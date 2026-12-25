#!/bin/sh
# Package relocatable Sidra compiler release tarball(s) into $DIST_DIR.
set -eu

VERSION="${VERSION:-dev}"
DIST_DIR="${DIST_DIR:-dist}"
BUILD_DIR="${BUILD_DIR:-build}"
CC="${CC:-clang}"

UNAME_S="$(uname -s)"
UNAME_M="$(uname -m)"

case "$UNAME_S" in
    Darwin) OS_NAME="darwin" ;;
    Linux)  OS_NAME="linux" ;;
    MINGW*|MSYS*|CYGWIN*) OS_NAME="windows" ;;
    *)      OS_NAME="$(echo "$UNAME_S" | tr '[:upper:]' '[:lower:]')" ;;
esac

if [ "${OS:-}" = "Windows_NT" ]; then
    OS_NAME="windows"
fi

EXE_EXT=""
if [ "$OS_NAME" = "windows" ]; then
    EXE_EXT=".exe"
fi

case "$UNAME_M" in
    arm64|aarch64) ARCH_NAME="arm64" ;;
    x86_64|amd64)  ARCH_NAME="x86_64" ;;
    *)             ARCH_NAME="$UNAME_M" ;;
esac

PYTHON="${PYTHON:-}"
if [ -z "$PYTHON" ]; then
    if command -v python3 >/dev/null 2>&1; then
        PYTHON="python3"
    else
        PYTHON="python"
    fi
fi

sha256_file() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum "$1" | awk '{print $1}'
    else
        shasum -a 256 "$1" | awk '{print $1}'
    fi
}

package_one() {
    pkg_os="$1"
    pkg_arch="$2"
    bin_path="$3"
    rt_path="$4"

    pkg_ext=""
    if [ "$pkg_os" = "windows" ]; then
        pkg_ext=".exe"
    fi

    stem="sidra-${VERSION}-${pkg_os}-${pkg_arch}"
    stage_root="$DIST_DIR/$stem"
    rm -rf "$stage_root"
    mkdir -p "$stage_root/bin" "$stage_root/lib/sidra"

    cp "$bin_path" "$stage_root/bin/sidra${pkg_ext}"
    chmod 0755 "$stage_root/bin/sidra${pkg_ext}" || true
    cp "$rt_path" "$stage_root/lib/libsidra_runtime.a"
    ver="${VERSION#v}"
    if [ -n "$ver" ]; then
        printf '%s\n' "$ver" > "$stage_root/lib/sidra/VERSION"
    fi
    bc_lib="$BUILD_DIR/libsidra_runtime_bc.a"
    bc_meta="$BUILD_DIR/libsidra_runtime_bc.meta"
    meta_os="$pkg_os"
    if [ "$meta_os" = "darwin" ]; then meta_os="macos"; fi
    if [ "$pkg_os" = "$OS_NAME" ] && [ "$pkg_arch" = "$ARCH_NAME" ] && [ -f "$bc_lib" ] && [ -f "$bc_meta" ]; then
        rt_hash="$(sha256_file "$rt_path")"
        bc_hash="$(sha256_file "$bc_lib")"
        meta_hash="$(grep '^native_hash=' "$bc_meta" | head -n 1 | cut -d= -f2- || true)"
        meta_bc_hash="$(grep '^bc_hash=' "$bc_meta" | head -n 1 | cut -d= -f2- || true)"
        meta_target="$(grep '^target=' "$bc_meta" | head -n 1 | cut -d= -f2- || true)"
        if [ "$meta_hash" = "$rt_hash" ] && [ "$meta_bc_hash" = "$bc_hash" ] && [ "$meta_target" = "${pkg_arch}-${meta_os}" ]; then
            cp "$bc_lib" "$stage_root/lib/libsidra_runtime_bc.a"
            cp "$bc_meta" "$stage_root/lib/libsidra_runtime_bc.meta"
        fi
    fi
    if [ -f "tools/sidra_lldb.py" ]; then
        cp "tools/sidra_lldb.py" "$stage_root/lib/sidra_lldb.py"
    fi
    cp README.md "$stage_root/README.md"

    if [ "$pkg_os" = "windows" ]; then
        archive="$DIST_DIR/${stem}.zip"
        rm -f "$archive"
        "$PYTHON" - "$DIST_DIR" "$stem" "$archive" << 'PY'
import os, sys, zipfile
dist_dir, stem, out_zip = sys.argv[1], sys.argv[2], sys.argv[3]
root = os.path.join(dist_dir, stem)
with zipfile.ZipFile(out_zip, "w", compression=zipfile.ZIP_DEFLATED) as zf:
    for base, dirs, files in os.walk(root):
        dirs.sort()
        for fn in sorted(files):
            full = os.path.join(base, fn)
            arc = os.path.relpath(full, dist_dir).replace("\\", "/")
            zf.write(full, arc)
PY
        rm -rf "$stage_root"
        sum="$(sha256_file "$archive")"
        printf "%s  %s\n" "$sum" "${stem}.zip" > "${archive}.sha256"
        echo "Packaged $archive ($sum)"
    else
        tarball="$DIST_DIR/${stem}.tar.gz"
        tar -C "$DIST_DIR" -czf "$tarball" "$stem"
        rm -rf "$stage_root"

        sum="$(sha256_file "$tarball")"
        printf "%s  %s\n" "$sum" "${stem}.tar.gz" > "${tarball}.sha256"
        echo "Packaged $tarball ($sum)"
    fi
}

mkdir -p "$DIST_DIR"
if [ -n "${SIDRA_BIN:-}" ]; then
    PKG_BIN="$SIDRA_BIN"
    if [ ! -f "$PKG_BIN" ]; then
        echo "ERROR: SIDRA_BIN does not exist: $PKG_BIN" >&2
        exit 1
    fi
else
    PKG_BIN="$BUILD_DIR/sidra3${EXE_EXT}"
    if [ ! -f "$PKG_BIN" ] && [ -f "$BUILD_DIR/sidra2${EXE_EXT}" ]; then
        PKG_BIN="$BUILD_DIR/sidra2${EXE_EXT}"
    fi
fi
package_one "$OS_NAME" "$ARCH_NAME" "$PKG_BIN" "$BUILD_DIR/libsidra_runtime.a"

# Optional cross-packaging of darwin-x86_64 on Apple Silicon macOS using the Universal SDK
if [ "${PACKAGE_DARWIN_X86_64:-0}" = "1" ] && [ "$OS_NAME" = "darwin" ] && [ "$ARCH_NAME" = "arm64" ]; then
    X64_DIR="$BUILD_DIR/darwin_x86_64"
    rm -rf "$X64_DIR"
    mkdir -p "$X64_DIR"

    "$PKG_BIN" --freestanding --no-project --src-root runtime/src -e runtime/src/runtime.sdr -o "$X64_DIR/runtime.ll"
    "$PKG_BIN" --freestanding --no-project --src-root runtime/src -e runtime/src/conc.sdr -o "$X64_DIR/conc.ll"
    "$PKG_BIN" --freestanding --no-project --src-root runtime/src -e runtime/src/base_fmt.sdr -o "$X64_DIR/base_fmt.ll"
    "$PKG_BIN" --freestanding --no-project --src-root runtime/src -e runtime/src/gc_verify.sdr -o "$X64_DIR/gc_verify.ll"
    "$PKG_BIN" --freestanding --no-project --src-root runtime/src -e runtime/src/sys_fs.sdr -o "$X64_DIR/sys_fs.ll"
    MACOSX_DEPLOYMENT_TARGET=14.0 "$CC" -target x86_64-apple-macosx14.0 -O2 -Wno-override-module -x ir -c "$X64_DIR/runtime.ll" -o "$X64_DIR/runtime.o" &
    p1=$!
    MACOSX_DEPLOYMENT_TARGET=14.0 "$CC" -target x86_64-apple-macosx14.0 -O2 -Wno-override-module -x ir -c "$X64_DIR/conc.ll" -o "$X64_DIR/conc.o" &
    p1b=$!
    MACOSX_DEPLOYMENT_TARGET=14.0 "$CC" -target x86_64-apple-macosx14.0 -Oz -Wno-override-module -x ir -c "$X64_DIR/base_fmt.ll" -o "$X64_DIR/base_fmt.o" &
    p1d=$!
    MACOSX_DEPLOYMENT_TARGET=14.0 "$CC" -target x86_64-apple-macosx14.0 -Oz -Wno-override-module -x ir -c "$X64_DIR/gc_verify.ll" -o "$X64_DIR/gc_verify.o" &
    p1c=$!
    MACOSX_DEPLOYMENT_TARGET=14.0 "$CC" -target x86_64-apple-macosx14.0 -Oz -Wno-override-module -x ir -c "$X64_DIR/sys_fs.ll" -o "$X64_DIR/sys_fs.o" &
    p2=$!
    MACOSX_DEPLOYMENT_TARGET=14.0 "$CC" -target x86_64-apple-macosx14.0 -O2 -Wall -Wextra -Iruntime/include -c runtime/sdr_pal.c -o "$X64_DIR/sdr_pal.o" &
    p3=$!
    MACOSX_DEPLOYMENT_TARGET=14.0 "$CC" -target x86_64-apple-macosx14.0 -Oz -Wall -Wextra -Iruntime/include -c runtime/sdr_os_fs.c -o "$X64_DIR/sdr_os_fs.o" &
    p4=$!
    MACOSX_DEPLOYMENT_TARGET=14.0 "$CC" -target x86_64-apple-macosx14.0 -Oz -Wall -Wextra -Iruntime/include -c runtime/sdr_os_net.c -o "$X64_DIR/sdr_os_net.o" &
    p5=$!
    MACOSX_DEPLOYMENT_TARGET=14.0 "$CC" -target x86_64-apple-macosx14.0 -O2 -Wall -Wextra -Iruntime/include -c runtime/sdr_os_poll.c -o "$X64_DIR/sdr_os_poll.o" &
    p6=$!
    MACOSX_DEPLOYMENT_TARGET=14.0 "$CC" -target x86_64-apple-macosx14.0 -Oz -Wall -Wextra -Iruntime/include -c runtime/sdr_os_proc.c -o "$X64_DIR/sdr_os_proc.o" &
    p7=$!
    wait_rc=0
    for pid in "$p1" "$p1b" "$p1c" "$p1d" "$p2" "$p3" "$p4" "$p5" "$p6" "$p7"; do
        wait "$pid" || wait_rc=$?
    done
    if [ "$wait_rc" -ne 0 ]; then
        exit "$wait_rc"
    fi
    ar rcs "$X64_DIR/libsidra_runtime.a" \
        "$X64_DIR/runtime.o" "$X64_DIR/conc.o" "$X64_DIR/base_fmt.o" "$X64_DIR/gc_verify.o" "$X64_DIR/sys_fs.o" \
        "$X64_DIR/sdr_pal.o" "$X64_DIR/sdr_os_fs.o" "$X64_DIR/sdr_os_net.o" "$X64_DIR/sdr_os_poll.o" "$X64_DIR/sdr_os_proc.o"

    SIDRA_TARGET_ARCH=x86_64 CC="$CC" "$PKG_BIN" build --runtime "$X64_DIR/libsidra_runtime.a" -O2 -o "$X64_DIR/sidra"
    package_one "darwin" "x86_64" "$X64_DIR/sidra" "$X64_DIR/libsidra_runtime.a"
    rm -rf "$X64_DIR"
fi
