#!/bin/sh
# Regression suite for LLVM symbol isolation across multi-CGU (--dev / -O2) and single-CGU builds.
# Verifies that non-exported top-level Sidra functions (e.g. write, read, close, exit, free,
# malloc, strlen, memcmp, gc_alloc, sdr_print_ln) are structurally isolated under `__sdr_fn_*`
# so they never collide with C/POSIX/libc/runtime symbols, while `main`, `@export` (`pub extern`),
# CLI `--export`, `extern`, and incremental `--dev` CGU caching remain intact.
set -eu

SIDRA_TEST_PREFIX="sidra_cgu_sym_iso"
. "$(dirname "$0")/lib_llvm_test.sh"

# ---------------------------------------------------------------------------
# 1. Multi-CGU (--dev & -O2) + Single-CGU: POSIX/libc/runtime symbol shadowing
#    alongside real printLn, sys.fs file I/O, sys.env, GC alloc, and String ==
# ---------------------------------------------------------------------------
PROJ1="$TMP_DIR/posix_clash"
mkdir -p "$PROJ1/src"
cat > "$PROJ1/sidra.toml" << 'EOF'
name = "posix_clash"
version = "0.1.0"
entry = "src/main.sdr"
EOF

cat > "$PROJ1/src/helper.sdr" << 'EOF'
pub def bump(x: Int): Int = x * 2 + 1
pub def tagStr(s: String): String = "[" + s + "]"
EOF

cat > "$PROJ1/src/main.sdr" << 'EOF'
use std.str.intToStr
use std.option.{Some, None}
use std.result.{Ok, Err}
use sys.env.{argCount, argAt, getEnv}
use sys.fs.{writeFile, readFile}
use helper.{bump, tagStr}

// All of these names collide with POSIX / libc / Sidra runtime symbols if emitted bare!
// Use non-trivial recursive or String-dereferencing bodies so neither -O0 nor -O2 can hide
// a misrouted C/POSIX call (e.g. POSIX `write(1, buf, len)` passing fd=1 as String* -> SIGSEGV).
def write(s: String): Int =
    if (strLen(s) <= 0) 0 else 1 + write(strSlice(s, 1, strLen(s)))

def read(s: String): Int =
    if (strLen(s) <= 0) 0 else 2 + read(strSlice(s, 1, strLen(s)))

def close(n: Int): Int =
    if (n <= 0) 0 else 1 + close(n - 1)

def exit(n: Int): Int =
    if (n <= 0) 0 else 3 + exit(n - 1)

def free(s: String): Int =
    strLen(tagStr(s))

def malloc(n: Int): Int =
    bump(n)

def open(s: String): Int =
    strLen(s) + 10

def strlen(n: Int): Int =
    if (n <= 0) 0 else 1 + strlen(n - 1)

def memcmp(a: Int, b: Int): Int =
    if (a == b) 7 else 9

def gc_alloc(n: Int): Int =
    n * 11

def sdr_print_ln(s: String): Int =
    strLen(s) * 4

def abort(n: Int): Int =
    n + 100

def main(): Void = {
    let tmpPath = if (argCount() > 1) argAt(1) else "";
    let w = write("hello");
    let r = read("abc");
    let c = close(4);
    let e = exit(3);
    let f = free("xy");
    let m = malloc(5);
    let o = open("z");
    let sl = strlen(6);
    let mc = memcmp(2, 2);
    let ga = gc_alloc(3);
    let sp = sdr_print_ln("ok");
    let ab = abort(1);

    // Exercise real runtime I/O (writeFile/readFile -> open/read/write/close/free),
    // env lookup (getEnv -> getenv/strlen), GC heap allocation, and String == (memcmp).
    let ioOk = if (strLen(tmpPath) > 0) {
        let _ = writeFile(tmpPath, "roundtrip-ok");
        match readFile(tmpPath) {
            Ok(txt) -> if (txt == "roundtrip-ok") 1 else 0,
            Err(_) -> 0,
        }
    } else 0;
    let envOk = match getEnv("SIDRA_SYM_ISO_PROBE") {
        Some(v) -> if (v == "probe-value-42") 1 else 0,
        None -> 0,
    };
    let total = w + r + c + e + f + m + o + sl + mc + ga + sp + ab;
    printLn(intToStr(total) + ":" + intToStr(ioOk) + ":" + intToStr(envOk))
}
EOF

# Expected: w=5 r=6 c=4 e=9 f=4 m=11 o=11 sl=6 mc=7 ga=33 sp=8 ab=101 => total = 205
EXPECTED_1="205:1:1"

# (1a) `sidra check` must pass cleanly with zero warnings
CHK_OUT="$(cd "$PROJ1" && "$ABS_SIDRA_BIN" check --no-cache 2>&1)"
if printf '%s\n' "$CHK_OUT" | grep -q "warning\["; then
    echo "FAIL [cgu_sym_iso_check]: unexpected warnings: $CHK_OUT" >&2
    exit 1
fi

# (1b) Emit single-CGU LLVM IR (-O2 and --dev), verify with opt, and assert structural isolation
(cd "$PROJ1" && "$ABS_SIDRA_BIN" build -O2 --no-cache -e -o "$TMP_DIR/posix_clash_o2.ll")
(cd "$PROJ1" && "$ABS_SIDRA_BIN" build --dev --no-cache -e -o "$TMP_DIR/posix_clash_dev.ll")
verify_ir "$TMP_DIR/posix_clash_o2.ll"
verify_ir "$TMP_DIR/posix_clash_dev.ll"
"$PYTHON" - "$TMP_DIR/posix_clash_dev.ll" "$TMP_DIR/posix_clash_o2.ll" << 'PYEOF'
import re, sys
dev_ir = open(sys.argv[1], encoding="utf-8").read()
o2_ir = open(sys.argv[2], encoding="utf-8").read()
all_fns = ["write", "read", "close", "exit", "free", "malloc", "open", "strlen", "memcmp", "gc_alloc", "sdr_print_ln", "abort"]
for fn in all_fns:
    assert not re.search(rf'^define [^\n]*@{fn}\(', dev_ir, re.M), f"bare @{fn} definition leaked into --dev LLVM IR!"
    assert not re.search(rf'^define [^\n]*@{fn}\(', o2_ir, re.M), f"bare @{fn} definition leaked into -O2 LLVM IR!"
    assert re.search(rf'^define internal [^\n]*@__sdr_fn_{fn}\(', dev_ir, re.M), f"missing isolated @__sdr_fn_{fn} in --dev IR!"
for fn in ["write", "read", "close", "exit", "strlen"]:
    assert re.search(rf'^define internal [^\n]*@__sdr_fn_{fn}\(', o2_ir, re.M), f"missing isolated @__sdr_fn_{fn} in -O2 IR!"
# Runtime declares for strlen & gc_alloc must NOT be suppressed by user defs
for label, ir in [("dev", dev_ir), ("o2", o2_ir)]:
    assert re.search(r'^declare i64 @strlen\(ptr\)', ir, re.M), f"{label}: missing libc declare @strlen(ptr)"
    assert re.search(r'^declare noalias nonnull ptr @gc_alloc\(i64\)', ir, re.M), f"{label}: missing runtime declare @gc_alloc(i64)"
    assert re.search(r'^define i32 @main\(i32 %argc, ptr %argv\)', ir, re.M), f"{label}: missing C entry @main"
PYEOF

# (1c) Build & execute in --dev (jobs=1 and jobs=4), -O2 multi-CGU (jobs=1 and jobs=4), and --single-cgu -O2
(cd "$PROJ1" && SIDRA_JOBS=1 "$ABS_SIDRA_BIN" build --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/posix_dev_j1$EXE_EXT")
(cd "$PROJ1" && SIDRA_JOBS=4 "$ABS_SIDRA_BIN" build --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/posix_dev_j4$EXE_EXT")
(cd "$PROJ1" && SIDRA_JOBS=1 "$ABS_SIDRA_BIN" build -O2 --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/posix_o2_j1$EXE_EXT")
(cd "$PROJ1" && SIDRA_JOBS=4 "$ABS_SIDRA_BIN" build -O2 --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/posix_o2_j4$EXE_EXT")
(cd "$PROJ1" && "$ABS_SIDRA_BIN" build --single-cgu -O2 --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/posix_single$EXE_EXT")

IO_FILE="$TMP_DIR/io_probe.txt"
assert_eq "cgu_sym_iso_dev_j1" "$EXPECTED_1" "$(SIDRA_SYM_ISO_PROBE=probe-value-42 "$TMP_DIR/posix_dev_j1$EXE_EXT" "$IO_FILE")"
assert_eq "cgu_sym_iso_dev_j4" "$EXPECTED_1" "$(SIDRA_SYM_ISO_PROBE=probe-value-42 "$TMP_DIR/posix_dev_j4$EXE_EXT" "$IO_FILE")"
assert_eq "cgu_sym_iso_o2_j1" "$EXPECTED_1" "$(SIDRA_SYM_ISO_PROBE=probe-value-42 "$TMP_DIR/posix_o2_j1$EXE_EXT" "$IO_FILE")"
assert_eq "cgu_sym_iso_o2_j4" "$EXPECTED_1" "$(SIDRA_SYM_ISO_PROBE=probe-value-42 "$TMP_DIR/posix_o2_j4$EXE_EXT" "$IO_FILE")"
assert_eq "cgu_sym_iso_single_o2" "$EXPECTED_1" "$(SIDRA_SYM_ISO_PROBE=probe-value-42 "$TMP_DIR/posix_single$EXE_EXT" "$IO_FILE")"
echo "PASS [cgu_sym_iso_posix_shadow]: --dev (j1/j4), -O2 multi-CGU (j1/j4), and --single-cgu -O2 zero-SIGSEGV parity ($EXPECTED_1)"
PASS=$((PASS + 1))

# ---------------------------------------------------------------------------
# 2. Incremental `--dev` CGU cache hit & dirty-bucket rebuild with POSIX-named fns
# ---------------------------------------------------------------------------
CACHE_DEV="$TMP_DIR/dev_cache"
(cd "$PROJ1" && SIDRA_CACHE_DIR="$CACHE_DEV" "$ABS_SIDRA_BIN" build --dev --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/posix_inc_1$EXE_EXT")
assert_eq "cgu_sym_iso_inc_cold" "$EXPECTED_1" "$(SIDRA_SYM_ISO_PROBE=probe-value-42 "$TMP_DIR/posix_inc_1$EXE_EXT" "$IO_FILE")"

# Edit helper.sdr body (`bump` changes from x*2+1 to x*2+101 => total +100 => 305)
cat > "$PROJ1/src/helper.sdr" << 'EOF'
pub def bump(x: Int): Int = x * 2 + 101
pub def tagStr(s: String): String = "[" + s + "]"
EOF
(cd "$PROJ1" && SIDRA_CACHE_DIR="$CACHE_DEV" "$ABS_SIDRA_BIN" build --dev --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/posix_inc_2$EXE_EXT")
assert_eq "cgu_sym_iso_inc_warm" "305:1:1" "$(SIDRA_SYM_ISO_PROBE=probe-value-42 "$TMP_DIR/posix_inc_2$EXE_EXT" "$IO_FILE")"
echo "PASS [cgu_sym_iso_dev_cache]: incremental --dev CGU rebuild preserved symbol isolation (305:1:1)"
PASS=$((PASS + 1))

# ---------------------------------------------------------------------------
# 3. `@export` (`pub extern`), CLI `--export`, `extern` coexistence, and
#    adversarial `__sdr_fn_*` export fallback + declaration-order independence
# ---------------------------------------------------------------------------
PROJ2="$TMP_DIR/export_coexist"
mkdir -p "$PROJ2/src"
cat > "$PROJ2/sidra.toml" << 'EOF'
name = "export_coexist"
version = "0.1.0"
entry = "src/main.sdr"
EOF

cat > "$PROJ2/src/extra.sdr" << 'EOF'
pub def helperA(x: Int): Int = x + 3
pub def helperB(x: Int): Int = x * 2
pub def helperC(x: Int): Int = helperA(x) + helperB(x)
pub def helperD(x: Int): Int = helperC(x) + 1
EOF

cat > "$PROJ2/src/main.sdr" << 'EOF'
use extra.{helperA, helperB, helperC, helperD}

// Non-exported top-level user functions colliding with libc/POSIX + user extern
def write(s: String): Int =
    if (strLen(s) <= 0) 0 else 1 + write(strSlice(s, 1, strLen(s)))

def strlen(n: Int): Int =
    if (n <= 0) 0 else 10 + strlen(n - 1)

def c_double(n: Int): Int =
    if (n <= 0) 999 else 1 + c_double(n - 1)

// Explicit `extern` with the exact same C link name as user `def c_double` and `def strlen`!
extern "c_double" def extDouble(x: Int): Int
extern "strlen" def extStrlen(s: String): Int

// Explicit `@export` (`pub extern`) with both renamed and same-name C ABI symbols
pub extern "sdr_iso_api" def exportedApi(x: Int): Int =
    write("abcd") + strlen(2) + extDouble(x) + extStrlen("hello!") + helperD(1) + c_double(1)

pub extern "sdr_iso_same" def sdr_iso_same(x: Int): Int =
    helperA(x) + helperB(x)

// Adversarial: explicit C export occupying `__sdr_fn_foo` alongside user `def foo`
def foo(n: Int): Int =
    if (n <= 0) 10 else 1 + foo(n - 1)
pub extern "__sdr_fn_foo" def barExport(x: Int): Int = foo(x) + 5

// CLI `--export cliExported` target
pub def cliExported(x: Int): Int = x + 7 + helperC(0)

def main(): Void = ()
EOF

cat > "$TMP_DIR/host_driver.c" << 'EOF'
#include <stdio.h>
#include <stdint.h>

int64_t c_double(int64_t x) { return x * 2; }

extern void __sidra_init(void);
extern int64_t sdr_iso_api(int64_t x);
extern int64_t sdr_iso_same(int64_t x);
extern int64_t __sdr_fn_foo(int64_t x);
extern int64_t cliExported(int64_t x, void *fvs);

int main(void) {
    __sidra_init();
    int64_t a = sdr_iso_api(5);    // 4 + 20 + 10 + 6 + (4+2+1=7) = 47
    int64_t b = sdr_iso_same(4);   // 7 + 8 = 15
    int64_t c = __sdr_fn_foo(3);   // (3 + 10) + 5 = 18
    int64_t d = cliExported(10, NULL); // 10 + 7 + 3 = 20
    printf("%lld:%lld:%lld:%lld\n", (long long)a, (long long)b, (long long)c, (long long)d);
    return 0;
}
EOF

"$CC" $HOST_CC_TARGET -O2 -c "$TMP_DIR/host_driver.c" -o "$TMP_DIR/host_driver.o"

# Build as staticlib in BOTH -O2 and --dev (multi-CGU!) with `--export cliExported`
(cd "$PROJ2" && "$ABS_SIDRA_BIN" build --no-main -O2 --no-cache --export cliExported -e -o "$TMP_DIR/export_coexist.ll")
verify_ir "$TMP_DIR/export_coexist.ll"
"$PYTHON" - "$TMP_DIR/export_coexist.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
# Public C exports retain exact external names
assert re.search(r'^define i64 @sdr_iso_api\(i64 %carg0\)', ir, re.M), "missing C export @sdr_iso_api"
assert re.search(r'^define i64 @sdr_iso_same\(i64 %carg0\)', ir, re.M), "missing C export @sdr_iso_same"
assert re.search(r'^define i64 @__sdr_fn_foo\(i64 %carg0\)', ir, re.M), "missing C export @__sdr_fn_foo"
assert re.search(r'^define i64 @cliExported\(i64 %arg0, ptr %fvs\)', ir, re.M), "missing CLI export @cliExported"
# User `def foo` must fall back to `__sdr_fn$0$foo` cleanly without colliding with C export `@__sdr_fn_foo`
assert re.search(r'^define internal [^\n]*@"__sdr_fn\$0\$foo"\(', ir, re.M), "expected fallback @\"__sdr_fn$0$foo\" for user def foo"
# User `def c_double` must NOT suppress `declare i64 @c_double(i64)`
assert re.search(r'^declare i64 @c_double\(i64\)', ir, re.M), "missing extern declare @c_double"
assert re.search(r'^define internal [^\n]*@__sdr_fn_c_double\(', ir, re.M), "missing isolated @__sdr_fn_c_double"
PYEOF

(cd "$PROJ2" && "$ABS_SIDRA_BIN" build --no-main --dev --no-cache --export cliExported --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/libcoexist_dev.a")
(cd "$PROJ2" && "$ABS_SIDRA_BIN" build --no-main -O2 --no-cache --export cliExported --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/libcoexist_o2.a")

"$CC" $HOST_CC_TARGET -O2 $HOST_CC_PTHREAD "$TMP_DIR/host_driver.o" "$TMP_DIR/libcoexist_dev.a" "$SIDRA_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/host_dev$EXE_EXT"
"$CC" $HOST_CC_TARGET -O2 $HOST_CC_PTHREAD "$TMP_DIR/host_driver.o" "$TMP_DIR/libcoexist_o2.a" "$SIDRA_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/host_o2$EXE_EXT"

assert_eq "cgu_sym_iso_export_coexist_dev" "1047:15:18:20" "$("$TMP_DIR/host_dev$EXE_EXT")"
assert_eq "cgu_sym_iso_export_coexist_o2" "1047:15:18:20" "$("$TMP_DIR/host_o2$EXE_EXT")"

# Verify actual object archive symbol tables (ELF/Mach-O) expose ONLY explicit exports,
# never bare `write`/`strlen`/`c_double`!
if [ "$IS_WIN" = "0" ] && command -v nm >/dev/null 2>&1; then
    for lib in "$TMP_DIR/libcoexist_dev.a" "$TMP_DIR/libcoexist_o2.a"; do
        NM_ALL="$(nm "$lib" 2>/dev/null || true)"
        NM_GLOB="$(nm -g "$lib" 2>/dev/null || true)"
        "$PYTHON" - "$NM_ALL" "$NM_GLOB" "$lib" << 'PYEOF'
import re, sys
nm_all, nm_glob, lib = sys.argv[1], sys.argv[2], sys.argv[3]
def parse_defined(txt):
    out = set()
    for line in txt.splitlines():
        m = re.match(r'^[0-9a-fA-F]+\s+[Tt]\s+(\S+)$', line.strip())
        if m:
            sym = m.group(1)
            if sys.platform == "darwin" and sym.startswith("_"):
                sym = sym[1:]
            out.add(sym)
    return out
all_syms = parse_defined(nm_all)
glob_syms = parse_defined(nm_glob)
for forbidden in ["write", "strlen", "c_double", "foo"]:
    assert forbidden not in all_syms, f"{lib}: forbidden bare user symbol '{forbidden}' leaked into object symbol table!"
for required in ["__sidra_init", "sdr_iso_api", "sdr_iso_same", "__sdr_fn_foo", "cliExported"]:
    assert required in glob_syms, f"{lib}: required exported symbol '{required}' missing from global symbol table (got {sorted(glob_syms)[:20]})!"
PYEOF
    done
    echo "PASS [cgu_sym_iso_nm_symtab]: archive symbol tables verified (zero bare user symbols, all exports intact)"
    PASS=$((PASS + 1))
fi

# Declaration-order independence: swapping `def foo` and `pub extern "__sdr_fn_foo" def barExport`
# must yield identical fallback symbol `@"__sdr_fn$0$foo"` and identical runtime behavior.
cat > "$TMP_DIR/order_a.sdr" << 'EOF'
def foo(n: Int): Int = if (n <= 0) 10 else 1 + foo(n - 1)
pub extern "__sdr_fn_foo" def barExport(x: Int): Int = foo(x) + 5
def main(): Void = ()
EOF
cat > "$TMP_DIR/order_b.sdr" << 'EOF'
pub extern "__sdr_fn_foo" def barExport(x: Int): Int = foo(x) + 5
def foo(n: Int): Int = if (n <= 0) 10 else 1 + foo(n - 1)
def main(): Void = ()
EOF
"$ABS_SIDRA_BIN" --no-project --no-main -O2 --no-cache -e "$TMP_DIR/order_a.sdr" -o "$TMP_DIR/order_a.ll"
"$ABS_SIDRA_BIN" --no-project --no-main -O2 --no-cache -e "$TMP_DIR/order_b.sdr" -o "$TMP_DIR/order_b.ll"
verify_ir "$TMP_DIR/order_a.ll"
verify_ir "$TMP_DIR/order_b.ll"
"$PYTHON" - "$TMP_DIR/order_a.ll" "$TMP_DIR/order_b.ll" << 'PYEOF'
import re, sys
for p in sys.argv[1:]:
    ir = open(p, encoding="utf-8").read()
    assert re.search(r'^define i64 @__sdr_fn_foo\(i64 %carg0\)', ir, re.M), f"{p}: missing @__sdr_fn_foo"
    assert re.search(r'^define internal [^\n]*@"__sdr_fn\$0\$foo"\(', ir, re.M), f"{p}: missing @\"__sdr_fn$0$foo\""
PYEOF
echo "PASS [cgu_sym_iso_exports_and_order]: @export, --export, extern coexistence & __sdr_fn_* fallback order-independence verified"
PASS=$((PASS + 1))

echo "All $PASS CGU symbol isolation tests passed!"
