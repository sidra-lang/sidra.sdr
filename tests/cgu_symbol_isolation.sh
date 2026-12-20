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
# Assert via SIDRA_CACHE_STATS=1 that multi-CGU builds actually emit >1 CGU while --single-cgu emits 1.
STATS_DEV_J1="$(cd "$PROJ1" && SIDRA_CACHE_STATS=1 SIDRA_JOBS=1 "$ABS_SIDRA_BIN" build --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/posix_dev_j1$EXE_EXT" 2>&1)"
STATS_DEV_J4="$(cd "$PROJ1" && SIDRA_CACHE_STATS=1 SIDRA_JOBS=4 "$ABS_SIDRA_BIN" build --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/posix_dev_j4$EXE_EXT" 2>&1)"
STATS_O2_J1="$(cd "$PROJ1" && SIDRA_CACHE_STATS=1 SIDRA_JOBS=1 "$ABS_SIDRA_BIN" build -O2 --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/posix_o2_j1$EXE_EXT" 2>&1)"
STATS_O2_J4="$(cd "$PROJ1" && SIDRA_CACHE_STATS=1 SIDRA_JOBS=4 "$ABS_SIDRA_BIN" build -O2 --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/posix_o2_j4$EXE_EXT" 2>&1)"
STATS_SINGLE="$(cd "$PROJ1" && SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" build --single-cgu -O2 --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/posix_single$EXE_EXT" 2>&1)"

"$PYTHON" - "$STATS_DEV_J1" "$STATS_DEV_J4" "$STATS_O2_J1" "$STATS_O2_J4" "$STATS_SINGLE" << 'PYEOF'
import re, sys
def extract_cgu_total(label, txt):
    m = re.search(r'\[sidra-cache\]\s+cgu_total=(\d+)', txt)
    assert m, f"{label}: missing [sidra-cache] cgu_total line in:\n{txt}"
    return int(m.group(1))
for label, txt in zip(["dev_j1", "dev_j4", "o2_j1", "o2_j4"], sys.argv[1:5]):
    n = extract_cgu_total(label, txt)
    assert n > 1, f"{label}: expected multi-CGU (cgu_total > 1), got cgu_total={n}"
n_single = extract_cgu_total("single_o2", sys.argv[5])
assert n_single == 1, f"single_o2: expected cgu_total == 1, got {n_single}"
PYEOF

IO_FILE="$TMP_DIR/io_probe.txt"
assert_eq "cgu_sym_iso_dev_j1" "$EXPECTED_1" "$(SIDRA_SYM_ISO_PROBE=probe-value-42 "$TMP_DIR/posix_dev_j1$EXE_EXT" "$IO_FILE")"
assert_eq "cgu_sym_iso_dev_j4" "$EXPECTED_1" "$(SIDRA_SYM_ISO_PROBE=probe-value-42 "$TMP_DIR/posix_dev_j4$EXE_EXT" "$IO_FILE")"
assert_eq "cgu_sym_iso_o2_j1" "$EXPECTED_1" "$(SIDRA_SYM_ISO_PROBE=probe-value-42 "$TMP_DIR/posix_o2_j1$EXE_EXT" "$IO_FILE")"
assert_eq "cgu_sym_iso_o2_j4" "$EXPECTED_1" "$(SIDRA_SYM_ISO_PROBE=probe-value-42 "$TMP_DIR/posix_o2_j4$EXE_EXT" "$IO_FILE")"
assert_eq "cgu_sym_iso_single_o2" "$EXPECTED_1" "$(SIDRA_SYM_ISO_PROBE=probe-value-42 "$TMP_DIR/posix_single$EXE_EXT" "$IO_FILE")"
echo "PASS [cgu_sym_iso_posix_shadow]: --dev (j1/j4), -O2 multi-CGU (j1/j4, cgu_total>1), and --single-cgu -O2 zero-SIGSEGV parity ($EXPECTED_1)"
PASS=$((PASS + 1))

# ---------------------------------------------------------------------------
# 2. Incremental `--dev` CGU cache hit & dirty-bucket rebuild with POSIX-named fns
# ---------------------------------------------------------------------------
CACHE_DEV="$TMP_DIR/dev_cache"
STATS_INC1="$(cd "$PROJ1" && SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$CACHE_DEV" "$ABS_SIDRA_BIN" build --dev --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/posix_inc_1$EXE_EXT" 2>&1)"
assert_eq "cgu_sym_iso_inc_cold" "$EXPECTED_1" "$(SIDRA_SYM_ISO_PROBE=probe-value-42 "$TMP_DIR/posix_inc_1$EXE_EXT" "$IO_FILE")"

# Edit helper.sdr body (`bump` changes from x*2+1 to x*2+101 => total +100 => 305)
cat > "$PROJ1/src/helper.sdr" << 'EOF'
pub def bump(x: Int): Int = x * 2 + 101
pub def tagStr(s: String): String = "[" + s + "]"
EOF
STATS_INC2="$(cd "$PROJ1" && SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$CACHE_DEV" "$ABS_SIDRA_BIN" build --dev --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/posix_inc_2$EXE_EXT" 2>&1)"
"$PYTHON" - "$STATS_INC1" "$STATS_INC2" << 'PYEOF'
import re, sys
m1 = re.search(r'\[sidra-cache\]\s+cgu_total=(\d+)', sys.argv[1])
assert m1 and int(m1.group(1)) > 1, f"cold inc build expected multi-CGU: {sys.argv[1]}"
m2 = re.search(r'\[sidra-cache\]\s+cgu_total=(\d+)\s+cgu_hit=(\d+)', sys.argv[2])
assert m2 and int(m2.group(1)) > 1 and int(m2.group(2)) >= 1, f"warm inc build expected multi-CGU cache hit: {sys.argv[2]}"
PYEOF
assert_eq "cgu_sym_iso_inc_warm" "305:1:1" "$(SIDRA_SYM_ISO_PROBE=probe-value-42 "$TMP_DIR/posix_inc_2$EXE_EXT" "$IO_FILE")"
echo "PASS [cgu_sym_iso_dev_cache]: incremental --dev multi-CGU rebuild preserved symbol isolation (305:1:1)"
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

# Build as staticlib (.a archives emit via the single-IR archive path) in BOTH -O2 and --dev
# with `--export cliExported`, then verify symbol tables and C host calls.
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

# Also verify `@export`, `extern` coexistence, and `__sdr_fn_foo` fallback in true multi-CGU executables (`cgu_total > 1`)
PROJ2_EXE="$TMP_DIR/export_coexist_mcgu"
mkdir -p "$PROJ2_EXE/src"
cat > "$PROJ2_EXE/sidra.toml" << 'EOF'
name = "export_coexist_mcgu"
version = "0.1.0"
entry = "src/main.sdr"

[target.native]
c_sources = ["src/native_double.c"]
EOF
cat > "$PROJ2_EXE/src/native_double.c" << 'EOF'
#include <stdint.h>
int64_t c_double_mcgu(int64_t x) { return x * 2; }
EOF
cat > "$PROJ2_EXE/src/extra.sdr" << 'EOF'
pub def helperA(x: Int): Int = if (x <= 0) 3 else 1 + helperA(x - 1)
pub def helperB(x: Int): Int = if (x <= 0) 0 else 2 + helperB(x - 1)
pub def helperC(x: Int): Int = helperA(x) + helperB(x)
pub def helperD(x: Int): Int = helperC(x) + 1
pub def pad1(n: Int): Int = if (n <= 0) 1 else 1 + pad1(n - 1)
pub def pad2(n: Int): Int = if (n <= 0) 2 else 1 + pad2(n - 1)
pub def pad3(n: Int): Int = if (n <= 0) 3 else 1 + pad3(n - 1)
pub def pad4(n: Int): Int = if (n <= 0) 4 else 1 + pad4(n - 1)
pub def pad5(n: Int): Int = if (n <= 0) 5 else 1 + pad5(n - 1)
pub def pad6(n: Int): Int = if (n <= 0) 6 else 1 + pad6(n - 1)
pub def pad7(n: Int): Int = if (n <= 0) 7 else 1 + pad7(n - 1)
pub def pad8(n: Int): Int = if (n <= 0) 8 else 1 + pad8(n - 1)
EOF
cat > "$PROJ2_EXE/src/main.sdr" << 'EOF'
use std.str.intToStr
use extra.{helperA, helperB, helperC, helperD, pad1, pad2, pad3, pad4, pad5, pad6, pad7, pad8}

def write(s: String): Int =
    if (strLen(s) <= 0) 0 else 1 + write(strSlice(s, 1, strLen(s)))

def strlen(n: Int): Int =
    if (n <= 0) 0 else 10 + strlen(n - 1)

def c_double_mcgu(n: Int): Int =
    if (n <= 0) 999 else 1 + c_double_mcgu(n - 1)

extern "c_double_mcgu" def extDouble(x: Int): Int
extern "strlen" def extStrlen(s: String): Int

def foo(n: Int): Int =
    if (n <= 0) 10 else 1 + foo(n - 1)

pub extern "__sdr_fn_foo" def barExport(x: Int): Int = foo(x) + 5
pub extern "sdr_mcgu_api" def exportedApi(x: Int): Int =
    write("abcd") + strlen(2) + extDouble(x) + extStrlen("hello!") + helperD(1) + c_double_mcgu(1)

def main(): Void = {
    let a = exportedApi(5);
    let b = barExport(3);
    let c = helperA(4) + helperB(4) + helperC(0)
        + pad1(1) + pad2(1) + pad3(1) + pad4(1) + pad5(1) + pad6(1) + pad7(1) + pad8(1);
    printLn(intToStr(a) + ":" + intToStr(b) + ":" + intToStr(c))
}
EOF
STATS_MCGU_DEV="$(cd "$PROJ2_EXE" && SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" build --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/coexist_mcgu_dev$EXE_EXT" 2>&1)"
STATS_MCGU_O2="$(cd "$PROJ2_EXE" && SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" build -O2 --no-cache --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/coexist_mcgu_o2$EXE_EXT" 2>&1)"
"$PYTHON" - "$STATS_MCGU_DEV" "$STATS_MCGU_O2" << 'PYEOF'
import re, sys
for label, txt in [("coexist_mcgu_dev", sys.argv[1]), ("coexist_mcgu_o2", sys.argv[2])]:
    m = re.search(r'\[sidra-cache\]\s+cgu_total=(\d+)', txt)
    assert m and int(m.group(1)) > 1, f"{label}: expected multi-CGU (cgu_total > 1), got:\n{txt}"
PYEOF
# pad1(1)..pad8(1) = 2+3+4+5+6+7+8+9 = 44; helperA(4)=7, helperB(4)=8, helperC(0)=3 => 18 + 44 = 62
assert_eq "cgu_sym_iso_coexist_mcgu_dev" "1047:18:62" "$("$TMP_DIR/coexist_mcgu_dev$EXE_EXT")"
assert_eq "cgu_sym_iso_coexist_mcgu_o2" "1047:18:62" "$("$TMP_DIR/coexist_mcgu_o2$EXE_EXT")"
echo "PASS [cgu_sym_iso_coexist_mcgu]: multi-CGU (cgu_total>1) --dev & -O2 export/extern/__sdr_fn_* fallback verified (1047:18:62)"
PASS=$((PASS + 1))

# ---------------------------------------------------------------------------
# 4. Freestanding `__rtGlobal` / `__rtTls` storage symbol coexistence & fallback
# ---------------------------------------------------------------------------
FS_DIR="$TMP_DIR/freestanding_rt_syms"
mkdir -p "$FS_DIR"

# (4a) `__rtGlobal("__sdr_fn_foo")` coexisting with internal `def foo`
cat > "$FS_DIR/rt_global_pref.sdr" << 'EOF'
def foo(n: Int): Int = if (n <= 0) 1 else 1 + foo(n - 1)
pub extern "fs_api_global" def api(n: Int): Int = {
    let g: Cell Int = __rtGlobal("__sdr_fn_foo");
    g <- @g + 10;
    foo(n) + @g
}
EOF

"$ABS_SIDRA_BIN" build --no-cache --freestanding --single-cgu --no-project -O2 -c "$FS_DIR/rt_global_pref.sdr" -o "$FS_DIR/rt_global_pref_o2.o"
"$ABS_SIDRA_BIN" build --no-cache --freestanding --dev --no-project -c "$FS_DIR/rt_global_pref.sdr" -o "$FS_DIR/rt_global_pref_dev.o"
"$ABS_SIDRA_BIN" --freestanding --no-project -O2 -e "$FS_DIR/rt_global_pref.sdr" -o "$FS_DIR/rt_global_pref.ll"
verify_ir "$FS_DIR/rt_global_pref.ll"
"$PYTHON" - "$FS_DIR/rt_global_pref.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
assert '@__sdr_fn_foo = global i64 zeroinitializer' in ir, f"missing __rtGlobal @__sdr_fn_foo:\n{ir}"
assert re.search(r'^define internal [^\n]*@"__sdr_fn\$0\$foo"\(', ir, re.M), f"expected fallback @\"__sdr_fn$0$foo\":\n{ir}"
PYEOF

# (4b) `__rtTls("__sdr_fn_foo")` coexisting with internal `def foo`
cat > "$FS_DIR/rt_tls_pref.sdr" << 'EOF'
def foo(n: Int): Int = if (n <= 0) 2 else 1 + foo(n - 1)
pub extern "fs_api_tls" def api(n: Int): Int = {
    let t: Cell Int = __rtTls("__sdr_fn_foo");
    t <- @t + 20;
    foo(n) + @t
}
EOF

"$ABS_SIDRA_BIN" build --no-cache --freestanding --single-cgu --no-project -O2 -c "$FS_DIR/rt_tls_pref.sdr" -o "$FS_DIR/rt_tls_pref_o2.o"
"$ABS_SIDRA_BIN" build --no-cache --freestanding --dev --no-project -c "$FS_DIR/rt_tls_pref.sdr" -o "$FS_DIR/rt_tls_pref_dev.o"
"$ABS_SIDRA_BIN" --freestanding --no-project -O2 -e "$FS_DIR/rt_tls_pref.sdr" -o "$FS_DIR/rt_tls_pref.ll"
verify_ir "$FS_DIR/rt_tls_pref.ll"
"$PYTHON" - "$FS_DIR/rt_tls_pref.ll" << 'PYEOF'
import re, sys
ir = open(sys.argv[1], encoding="utf-8").read()
assert '@__sdr_fn_foo = thread_local global i64 zeroinitializer' in ir, f"missing __rtTls @__sdr_fn_foo:\n{ir}"
assert re.search(r'^define internal [^\n]*@"__sdr_fn\$0\$foo"\(', ir, re.M), f"expected fallback @\"__sdr_fn$0$foo\":\n{ir}"
PYEOF

# (4c) Chained occupation: `pub extern "__sdr_fn_foo"` + `__rtTls("__sdr_fn$0$foo")` + `__rtGlobal("__sdr_fn$1$foo")`
#      forces internal `def foo` to skip to `@"__sdr_fn$2$foo"` (order-independent)
cat > "$FS_DIR/rt_chain_a.sdr" << 'EOF'
def foo(n: Int): Int = if (n <= 0) 3 else 1 + foo(n - 1)
pub extern "__sdr_fn_foo" def expFoo(n: Int): Int = {
    let t: Cell Int = __rtTls("__sdr_fn$0$foo");
    let g: Cell Int = __rtGlobal("__sdr_fn$1$foo");
    t <- @t + 4;
    g <- @g + 7;
    foo(n) + @t + @g
}
EOF
cat > "$FS_DIR/rt_chain_b.sdr" << 'EOF'
pub extern "__sdr_fn_foo" def expFoo(n: Int): Int = {
    let t: Cell Int = __rtTls("__sdr_fn$0$foo");
    let g: Cell Int = __rtGlobal("__sdr_fn$1$foo");
    t <- @t + 4;
    g <- @g + 7;
    foo(n) + @t + @g
}
def foo(n: Int): Int = if (n <= 0) 3 else 1 + foo(n - 1)
EOF

"$ABS_SIDRA_BIN" build --no-cache --freestanding --single-cgu --no-project -O2 -c "$FS_DIR/rt_chain_a.sdr" -o "$FS_DIR/rt_chain_o2.o"
"$ABS_SIDRA_BIN" build --no-cache --freestanding --dev --no-project -c "$FS_DIR/rt_chain_a.sdr" -o "$FS_DIR/rt_chain_dev.o"
"$ABS_SIDRA_BIN" --freestanding --no-project -O2 -e "$FS_DIR/rt_chain_a.sdr" -o "$FS_DIR/rt_chain_a.ll"
"$ABS_SIDRA_BIN" --freestanding --no-project -O2 -e "$FS_DIR/rt_chain_b.sdr" -o "$FS_DIR/rt_chain_b.ll"
verify_ir "$FS_DIR/rt_chain_a.ll"
verify_ir "$FS_DIR/rt_chain_b.ll"
"$PYTHON" - "$FS_DIR/rt_chain_a.ll" "$FS_DIR/rt_chain_b.ll" << 'PYEOF'
import re, sys
for p in sys.argv[1:]:
    ir = open(p, encoding="utf-8").read()
    assert re.search(r'^define i64 @__sdr_fn_foo\(i64 %carg0\)', ir, re.M), f"{p}: missing C export @__sdr_fn_foo:\n{ir}"
    assert '@"__sdr_fn$0$foo" = thread_local global i64 zeroinitializer' in ir, f"{p}: missing __rtTls __sdr_fn$0$foo:\n{ir}"
    assert '@"__sdr_fn$1$foo" = global i64 zeroinitializer' in ir, f"{p}: missing __rtGlobal __sdr_fn$1$foo:\n{ir}"
    assert re.search(r'^define internal [^\n]*@"__sdr_fn\$2\$foo"\(', ir, re.M), f"{p}: expected fallback @\"__sdr_fn$2$foo\":\n{ir}"
PYEOF

# Link and execute the freestanding objects with a minimal C harness to verify runtime semantics
cat > "$FS_DIR/fs_driver_g.c" << 'EOF'
#include <stdio.h>
#include <stdint.h>
extern int64_t fs_api_global(int64_t n);
int main(void) {
    int64_t a = fs_api_global(3); // (3+1) + 10 = 14
    int64_t b = fs_api_global(3); // (3+1) + 20 = 24
    printf("%lld:%lld\n", (long long)a, (long long)b);
    return 0;
}
EOF
cat > "$FS_DIR/fs_driver_t.c" << 'EOF'
#include <stdio.h>
#include <stdint.h>
extern int64_t fs_api_tls(int64_t n);
int main(void) {
    int64_t a = fs_api_tls(3); // (3+2) + 20 = 25
    int64_t b = fs_api_tls(3); // (3+2) + 40 = 45
    printf("%lld:%lld\n", (long long)a, (long long)b);
    return 0;
}
EOF
cat > "$FS_DIR/fs_driver_c.c" << 'EOF'
#include <stdio.h>
#include <stdint.h>
extern int64_t __sdr_fn_foo(int64_t n);
int main(void) {
    int64_t a = __sdr_fn_foo(2); // (2+3) + 4 + 7 = 16
    int64_t b = __sdr_fn_foo(2); // (2+3) + 8 + 14 = 27
    printf("%lld:%lld\n", (long long)a, (long long)b);
    return 0;
}
EOF
"$CC" $HOST_CC_TARGET -O2 "$FS_DIR/fs_driver_g.c" "$FS_DIR/rt_global_pref_o2.o" -o "$FS_DIR/fs_g_o2$EXE_EXT"
"$CC" $HOST_CC_TARGET -O2 "$FS_DIR/fs_driver_g.c" "$FS_DIR/rt_global_pref_dev.o" -o "$FS_DIR/fs_g_dev$EXE_EXT"
"$CC" $HOST_CC_TARGET -O2 "$FS_DIR/fs_driver_t.c" "$FS_DIR/rt_tls_pref_o2.o" -o "$FS_DIR/fs_t_o2$EXE_EXT"
"$CC" $HOST_CC_TARGET -O2 "$FS_DIR/fs_driver_t.c" "$FS_DIR/rt_tls_pref_dev.o" -o "$FS_DIR/fs_t_dev$EXE_EXT"
"$CC" $HOST_CC_TARGET -O2 "$FS_DIR/fs_driver_c.c" "$FS_DIR/rt_chain_o2.o" -o "$FS_DIR/fs_c_o2$EXE_EXT"
"$CC" $HOST_CC_TARGET -O2 "$FS_DIR/fs_driver_c.c" "$FS_DIR/rt_chain_dev.o" -o "$FS_DIR/fs_c_dev$EXE_EXT"

assert_eq "cgu_sym_iso_fs_global_o2" "14:24" "$("$FS_DIR/fs_g_o2$EXE_EXT")"
assert_eq "cgu_sym_iso_fs_global_dev" "14:24" "$("$FS_DIR/fs_g_dev$EXE_EXT")"
assert_eq "cgu_sym_iso_fs_tls_o2" "25:45" "$("$FS_DIR/fs_t_o2$EXE_EXT")"
assert_eq "cgu_sym_iso_fs_tls_dev" "25:45" "$("$FS_DIR/fs_t_dev$EXE_EXT")"
assert_eq "cgu_sym_iso_fs_chain_o2" "16:27" "$("$FS_DIR/fs_c_o2$EXE_EXT")"
assert_eq "cgu_sym_iso_fs_chain_dev" "16:27" "$("$FS_DIR/fs_c_dev$EXE_EXT")"

# (4d) Genuine runtime symbol conflicts remain cleanly diagnosed
cat > "$FS_DIR/rt_neg_export_conflict.sdr" << 'EOF'
pub extern "__sdr_fn_foo" def expFoo(n: Int): Int = {
    let g: Cell Int = __rtGlobal("__sdr_fn_foo");
    @g + n
}
EOF
set +e
FS_NEG1="$("$ABS_SIDRA_BIN" --freestanding --no-project -O2 -e "$FS_DIR/rt_neg_export_conflict.sdr" -o "$FS_DIR/rt_neg1.ll" 2>&1)"
FS_NEG1_RC=$?
set -e
if [ "$FS_NEG1_RC" -eq 0 ] || ! printf '%s' "$FS_NEG1" | grep -q "conflicting declaration for runtime symbol"; then
    echo "FAIL [cgu_sym_iso_fs_neg_export]: expected runtime symbol conflict error, got rc=$FS_NEG1_RC: $FS_NEG1" >&2
    exit 1
fi

echo "PASS [cgu_sym_iso_freestanding_rt_syms]: __rtGlobal/__rtTls preferred & chained fallback coexistence + real-conflict diagnostics verified"
PASS=$((PASS + 1))

# Identically named private recursive types in separate modules need distinct
# field layouts and scan classes. Exercise both call order and CGU isolation.
TREE_DIR="$TMP_DIR/trees"
mkdir -p "$TREE_DIR/src"
cat > "$TREE_DIR/sidra.toml" <<'EOF'
name = "trees"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$TREE_DIR/src/left.sdr" <<'EOF'
data Node { End, Link(Int, Node) }
def total(t: Node): Int = match t {
    End -> 0,
    Link(x, rest) -> x + total(rest),
}
pub def left(n: Int): Int = {
    let t = Link(n, Link(n + 1, Link(n + 2, End)));
    total(t) + match t { End -> 0, Link(_, rest) -> total(rest) }
}
EOF
cat > "$TREE_DIR/src/right.sdr" <<'EOF'
data Node { End, Link(Node, Int, String) }
def total(t: Node): Int = match t {
    End -> 0,
    Link(rest, x, s) -> x + strLen(s) + total(rest),
}
pub def right(n: Int): Int = {
    let t = Link(Link(Link(End, n, "ab"), n + 1, "c"), n + 2, "de");
    total(t) + match t { End -> 0, Link(_, x, s) -> x + strLen(s) }
}
EOF
cat > "$TREE_DIR/src/main.sdr" <<'EOF'
use left.left
use right.right
use std.str.intToStr
pub extern ".poll" def exported(n: Int): Int = left(n) + right(n)
def main(): Void = printLn(intToStr(exported(4)))
EOF
# Keep both modules above the driver's 16-function single-CGU cutoff.
"$PYTHON" - "$TREE_DIR/src/main.sdr" <<'PYTEST'
import sys
with open(sys.argv[1], "a") as out:
    for i in range(17):
        print(f'pub extern "tree_keep{i}" def keep{i}(x: Int): Int = x + {i}', file=out)
PYTEST
for jobs in 1 4; do
    (cd "$TREE_DIR" && SIDRA_JOBS="$jobs" "$ABS_SIDRA_BIN" build -c -O2 -e --no-cache -o "$TREE_DIR/j$jobs.ll")
    verify_ir "$TREE_DIR/j$jobs.ll"
    stats="$(cd "$TREE_DIR" && SIDRA_CACHE_STATS=1 SIDRA_JOBS="$jobs" "$ABS_SIDRA_BIN" build -O2 --no-cache --runtime "$SIDRA_RUNTIME" -o "$TREE_DIR/j$jobs$EXE_EXT" 2>&1)"
    printf '%s\n' "$stats" | grep -Eq 'cgu_total=([2-9]|[1-9][0-9]+) ' || { echo "$stats" >&2; exit 1; }
    assert_eq "recursive_node_j$jobs" "54" "$(SIDRA_GC_STRESS=1 "$TREE_DIR/j$jobs$EXE_EXT")"
done
cmp "$TREE_DIR/j1.ll" "$TREE_DIR/j4.ll"
"$PYTHON" - "$TREE_DIR/j1.ll" <<'PY'
import re, sys
ir = open(sys.argv[1]).read()
assert re.search(r'^define (?!internal)[^\n]*@\.poll\(i64 ', ir, re.M)
assert 'notail call void @".poll$0"()' in ir
assert 'define internal void @".poll$0"() alwaysinline' in ir
stores = dict(re.findall(r'^define internal void @(\.f[A-Z]\w*)\([^\n]*alwaysinline[^\n]*\n(.*?)^\}', ir, re.M | re.S))
def stores_in(name):
    body = re.search(r'^define [^\n]*@__sdr_fn_' + re.escape(name) + r'\([^\n]*\n(.*?)^\}', ir, re.M | re.S)
    assert body, name
    return [stores[k] for k in re.findall(r'call void@(\.f[A-Z]\w*)\(', body[1])]
left, right = stores_in("left.left"), stores_in("right.right")
# The first and subsequent uses must have the same spelling, so a function
# emitted early can still deduplicate with an equivalent later definition.
assert len(left) == 3 and len(set(left)) == 1, left
assert len(right) == 6 and len(set(right)) == 2, right
assert any("store ptr" in s and "!invariant.group" not in s for s in left)
assert any("store i64" in s and "!invariant.group" in s for s in right)
assert any("store ptr" in s and "!invariant.group" not in s for s in right)
assert not set(left).intersection(right), "different recursive layouts reused a field helper"
PY

# Compact single-module IR: cross the large-unit threshold with exported
# C entry points. A, B and A$0 also exercise exact synthetic-name reservation.
LARGE="$TMP_DIR/large"
mkdir -p "$LARGE/src"
cat > "$LARGE/sidra.toml" <<'TOML'
name = "large_ir"
version = "0.1.0"
entry = "src/main.sdr"
TOML
cat > "$LARGE/src/trees.sdr" <<'SDR'
data Tree { Tip(String), Fork(Tree, Tree) }
def sum(t: Tree): Int = match t {
    Tip(s) -> strLen(s),
    Fork(l, r) -> sum(l) + sum(r),
}
pub def run(n: Int): Int = {
    let s = "raw @A, %arg0 ; { ptr, i64 }";
    let root = cell (Fork(Tip(s), Tip("AB")));
    root <- Fork(@root, Tip("x"));
    let a = arrayNew(3, "XY");
    let pair = (n, sum(@root), arrayGet(a, 1));
    let (x, y, z) = pair;
    x + y + strLen(z)
}
SDR
cat > "$LARGE/src/main.sdr" <<'SDR'
use trees.run
use std.str.intToStr
pub extern "A" def cEntry(x: Int): Int = run(x)
pub extern "A$0" def cAlt(x: Int): Int = x + 2
pub extern "B" def cOther(x: Int): Int = x + 3
def main(): Void = printLn(intToStr(cEntry(7) + cAlt(2) + cOther(1)))
SDR
"$PYTHON" - "$LARGE/src/main.sdr" <<'PY'
import sys
with open(sys.argv[1], 'a') as f:
    for i in range(805):
        print(f'pub extern "keep{i}" def keep{i}(x: Int): Int = x + {i}', file=f)
PY
(
    cd "$LARGE"
    for j in 1 4; do
        SIDRA_JOBS="$j" "$ABS_SIDRA_BIN" build --gc-verify -O2 --no-cache -e -o "compact$j.ll"
        verify_ir "compact$j.ll"
    done
    cmp compact1.ll compact4.ll
    for j in 1 4; do
        stats="$(SIDRA_JOBS="$j" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" build --gc-verify --runtime "$SIDRA_RUNTIME" -O2 --no-cache -o "multi$j$EXE_EXT" 2>&1)"
        printf '%s\n' "$stats" | grep -Eq 'cgu_total=([2-9]|[1-9][0-9]+) ' || { echo "$stats" >&2; exit 1; }
        test "$(SIDRA_GC_STRESS=1 SIDRA_GC_POISON=1 SIDRA_GC_VERIFY_WB=1 "./multi$j$EXE_EXT")" = 48
    done
    "$ABS_SIDRA_BIN" build --no-cache -g -e -o debug.ll
    verify_ir debug.ll
    "$PYTHON" - <<'PY'
import re
ir = open("compact1.ll", encoding="utf-8").read()
dbg = open("debug.ll", encoding="utf-8").read()
for text in [ir, dbg]:
    for name in ['A', '"A$0"', 'B', 'keep804']:
        assert re.search(r'^define i64 @' + re.escape(name) + r'\(i64 ', text, re.M), name
    assert 'raw @A, %arg0 ; { ptr, i64 }' in text
assert 'attributes #0 = { alwaysinline nounwind' in ir
assert 'attributes #0' not in dbg and '!DISubprogram' in dbg
assert '@__sdr_fn_trees.sum(' in dbg and '@__sdr_fn_trees.sum(' not in ir
assert re.search(r'^define internal .* #0 \{',ir,re.M)
PY
    if [ -n "$OPT_BIN" ]; then
        "$OPT_BIN" -passes=always-inline,verify -S compact1.ll -o expanded.ll
        if grep -q 'alwaysinline' expanded.ll; then
            echo "FAIL [compact_inline]: templates survived LLVM always-inline" >&2
            exit 1
        fi
    fi
    link_ir -O2 compact1.ll "compact$EXE_EXT"
    test "$(SIDRA_GC_STRESS=1 SIDRA_GC_POISON=1 SIDRA_GC_VERIFY_WB=1 "./compact$EXE_EXT")" = 48
)
echo "PASS [compact_ir]: private names, protected C exports, debug, jobs and forced inlining"
PASS=$((PASS + 1))

# CLI --export has a different wrapper from pub extern. Cross the exact
# compact-mode boundary and call the exported function from a C host.
CLI_DIR="$TMP_DIR/cli_boundary"
mkdir -p "$CLI_DIR/src"
cat > "$CLI_DIR/sidra.toml" <<'TOML'
name = "cli_boundary"
entry = "src/main.sdr"
TOML
(
    cd "$CLI_DIR"
    for total in 799 800; do
        "$PYTHON" - "$total" <<'PY'
import sys
with open("src/main.sdr", "w") as out:
    print("pub def combine(x: Int, y: Int): Int = x * 10 + y", file=out)
    for i in range(int(sys.argv[1]) - 1):
        print(f'pub extern "keep{i}" def keep{i}(x: Int): Int = x + {i}', file=out)
PY
        "$ABS_SIDRA_BIN" build --no-main --export combine -O2 --no-cache -e -o "$total.ll"
        verify_ir "$total.ll"
    done
    grep -Fq 'define i64 @combine(i64 %arg0, i64 %arg1, ptr %fvs)' 799.ll
    grep -Fq 'define i64 @combine(i64 %a0, i64 %a1, ptr %fvs)' 800.ll
    "$ABS_SIDRA_BIN" build --no-main --export combine -O2 --no-cache --runtime "$SIDRA_RUNTIME" -o libcombine.a
    cat > host.c <<'EOF'
#include <stdint.h>
extern void __sidra_init(void);
extern int64_t combine(int64_t x, int64_t y, void *fvs);
int main(void) {
    __sidra_init();
    return combine(4, 2, 0) == 42 ? 0 : 1;
}
EOF
    "$CC" $HOST_CC_TARGET -O2 $HOST_CC_PTHREAD host.c libcombine.a "$SIDRA_RUNTIME" $HOST_CC_LIBS -o "host$EXE_EXT"
    "./host$EXE_EXT"
)
echo "PASS [cli_export_boundary]: argument forwarding at 799 and 800 functions"
PASS=$((PASS + 1))

# ---------------------------------------------------------------------------
# 6. Multi-CGU local mcCompact: cross-CGU linking, available_externally,
#    @llvm.used / [N-Z] short-name collision avoidance, -g debug, --dev
#    incremental rebuild, SIDRA_JOBS=1 vs 4 byte-identical CGU IR hashes,
#    declaration-order independence, and IR size shrinkage.
# ---------------------------------------------------------------------------
MCGU_DIR="$TMP_DIR/mcgu_compact"
mkdir -p "$MCGU_DIR/src"
cat > "$MCGU_DIR/sidra.toml" <<'TOML'
name = "mcgu_compact"
version = "0.1.0"
entry = "src/main.sdr"
TOML
cat > "$MCGU_DIR/src/alpha.sdr" <<'SDR'
pub data BoxTree { Leaf(Int, String), Branch(BoxTree, BoxTree, Int) }

pub def leafTiny(n: Int): Int = n * 3 + 1
pub def strTag(s: String): String = "<" + s + ">"

pub def treeScore(t: BoxTree): Int = match t {
    Leaf(v, s) -> v + strLen(s),
    Branch(l, r, w) -> treeScore(l) + treeScore(r) + w,
}

pub def buildTree(n: Int): Int = {
    let t0 = Leaf(leafTiny(n), strTag("alpha"));
    let t1 = Branch(t0, Leaf(n + 2, "beta"), 5);
    let c = cell t1;
    c <- Branch(@c, Leaf(n + 4, "gamma"), 7);
    let arr = arrayNew(4, "xy");
    let (a, b, s) = (treeScore(@c), leafTiny(n + 1), arrayGet(arr, 2));
    a + b + strLen(s)
}
SDR
cat > "$MCGU_DIR/src/beta.sdr" <<'SDR'
use alpha.{BoxTree, Leaf, Branch, leafTiny, strTag, treeScore, buildTree}

pub def combineAcross(n: Int): Int = {
    let t = Branch(Leaf(leafTiny(n), strTag("x")), Leaf(n, "yz"), 3);
    let base = buildTree(n) + treeScore(t);
    let buf = cell (base, "tail");
    let (v, tail) = @buf;
    v + strLen(tail)
}

pub def P(x: Int): Int = leafTiny(x) + 11
SDR
cat > "$MCGU_DIR/src/main.sdr" <<'SDR'
use alpha.{leafTiny, buildTree}
use beta.{combineAcross, P}
use std.str.intToStr

// Directly occupy the initial [N-Z] short-name slots reserved for private
// local strings and inline helpers to verify collision avoidance per CGU.
pub extern "N" def expN(x: Int): Int = combineAcross(x)
pub extern "N$0" def expN0(x: Int): Int = leafTiny(x) + P(x)
pub extern "O" def expO(x: Int): Int = buildTree(x) + 2

def main(): Void = printLn(intToStr(expN(4) + expN0(3) + expO(2)))
SDR
"$PYTHON" - "$MCGU_DIR/src/main.sdr" <<'PY'
import sys
with open(sys.argv[1], "a", encoding="utf-8") as out:
    for i in range(18):
        print(f'pub extern "mcgu_keep{i}" def mcguKeep{i}(x: Int): Int = leafTiny(x) + {i}', file=out)
PY

(
    cd "$MCGU_DIR"
    CHK_MCGU="$("$ABS_SIDRA_BIN" check --no-cache 2>&1)"
    if printf '%s\n' "$CHK_MCGU" | grep -q "warning\["; then
        echo "FAIL [mcgu_compact_check]: unexpected warnings: $CHK_MCGU" >&2
        exit 1
    fi

    # Build -O2 multi-CGU with SIDRA_JOBS=1 and SIDRA_JOBS=4 into separate cache dirs
    # and assert identical cgu_total, identical cgu_ir_bytes, and identical cgu_*.o content hashes.
    C1="$MCGU_DIR/cache_j1"
    C4="$MCGU_DIR/cache_j4"
    S1="$(SIDRA_JOBS=1 SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$C1" "$ABS_SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$MCGU_DIR/o2_j1$EXE_EXT" 2>&1)"
    S4="$(SIDRA_JOBS=4 SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$C4" "$ABS_SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$MCGU_DIR/o2_j4$EXE_EXT" 2>&1)"
    SW="$(SIDRA_JOBS=4 SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$C4" "$ABS_SIDRA_BIN" build -O2 --runtime "$SIDRA_RUNTIME" -o "$MCGU_DIR/o2_warm$EXE_EXT" 2>&1)"
    SG="$(SIDRA_JOBS=4 SIDRA_CACHE_STATS=1 "$ABS_SIDRA_BIN" build -g -O2 --no-cache --runtime "$SIDRA_RUNTIME" -o "$MCGU_DIR/dbg_o2$EXE_EXT" 2>&1)"
    SD="$(SIDRA_JOBS=4 SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$MCGU_DIR/cache_dev" "$ABS_SIDRA_BIN" build --dev --runtime "$SIDRA_RUNTIME" -o "$MCGU_DIR/dev_cold$EXE_EXT" 2>&1)"
    "$ABS_SIDRA_BIN" build --single-cgu -O2 --no-cache --runtime "$SIDRA_RUNTIME" -o "$MCGU_DIR/single_o2$EXE_EXT"
    "$ABS_SIDRA_BIN" build -O2 --no-cache -e -o "$MCGU_DIR/single_o2.ll"
    verify_ir "$MCGU_DIR/single_o2.ll"

    "$PYTHON" - "$S1" "$S4" "$SW" "$SG" "$SD" "$C1" "$C4" <<'PY'
import glob, os, re, sys
s1, s4, sw, sg, sd, c1, c4 = sys.argv[1:8]

def get_int(label, pat, txt):
    m = re.search(pat, txt)
    assert m, f"{label}: missing {pat} in:\n{txt}"
    return int(m.group(1))

t1 = get_int("j1", r'cgu_total=(\d+)', s1)
t4 = get_int("j4", r'cgu_total=(\d+)', s4)
b1 = get_int("j1", r'cgu_ir_bytes=(\d+)', s1)
b4 = get_int("j4", r'cgu_ir_bytes=(\d+)', s4)
bg = get_int("dbg", r'cgu_ir_bytes=(\d+)', sg)
bd = get_int("dev", r'cgu_ir_bytes=(\d+)', sd)
assert t1 >= 3 and t1 == t4, (t1, t4)
assert b1 == b4 and b1 > 0, (b1, b4)
assert b1 < bg, f"expected compact multi-CGU O2 IR ({b1}) < debug multi-CGU IR ({bg})"
assert b1 < bd, f"expected compact multi-CGU O2 IR ({b1}) < dev multi-CGU IR ({bd})"
assert re.search(r'cgu_miss=0\b', sw) or re.search(r'project_hit=1\b', sw), f"expected warm O2 cache hit:\n{sw}"

objs1 = sorted(os.path.basename(p) for p in glob.glob(os.path.join(c1, "**", "cgu_*.o"), recursive=True))
objs4 = sorted(os.path.basename(p) for p in glob.glob(os.path.join(c4, "**", "cgu_*.o"), recursive=True))
assert len(objs1) == t1 and objs1 == objs4, f"CGU object hashes diverged between J=1 and J=4:\n{objs1}\nvs\n{objs4}"
PY

    EXP_MCGU="$(SIDRA_GC_STRESS=1 "$MCGU_DIR/single_o2$EXE_EXT")"
    assert_eq "mcgu_compact_o2_j1" "$EXP_MCGU" "$(SIDRA_GC_STRESS=1 "$MCGU_DIR/o2_j1$EXE_EXT")"
    assert_eq "mcgu_compact_o2_j4" "$EXP_MCGU" "$(SIDRA_GC_STRESS=1 "$MCGU_DIR/o2_j4$EXE_EXT")"
    assert_eq "mcgu_compact_o2_warm" "$EXP_MCGU" "$("$MCGU_DIR/o2_warm$EXE_EXT")"
    assert_eq "mcgu_compact_dbg_o2" "$EXP_MCGU" "$("$MCGU_DIR/dbg_o2$EXE_EXT")"
    assert_eq "mcgu_compact_dev_cold" "$EXP_MCGU" "$("$MCGU_DIR/dev_cold$EXE_EXT")"

    # Incremental --dev dirty-bucket edit in beta.sdr (+100 via P) must hit dev_cgu_cache and rebuild cleanly
    cat > "$MCGU_DIR/src/beta.sdr" <<'SDR'
use alpha.{BoxTree, Leaf, Branch, leafTiny, strTag, treeScore, buildTree}

pub def combineAcross(n: Int): Int = {
    let t = Branch(Leaf(leafTiny(n), strTag("x")), Leaf(n, "yz"), 3);
    let base = buildTree(n) + treeScore(t);
    let buf = cell (base, "tail");
    let (v, tail) = @buf;
    v + strLen(tail)
}

pub def P(x: Int): Int = leafTiny(x) + 111
SDR
    SD_DIRTY="$(SIDRA_JOBS=4 SIDRA_CACHE_STATS=1 SIDRA_CACHE_DIR="$MCGU_DIR/cache_dev" "$ABS_SIDRA_BIN" build --dev --runtime "$SIDRA_RUNTIME" -o "$MCGU_DIR/dev_dirty$EXE_EXT" 2>&1)"
    printf '%s\n' "$SD_DIRTY" | grep -Eq 'dev_fast_hit=1|cgu_hit=[1-9]' || { echo "FAIL [mcgu_compact_dev_dirty]: expected incremental hit: $SD_DIRTY" >&2; exit 1; }
    EXP_DIRTY="$((EXP_MCGU + 100))"
    assert_eq "mcgu_compact_dev_dirty" "$EXP_DIRTY" "$("$MCGU_DIR/dev_dirty$EXE_EXT")"

    # Declaration-order swap in alpha.sdr must preserve exact semantics under multi-CGU -O2
    cat > "$MCGU_DIR/src/alpha.sdr" <<'SDR'
pub data BoxTree { Branch(BoxTree, BoxTree, Int), Leaf(Int, String) }

pub def buildTree(n: Int): Int = {
    let t0 = Leaf(leafTiny(n), strTag("alpha"));
    let t1 = Branch(t0, Leaf(n + 2, "beta"), 5);
    let c = cell t1;
    c <- Branch(@c, Leaf(n + 4, "gamma"), 7);
    let arr = arrayNew(4, "xy");
    let (a, b, s) = (treeScore(@c), leafTiny(n + 1), arrayGet(arr, 2));
    a + b + strLen(s)
}

pub def treeScore(t: BoxTree): Int = match t {
    Branch(l, r, w) -> treeScore(l) + treeScore(r) + w,
    Leaf(v, s) -> v + strLen(s),
}

pub def strTag(s: String): String = "<" + s + ">"
pub def leafTiny(n: Int): Int = n * 3 + 1
SDR
    "$ABS_SIDRA_BIN" build -O2 --no-cache --runtime "$SIDRA_RUNTIME" -o "$MCGU_DIR/o2_swapped$EXE_EXT"
    assert_eq "mcgu_compact_decl_swap" "$EXP_DIRTY" "$("$MCGU_DIR/o2_swapped$EXE_EXT")"
)
echo "PASS [mcgu_compact_ir]: multi-CGU local mcCompact determinism (J=1 vs J=4), collision safety, -g/--dev/swap parity, and IR shrinkage"
PASS=$((PASS + 1))

echo "All $PASS CGU symbol isolation tests passed!"
