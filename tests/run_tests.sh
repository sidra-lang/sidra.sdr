#!/bin/sh
# End-to-end test suite for the self-hosted Sidra compiler (`sidra.sdr`)
set -eu

if [ "${SIDRA_TEST_JOBS:-}" != "1" ] && [ "${SIDRA_TEST_SERIAL:-0}" != "1" ]; then
    _PY="${PYTHON:-}"
    if [ -z "$_PY" ]; then
        if command -v python3 >/dev/null 2>&1 && python3 --version >/dev/null 2>&1; then
            _PY="python3"
        elif command -v python >/dev/null 2>&1 && python --version >/dev/null 2>&1; then
            _PY="python"
        fi
    fi
    if [ -n "$_PY" ] && [ -f "tests/run_tests_parallel.py" ]; then
        exec "$_PY" tests/run_tests_parallel.py
    fi
fi

CC="${CC:-clang}"
SIDRA_BIN="${SIDRA_BIN:-./build/sidra2}"
SIDRA_RUNTIME="${SIDRA_RUNTIME:-./build/libsidra_runtime.a}"
export SIDRA_RUNTIME

UNAME_S="$(uname -s)"
UNAME_M="$(uname -m)"
HOST_CC_TARGET=""
HOST_CC_LIBS=""
HOST_CC_PTHREAD="-pthread"
EXE_EXT=""
IS_WIN=0
FILE_URL_PREFIX="file://"
if [ "${OS:-}" = "Windows_NT" ] || case "$UNAME_S" in MINGW*|MSYS*|CYGWIN*) true ;; *) false ;; esac; then
    IS_WIN=1
    HOST_CC_LIBS="-lws2_32 -lbcrypt -Wl,/STACK:16777216"
    HOST_CC_PTHREAD=""
    EXE_EXT=".exe"
    FILE_URL_PREFIX="file:///"
elif [ "$UNAME_S" = "Darwin" ]; then
    export MACOSX_DEPLOYMENT_TARGET=14.0
    case "$UNAME_M" in
        arm64|aarch64) HOST_CC_TARGET="-target arm64-apple-macosx14.0" ;;
        x86_64|amd64)  HOST_CC_TARGET="-target x86_64-apple-macosx14.0" ;;
    esac
else
    HOST_CC_LIBS="-lm"
fi

PYTHON="${PYTHON:-}"
if [ -z "$PYTHON" ]; then
    if command -v python3 >/dev/null 2>&1 && python3 --version >/dev/null 2>&1; then
        PYTHON="python3"
    else
        PYTHON="python"
    fi
fi
export SIDRA_TEST_PYTHON="$PYTHON"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sidra_gsa_tests.XXXXXX")"
if [ "$IS_WIN" = "1" ] && command -v cygpath >/dev/null 2>&1; then
    TMP_DIR="$(cygpath -m "$TMP_DIR")"
fi
trap 'rm -rf "$TMP_DIR"' EXIT

# Materialize compiler's locked `parsec`, `json`, and `toml` source dirs for whitebox compiler-`src/` & pkg tests
"$SIDRA_BIN" fetch >/dev/null
resolve_locked_pkg_src() {
    pkg_name="$1"
    hash12="$("$PYTHON" - sidra.lock "$pkg_name" << 'PY'
import sys
path, target = sys.argv[1], sys.argv[2]
cur_name = None
for line in open(path, encoding="utf-8"):
    s = line.strip()
    if s == "[[pkg]]":
        cur_name = None
    elif s.startswith("name = "):
        cur_name = s.split('"', 2)[1]
    elif s.startswith("sha256 = ") and cur_name == target:
        print(s.split('"', 2)[1][:12])
        break
PY
)"
    if [ -z "$hash12" ]; then
        echo "FAIL [${pkg_name}_lock_resolve]: could not locate $pkg_name sha256 in sidra.lock" >&2
        exit 1
    fi
    found_src=""
    for cand in "${SIDRA_HOME:-$HOME/.sidra}"/cache/p/"${pkg_name}"-*"$hash12"/src; do
        if [ -d "$cand" ]; then
            found_src="$cand"
            break
        fi
    done
    if [ -z "$found_src" ]; then
        echo "FAIL [${pkg_name}_pkg_src_resolve]: could not locate cached ${pkg_name}-*$hash12/src" >&2
        exit 1
    fi
    if [ "$IS_WIN" = "1" ] && command -v cygpath >/dev/null 2>&1; then
        found_src="$(cygpath -m "$found_src")"
    fi
    printf '%s' "$found_src"
}
PARSEC_PKG_SRC="$(resolve_locked_pkg_src parsec)"
JSON_PKG_SRC="$(resolve_locked_pkg_src json)"
TOML_PKG_SRC="$(resolve_locked_pkg_src toml)"

PASS=0

assert_eq() {
    name="$1"
    expected="$2"
    actual="$3"
    if [ "$IS_WIN" = "1" ]; then
        actual="$(printf '%s' "$actual" | tr -d '\r')"
    fi
    if [ "$expected" != "$actual" ]; then
        echo "FAIL [$name]: expected '$expected', got '$actual'" >&2
        exit 1
    fi
    echo "PASS [$name]: $actual"
    PASS=$((PASS + 1))
}

# 1. ADTs, Struct `.field`, Pattern Guards, Mutual Recursion, and `?` Sugar
cat > "$TMP_DIR/t1_lang.sdr" << 'EOF'
use std.result.{Result, Ok, Err}
use std.str.{intToStr, parseInt}

data Point {
    MkPoint { px: Int, py: Int },
}

def isEven(n: Int): Bool = if (n == 0) true else isOdd(n - 1)
def isOdd(n: Int): Bool = if (n == 0) false else isEven(n - 1)

def sumCsv(items: List String): Result Int String = {
    let acc = cellNew(0);
    let cur = cellNew(items);
    while (match cellGet(cur) { Nil -> false, _ -> true }) {
        match cellGet(cur) {
            Cons(s, r) -> {
                let v = parseInt(s)?;
                cellSet(acc, cellGet(acc) + v);
                cellSet(cur, r)
            },
            Nil -> (),
        }
    };
    Ok(cellGet(acc))
}

def classify(p: Point): String = match p {
    MkPoint { px: x, py: y } if (x == y) -> "diag:" + intToStr(p.px + p.py),
    _ -> "other",
}

def main() = {
    let p = MkPoint { px: 7, py: 7 };
    let s1 = match sumCsv(["10", "20", "12"]) { Ok(v) -> v, Err(_) -> -1 };
    let s2 = match sumCsv(["10", "bad", "12"]) { Ok(_) -> "ok", Err(_) -> "err" };
    let b = if (isEven(10) && !isOdd(10)) "even" else "bad";
    printLn(classify(p) + "|" + intToStr(s1) + "|" + s2 + "|" + b)
}
EOF
"$SIDRA_BIN" -o "$TMP_DIR/t1_lang" "$TMP_DIR/t1_lang.sdr"
assert_eq "adt_field_try_mutual_rec" "diag:14|42|err|even" "$("$TMP_DIR/t1_lang")"

# 2. Open Concepts, Custom Symbolic Operators, Prefix `~`, Bitwise Ops & Int64
cat > "$TMP_DIR/t2_ops.sdr" << 'EOF'
use std.str.{intToStr, i64ToStr}
use std.bits.{popCount, trailingZeros}

data Mask { MkMask(Int) }

instance BitOr Mask {
    def (|)(a, b) = match (a, b) { (MkMask(x), MkMask(y)) -> MkMask(x | y) }
}

instance BitNot Mask {
    def (~)(a) = match a { MkMask(x) -> MkMask((~x) & 255) }
}

concept Combine a {
    def (<+>)(x: a, y: a): a
}

instance Combine Int {
    def (<+>)(x, y) = x * 10 + y
}

def applyUnary(f: Int -> Int, x: Int): Int = f(x)

def main() = {
    let m = ~(MkMask(240) | MkMask(12));
    let mv = match m { MkMask(v) -> v };
    let x64 = (intToI64(1) << 40) | intToI64(255);
    let u = (-16) >>> 28;
    let negBits = applyUnary((~), 0);
    let comb = 3 <+> 4;
    printLn(
        intToStr(mv) + "|" +
        i64ToStr(x64) + "|" +
        intToStr(u) + "|" +
        intToStr(negBits) + "|" +
        intToStr(popCount(255)) + "|" +
        intToStr(trailingZeros(16)) + "|" +
        intToStr(comb)
    )
}
EOF
"$SIDRA_BIN" -o "$TMP_DIR/t2_ops" "$TMP_DIR/t2_ops.sdr"
assert_eq "concepts_custom_and_bitwise_ops" "3|1099511628031|68719476735|-1|8|4|34" "$("$TMP_DIR/t2_ops")"

# 3. C `extern` FFI + Float IEEE-754 Bit Intrinsics
cat > "$TMP_DIR/t3_ffi.sdr" << 'EOF'
use std.str.{intToStr, floatToHex16, parseFloat}
use std.result.{Ok, Err}

extern "abs" def c_abs(x: Int): Int
extern "strlen" def c_strlen(s: String): Int64

def main() = {
    let a = c_abs(-99);
    let n = i64ToInt(c_strlen("sidra-ffi"));
    let parsed = match parseFloat("2.5") { Ok(f) -> f * 2.0, Err(_) -> 0.0 };
    printLn(intToStr(a) + "|" + intToStr(n) + "|" + floatToHex16(parsed))
}
EOF
"$SIDRA_BIN" -o "$TMP_DIR/t3_ffi" "$TMP_DIR/t3_ffi.sdr"
assert_eq "c_extern_ffi_and_floats" "99|9|0x4014000000000000" "$("$TMP_DIR/t3_ffi")"

# 4. Multi-file Project Mode (`--src-root`) with `pub use` Re-export
mkdir -p "$TMP_DIR/proj/math"
cat > "$TMP_DIR/proj/math/inner.sdr" << 'EOF'
pub def triple(x: Int): Int = x * 3
EOF
cat > "$TMP_DIR/proj/math.sdr" << 'EOF'
pub use proj.math.inner.triple
pub def addOne(x: Int): Int = x + 1
EOF
cat > "$TMP_DIR/proj/main.sdr" << 'EOF'
use proj.math.{triple, addOne}
use std.str.intToStr

def main() = printLn(intToStr(addOne(triple(13))))
EOF
"$SIDRA_BIN" --src-root "$TMP_DIR" -o "$TMP_DIR/t4_proj" "$TMP_DIR/proj/main.sdr"
assert_eq "multifile_modules_pub_use" "40" "$("$TMP_DIR/t4_proj")"

# 5. Concurrency (`Task`, `Chan`, `Actor`)
cat > "$TMP_DIR/t5_conc.sdr" << 'EOF'
use std.task.{spawn, await}
use std.sync.{chanNew, chanSend, chanRecv}
use std.actor.{actorSpawn, actorSend, actorCall, actorStop}
use std.option.{Option, Some, None}
use std.str.intToStr

def main() = {
    let t1 = spawn(() -> 21 * 2);
    let ch = chanNew(4);
    let _ = chanSend(ch, 100);
    let cv = match chanRecv(ch) { Some(x) -> x, None -> 0 };

    let act = actorSpawn(() -> cellNew(10));
    actorSend(act, (st) -> cellSet(st, cellGet(st) + 5));
    let av = await(actorCall(act, (st) -> cellGet(st)));
    actorStop(act);

    printLn(intToStr(await(t1)) + "|" + intToStr(cv) + "|" + intToStr(av))
}
EOF
"$SIDRA_BIN" -o "$TMP_DIR/t5_conc" "$TMP_DIR/t5_conc.sdr"
assert_eq "concurrency_task_chan_actor" "42|100|15" "$("$TMP_DIR/t5_conc")"

# 6. Negative Compile-Time Check: Non-exhaustive Pattern Match Rejected
cat > "$TMP_DIR/t6_bad.sdr" << 'EOF'
use std.option.{Option, Some, None}
def bad(x: Option Int): Int = match x {
    Some(v) -> v,
}
def main() = putNumber(bad(None))
EOF
if "$SIDRA_BIN" -o "$TMP_DIR/t6_bad" "$TMP_DIR/t6_bad.sdr" >/dev/null 2>&1; then
    echo "FAIL [non_exhaustive_rejected]: compiler unexpectedly accepted non-exhaustive match" >&2
    exit 1
fi
echo "PASS [non_exhaustive_rejected]: rejected non-exhaustive match"
PASS=$((PASS + 1))

# 7. `std.codec`: First-class Decoder Pipelines, `Encode` + `:=`, Tagged ADTs & Path Errors
cat > "$TMP_DIR/t7_codec.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.str.intToStr
use std.codec.{
    Value, VNull, VBool, VInt, VStr, VArr, VObj,
    DecodeErr, Decoder, Encode, encode, run, formatErr,
    object, (:=), (|>),
    succeed, map, int, str, list, at, req, opt, withDefault, tagged
}

data Player {
    Player { id: String, name: String, hp: Int, title: Option String },
}

data Action {
    Move(String),
    Rest,
}

instance Encode Player {
    def encode(p) = object([
        "id"    := p.id,
        "name"  := p.name,
        "hp"    := p.hp,
        "title" := p.title,
    ])
}

def decodePlayer(): Decoder Player =
    succeed((id) -> (name) -> (hp) -> (title) -> Player {
        id: id, name: name, hp: hp, title: title
    })
        |> req("id", str)
        |> req("name", str)
        |> withDefault("hp", int, 100)
        |> opt("title", str)

def decodeAction(): Decoder Action =
    tagged("type", [
        ("move", map((d) -> Move(d), at("dir", str))),
        ("rest", succeed(Rest)),
    ])

def main() = {
    let p = Player { id: "p1", name: "Linghu", hp: 85, title: Some("Swordsman") };
    let val = encode(p);
    let rt = match run(decodePlayer(), val) {
        Ok(p2) -> p2.id + ":" + p2.name + ":" + intToStr(p2.hp) + ":" + match p2.title { Some(t) -> t, None -> "-" },
        Err(e) -> "ERR:" + formatErr(e),
    };

    // Missing optional + default hp
    let defVal = object(["id" := "p2", "name" := "Ali"]);
    let defRes = match run(decodePlayer(), defVal) {
        Ok(p2) -> p2.name + ":" + intToStr(p2.hp),
        Err(e) -> "ERR:" + formatErr(e),
    };

    // Tagged ADT sum type
    let actVal = object(["type" := "move", "dir" := "north"]);
    let actRes = match run(decodeAction(), actVal) {
        Ok(Move(d)) -> "move:" + d,
        Ok(Rest) -> "rest",
        Err(e) -> "ERR:" + formatErr(e),
    };

    // Nested JSONPath error reporting
    let badVal = object(["items" := VArr([VInt(intToI64(1)), VStr("oops"), VInt(intToI64(3))])]);
    let badRes = match run(at("items", list(int)), badVal) {
        Ok(_) -> "unexpected-ok",
        Err(e) -> e.path,
    };

    printLn(rt + "|" + defRes + "|" + actRes + "|" + badRes)
}
EOF
"$SIDRA_BIN" -o "$TMP_DIR/t7_codec" "$TMP_DIR/t7_codec.sdr"
assert_eq "codec_pipeline_and_errors" "p1:Linghu:85:Swordsman|Ali:100|move:north|$.items[1]" "$("$TMP_DIR/t7_codec")"

# 8. `sys.fs` (`mkdirAll`/`isDir`/`readDir`), `sys.time`, and `std.rand`
cat > "$TMP_DIR/t8_sys_rand.sdr" << 'EOF'
use std.result.{Ok, Err}
use std.list.{listLen, listAny}
use std.str.intToStr
use sys.fs.{mkdirAll, isDir, writeFile, readFile, readDir, withMmap, mmapLen, mmapByteAt}
use sys.time.{nowMs, monotonicMs}
use std.rand.{fromSeed, fromEntropy, nextInt, nextRange}

def main() = {
    let base = "TMP_FS_DIR_PLACEHOLDER";
    let nested = base + "/a/b";
    let mkOk = match mkdirAll(nested) { Ok(_) -> isDir(nested), Err(_) -> false };
    let _ = writeFile(nested + "/one.txt", "hello-mmap");
    let _ = writeFile(nested + "/two.txt", "2");
    let rfOk = match readFile(nested + "/one.txt") { Ok(s) -> s == "hello-mmap", Err(_) -> false };
    let mmOk = match withMmap(nested + "/one.txt", (m) -> i64ToInt(mmapLen(m)) == 10 && mmapByteAt(m, 0) == 104 && mmapByteAt(m, 9) == 112) {
        Ok(b) -> b,
        Err(_) -> false,
    };
    let dirOk = match readDir(nested) {
        Ok(entries) -> listLen(entries) == 2 && listAny(entries, (e) -> e == "one.txt"),
        Err(_) -> false,
    };

    let tOk = nowMs() > (intToI64(1700000000) * intToI64(1000)) && monotonicMs() >= intToI64(0);

    let r1 = fromSeed(intToI64(42));
    let (a1, r1b) = nextRange(r1, 10, 20);
    let (a2, _) = nextRange(fromSeed(intToI64(42)), 10, 20);
    let (b1, _) = nextInt(r1b, 100);
    let (_, _) = nextInt(fromEntropy(), 100);
    let randOk = (a1 == a2) && (a1 >= 10) && (a1 <= 20) && (b1 >= 0) && (b1 < 100);

    let s = (if (mkOk && rfOk && mmOk) "1" else "0") + (if (dirOk) "1" else "0") + (if (tOk) "1" else "0") + (if (randOk) "1" else "0");
    printLn(s)
}
EOF
sed "s|TMP_FS_DIR_PLACEHOLDER|$TMP_DIR/fs_test|g" "$TMP_DIR/t8_sys_rand.sdr" > "$TMP_DIR/t8_sys_rand_run.sdr"
"$SIDRA_BIN" -o "$TMP_DIR/t8_sys_rand" "$TMP_DIR/t8_sys_rand_run.sdr"
assert_eq "sys_fs_time_and_std_rand" "1111" "$("$TMP_DIR/t8_sys_rand")"

# 9. `sys.net`: Concurrent Loopback TCP Echo
cat > "$TMP_DIR/t9_tcp_loopback.sdr" << 'EOF'
use std.result.{Ok, Err}
use std.task.{spawn, await}
use sys.net.{tcpListen, tcpLocalPort, tcpAccept, tcpConnect, tcpRead, tcpWrite, tcpClose, tcpCloseListener}

def main() = {
    let listener = match tcpListen("127.0.0.1", 0) {
        Ok(l) -> l,
        Err(e) -> { printLn("LISTEN_ERR:" + e); l_fail() },
    };
    let port = tcpLocalPort(listener);

    let srv = spawn(() -> {
        let res = match tcpAccept(listener) {
            Err(e) -> "ACCEPT_ERR:" + e,
            Ok(stream) -> {
                let out = match tcpRead(stream, 4096) {
                    Ok(msg) -> {
                        let _ = tcpWrite(stream, msg + "!");
                        "srv-ok"
                    },
                    Err(_) -> "recv-err",
                };
                tcpClose(stream);
                out
            },
        };
        tcpCloseListener(listener);
        res
    });

    let cliRes = match tcpConnect("127.0.0.1", port) {
        Err(e) -> "CLI_CONN_ERR:" + e,
        Ok(conn) -> {
            let _ = tcpWrite(conn, "tingfeng");
            let got = match tcpRead(conn, 4096) {
                Ok(reply) -> reply,
                Err(_) -> "cli-recv-err",
            };
            tcpClose(conn);
            got
        },
    };

    let srvRes = await(srv);
    printLn(srvRes + "|" + cliRes)
}

def l_fail(): sys.net.TcpListener = panic("tcpListen failed")
EOF
"$SIDRA_BIN" -o "$TMP_DIR/t9_tcp_loopback" "$TMP_DIR/t9_tcp_loopback.sdr"
assert_eq "sys_net_tcp_loopback" "srv-ok|tingfeng!" "$("$TMP_DIR/t9_tcp_loopback")"

# 10. Superclasses (`Functor -> Applicative -> Monad`), Multi-Param Concepts & FunDeps (`MonadState s m | m -> s`), and HKT Kinds
cat > "$TMP_DIR/t10_mtl.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr

concept Functor f {
    def fmap(g: a -> b, fa: f a): f b
}

concept Applicative f : Functor f {
    def pure(x: a): f a,
    def ap(ff: f (a -> b), fa: f a): f b
}

concept Monad m : Applicative m {
    def (>>=)(ma: m a, k: a -> m b): m b
}

concept MonadState s m : Monad m | m -> s {
    def get(): m s,
    def put(st: s): m Void
}

data State s a {
    MkState(s -> (a, s)),
}

def runState(st: State s a, init: s): (a, s) = match st {
    MkState(f) -> f(init),
}

instance Functor (State s) {
    def fmap(g, st) = MkState((s0) -> {
        let (a, s1) = runState(st, s0);
        (g(a), s1)
    })
}

instance Applicative (State s) {
    def pure(x) = MkState((s0) -> (x, s0))
    def ap(sf, sa) = MkState((s0) -> {
        let (f, s1) = runState(sf, s0);
        let (a, s2) = runState(sa, s1);
        (f(a), s2)
    })
}

instance Monad (State s) {
    def (>>=)(ma, k) = MkState((s0) -> {
        let (a, s1) = runState(ma, s0);
        runState(k(a), s1)
    })
}

instance MonadState s (State s) {
    def get() = MkState((s0) -> (s0, s0))
    def put(newS) = MkState((_) -> ((), newS))
}

instance Functor Option {
    def fmap(g, o) = match o { None -> None, Some(x) -> Some(g(x)) }
}

instance Applicative Option {
    def pure(x) = Some(x)
    def ap(ofn, oa) = match (ofn, oa) {
        (Some(f), Some(a)) -> Some(f(a)),
        _ -> None,
    }
}

instance Monad Option {
    def (>>=)(ma, k) = match ma { None -> None, Some(x) -> k(x) }
}

// Uses grandparent `Functor` (`fmap`), parent `Applicative` (`pure`), and `Monad` (`>>=`)
// purely from `Monad m` constraint via superclass expansion!
def tripleViaMonad(mx, step) =
    fmap((z) -> z + 1, mx >>= (x) -> step(x) >>= (y) -> pure(y * 3))

// Polymorphic MTL computation: `s` is inferred as `Int` via `m -> s` FunDep!
def incAndDouble(delta) =
    get() >>= (cur) ->
    put(cur + delta) >>= (_) ->
    get() >>= (after) ->
    pure(after * 2)

// Higher-kinded ADT (`Free : (* -> *) -> * -> *`) verified by kind inference
data Free f a {
    Pure(a),
    Bind(f (Free f a)),
}

def main() = {
    let optRes = tripleViaMonad(Some(4), (x) -> Some(x + 1));
    let optVal = match optRes { Some(v) -> v, None -> -1 };
    let (resVal, finalState) = runState(incAndDouble(5), 10);
    let freeBox: Free Option Int = Pure(7);
    let freeVal = match freeBox { Pure(x) -> x, Bind(_) -> 0 };
    printLn(intToStr(optVal) + "|" + intToStr(resVal) + "|" + intToStr(finalState) + "|" + intToStr(freeVal))
}
EOF
"$SIDRA_BIN" -o "$TMP_DIR/t10_mtl" "$TMP_DIR/t10_mtl.sdr"
assert_eq "hkt_superclasses_fundeps_mtl" "16|30|15|7" "$("$TMP_DIR/t10_mtl")"

# 11. Negative Compile-Time Checks: Kind Mismatch & Missing Superclass Instance
cat > "$TMP_DIR/t8_bad_kind.sdr" << 'EOF'
concept Functor f {
    def fmap(g: a -> b, fa: f a): f b
}
instance Functor Int {
    def fmap(g, x) = x
}
def main() = ()
EOF
if "$SIDRA_BIN" -o "$TMP_DIR/t8_bad_kind" "$TMP_DIR/t8_bad_kind.sdr" >/dev/null 2>&1; then
    echo "FAIL [kind_mismatch_rejected]: compiler unexpectedly accepted Functor Int" >&2
    exit 1
fi
echo "PASS [kind_mismatch_rejected]: rejected kind mismatch (Functor Int)"
PASS=$((PASS + 1))

cat > "$TMP_DIR/t8_bad_super.sdr" << 'EOF'
concept Functor f {
    def fmap(g: a -> b, fa: f a): f b
}
concept Monad m : Functor m {
    def pure(x: a): m a
}
data Box a { MkBox(a) }
instance Monad Box {
    def pure(x) = MkBox(x)
}
def main() = ()
EOF
if "$SIDRA_BIN" -o "$TMP_DIR/t8_bad_super" "$TMP_DIR/t8_bad_super.sdr" >/dev/null 2>&1; then
    echo "FAIL [missing_superclass_rejected]: compiler unexpectedly accepted Monad Box without Functor Box" >&2
    exit 1
fi
echo "PASS [missing_superclass_rejected]: rejected missing superclass instance"
PASS=$((PASS + 1))

# 12. Retired `wasm32` target & flag diagnostics (`--target wasm32`, `--strip`, `--slim-runtime`, `[target.wasm32]`)
cat > "$TMP_DIR/t12_retire.sdr" << 'EOF'
def main(): Void = ()
EOF
T12_ERR="$("$SIDRA_BIN" --target wasm32 -o "$TMP_DIR/t12_retire.wasm" "$TMP_DIR/t12_retire.sdr" 2>&1 || true)"
if "$SIDRA_BIN" --target wasm32 -o "$TMP_DIR/t12_retire.wasm" "$TMP_DIR/t12_retire.sdr" >/dev/null 2>&1; then
    echo "FAIL [wasm32_retired_cli]: expected --target wasm32 to fail" >&2
    exit 1
fi
if ! printf '%s\n' "$T12_ERR" | grep -q "retired" || ! printf '%s\n' "$T12_ERR" | grep -q "wasm-gc"; then
    echo "FAIL [wasm32_retired_cli_msg]: unexpected error: $T12_ERR" >&2
    exit 1
fi
for bad_flag in --strip --slim-runtime; do
    F_ERR="$("$SIDRA_BIN" "$bad_flag" "$TMP_DIR/t12_retire.sdr" 2>&1 || true)"
    if "$SIDRA_BIN" "$bad_flag" "$TMP_DIR/t12_retire.sdr" >/dev/null 2>&1; then
        echo "FAIL [wasm32_retired_flag]: expected $bad_flag to fail" >&2
        exit 1
    fi
    if ! printf '%s\n' "$F_ERR" | grep -q "removed with the wasm32 target"; then
        echo "FAIL [wasm32_retired_flag_msg]: unexpected error for $bad_flag: $F_ERR" >&2
        exit 1
    fi
done
T12_PROJ="$TMP_DIR/t12_retire_proj"
mkdir -p "$T12_PROJ/src"
cat > "$T12_PROJ/src/main.sdr" << 'EOF'
def main(): Void = ()
EOF
cat > "$T12_PROJ/sidra.toml" << 'EOF'
name = "t12_retire_proj"
version = "0.1.0"

[target.wasm32]
exports = ["main"]
EOF
ABS_SIDRA_12="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
T12_TOML_ERR="$(cd "$T12_PROJ" && "$ABS_SIDRA_12" check 2>&1 || true)"
if (cd "$T12_PROJ" && "$ABS_SIDRA_12" check >/dev/null 2>&1); then
    echo "FAIL [wasm32_retired_toml]: expected [target.wasm32] to be rejected" >&2
    exit 1
fi
if ! printf '%s\n' "$T12_TOML_ERR" | grep -q "sidra.toml" || ! printf '%s\n' "$T12_TOML_ERR" | grep -q "retired" || ! printf '%s\n' "$T12_TOML_ERR" | grep -q "wasm-gc"; then
    echo "FAIL [wasm32_retired_toml_msg]: unexpected error: $T12_TOML_ERR" >&2
    exit 1
fi
cat > "$T12_PROJ/sidra.toml" << 'EOF'
name = "t12_retire_proj"
version = "0.1.0"
EOF
cat > "$T12_PROJ/sidra.local.toml" << 'EOF'
[target.wasm32]
exports = ["main"]
EOF
T12_LOCAL_ERR="$(cd "$T12_PROJ" && "$ABS_SIDRA_12" check 2>&1 || true)"
if ! printf '%s\n' "$T12_LOCAL_ERR" | grep -q "sidra.local.toml" || ! printf '%s\n' "$T12_LOCAL_ERR" | grep -q "retired"; then
    echo "FAIL [wasm32_retired_local_toml_msg]: unexpected error: $T12_LOCAL_ERR" >&2
    exit 1
fi
rm -f "$T12_PROJ/sidra.local.toml"
T12_DEP="$TMP_DIR/t12_retire_dep"
mkdir -p "$T12_DEP/src"
cat > "$T12_DEP/src/t12_retire_dep.sdr" << 'EOF'
pub def v(): Int = 1
EOF
cat > "$T12_DEP/sidra.toml" << 'EOF'
name = "t12_retire_dep"
version = "0.1.0"

[target.wasm32]
exports = ["v"]
EOF
cat > "$T12_PROJ/sidra.toml" << EOF
name = "t12_retire_proj"
version = "0.1.0"

[deps]
bad_dep = { path = "$T12_DEP" }
EOF
T12_DEP_ERR="$(cd "$T12_PROJ" && "$ABS_SIDRA_12" check 2>&1 || true)"
if ! printf '%s\n' "$T12_DEP_ERR" | grep -q "t12_retire_dep" || ! printf '%s\n' "$T12_DEP_ERR" | grep -q "bad_dep" || ! printf '%s\n' "$T12_DEP_ERR" | grep -q "retired"; then
    echo "FAIL [wasm32_retired_dep_toml_msg]: unexpected error: $T12_DEP_ERR" >&2
    exit 1
fi
for bad_key in "strip = true" "slim_runtime = true"; do
    cat > "$T12_PROJ/sidra.toml" << EOF
name = "t12_retire_proj"
version = "0.1.0"

[target.wasm-gc]
$bad_key
EOF
    TK_ERR="$(cd "$T12_PROJ" && "$ABS_SIDRA_12" check 2>&1 || true)"
    if (cd "$T12_PROJ" && "$ABS_SIDRA_12" check >/dev/null 2>&1); then
        echo "FAIL [wasm32_retired_toml_key]: expected '$bad_key' to be rejected" >&2
        exit 1
    fi
    if ! printf '%s\n' "$TK_ERR" | grep -q "removed with the wasm32 target"; then
        echo "FAIL [wasm32_retired_toml_key_msg]: unexpected error for '$bad_key': $TK_ERR" >&2
        exit 1
    fi
done
echo "PASS [wasm32_retired_diagnostics]: --target wasm32, --strip, --slim-runtime, [target.wasm32], strip & slim_runtime rejected cleanly"
PASS=$((PASS + 1))

# 13. Mode-Polymorphic `Send` Closures & Implicit Mode-Lifted ADTs (Positive + 8 Negative Soundness Checks)
cat > "$TMP_DIR/t13_send_modes_ok.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.list.listMap
use std.str.intToStr
use std.sync.{chanNew, chanSend, chanRecv}
use std.task.{Task, spawn, await, parMap}

// Zero `=>` syntax: `Lens` automatically receives hidden capture-mode parameter!
data Lens s a {
    MkLens { viewL: s -> a, setL: (s, a) -> s },
}

data Pair {
    MkPair { fst: Int, snd: Int },
}

// Mode-polymorphic HOF: accepts both `$Local` and `$Shared` closures
def applyTwice(f: a -> a, x: a): a = f(f(x))

// Higher-order concurrency wrapper: HM automatically infers `f` must be `$Shared`!
def runAsync(f: () -> a): Task a = spawn(f)

// Conditional capture (`SendIf`): works with `Cell Int` locally AND `Int` across threads!
def makeGetter(x: a): () -> a = () -> x

def main() = {
    // 1. Local `$Local` closure with `applyTwice`, `makeGetter`, and local `Lens`
    let localAcc = cellNew(0);
    let localBump = (n: Int) -> {
        cellSet(localAcc, cellGet(localAcc) + 1);
        n + 10
    };
    let r1 = applyTwice(localBump, 5); // 25, localAcc == 2
    let getCell = makeGetter(localAcc);
    let r2 = cellGet(getCell()); // 2

    let dirtyLens = MkLens {
        viewL: (p: Pair) -> {
            cellSet(localAcc, cellGet(localAcc) + 1);
            p.fst
        },
        setL: (p: Pair, v: Int) -> MkPair { fst: v, snd: p.snd },
    };
    let r3 = dirtyLens.viewL(MkPair { fst: 7, snd: 8 }) + cellGet(localAcc); // 7 + 3 = 10

    // 2. Clean `$Shared` closures & `Lens` across `runAsync`, `Chan`, and `parMap`
    let fstLens = MkLens {
        viewL: (p: Pair) -> p.fst,
        setL: (p: Pair, v: Int) -> MkPair { fst: v, snd: p.snd },
    };
    let lensCh = chanNew(2);
    let _ = chanSend(lensCh, fstLens);
    let tLens = runAsync(() -> match chanRecv(lensCh) {
        Some(l) -> {
            let p2 = l.setL(MkPair { fst: 1, snd: 9 }, 40);
            l.viewL(p2) + p2.snd
        },
        None -> 0,
    });

    let tGetter = runAsync(makeGetter(100));

    // 3. Thread-local `Cell` created INSIDE `spawn` with nested `$Local` helper closure
    let tNestedLocal = spawn(() -> {
        let inner = cellNew(10);
        let incInner = () -> cellSet(inner, cellGet(inner) + 6);
        incInner();
        incInner();
        cellGet(inner)
    });

    let mapped = parMap([1, 2, 3], (x) -> applyTwice((y) -> y + 1, x));
    let sumMapped = match mapped {
        Cons(a, Cons(b, Cons(c, Nil))) -> a + b + c,
        _ -> 0,
    };

    printLn(
        intToStr(r1) + "|" +
        intToStr(r2) + "|" +
        intToStr(r3) + "|" +
        intToStr(await(tLens)) + "|" +
        intToStr(await(tGetter)) + "|" +
        intToStr(await(tNestedLocal)) + "|" +
        intToStr(sumMapped)
    )
}
EOF
"$SIDRA_BIN" -o "$TMP_DIR/t13_send_modes_ok" "$TMP_DIR/t13_send_modes_ok.sdr"
assert_eq "typed_send_closures_and_mode_adts" "25|2|10|49|100|22|12" "$("$TMP_DIR/t13_send_modes_ok")"

assert_compile_fails() {
    name="$1"
    src_file="$2"
    if "$SIDRA_BIN" -o "$TMP_DIR/bad_out" "$src_file" >/dev/null 2>&1; then
        echo "FAIL [$name]: compiler unexpectedly accepted unsound concurrent program" >&2
        exit 1
    fi
    echo "PASS [$name]: rejected unsound !Send closure"
    PASS=$((PASS + 1))
}

# 13a. Higher-order `runAsync(f)` wrapper around `spawn(f)` must reject `!Send` closure
cat > "$TMP_DIR/t13_bad_hof.sdr" << 'EOF'
use std.task.{Task, spawn, await}
def runAsync(f: () -> Int): Task Int = spawn(f)
def main() = {
    let c = cellNew(0);
    let _ = await(runAsync(() -> cellGet(c)));
    ()
}
EOF
assert_compile_fails "send_reject_higher_order_spawn" "$TMP_DIR/t13_bad_hof.sdr"

# 13b. Sending a closure that captures `Cell` over `Chan` must be rejected
cat > "$TMP_DIR/t13_bad_chan_fn.sdr" << 'EOF'
use std.sync.{chanNew, chanSend}
def main() = {
    let c = cellNew(0);
    let ch = chanNew(2);
    let _ = chanSend(ch, () -> cellSet(c, 1));
    ()
}
EOF
assert_compile_fails "send_reject_chan_dirty_closure" "$TMP_DIR/t13_bad_chan_fn.sdr"

# 13c. Function-bearing ADT (`BoxFn`) holding a dirty closure must be rejected by `spawn`
cat > "$TMP_DIR/t13_bad_adt_fn.sdr" << 'EOF'
use std.task.{spawn, await}
data BoxFn { MkBox(() -> Int) }
def runBox(b: BoxFn): Int = match b { MkBox(f) -> f() }
def main() = {
    let c = cellNew(7);
    let b = MkBox(() -> cellGet(c));
    let _ = await(spawn(() -> runBox(b)));
    ()
}
EOF
assert_compile_fails "send_reject_dirty_mode_adt" "$TMP_DIR/t13_bad_adt_fn.sdr"

# 13d. Conditional capture (`makeGetter`) instantiated with `Cell` must be rejected by `spawn`
cat > "$TMP_DIR/t13_bad_cond_cap.sdr" << 'EOF'
use std.task.{spawn, await}
def makeGetter(x: a): () -> a = () -> x
def main() = {
    let c = cellNew(1);
    let g = makeGetter(c);
    let _ = await(spawn(() -> { let _ = g(); 0 }));
    ()
}
EOF
assert_compile_fails "send_reject_conditional_capture_cell" "$TMP_DIR/t13_bad_cond_cap.sdr"

# 13e. Returning a closure that captures a thread-local `Cell` out of `spawn` must be rejected
cat > "$TMP_DIR/t13_bad_return_cls.sdr" << 'EOF'
use std.task.{spawn, await}
def main() = {
    let f = await(spawn(() -> {
        let c = cellNew(0);
        () -> cellGet(c)
    }));
    let _ = f();
    ()
}
EOF
assert_compile_fails "send_reject_returning_local_closure_from_spawn" "$TMP_DIR/t13_bad_return_cls.sdr"

# 13f. HKT `State` tainted via `Functor.fmap` with a dirty closure must be rejected by `spawn`
cat > "$TMP_DIR/t13_bad_hkt_state.sdr" << 'EOF'
use std.control.{Functor, fmap}
use std.task.{spawn, await}
data State s a { MkState(s -> (a, s)) }
def runState(st: State s a, init: s): (a, s) = match st { MkState(f) -> f(init) }
instance Functor (State s) {
    def fmap(st, g) = MkState((s0) -> {
        let (a, s1) = runState(st, s0);
        (g(a), s1)
    })
}
def main() = {
    let c = cellNew(0);
    let st0 = MkState((s: Int) -> (s, s));
    let st1 = fmap(st0, (x: Int) -> { cellSet(c, x); x });
    let _ = await(spawn(() -> { let (v, _) = runState(st1, 1); v }));
    ()
}
EOF
assert_compile_fails "send_reject_tainted_hkt_state" "$TMP_DIR/t13_bad_hkt_state.sdr"

# 13g. Forward/mutually-recursive top-level function touching `!Send` global passed to `runAsync`
cat > "$TMP_DIR/t13_bad_global_mutrec.sdr" << 'EOF'
use std.task.{Task, spawn, await}
def runAsync(f: () -> Int): Task Int = spawn(f)
def stepA(): Int = stepB()
def stepB(): Int = cellGet(globalCell)
def globalCell: Cell Int = cellNew(42)
def main() = {
    let _ = await(runAsync(stepA));
    ()
}
EOF
assert_compile_fails "send_reject_mutrec_global_cell_via_hof" "$TMP_DIR/t13_bad_global_mutrec.sdr"

# 13h. `parMap` callback capturing `Cell` must be rejected
cat > "$TMP_DIR/t13_bad_parmap.sdr" << 'EOF'
use std.task.parMap
def main() = {
    let c = cellNew(0);
    let _ = parMap([1, 2, 3], (x) -> { cellSet(c, x); x });
    ()
}
EOF
assert_compile_fails "send_reject_parmap_dirty_callback" "$TMP_DIR/t13_bad_parmap.sdr"

# 14. Generational GC Stress Test: Old->Young Write Barriers (Cell & MutArray), Large Object Munmap, and Multicore STW + FFI
cat > "$TMP_DIR/t14_gc_gen.sdr" << 'EOF'
use std.str.intToStr
use std.task.{spawn, await}

extern "gc_collect_major" def gcCollectMajor(): Void
extern "gc_minor_collection_count" def gcMinorCount(): Int64
extern "gc_major_collection_count" def gcMajorCount(): Int64
extern "gc_heap_live_bytes" def gcLiveBytes(): Int64
extern "strlen" def c_strlen(s: String): Int64

data Tree {
    TLeaf(Int, String),
    TNode(Tree, Tree),
}

def makeTree(d: Int): Tree =
    if (d <= 0) TLeaf(1, "leaf-ok")
    else TNode(makeTree(d - 1), makeTree(d - 1))

def checkTree(t: Tree): Int = match t {
    TLeaf(n, s) -> if (s == "leaf-ok") n else -999999,
    TNode(l, r) -> checkTree(l) + checkTree(r),
}

def main() = {
    // 1. Promote old structures via Major GC
    let oldTree = makeTree(12);
    let oldCell = cellNew("old-init");
    let oldArr = arrayNew(16, "arr-init");
    gcCollectMajor();

    // 2. Mutate Old Cell & Old MutArray with Young objects across many Minor GCs
    let i = cellNew(0);
    while (cellGet(i) < 40000) {
        let k = cellGet(i);
        let youngStr = "y-" + intToStr(k);
        if (k % 100 == 0) {
            cellSet(oldCell, youngStr);
            arraySet(oldArr, k % 16, youngStr)
        } else ();
        cellSet(i, k + 1)
    };

    // 3. Allocate and drop >64KB large objects repeatedly, then Major GC and check live bytes stay bounded
    let j = cellNew(0);
    while (cellGet(j) < 32) {
        let _ = ptrAllocBytes(131072);
        cellSet(j, cellGet(j) + 1)
    };
    gcCollectMajor();
    let liveAfter = i64ToInt(gcLiveBytes());

    // 4. Concurrent threads allocating + lock-free FFI while GCs run
    let t1 = spawn(() -> {
        let acc = cellNew(0);
        let m = cellNew(0);
        while (cellGet(m) < 5000) {
            let s = "thr1-" + intToStr(cellGet(m));
            cellSet(acc, cellGet(acc) + i64ToInt(c_strlen(s)));
            cellSet(m, cellGet(m) + 1)
        };
        cellGet(acc)
    });
    let t2 = spawn(() -> {
        let acc = cellNew(0);
        let m = cellNew(0);
        while (cellGet(m) < 5000) {
            let s = "thr2-" + intToStr(cellGet(m));
            cellSet(acc, cellGet(acc) + i64ToInt(c_strlen(s)));
            cellSet(m, cellGet(m) + 1)
        };
        cellGet(acc)
    });

    let sumWorkers = await(t1) + await(t2);
    let treeOk = checkTree(oldTree);
    let cellOk = cellGet(oldCell);
    let arrOk = arrayGet(oldArr, 39900 % 16);
    let genOk = if (gcMinorCount() > intToI64(0) && gcMajorCount() >= intToI64(2) && liveAfter < 2000000) "gen-ok" else "gen-bad";
    printLn(intToStr(treeOk) + "|" + cellOk + "|" + arrOk + "|" + intToStr(sumWorkers) + "|" + genOk)
}
EOF
"$SIDRA_BIN" -o "$TMP_DIR/t14_gc_gen" "$TMP_DIR/t14_gc_gen.sdr"
assert_eq "generational_gc_write_barrier_and_reclaim" "4096|y-39900|y-39900|87780|gen-ok" "$(SIDRA_GC_HEAP_WORDS=32768 "$TMP_DIR/t14_gc_gen")"

# 15. Removed legacy `-L` / `--lib-path` flags must be rejected with clear guidance (use `sidra.toml` or `--pkg`)
cat > "$TMP_DIR/t15_removed_lib.sdr" << 'EOF'
def main(): Void = ()
EOF
if "$SIDRA_BIN" -L "$TMP_DIR" check "$TMP_DIR/t15_removed_lib.sdr" >/dev/null 2>&1; then
    echo "FAIL [removed_lib_path_short]: expected -L to be rejected" >&2
    exit 1
fi
if "$SIDRA_BIN" --lib-path "$TMP_DIR" check "$TMP_DIR/t15_removed_lib.sdr" >/dev/null 2>&1; then
    echo "FAIL [removed_lib_path_long]: expected --lib-path to be rejected" >&2
    exit 1
fi
echo "PASS [removed_lib_path_rejected]: -L and --lib-path rejected cleanly"
PASS=$((PASS + 1))

# 16. Standard library `std.sha256` (NIST FIPS 180-4 vectors) & external `toml` v1.0 + `std.codec` roundtrip
cat > "$TMP_DIR/t16_sha256.sdr" << 'EOF'
use std.sha256.{sha256New, sha256Update, sha256FinishHex, sha256Hex}

def main(): Void = {
    let hEmpty = sha256Hex("");
    let hAbc = sha256Hex("abc");
    let hMulti = sha256Hex("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq");
    let sctx = sha256New();
    sha256Update(sctx, "abcdbcdecdefdefgefghfghighij");
    sha256Update(sctx, "hijkijkljklmklmnlmnomnopnopq");
    let hStream = sha256FinishHex(sctx);

    let shaOk =
        hEmpty == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        && hAbc == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        && hMulti == "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        && hStream == hMulti;
    printLn(if (shaOk) "sha-ok" else "sha-bad")
}
EOF
"$SIDRA_BIN" -o "$TMP_DIR/t16_sha256" "$TMP_DIR/t16_sha256.sdr"
assert_eq "stdlib_sha256_vectors" "sha-ok" "$("$TMP_DIR/t16_sha256")"

cat > "$TMP_DIR/t16_toml_codec.sdr" << 'EOF'
use std.result.{Ok, Err}
use toml.{parse, stringify, decodeString}
use std.codec.{succeed, (|>), req, at, str, int, bool, list, map, formatErr}
use std.str.intToStr

data ManifestSample {
    MkManifestSample {
        msName: String,
        msPort: Int,
        msDepUrl: String,
        msOwnsMain: Bool,
        msExports: List String,
        msLockSha: String,
    },
}

def main(): Void = {
    let doc = "# Sample TOML v1.0\nname = \"crema\"\nport = 0x1f_90\n\n[deps]\n\"github.com/sidra-lang/codec\" = { git = 'github.com/sidra-lang/codec', version = \"0.2.0\" }\n\n[target.native]\nowns_main = true\nexports = [\n  \"crema_init\", # inline comment\n  \"crema_step\",\n]\n\n[[pkg]]\nname = \"codec\"\nsha256 = \"9f86d081\"\n";

    let dec = succeed((nm) -> (pt) -> (du) -> (om) -> (ex) -> (ls) -> MkManifestSample {
        msName: nm, msPort: pt, msDepUrl: du, msOwnsMain: om, msExports: ex, msLockSha: ls
    })
        |> req("name", str)
        |> req("port", int)
        |> req("deps", at("github.com/sidra-lang/codec", at("git", str)))
        |> req("target", at("native", at("owns_main", bool)))
        |> req("target", at("native", at("exports", list(str))))
        |> req("pkg", map((xs) -> match xs { Cons(h, _) -> h, Nil -> "" }, list(at("sha256", str))));

    match parse(doc) {
        Err(pe) -> printLn("parse-err:" + pe),
        Ok(val) -> {
            let rt = stringify(val);
            match decodeString(dec, rt) {
                Err(de) -> printLn("decode-err:" + formatErr(de)),
                Ok(ms) -> printLn(
                    ms.msName
                    + "|" + intToStr(ms.msPort)
                    + "|" + ms.msDepUrl
                    + "|" + ms.msLockSha
                ),
            }
        },
    }
}
EOF
"$SIDRA_BIN" --pkg "toml=$TOML_PKG_SRC" --pkg "parsec=$PARSEC_PKG_SRC" --dep "toml:parsec=parsec" -o "$TMP_DIR/t16_toml_codec" "$TMP_DIR/t16_toml_codec.sdr"
assert_eq "pkg_toml_codec_roundtrip" "crema|8080|github.com/sidra-lang/codec|9f86d081" "$("$TMP_DIR/t16_toml_codec")"

# 17. `mod`-free demand-driven module loader + sibling umbrella (`stage.sdr` + `stage/ik.sdr`) + module aliasing + dead-file skip
mkdir -p "$TMP_DIR/modfree/src/stage"
cat > "$TMP_DIR/modfree/src/stage/ik.sdr" << 'EOF'
pub def solveReach(a: Int, b: Int): Int = a + b
EOF
cat > "$TMP_DIR/modfree/src/stage.sdr" << 'EOF'
pub use stage.ik.*
pub def stageScale(v: Int): Int = v * 3
EOF
# Unreferenced broken file must NOT be loaded under demand-driven `use` resolution!
cat > "$TMP_DIR/modfree/src/unused_dead.sdr" << 'EOF'
this file has intentional syntax errors and is never imported! @@@
EOF
cat > "$TMP_DIR/modfree/src/main.sdr" << 'EOF'
use stage.{solveReach, stageScale}
use stage.ik as ikMod

def main(): Void = {
    let v = stageScale(solveReach(4, 6)) + ikMod.solveReach(1, 2);
    printLn("modfree:" + std.str.intToStr(v))
}
EOF
"$SIDRA_BIN" --src-root "$TMP_DIR/modfree/src" -o "$TMP_DIR/t17_modfree" "$TMP_DIR/modfree/src/main.sdr"
assert_eq "mod_free_demand_loader_and_sibling_umbrella" "modfree:33" "$("$TMP_DIR/t17_modfree")"

# 18. Decentralized Package Manager (`sidra init/add/fetch/build/run/test`, MVS, static Git index, C host, lockfile tamper check, overrides & Orphan Rule)
SAVED_T18_SIDRA_HOME="${SIDRA_HOME:-}"
SAVED_T18_SIDRA_INDEX="${SIDRA_INDEX:-}"
export SIDRA_HOME="$TMP_DIR/ghome"
export SIDRA_INDEX="$TMP_DIR/pkg_index.git"

# 18a. Create Git repo `core_math` with tags `v0.1.0` (scale=10) and `v0.2.0` (scale=100)
mkdir -p "$TMP_DIR/repos/core_math_work/src"
cat > "$TMP_DIR/repos/core_math_work/sidra.toml" << 'EOF'
name = "core_math"
version = "0.1.0"
EOF
cat > "$TMP_DIR/repos/core_math_work/src/vec.sdr" << 'EOF'
pub data Vec2 {
    MkVec2 { vx: Int, vy: Int },
}
pub def scaleSum(v: Vec2): Int = (v.vx + v.vy) * 10
EOF
cat > "$TMP_DIR/repos/core_math_work/src/core_math.sdr" << 'EOF'
pub use core_math.vec.*
EOF
git -C "$TMP_DIR/repos/core_math_work" init -q
git -C "$TMP_DIR/repos/core_math_work" config user.email "test@sidra.local"
git -C "$TMP_DIR/repos/core_math_work" config user.name "Sidra Test"
git -C "$TMP_DIR/repos/core_math_work" add .
git -C "$TMP_DIR/repos/core_math_work" commit -q -m "release v0.1.0"
git -C "$TMP_DIR/repos/core_math_work" tag v0.1.0

cat > "$TMP_DIR/repos/core_math_work/sidra.toml" << 'EOF'
name = "core_math"
version = "0.2.0"
EOF
cat > "$TMP_DIR/repos/core_math_work/src/vec.sdr" << 'EOF'
pub data Vec2 {
    MkVec2 { vx: Int, vy: Int },
}
pub def scaleSum(v: Vec2): Int = (v.vx + v.vy) * 100
EOF
git -C "$TMP_DIR/repos/core_math_work" add .
git -C "$TMP_DIR/repos/core_math_work" commit -q -m "release v0.2.0"
git -C "$TMP_DIR/repos/core_math_work" tag v0.2.0
git clone --bare -q "$TMP_DIR/repos/core_math_work" "$TMP_DIR/repos/core_math.git"

# 18b. Create Git repo `ui_kit` depending on `core_math` 0.2.0 + custom C `main()` host + exported Sidra callback!
mkdir -p "$TMP_DIR/repos/ui_kit_work/src" "$TMP_DIR/repos/ui_kit_work/host"
cat > "$TMP_DIR/repos/ui_kit_work/sidra.toml" << EOF
name = "ui_kit"
version = "0.1.0"

[deps]
core_math = { git = "${FILE_URL_PREFIX}$TMP_DIR/repos/core_math.git", version = "0.2.0" }

[target.native]
c_sources = ["host/bridge.c"]
exports = ["ui_render_frame"]
owns_main = true
boot_symbol = "__sidra_ui_boot"
EOF
cat > "$TMP_DIR/repos/ui_kit_work/src/widget.sdr" << 'EOF'
use core_math.{MkVec2, scaleSum}
pub def computeLayout(n: Int): Int = scaleSum(MkVec2 { vx: n, vy: 0 })
EOF
cat > "$TMP_DIR/repos/ui_kit_work/host/bridge.c" << 'EOF'
#include <stdio.h>
#include <stdint.h>
extern void gc_init_with_stack(int64_t heap_words, void *stack_anchor);
extern void gc_enable_generational(void);
extern void __sidra_ui_boot(void);
extern int32_t ui_render_frame(int32_t input, void *fv);

int main(void) {
    int64_t anchor = 0;
    gc_init_with_stack(65536, &anchor);
    gc_enable_generational();
    __sidra_ui_boot();
    int32_t out = ui_render_frame(7, (void *)0);
    printf("native-host:%d\n", out);
    return 0;
}
EOF
git -C "$TMP_DIR/repos/ui_kit_work" init -q
git -C "$TMP_DIR/repos/ui_kit_work" config user.email "test@sidra.local"
git -C "$TMP_DIR/repos/ui_kit_work" config user.name "Sidra Test"
git -C "$TMP_DIR/repos/ui_kit_work" add .
git -C "$TMP_DIR/repos/ui_kit_work" commit -q -m "release v0.1.0"
git -C "$TMP_DIR/repos/ui_kit_work" tag v0.1.0
git clone --bare -q "$TMP_DIR/repos/ui_kit_work" "$TMP_DIR/repos/ui_kit.git"

# 18c. Create Static Git Index repo (`$SIDRA_INDEX`)
mkdir -p "$TMP_DIR/repos/index_work/packages/c" "$TMP_DIR/repos/index_work/packages/u"
cat > "$TMP_DIR/repos/index_work/packages/c/core_math.toml" << EOF
git = "${FILE_URL_PREFIX}$TMP_DIR/repos/core_math.git"
EOF
cat > "$TMP_DIR/repos/index_work/packages/u/ui_kit.toml" << EOF
git = "${FILE_URL_PREFIX}$TMP_DIR/repos/ui_kit.git"
EOF
git -C "$TMP_DIR/repos/index_work" init -q
git -C "$TMP_DIR/repos/index_work" config user.email "test@sidra.local"
git -C "$TMP_DIR/repos/index_work" config user.name "Sidra Test"
git -C "$TMP_DIR/repos/index_work" add .
git -C "$TMP_DIR/repos/index_work" commit -q -m "init static index"
git clone --bare -q "$TMP_DIR/repos/index_work" "$SIDRA_INDEX"

# 18d. Scaffold `demo_app` with `sidra init`, add `core_math@0.1.0` + `ui_kit` (MVS upgrades `core_math` to `0.2.0`!)
ABS_SIDRA="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RUNTIME="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
export SIDRA_RUNTIME="$ABS_RUNTIME"

"$ABS_SIDRA" init "$TMP_DIR/demo_app" >/dev/null
(
    cd "$TMP_DIR/demo_app"
    "$ABS_SIDRA" add core_math --version 0.1.0 >/dev/null
    "$ABS_SIDRA" add ui_kit >/dev/null
)
cat > "$TMP_DIR/demo_app/src/main.sdr" << 'EOF'
use core_math.{MkVec2, scaleSum}
use ui_kit.widget.computeLayout

def bootBias: Cell Int = cellNew(0)

def main(): Void = cellSet(bootBias, 5)

pub def ui_render_frame(n: Int): Int =
    computeLayout(n) + scaleSum(MkVec2 { vx: 0, vy: 1 }) + cellGet(bootBias)
EOF

APP_OUT="$(cd "$TMP_DIR/demo_app" && "$ABS_SIDRA" run)"
assert_eq "pkg_mvs_upgrade_and_native_host" "native-host:805" "$APP_OUT"

# 18e. Delete ALL Git remotes & bare git DBs — verify 100% offline build from content-addressed cache + `sidra.lock`!
rm -rf "$TMP_DIR/repos" "$SIDRA_HOME/git" "$TMP_DIR/demo_app/build"
OFFLINE_OUT="$(cd "$TMP_DIR/demo_app" && "$ABS_SIDRA" run)"
assert_eq "pkg_offline_content_addressed_build" "native-host:805" "$OFFLINE_OUT"

# 18f. Tamper 1 file inside content-addressed cache -> must fail SHA-256 integrity check!
CACHED_VEC="$(find "$SIDRA_HOME/cache/p" -path "*0_2_0*" -name "vec.sdr" | head -n 1)"
cp "$CACHED_VEC" "$TMP_DIR/vec.sdr.bak"
printf "\n// tampered\n" >> "$CACHED_VEC"
rm -rf "$TMP_DIR/demo_app/build"
if (cd "$TMP_DIR/demo_app" && "$ABS_SIDRA" build >/dev/null 2>&1); then
    echo "FAIL [pkg_lockfile_tamper_rejected]: tampered cache was accepted!" >&2
    exit 1
fi
echo "PASS [pkg_lockfile_tamper_rejected]: rejected tampered cache via sidra.lock sha256"
PASS=$((PASS + 1))
mv "$TMP_DIR/vec.sdr.bak" "$CACHED_VEC"

# 18g. Local development override via `sidra.local.toml` (`[overrides]`) without modifying `sidra.lock`!
mkdir -p "$TMP_DIR/local_math/src"
cat > "$TMP_DIR/local_math/sidra.toml" << 'EOF'
name = "core_math"
version = "0.3.0-dev"
EOF
cat > "$TMP_DIR/local_math/src/vec.sdr" << 'EOF'
pub data Vec2 {
    MkVec2 { vx: Int, vy: Int },
}
pub def scaleSum(v: Vec2): Int = (v.vx + v.vy) * 1000
EOF
cat > "$TMP_DIR/local_math/src/core_math.sdr" << 'EOF'
pub use core_math.vec.*
EOF
LOCK_BEFORE="$(cat "$TMP_DIR/demo_app/sidra.lock")"
cat > "$TMP_DIR/demo_app/sidra.local.toml" << EOF
[overrides]
core_math = { path = "$TMP_DIR/local_math" }
EOF
OVERRIDE_OUT="$(cd "$TMP_DIR/demo_app" && "$ABS_SIDRA" run)"
LOCK_AFTER="$(cat "$TMP_DIR/demo_app/sidra.lock")"
assert_eq "pkg_local_toml_override" "native-host:8005" "$OVERRIDE_OUT"
assert_eq "pkg_local_override_preserves_lockfile" "$LOCK_BEFORE" "$LOCK_AFTER"
rm -f "$TMP_DIR/demo_app/sidra.local.toml"

# 18h. `sidra init --lib` + `sidra test`
"$ABS_SIDRA" init --lib "$TMP_DIR/sample_lib" >/dev/null
LIB_TEST_OUT="$(cd "$TMP_DIR/sample_lib" && "$ABS_SIDRA" test | tail -n 1)"
assert_eq "pkg_init_lib_and_test" "All 1 test target(s) passed." "$LIB_TEST_OUT"

# 18i. Hermetic phantom dependency rejection (`demo_app` drops `core_math` from `[deps]` while `ui_kit` still depends on it)
(cd "$TMP_DIR/demo_app" && "$ABS_SIDRA" remove core_math >/dev/null)
if (cd "$TMP_DIR/demo_app" && "$ABS_SIDRA" build >/dev/null 2>&1); then
    echo "FAIL [pkg_phantom_dep_rejected]: undeclared transitive import was accepted!" >&2
    exit 1
fi
echo "PASS [pkg_phantom_dep_rejected]: blocked undeclared transitive dependency import"
PASS=$((PASS + 1))

# 18j. Cross-package Orphan Instance Rule rejection
mkdir -p "$TMP_DIR/rogue_lib/src" "$TMP_DIR/orphan_app/src"
cat > "$TMP_DIR/rogue_lib/src/bad.sdr" << 'EOF'
use std.codec.{Encode, VInt}
use core_math.Vec2

// Neither `Encode` (stdlib) nor `Vec2` (`core_math`) belongs to `rogue_lib`!
instance Encode Vec2 {
    def encode(v) = VInt(intToI64(v.vx))
}
pub def touch(): Int = 1
EOF
cat > "$TMP_DIR/orphan_app/src/main.sdr" << 'EOF'
use rogue_lib.bad.touch
def main(): Void = printLn(std.str.intToStr(touch()))
EOF
if "$ABS_SIDRA" --src-root "$TMP_DIR/orphan_app/src" \
    --pkg "core_math=$TMP_DIR/local_math/src" \
    --pkg "rogue_lib=$TMP_DIR/rogue_lib/src" \
    --dep "rogue_lib:core_math=core_math" \
    -o "$TMP_DIR/orphan_bin" "$TMP_DIR/orphan_app/src/main.sdr" 2>/dev/null; then
    echo "FAIL [pkg_orphan_instance_rejected]: foreign orphan instance was accepted!" >&2
    exit 1
fi
echo "PASS [pkg_orphan_instance_rejected]: rejected cross-package orphan instance"
PASS=$((PASS + 1))

if [ -n "$SAVED_T18_SIDRA_HOME" ]; then
    export SIDRA_HOME="$SAVED_T18_SIDRA_HOME"
else
    unset SIDRA_HOME
fi
if [ -n "$SAVED_T18_SIDRA_INDEX" ]; then
    export SIDRA_INDEX="$SAVED_T18_SIDRA_INDEX"
else
    unset SIDRA_INDEX
fi

# 19. Zero-Copy Binary `Ptr` Read/Write + `f32ToBits32` / `bits32ToF32` + `ptrOffset`
cat > "$TMP_DIR/t19_ptr_bin.sdr" << 'EOF'
use std.str.{intToStr, i64ToStr}

def main(): Void = {
    let buf = ptrAllocBytes(64);
    ptrSetByte(buf, 0, 251); // -5 as signed i8
    ptrWriteU16Le(buf, 1, 51321); // unaligned offset 1
    ptrWriteU32Le(buf, 3, 305419896); // 0x12345678 at unaligned offset 3
    ptrWriteI64Le(buf, 7, (intToI64(1) << 40) | intToI64(255)); // unaligned offset 7
    ptrWriteF32Le(buf, 15, 1.5);
    ptrWriteF64Le(buf, 19, 3.25);

    let i8v = ptrReadI8(buf, 0);
    let u16v = ptrReadU16Le(buf, 1);
    let u32v = ptrReadU32Le(buf, 3);
    let i64v = ptrReadI64Le(buf, 7);
    let f32v = floatToInt(ptrReadF32Le(buf, 15) * 10.0);
    let f64v = floatToInt(ptrReadF64Le(buf, 19) * 100.0);
    let offPtr = ptrOffset(buf, 3);
    let u32ViaOff = ptrReadU32Le(offPtr, 0);
    let b32 = f32ToBits32(floatToF32(1.5));
    let rt32 = floatToInt(f32ToFloat(bits32ToF32(b32)) * 10.0);
    printLn(
        intToStr(i8v) + "|" +
        intToStr(u16v) + "|" +
        intToStr(u32v) + "|" +
        intToStr(u32ViaOff) + "|" +
        i64ToStr(i64v) + "|" +
        intToStr(f32v) + "|" +
        intToStr(f64v) + "|" +
        intToStr(rt32)
    )
}
EOF
"$SIDRA_BIN" -o "$TMP_DIR/t19_ptr_bin" "$TMP_DIR/t19_ptr_bin.sdr"
assert_eq "ptr_binary_le_and_f32" "-5|51321|305419896|305419896|1099511628031|15|325|15" "$("$TMP_DIR/t19_ptr_bin")"

# 20. Zero-Overhead `extern noalloc` (no `_setjmp` / `gc_enter_blocking`) + C SIMD-style kernel
cat > "$TMP_DIR/t20_kernel.c" << 'EOF'
#include <stdint.h>
int32_t dot_i8_kernel(const int8_t *a, const int8_t *b, int32_t n) {
    int32_t acc = 0;
    for (int32_t i = 0; i < n; i++) {
        acc += (int32_t)a[i] * (int32_t)b[i];
    }
    return acc;
}
EOF
cat > "$TMP_DIR/t20_noalloc.sdr" << 'EOF'
use std.str.intToStr

extern noalloc "dot_i8_kernel" def c_dot_i8(a: Ptr, b: Ptr, n: Int32): Int32

def runDot(): Int = {
    let a = ptrAllocBytes(4);
    let b = ptrAllocBytes(4);
    ptrSetByte(a, 0, 3);  ptrSetByte(a, 1, 254); // 3, -2
    ptrSetByte(a, 2, 5);  ptrSetByte(a, 3, 4);
    ptrSetByte(b, 0, 10); ptrSetByte(b, 1, 7);   // 30 - 14 + 10 + 12 = 38
    ptrSetByte(b, 2, 2);  ptrSetByte(b, 3, 3);
    i32ToInt(c_dot_i8(a, b, 4i32))
}

def main(): Void = printLn(intToStr(runDot()))
EOF
"$SIDRA_BIN" -e -o "$TMP_DIR/t20_noalloc.ll" "$TMP_DIR/t20_noalloc.sdr"
if awk '/define .*@runDot\(/,/^}/' "$TMP_DIR/t20_noalloc.ll" | grep -q "gc_enter_blocking"; then
    echo "FAIL [extern_noalloc_ir]: gc_enter_blocking should not be emitted inside runDot for extern noalloc" >&2
    exit 1
fi
if ! grep -q "declare i32 @dot_i8_kernel(ptr, ptr, i32) nounwind" "$TMP_DIR/t20_noalloc.ll"; then
    echo "FAIL [extern_noalloc_ir]: expected nounwind attribute on extern noalloc declaration" >&2
    exit 1
fi
echo "PASS [extern_noalloc_ir]: zero blocking-section overhead verified in LLVM IR"
PASS=$((PASS + 1))
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module $HOST_CC_PTHREAD \
    -x ir "$TMP_DIR/t20_noalloc.ll" -x c "$TMP_DIR/t20_kernel.c" -x none "$SIDRA_RUNTIME" $HOST_CC_LIBS \
    -o "$TMP_DIR/t20_noalloc$EXE_EXT"
assert_eq "extern_noalloc_exec" "38" "$("$TMP_DIR/t20_noalloc$EXE_EXT")"

# 21. Embedded Static Library (`--no-main --export ... -o libembed.a`) + StableHandle + Multi-Thread C Host + `gcTrim`
cat > "$TMP_DIR/t21_embed.sdr" << 'EOF'
data EngineState {
    MkEngine { counter: Cell Int, label: String },
}

pub def eng_new(initVal: Int, name: String): GCHandle EngineState = {
    gcSetThresholds(intToI64(262144), intToI64(1048576));
    let st = MkEngine { counter: cellNew(initVal), label: name };
    gcPin(st)
}

pub def eng_add(h: GCHandle EngineState, delta: Int): Int = {
    // Churn temporary allocations to exercise GC while handle stays pinned
    let i = cellNew(0);
    while (cellGet(i) < 200) {
        let _ = ptrAllocBytes(256);
        cellSet(i, cellGet(i) + 1)
    };
    let st: EngineState = gcDeref(h);
    let next = cellGet(st.counter) + delta;
    cellSet(st.counter, next);
    next
}

pub def eng_label_len(h: GCHandle EngineState): Int = {
    let st: EngineState = gcDeref(h);
    strLen(st.label)
}

pub def eng_trim(): Int64 = {
    gcTrim();
    gcHeapLiveBytes()
}

pub def eng_free(h: GCHandle EngineState): Void = gcUnpin(h)
EOF
"$SIDRA_BIN" --no-main \
    --export eng_new --export eng_add --export eng_label_len --export eng_trim --export eng_free \
    -o "$TMP_DIR/libt21_embed.a" "$TMP_DIR/t21_embed.sdr"
cat > "$TMP_DIR/t21_host.c" << 'EOF'
#include <stdint.h>
#include <stdio.h>
#include "sdr_os_thread.h"

extern void __sidra_init(void);
extern int64_t eng_new(int32_t init_val, const char *name, void *fv);
extern int32_t eng_add(int64_t h, int32_t delta, void *fv);
extern int32_t eng_label_len(int64_t h, void *fv);
extern int64_t eng_trim(void *fv);
extern void eng_free(int64_t h, void *fv);

typedef struct { int64_t handle; int32_t out; } WorkerArg;

static void *worker_fn(void *arg) {
    WorkerArg *wa = (WorkerArg *)arg;
    int32_t v = 0;
    for (int i = 0; i < 5; i++) {
        v = eng_add(wa->handle, 3, NULL);
    }
    (void)eng_trim(NULL);
    wa->out = v;
    return NULL;
}

int main(void) {
    /* Deliberately NO gc_init_with_stack / gc_thread_attach from host! */
    __sidra_init();
    int64_t h = eng_new(10, "juxu-core", NULL);
    WorkerArg wa = { .handle = h, .out = 0 };
    sdr_thread_t tid;
    sdr_thread_create(&tid, worker_fn, &wa, false);
    sdr_thread_join(tid);
    int32_t final_val = eng_add(h, 5, NULL);
    int32_t llen = eng_label_len(h, NULL);
    eng_free(h, NULL);
    (void)eng_trim(NULL);
    printf("%d|%d|%d\n", wa.out, final_val, llen);
    return 0;
}
EOF
"$CC" $HOST_CC_TARGET -O2 -Iruntime/include $HOST_CC_PTHREAD \
    "$TMP_DIR/t21_host.c" "$TMP_DIR/libt21_embed.a" $HOST_CC_LIBS -o "$TMP_DIR/t21_host$EXE_EXT"
assert_eq "embedded_static_lib_handles_and_threads" "25|30|9" "$("$TMP_DIR/t21_host$EXE_EXT")"

# 22. iOS & iOS Simulator Cross-Compilation Static Libraries (`--target ios` & `--target ios-sim`)
if [ -f "./build/libsidra_runtime_ios.a" ] && [ -f "./build/libsidra_runtime_ios_sim.a" ]; then
    cat > "$TMP_DIR/t22_embed.sdr" << 'EOF'
pub extern "eng_new" def engNew(initVal: Int32, name: String): Int64 = 1
pub extern "eng_add" def engAdd(h: Int64, delta: Int32): Int32 = delta
pub extern "eng_free" def engFree(h: Int64): Void = ()
EOF
    "$SIDRA_BIN" --target ios --no-main --export eng_new --export eng_add --export eng_free \
        -o "$TMP_DIR/libt22_ios.a" "$TMP_DIR/t22_embed.sdr"
    "$SIDRA_BIN" --target ios-sim --no-main --export eng_new --export eng_add --export eng_free \
        -o "$TMP_DIR/libt22_iossim.a" "$TMP_DIR/t22_embed.sdr"
    IOS_PLAT="$(otool -l "$TMP_DIR/libt22_ios.a" | grep -m1 'platform ' | awk '{print $2}')"
    SIM_PLAT="$(otool -l "$TMP_DIR/libt22_iossim.a" | grep -m1 'platform ' | awk '{print $2}')"
    assert_eq "ios_static_lib_platform" "2" "$IOS_PLAT"
    assert_eq "ios_sim_static_lib_platform" "7" "$SIM_PLAT"
fi

# 23. Transparent Value-Type ADT Unboxing (Zero-Alloc `BytesView` + Flat `Vec Candidate` + IR Check)
cat > "$TMP_DIR/t23_unbox.sdr" << 'EOF'
use std.vec.{Vec, vecNew, vecPush, vecGetOr, vecLen}
use std.str.intToStr

data BytesView {
    MkView { base: Ptr, off: Int, len: Int },
}

data Candidate {
    MkCand { text: String, score: Float, code: Int },
}

def makeView(p: Ptr, off: Int, len: Int): BytesView =
    MkView { base: p, off: off, len: len }

def viewByteSum(v: BytesView): Int = {
    let acc = cellNew(0);
    let i = cellNew(0);
    while (cellGet(i) < v.len) {
        let idx = cellGet(i);
        cellSet(acc, cellGet(acc) + ptrByteAt(v.base, v.off + idx));
        cellSet(i, idx + 1)
    };
    cellGet(acc)
}

def main(): Void = {
    let raw = ptrAllocBytes(8);
    ptrSetByte(raw, 2, 10);
    ptrSetByte(raw, 3, 20);
    ptrSetByte(raw, 4, 12);
    let v = makeView(raw, 2, 3);
    let sum = viewByteSum(v);

    let cands: Vec Candidate = vecNew();
    let k = cellNew(0);
    while (cellGet(k) < 100) {
        let idx = cellGet(k);
        vecPush(cands, MkCand { text: "cand-" + intToStr(idx), score: intToFloat(idx) * 1.5, code: idx });
        cellSet(k, idx + 1)
    };
    gcTrim();
    let c42 = vecGetOr(cands, 42, MkCand { text: "", score: 0.0, code: -1 });
    printLn(intToStr(sum) + "|" + intToStr(vecLen(cands)) + "|" + c42.text + "|" + intToStr(floatToInt(c42.score)))
}
EOF
"$SIDRA_BIN" -e -o "$TMP_DIR/t23_unbox.ll" "$TMP_DIR/t23_unbox.sdr"
if awk '/define .*@makeView\(/,/^}/' "$TMP_DIR/t23_unbox.ll" | grep -q "gc_alloc"; then
    echo "FAIL [transparent_adt_unbox_ir]: makeView should not call gc_alloc for small non-recursive ADT" >&2
    exit 1
fi
if ! awk '/define .*@makeView\(/,/^}/' "$TMP_DIR/t23_unbox.ll" | grep -q "insertvalue { ptr, i64, i64 }"; then
    echo "FAIL [transparent_adt_unbox_ir]: expected flat LLVM struct { ptr, i64, i64 } for BytesView" >&2
    exit 1
fi
echo "PASS [transparent_adt_unbox_ir]: BytesView compiled to zero-alloc flat { ptr, i64, i64 }"
PASS=$((PASS + 1))
"$SIDRA_BIN" -o "$TMP_DIR/t23_unbox" "$TMP_DIR/t23_unbox.sdr"
assert_eq "transparent_adt_unbox_exec" "42|100|cand-42|63" "$("$TMP_DIR/t23_unbox")"

# 24. Heterogeneous Multi-Parameter Operator Concepts (`Add`/`Sub`/`Mul`/`Div` with `a b -> c` fundep)
cat > "$TMP_DIR/t24_hetero_ops.sdr" << 'EOF'
use std.str.intToStr

data Vec2 {
    MkVec2 { x: Float, y: Float },
}

data Mat2 {
    MkMat2 { a: Float, b: Float, c: Float, d: Float },
}

data Plot {
    Plot(Int),
}

data PlotPart {
    PlotPart(Int),
}

instance Add Vec2 Vec2 Vec2 {
    def (+)(a: Vec2, b: Vec2): Vec2 = MkVec2 { x: a.x + b.x, y: a.y + b.y }
}

instance Add Vec2 Float Vec2 {
    def (+)(a: Vec2, s: Float): Vec2 = MkVec2 { x: a.x + s, y: a.y + s }
}

instance Add Float Vec2 Vec2 {
    def (+)(s: Float, a: Vec2): Vec2 = MkVec2 { x: s + a.x, y: s + a.y }
}

instance Mul Float Vec2 Vec2 {
    def (*)(s: Float, a: Vec2): Vec2 = MkVec2 { x: s * a.x, y: s * a.y }
}

instance Mul Vec2 Float Vec2 {
    def (*)(a: Vec2, s: Float): Vec2 = MkVec2 { x: a.x * s, y: a.y * s }
}

instance Mul Mat2 Vec2 Vec2 {
    def (*)(m: Mat2, v: Vec2): Vec2 = MkVec2 {
        x: m.a * v.x + m.b * v.y,
        y: m.c * v.x + m.d * v.y,
    }
}

instance Add Plot PlotPart Plot {
    def (+)(p: Plot, part: PlotPart): Plot = match (p, part) { (Plot(a), PlotPart(b)) -> Plot(a + b) }
}

def main(): Void = {
    let v = MkVec2 { x: 2.0, y: 3.0 };
    let r = (2.0 * v + 1.0) + (v * 3.0);
    // 2.0*(2,3)+1 = (5,7); v*3 = (6,9); sum = (11, 16)
    let m = MkMat2 { a: 1.0, b: 2.0, c: 3.0, d: 4.0 };
    let mv = m * v; // (1*2+2*3, 3*2+4*3) = (8, 18)
    let p = Plot(10) + PlotPart(5) + PlotPart(7);
    let pv = match p { Plot(n) -> n };
    printLn(
        intToStr(floatToInt(r.x)) + "|" + intToStr(floatToInt(r.y))
        + "|" + intToStr(floatToInt(mv.x)) + "|" + intToStr(floatToInt(mv.y))
        + "|" + intToStr(pv)
    )
}
EOF
"$SIDRA_BIN" -o "$TMP_DIR/t24_hetero_ops" "$TMP_DIR/t24_hetero_ops.sdr"
assert_eq "hetero_fundep_ops" "11|16|8|18|22" "$("$TMP_DIR/t24_hetero_ops")"
assert_eq "hetero_fundep_ops_eval" "11|16|8|18|22" "$("$SIDRA_BIN" eval --no-project '
use std.str.intToStr
data Plot { Plot(Int) }
data PlotPart { PlotPart(Int) }
instance Add Plot PlotPart Plot { def (+)(p, part) = match (p, part) { (Plot(a), PlotPart(b)) -> Plot(a + b) } }
data Vec2 { Vec2 { x: Float, y: Float } }
data Mat2 { Mat2 { a: Float, b: Float, c: Float, d: Float } }
instance Add Vec2 Vec2 Vec2 { def (+)(a, b) = Vec2 { x: a.x + b.x, y: a.y + b.y } }
instance Add Vec2 Float Vec2 { def (+)(a, s) = Vec2 { x: a.x + s, y: a.y + s } }
instance Mul Float Vec2 Vec2 { def (*)(s, a) = Vec2 { x: s * a.x, y: s * a.y } }
instance Mul Vec2 Float Vec2 { def (*)(a, s) = Vec2 { x: a.x * s, y: a.y * s } }
instance Mul Mat2 Vec2 Vec2 { def (*)(m, v) = Vec2 { x: m.a * v.x + m.b * v.y, y: m.c * v.x + m.d * v.y } }
let v = Vec2 { x: 2.0, y: 3.0 };
let r = (2.0 * v + 1.0) + (v * 3.0);
let mv = Mat2 { a: 1.0, b: 2.0, c: 3.0, d: 4.0 } * v;
let pv = match (Plot(10) + PlotPart(5) + PlotPart(7)) { Plot(n) -> n };
printLn(intToStr(floatToInt(r.x)) + "|" + intToStr(floatToInt(r.y)) + "|" + intToStr(floatToInt(mv.x)) + "|" + intToStr(floatToInt(mv.y)) + "|" + intToStr(pv))
')"

# 24b. PR #141 FunDep & Primitive Operator Dispatch Regressions (outer given in local let,
# same-type non-builtin primitive instance `Add Bool Bool Int`, polymorphic closure capturing
# FunDep-constrained var, and unanimous multi-instance FunDep RHS improvement)
cat > "$TMP_DIR/t24_fundep_regressions.sdr" << 'EOF'
use std.str.intToStr

concept MyFD a b | a -> b { def conv(x: a): b }
instance MyFD Int Int { def conv(x) = x + 100 }
def (MyFD Int b) => demoFdClosure(x: Int): b = { let f = () -> conv(x); f() }
def (MyFD k a, MyFD k b) => castKeyFd(key: k, x: a): b = x
def (Add a b c1, Add a b c2) => castAddFd(_l: a, _r: b, x: c1): c2 = x
concept MarkFd t { def markFd(x: t): Int }
instance MarkFd Int { def markFd(x) = x + 1 }
def (MyFD k a, MyFD k b, MarkFd a) => useMarkViaFdEq(key: k, x: a, y: b): Int = markFd(y)
def (MyFD a15 a16, MyFD b15 b16, MyFD a14 a15, MyFD b14 b15, MyFD a13 a14, MyFD b13 b14, MyFD a12 a13, MyFD b12 b13, MyFD a11 a12, MyFD b11 b12, MyFD a10 a11, MyFD b10 b11, MyFD a9 a10, MyFD b9 b10, MyFD a8 a9, MyFD b8 b9, MyFD a7 a8, MyFD b7 b8, MyFD a6 a7, MyFD b6 b7, MyFD a5 a6, MyFD b5 b6, MyFD a4 a5, MyFD b4 b5, MyFD a3 a4, MyFD b3 b4, MyFD a2 a3, MyFD b2 b3, MyFD a1 a2, MyFD b1 b2, MyFD a0 a1, MyFD b0 b1, MyFD k a0, MyFD k b0) => castReverseChain17(key: k, x: a16): b16 = x
def laterDistinctPair(x: a, y: b): (a, b) = (x, y)

concept (MyFD Int b) => HasDefaultFd b {
    def nestedDefaultFd(x: Int): b = { let f = () -> conv(x); f() }
}
instance HasDefaultFd Int {}

data Pair2 a b { Pair2(a, b) }

def demoCellPolyRead(x) = {
    let f = y -> { let c = cell (x, y); match @c { (_, v) -> v } };
    let g = y -> { let c = cell Pair2(x, y); match @c { Pair2(_, v) -> v } };
    let (a1, b1) = (f(1), f(true));
    let (a2, b2) = (g(2), g(false));
    (a1 + a2, b1 && !b2)
}

instance Add Bool Bool Int { def (+)(x, y) = if (x && !y) 27 else 13 }
def (Add Bool Bool b) => demoArithGivenClosure(x: Bool): b = { let f = () -> x + false; f() }

data Box(Int)
instance Add Box Int Int { def (+)(Box(x), y) = x + y + 20 }
def (Add a Int b) => bumpAnnot(x: a): b = { let f = () -> x + 1; f() }
def (Add a Int b) => bumpPolyLocal(x: a): b = { let f = (y) -> { let _ = y; x + 1 }; let _ = f(0); f("hi") }
def identityPairNoCap(x: a): a = { let f = (y: a, z) -> { let _ = z; y }; let _ = f(x, 1); f(x, true) }
def (Add a Int b) => viaLocalNoCapArith(x: a): b = { let f = (y: a, z) -> { let _ = z; y + 1 }; let _ = f(x, 1); f(x, true) }
def bumpUnann(x) = { let f = () -> x + 1; f() }

data TagA { TagA }
data TagB { TagB }
concept Pick t k v | k -> v { def pick(t: t, k: k): v }
instance Pick TagA Int Bool { def pick(t, k) = true }
instance Pick TagB Int Bool { def pick(t, k) = false }
def usePickDiscard(tag) = { let _ = pick(tag, 1); () }
def (Pick t Int v) => usePickGiven(tag: t): v = pick(tag, 1)

def main(): Void = {
    usePickDiscard(TagA);
    let r1: Int = demoFdClosure(7);
    let r2: Int = true + false;
    let r3: Int = demoArithGivenClosure(true);
    let r4: Int = bumpAnnot(Box(6));
    let r5: Int = bumpPolyLocal(Box(6));
    let r6: Int = bumpUnann(Box(6));
    let r7 = if (usePickGiven(TagA)) 1 else 0;
    let r8: Int = nestedDefaultFd(5);
    let r9 = match demoCellPolyRead(()) { (n, b) -> if (n == 3 && b) 1 else 0 };
    let r10: Int = castKeyFd(1, 42);
    let r11: Int = castAddFd(true, false, true + false);
    let (lpA, lpB) = laterDistinctPair(9, true);
    let r12 = if (lpA == 9 && lpB) 1 else 0;
    let r13: Int = useMarkViaFdEq(1, 10, 41);
    let r14: Int = castReverseChain17(1, 55);
    let r15 = match identityPairNoCap(Box(7)) { Box(n) -> n };
    let r16: Int = viaLocalNoCapArith(Box(6));
    printLn(
        intToStr(r1) + "|" + intToStr(r2) + "|" + intToStr(r3)
        + "|" + intToStr(r4) + "|" + intToStr(r5) + "|" + intToStr(r6)
        + "|" + intToStr(r7) + "|" + intToStr(r8) + "|" + intToStr(r9)
        + "|" + intToStr(r10) + "|" + intToStr(r11) + "|" + intToStr(r12)
        + "|" + intToStr(r13) + "|" + intToStr(r14) + "|" + intToStr(r15) + "|" + intToStr(r16)
    )
}
EOF
T24_EXP="107|27|27|27|27|27|1|105|1|42|27|1|42|55|7|27"
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t24_fundep_regressions$EXE_EXT" "$TMP_DIR/t24_fundep_regressions.sdr"
assert_eq "fundep_regressions_native" "$T24_EXP" "$("$TMP_DIR/t24_fundep_regressions$EXE_EXT")"
assert_eq "fundep_regressions_eval" "$T24_EXP" "$("$SIDRA_BIN" eval --no-project - < "$TMP_DIR/t24_fundep_regressions.sdr")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t24_fundep_regressions.mjs" "$TMP_DIR/t24_fundep_regressions.sdr"
    assert_eq "fundep_regressions_js" "$T24_EXP" "$(node "$TMP_DIR/t24_fundep_regressions.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t24_fundep_regressions_wgc.wasm" "$TMP_DIR/t24_fundep_regressions.sdr"
    assert_eq "fundep_regressions_wasmgc" "$T24_EXP" "$(node "$TMP_DIR/t24_fundep_regressions_wgc.mjs")"
fi
for r24_spec in \
    "rigid_add_closure|instance Add Bool Bool Bool { def (+)(x, y) = x || y }
def (Add Bool Bool b) => bad(x: Bool): Int = { let f = () -> x + false; f() }
def main(): Void = ()" \
    "rigid_fd_closure|concept FD a b | a -> b { def cv(x: a): b }
instance FD Int Bool { def cv(x) = true }
def (FD Int b) => bad(x: Int): Int = { let f = () -> cv(x); f() }
def main(): Void = ()" \
    "cell_poly_noscoped_escape|use sys.ffi.withStack
def demo(x) = { let f = y -> { let c = cell (x, y); match @c { (_, v) -> v } }; withStack(8, sp -> { let _ = f(sp); () }) }
def main(): Void = demo(())" \
    "cell_poly_adt_noscoped_escape|use sys.ffi.withStack
data Pair a b { Pair(a, b) }
def demo(x) = { let f = y -> { let c = cell Pair(x, y); match @c { Pair(_, v) -> v } }; withStack(8, sp -> { let _ = f(sp); () }) }
def main(): Void = demo(())" \
    "late_forward_fundep_rigid|concept FD a b | a -> b { def cv(x: a): b }
instance FD Int Bool { def cv(x) = true }
def main(): Void = if (bad(8, 9) == 9) () else ()
def (Eq a) => bad(x: Int, y: a): a = cv(x)" \
    "early_quant_rigid|concept FD a b | a -> b { def cv(x: a): b }
instance FD Int Bool { def cv(x) = true }
def (Eq a) => bad(x: Int, y: a): a = true
def main(): Void = ()" \
    "mode_var_only_fn_noscoped_escape|use sys.ffi.{withStack, byteAt}
def sink(f: Int -> Int): Void = { let _ = cell f; () }
def main(): Void = withStack(8, (sp: ScopedPtr) -> { sink((x: Int) -> byteAt(sp, x)); () })" \
    "sibling_mode_adt_noscoped_escape|use sys.ffi.{withStack, byteAt}
data Pair a b { Pair(a, b) }
def main(): Void = withStack(8, (sp: ScopedPtr) -> {
    let f1 = (x: Int) -> x + 1;
    let f2 = (x: Int) -> byteAt(sp, x);
    let _ = cell (Pair(1, f1), Pair(2, f2));
    ()
})"; do
    r24_name="${r24_spec%%|*}"
    r24_src="${r24_spec#*|}"
    printf '%s\n' "$r24_src" > "$TMP_DIR/t24_neg_${r24_name}.sdr"
    if "$SIDRA_BIN" check "$TMP_DIR/t24_neg_${r24_name}.sdr" >/dev/null 2>&1; then
        echo "FAIL [t24_neg_${r24_name}]: expected rigid type parameter rejection" >&2
        exit 1
    fi
done
echo "PASS [t24_neg_rigid_given]: rigid quantified type parameter unification rejected for Add & custom FunDep"
PASS=$((PASS + 1))

# 25. First-class `Float32`, `std.math` LLVM intrinsics, 64-bit `Ptr` ops, and Leaf-Loop Safepoint Omission
cat > "$TMP_DIR/t25_f32_math.sdr" << 'EOF'
use std.math.{sqrt, exp, log, tanh, fma, sqrtF32, fmaF32, absF32}
use std.str.intToStr

def dotF32(a: MutArray Float32, b: MutArray Float32, n: Int): Float32 = {
    let acc = cellNew(intToF32(0));
    let i = cellNew(0);
    while (cellGet(i) < n) {
        let idx = cellGet(i);
        cellSet(acc, mathFmaF32(arrayGet(a, idx), arrayGet(b, idx), cellGet(acc)));
        cellSet(i, idx + 1)
    };
    cellGet(acc)
}

def main(): Void = {
    let a = arrayNew(4, intToF32(0));
    let b = arrayNew(4, intToF32(0));
    arraySet(a, 0, floatToF32(1.0)); arraySet(a, 1, floatToF32(2.0));
    arraySet(a, 2, floatToF32(3.0)); arraySet(a, 3, floatToF32(4.0));
    arraySet(b, 0, floatToF32(2.0)); arraySet(b, 1, floatToF32(3.0));
    arraySet(b, 2, floatToF32(4.0)); arraySet(b, 3, floatToF32(5.0));
    let d = dotF32(a, b, 4); // 2 + 6 + 12 + 20 = 40.0

    let p = ptrAllocBytes64(intToI64(16));
    ptrWriteF32Le64(p, intToI64(0), d);
    let dBack = ptrReadF32Le64(p, intToI64(0));

    let s = sqrtF32(floatToF32(16.0)); // 4.0
    let negAbs = absF32(-s);           // 4.0
    let m = floatToInt(sqrt(25.0) + fma(2.0, 3.0, 4.0) + log(exp(3.0)) + tanh(0.0)); // 5 + 10 + 3 + 0 = 18
    printLn(intToStr(f32ToInt(dBack)) + "|" + intToStr(f32ToInt(negAbs)) + "|" + intToStr(m))
}
EOF
"$SIDRA_BIN" -e -o "$TMP_DIR/t25_f32_math.ll" "$TMP_DIR/t25_f32_math.sdr"
if awk '/define .*@dotF32\(/,/^}/' "$TMP_DIR/t25_f32_math.ll" | grep -q "gc_safepoint_slow"; then
    echo "FAIL [leaf_loop_safepoint_ir]: pure numerical leaf loop dotF32 should not emit gc_safepoint_slow" >&2
    exit 1
fi
echo "PASS [leaf_loop_safepoint_ir]: pure numerical leaf loop omits inner safepoint poll"
PASS=$((PASS + 1))
"$SIDRA_BIN" -o "$TMP_DIR/t25_f32_math" "$TMP_DIR/t25_f32_math.sdr"
assert_eq "f32_math_and_ptr64" "40|4|18" "$("$TMP_DIR/t25_f32_math")"

# 26. Two-Phase GC Cleanup (`ForeignPtr` + `withForeignPtr` keep-alive), `withAlloca` (`stacksave`/`stackrestore`), & `withArena`
cat > "$TMP_DIR/t26_scoped_mem.sdr" << 'EOF'
use std.str.intToStr

def allocAndReadForeign(): Int = {
    let fp = foreignPtrAlloc(intToI64(4096));
    let liveBefore = i64ToInt(gcExternalLiveBytes());
    let v = withForeignPtr(fp, (p) -> {
        scopedPtrWriteF32Le(p, 0, floatToF32(42.5));
        f32ToInt(scopedPtrReadF32Le(p, 0) + floatToF32(0.5))
    });
    if (liveBefore >= 4096) v else -1
}

def main(): Void = {
    let fv = allocAndReadForeign();
    let k = cellNew(0);
    while (cellGet(k) < 32) {
        let _ = allocAndReadForeign();
        cellSet(k, cellGet(k) + 1)
    };
    let livePeak = i64ToInt(gcExternalLiveBytes());
    gcTrim();
    let liveAfter = i64ToInt(gcExternalLiveBytes());
    let reclaimedOk = if (livePeak >= 4096 && liveAfter < livePeak) 1 else 0;

    // Exercise withAlloca 5000 times in a loop (would stack-overflow without stacksave/stackrestore)
    let sumAlloca = cellNew(0);
    let i = cellNew(0);
    while (cellGet(i) < 5000) {
        let cur = withAlloca(4096, (p) -> {
            scopedPtrWriteI32Le(p, 0, 1);
            scopedPtrReadI32Le(p, 0)
        });
        cellSet(sumAlloca, cellGet(sumAlloca) + cur);
        cellSet(i, cellGet(i) + 1)
    };

    let stackRes = withAlloca(2048, (p1) -> {
        let p2 = scopedPtrOffset(p1, 1024);
        scopedPtrWriteF32Le64(p1, intToI64(0), floatToF32(12.0));
        scopedPtrWriteF32Le64(p2, intToI64(0), floatToF32(30.0));
        f32ToInt(scopedPtrReadF32Le64(p1, intToI64(0)) + scopedPtrReadF32Le64(p2, intToI64(0)))
    });

    printLn(intToStr(fv) + "|" + intToStr(reclaimedOk) + "|" + intToStr(cellGet(sumAlloca)) + "|" + intToStr(stackRes))
}
EOF
"$SIDRA_BIN" -e -o "$TMP_DIR/t26_scoped_mem.ll" "$TMP_DIR/t26_scoped_mem.sdr"
if ! grep -q "asm sideeffect" "$TMP_DIR/t26_scoped_mem.ll"; then
    echo "FAIL [withForeignPtr_keepalive_ir]: expected compiler keep-alive asm barrier in LLVM IR" >&2
    exit 1
fi
echo "PASS [withForeignPtr_keepalive_ir]: keep-alive barrier verified in LLVM IR"
PASS=$((PASS + 1))
"$SIDRA_BIN" -o "$TMP_DIR/t26_scoped_mem" "$TMP_DIR/t26_scoped_mem.sdr"
assert_eq "scoped_foreign_alloca_arena" "43|1|5000|42" "$("$TMP_DIR/t26_scoped_mem")"

# 27. `$Scoped` Mode Compile-Time Escape Rejections (all 5 must fail to compile)
cat > "$TMP_DIR/t27_esc1.sdr" << 'EOF'
def main(): Void = {
    let _ = withAlloca(64, (p) -> p);
    ()
}
EOF
if "$SIDRA_BIN" -o "$TMP_DIR/t27_esc1" "$TMP_DIR/t27_esc1.sdr" 2>/dev/null; then
    echo "FAIL [scoped_escape_direct]: returning ScopedPtr from withAlloca should be rejected" >&2
    exit 1
fi
cat > "$TMP_DIR/t27_esc2.sdr" << 'EOF'
use std.option.{Option, Some, None}
def main(): Void = {
    let fp = foreignPtrAlloc(intToI64(64));
    let _ = withForeignPtr(fp, (p) -> Some(p));
    ()
}
EOF
if "$SIDRA_BIN" -o "$TMP_DIR/t27_esc2" "$TMP_DIR/t27_esc2.sdr" 2>/dev/null; then
    echo "FAIL [scoped_escape_adt]: returning Some(ScopedPtr) from withForeignPtr should be rejected" >&2
    exit 1
fi
cat > "$TMP_DIR/t27_esc3.sdr" << 'EOF'
def main(): Void = {
    let _ = withAlloca(64, (p) -> () -> scopedPtrByteAt(p, 0));
    ()
}
EOF
if "$SIDRA_BIN" -o "$TMP_DIR/t27_esc3" "$TMP_DIR/t27_esc3.sdr" 2>/dev/null; then
    echo "FAIL [scoped_escape_closure]: returning $Scoped closure capturing ScopedPtr should be rejected" >&2
    exit 1
fi
cat > "$TMP_DIR/t27_esc4.sdr" << 'EOF'
use std.option.{Option, Some, None}
def main(): Void = {
    let c = cellNew(None);
    withAlloca(64, (p) -> cellSet(c, Some(p)))
}
EOF
if "$SIDRA_BIN" -o "$TMP_DIR/t27_esc4" "$TMP_DIR/t27_esc4.sdr" 2>/dev/null; then
    echo "FAIL [scoped_escape_cell]: storing ScopedPtr in Cell should be rejected" >&2
    exit 1
fi
cat > "$TMP_DIR/t27_esc5.sdr" << 'EOF'
use std.task.{spawn, await}
def main(): Void = {
    let _ = withAlloca(64, (p) -> {
        let t = spawn(() -> scopedPtrByteAt(p, 0));
        await(t)
    });
    ()
}
EOF
if "$SIDRA_BIN" -o "$TMP_DIR/t27_esc5" "$TMP_DIR/t27_esc5.sdr" 2>/dev/null; then
    echo "FAIL [scoped_escape_spawn]: capturing ScopedPtr in spawn should be rejected" >&2
    exit 1
fi
echo "PASS [scoped_mode_escape_rejected]: all 5 ScopedPtr/Arena escape attempts rejected at compile time"
PASS=$((PASS + 1))

# 28. Thread-Safe `ImmArray` (`Send`) + Data-Parallel `parTabulate`
cat > "$TMP_DIR/t28_imm_par.sdr" << 'EOF'
use std.str.intToStr

def main(): Void = {
    let src = arrayNew(1000, intToF32(0));
    let i = cellNew(0);
    while (cellGet(i) < 1000) {
        let idx = cellGet(i);
        arraySet(src, idx, intToF32(idx));
        cellSet(i, idx + 1)
    };
    let frozen: ImmArray Float32 = arrayFreeze(src);
    // Capture `frozen` (Send!) inside `parTabulate`'s $Shared closure across multicore workers
    let doubled: ImmArray Float32 = parTabulate(1000, (idx) -> immArrayGet(frozen, idx) * floatToF32(2.0));
    let acc = cellNew(intToF32(0));
    let k = cellNew(0);
    while (cellGet(k) < immArrayLen(doubled)) {
        cellSet(acc, cellGet(acc) + immArrayGet(doubled, cellGet(k)));
        cellSet(k, cellGet(k) + 1)
    };
    // sum_{i=0}^{999} 2*i = 999 * 1000 = 999000
    printLn(intToStr(immArrayLen(doubled)) + "|" + intToStr(f32ToInt(cellGet(acc))))
}
EOF
"$SIDRA_BIN" -o "$TMP_DIR/t28_imm_par" "$TMP_DIR/t28_imm_par.sdr"
assert_eq "imm_array_and_par_tabulate" "1000|999000" "$("$TMP_DIR/t28_imm_par")"

# 29. FFI Auto-Borrow (`ForeignPtr` -> `ScopedPtr` at `extern` boundary + mixed `ForeignPtr`/`Arena` `ScopedPtr` + keep-alive IR)
cat > "$TMP_DIR/t29_ffi_kernel.c" << 'EOF'
#include <stdint.h>
void vec_axpy_f32(const float *w, const float *x, float *out, int32_t n) {
    for (int32_t i = 0; i < n; i++) {
        out[i] = w[i] * x[i] + 1.0f;
    }
}
EOF
cat > "$TMP_DIR/t29_ffi_borrow.sdr" << 'EOF'
use std.str.intToStr

extern noalloc "vec_axpy_f32" def c_axpy(w: ScopedPtr, x: ScopedPtr, out: ScopedPtr, n: Int): Void

def runAxpy(): Int = {
    let w = foreignPtrAlloc(intToI64(16));
    let out = foreignPtrAlloc(intToI64(16));
    withForeignPtr(w, (pw) -> {
        scopedPtrWriteF32Le(pw, 0, floatToF32(2.0));
        scopedPtrWriteF32Le(pw, 4, floatToF32(3.0));
        scopedPtrWriteF32Le(pw, 8, floatToF32(4.0));
        scopedPtrWriteF32Le(pw, 12, floatToF32(5.0))
    });
    withAlloca(16, (x) -> {
        scopedPtrWriteF32Le(x, 0, floatToF32(10.0));
        scopedPtrWriteF32Le(x, 4, floatToF32(10.0));
        scopedPtrWriteF32Le(x, 8, floatToF32(10.0));
        scopedPtrWriteF32Le(x, 12, floatToF32(10.0));
        // Mix ForeignPtr (`w`, `out`) and stack ScopedPtr (`x`) directly in one flat extern call!
        c_axpy(w, x, out, 4)
    });
    withForeignPtr(out, (po) ->
        f32ToInt(
            scopedPtrReadF32Le(po, 0) + scopedPtrReadF32Le(po, 4)
            + scopedPtrReadF32Le(po, 8) + scopedPtrReadF32Le(po, 12)
        )
    )
}

def main(): Void = printLn(intToStr(runAxpy()))
EOF
"$SIDRA_BIN" -e -o "$TMP_DIR/t29_ffi_borrow.ll" "$TMP_DIR/t29_ffi_borrow.sdr"
if ! awk '/define .*@runAxpy\(/,/^}/' "$TMP_DIR/t29_ffi_borrow.ll" | grep -q "gc_foreign_ptr_get"; then
    echo "FAIL [ffi_auto_borrow_ir]: expected gc_foreign_ptr_get auto-unwrap in runAxpy" >&2
    exit 1
fi
if ! awk '/define .*@runAxpy\(/,/^}/' "$TMP_DIR/t29_ffi_borrow.ll" | grep -q "asm sideeffect"; then
    echo "FAIL [ffi_auto_borrow_ir]: expected keep-alive asm barrier after extern call in runAxpy" >&2
    exit 1
fi
echo "PASS [ffi_auto_borrow_ir]: ForeignPtr auto-unwrap + keep-alive barrier verified in LLVM IR"
PASS=$((PASS + 1))
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module $HOST_CC_PTHREAD \
    -x ir "$TMP_DIR/t29_ffi_borrow.ll" -x c "$TMP_DIR/t29_ffi_kernel.c" -x none "$SIDRA_RUNTIME" $HOST_CC_LIBS \
    -o "$TMP_DIR/t29_ffi_borrow$EXE_EXT"
# (2*10+1) + (3*10+1) + (4*10+1) + (5*10+1) = 21 + 31 + 41 + 51 = 144
assert_eq "ffi_auto_borrow_exec" "144" "$("$TMP_DIR/t29_ffi_borrow$EXE_EXT")"

# 30. Zero-Keyword Generic Deriving (`data T : C1, C2 { ... }` & bodyless `instance C T`)
cat > "$TMP_DIR/t30_generic_derive.sdr" << 'EOF'
use std.generic.*
use std.str.intToStr

// Custom user Concept: DL-style `Params` (mapParams + zipParams) + `Describe` (reads field names!)
concept Params a {
    def mapParams(f: Int -> Int, x: a): a,
    def zipParams(f: (Int, Int) -> Int, x: a, y: a): a
}

instance Params Int {
    def mapParams(f, x) = f(x)
    def zipParams(f, x, y) = f(x, y)
}
instance Params Unit {
    def mapParams(_, u) = u
    def zipParams(_, u, _) = u
}
instance (KnownLabel l, Params a) => Params (Field l a) {
    def mapParams(f, x) = match x { Field(v) -> Field(mapParams(f, v)) }
    def zipParams(f, x, y) = match (x, y) {
        (Field(a), Field(b)) -> Field(zipParams(f, a, b)),
    }
}
instance (Params a, Params b) => Params (Prod a b) {
    def mapParams(f, x) = match x { Prod(a, b) -> Prod(mapParams(f, a), mapParams(f, b)) }
    def zipParams(f, x, y) = match (x, y) {
        (Prod(a1, b1), Prod(a2, b2)) -> Prod(zipParams(f, a1, a2), zipParams(f, b1, b2)),
    }
}

concept FieldList a {
    def fieldNamesOf(x: a): String
}
instance FieldList Int { def fieldNamesOf(_) = "" }
instance FieldList Unit { def fieldNamesOf(_) = "" }
instance (KnownLabel l, FieldList a) => FieldList (Field l a) {
    def fieldNamesOf(x) = fieldName(x)
}
instance (FieldList a, FieldList b) => FieldList (Prod a b) {
    def fieldNamesOf(x) = match x { Prod(a, b) -> fieldNamesOf(a) + "," + fieldNamesOf(b) }
}

// Header-colon zero-keyword deriving + record-struct shorthand (no `Mk*`!)
data Linear : Params, Eq, FieldList {
    w: Int,
    b: Int,
}

data MLP : Params, Eq {
    l1: Linear,
    l2: Linear,
}

// Multi-constructor sum ADT deriving `Eq`!
data Act : Eq {
    ReLU,
    GELU,
    SwiGLU(Int),
}

// Polymorphic tuple/newtype shorthand + standalone bodyless `instance`!
data Box a (a)
instance (Eq a) => Eq (Box a)

// Tuple shorthand with inline `: Eq` deriving (both before and after parens)
data Pair2 a b (a, b) : Eq
data Tag(Int) : Eq

def main(): Void = {
    let m1 = MLP { l1: Linear { w: 2, b: 3 }, l2: Linear { w: 4, b: 5 } };
    let m2 = mapParams((x) -> x * 10, m1);
    let m3 = zipParams((a, b) -> a + b, m1, m2);
    let eqM = if (m1 == m1 && !(m1 == m2)) 1 else 0;
    let eqSum = if (ReLU == ReLU && !(ReLU == GELU) && SwiGLU(7) == SwiGLU(7) && !(SwiGLU(7) == SwiGLU(8))) 1 else 0;
    let eqBox = if (Box(42) == Box(42) && !(Box(42) == Box(99)) && Pair2(1, 2) == Pair2(1, 2) && Tag(7) == Tag(7)) 1 else 0;
    let fnames = fieldNamesOf(m1.l1);
    printLn(
        intToStr(m3.l1.w) + "|" + intToStr(m3.l2.b) + "|"
        + intToStr(eqM) + "|" + intToStr(eqSum) + "|" + intToStr(eqBox) + "|" + fnames
    )
}
EOF
"$SIDRA_BIN" -o "$TMP_DIR/t30_generic_derive" "$TMP_DIR/t30_generic_derive.sdr"
assert_eq "generic_zero_keyword_derive" "22|55|1|1|1|w,b" "$("$TMP_DIR/t30_generic_derive")"

# 30b. Type-level `std.generic.Proxy`, `Datatype`, & `CStruct` Generic deriving (ADTs, `extern data`, transparent newtypes, sums, functions, opaque guard)
cat > "$TMP_DIR/t30b_generic_proxy.sdr" << 'EOF'
use std.generic.{
    Unit, Prod, Sum, Field, Ctor, Datatype, CStruct, Proxy,
    labelName, proxyOf, proxyField, proxyFieldLabel, proxyCtor, proxyCtorLabel,
    proxyDatatype, proxyDatatypeLabel, proxyCStruct, proxyCStructLabel,
    proxyProdL, proxyProdR, proxySumL, proxySumR
}
use std.str.intToStr

concept Enc a {
    def enc(p: Proxy a): String
}

instance Enc Void { def enc(_) = "v" }
instance Enc Bool { def enc(_) = "B" }
instance Enc Int { def enc(_) = "q" }
instance Enc Float { def enc(_) = "d" }
instance Enc String { def enc(_) = "*" }
instance Enc Ptr { def enc(_) = "@" }
instance Enc Unit { def enc(_) = "" }
instance (Enc a) => Enc (Field l a) { def enc(p) = enc(proxyField(p)) }
instance (Enc a, Enc b) => Enc (Prod a b) { def enc(p) = enc(proxyProdL(p)) + enc(proxyProdR(p)) }
instance (KnownLabel l, Enc a) => Enc (Datatype l a) {
    def enc(p) = "{" + labelName(proxyDatatypeLabel(p)) + "=" + enc(proxyDatatype(p)) + "}"
}
instance (KnownLabel l, Enc a) => Enc (CStruct l a) {
    def enc(p) = "{" + labelName(proxyCStructLabel(p)) + "=" + enc(proxyCStruct(p)) + "}"
}

// Nested `extern data` C structs + single-field `extern data` (must NOT transparently unwrap)
extern data CGPoint : Enc { x: Float, y: Float }
extern data CGSize : Enc { w: Float, h: Float }
extern data CGRect : Enc { origin: CGPoint, size: CGSize }
extern data SingleNamed : Enc { v: Float }
extern data SingleTuple(Float) : Enc

// Non-extern transparent newtype & phantom newtype (must transparently unwrap)
data WrapInt(Int) : Enc
data Handle a (Ptr)
data TagObj { TagObj }
instance Enc (Handle a)

// Polymorphic record ADT
data PairRec a b { fst: a, snd: b }
instance (Enc a, Enc b) => Enc (PairRec a b)

// Multi-variant sum ADT with full field/ctor/datatype labels
concept Schema a {
    def schema(p: Proxy a): String
}
instance Schema Int { def schema(_) = "Int" }
instance Schema Float { def schema(_) = "Float" }
instance Schema String { def schema(_) = "String" }
instance Schema Unit { def schema(_) = "()" }
instance (KnownLabel l, Schema a) => Schema (Field l a) {
    def schema(p) = labelName(proxyFieldLabel(p)) + ":" + schema(proxyField(p))
}
instance (KnownLabel l, Schema a) => Schema (Ctor l a) {
    def schema(p) = labelName(proxyCtorLabel(p)) + "(" + schema(proxyCtor(p)) + ")"
}
instance (KnownLabel l, Schema a) => Schema (Datatype l a) {
    def schema(p) = labelName(proxyDatatypeLabel(p)) + "<" + schema(proxyDatatype(p)) + ">"
}
instance (Schema a, Schema b) => Schema (Prod a b) {
    def schema(p) = schema(proxyProdL(p)) + "," + schema(proxyProdR(p))
}
instance (Schema a, Schema b) => Schema (Sum a b) {
    def schema(p) = schema(proxySumL(p)) + "|" + schema(proxySumR(p))
}

data Shape : Schema {
    Circle(Float),
    Rect { w: Float, h: Float },
    Empty,
}

// Userland function-type method signature encoding (zero compiler ObjC intrinsics)
concept SigEnc f {
    def sigEnc(p: Proxy f): String
}
def pFn2A0(p: Proxy ((a0, a1) -> r)): Proxy a0 = Proxy
def pFn2A1(p: Proxy ((a0, a1) -> r)): Proxy a1 = Proxy
def pFn2R(p: Proxy ((a0, a1) -> r)): Proxy r = Proxy
def pFn3A0(p: Proxy ((a0, a1, a2) -> r)): Proxy a0 = Proxy
def pFn3A1(p: Proxy ((a0, a1, a2) -> r)): Proxy a1 = Proxy
def pFn3A2(p: Proxy ((a0, a1, a2) -> r)): Proxy a2 = Proxy
def pFn3R(p: Proxy ((a0, a1, a2) -> r)): Proxy r = Proxy
instance (Enc a0, Enc a1, Enc r) => SigEnc ((a0, a1) -> r) {
    def sigEnc(p) = enc(pFn2R(p)) + enc(pFn2A0(p)) + enc(pFn2A1(p))
}
instance (Enc a0, Enc a1, Enc a2, Enc r) => SigEnc ((a0, a1, a2) -> r) {
    def sigEnc(p) = enc(pFn3R(p)) + enc(pFn3A0(p)) + enc(pFn3A1(p)) + enc(pFn3A2(p))
}
def (SigEnc f) => methodSig(fn: f): String = sigEnc(proxyOf(fn))
def drawRectImp(self: Ptr, _cmd: Ptr, rect: CGRect): Void = { let _ = (self, _cmd, rect); () }

// First-class `labelName` & strict CBV side-effect preservation
def (KnownLabel l) => applyLbl(f: Proxy l -> String, p: Proxy l): String = f(p)
concept FirstClassLbl a { def fcLbl(p: Proxy a, ticks: Cell Int): String }
instance (KnownLabel l) => FirstClassLbl (Datatype l a) {
    def fcLbl(p, ticks) = applyLbl(labelName, { ticks <- @ticks + 1; proxyDatatypeLabel(p) })
}
data Marker : FirstClassLbl { Marker }

def main(): Void = {
    let pRect: Proxy CGRect = Proxy;
    let pSN: Proxy SingleNamed = Proxy;
    let pST: Proxy SingleTuple = Proxy;
    let pW: Proxy WrapInt = Proxy;
    let pH: Proxy (Handle TagObj) = Proxy;
    let pPR: Proxy (PairRec Int Bool) = Proxy;
    let pSh: Proxy Shape = Proxy;
    let ticks = cell 0;
    let pM: Proxy Marker = Proxy;
    let mLbl = fcLbl(pM, ticks);
    printLn(
        enc(pRect) + "|" + enc(pSN) + "|" + enc(pST) + "|"
        + enc(pW) + "|" + enc(pH) + "|" + enc(pPR) + "|"
        + schema(pSh) + "|" + methodSig(drawRectImp) + "|"
        + mLbl + ":" + intToStr(@ticks)
    )
}
EOF
T30B_EXP='{CGRect={CGPoint=dd}{CGSize=dd}}|{SingleNamed=d}|{SingleTuple=d}|q|@|{PairRec=qB}|Shape<Circle(Float)|Rect(w:Float,h:Float)|Empty(())>|v@@{CGRect={CGPoint=dd}{CGSize=dd}}|Marker:1'
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t30b_generic_proxy$EXE_EXT" "$TMP_DIR/t30b_generic_proxy.sdr"
assert_eq "generic_proxy_derive_native" "$T30B_EXP" "$("$TMP_DIR/t30b_generic_proxy$EXE_EXT")"
assert_eq "generic_proxy_derive_eval" '"{Pt=dd}"' "$("$SIDRA_BIN" eval --no-project 'use std.generic.{Proxy, CStruct, Field, Prod, labelName, proxyCStruct, proxyCStructLabel, proxyField, proxyProdL, proxyProdR}
concept E a { def e(p: Proxy a): String }
instance E Float { def e(_) = "d" }
instance (E a) => E (Field l a) { def e(p) = e(proxyField(p)) }
instance (E a, E b) => E (Prod a b) { def e(p) = e(proxyProdL(p)) + e(proxyProdR(p)) }
instance (KnownLabel l, E a) => E (CStruct l a) { def e(p) = "{" + labelName(proxyCStructLabel(p)) + "=" + e(proxyCStruct(p)) + "}" }
extern data Pt : E { x: Float, y: Float }
let p: Proxy Pt = Proxy;
e(p)')"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t30b_generic_proxy.mjs" "$TMP_DIR/t30b_generic_proxy.sdr"
    assert_eq "generic_proxy_derive_js" "$T30B_EXP" "$(node "$TMP_DIR/t30b_generic_proxy.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t30b_generic_proxy_wgc.wasm" "$TMP_DIR/t30b_generic_proxy.sdr"
    assert_eq "generic_proxy_derive_wasmgc" "$T30B_EXP" "$(node "$TMP_DIR/t30b_generic_proxy_wgc.mjs")"
fi

# Negative test: CStruct-only concept accepts `extern data` and rejects regular Sidra `data` records,
# and bodyless deriving on `std.generic.CStruct` itself is rejected.
cat > "$TMP_DIR/t30b_cstruct_reject_data.sdr" << 'EOF'
use std.generic.{Proxy, CStruct, Field, Prod, labelName, proxyCStruct, proxyCStructLabel, proxyField, proxyProdL, proxyProdR}
concept COnly a { def cEnc(p: Proxy a): String }
instance COnly Float { def cEnc(_) = "d" }
instance (COnly a) => COnly (Field l a) { def cEnc(p) = cEnc(proxyField(p)) }
instance (COnly a, COnly b) => COnly (Prod a b) { def cEnc(p) = cEnc(proxyProdL(p)) + cEnc(proxyProdR(p)) }
instance (KnownLabel l, COnly a) => COnly (CStruct l a) { def cEnc(p) = "{" + labelName(proxyCStructLabel(p)) + "=" + cEnc(proxyCStruct(p)) + "}" }
data RegularRec : COnly { x: Float, y: Float }
def main(): Void = ()
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t30b_cstruct_reject_data.sdr" >/dev/null 2>&1; then
    echo "FAIL [cstruct_reject_regular_data]: regular Sidra data record must not satisfy CStruct-only concept" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/t30b_cstruct_self_derive.sdr" << 'EOF'
use std.generic.{Proxy, CStruct}
concept CSelf a { def f(p: Proxy a): String }
instance (CSelf a) => CSelf (CStruct l a)
def main(): Void = ()
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t30b_cstruct_self_derive.sdr" >/dev/null 2>&1; then
    echo "FAIL [cstruct_self_derive]: bodyless deriving on std.generic.CStruct must be rejected" >&2
    exit 1
fi
PASS=$((PASS + 1))

# C ABI scalar extension verification for Char (unsigned char, 0xFF -> 255) & Bool across `pub extern` + C caller
# Matches Clang per-target ABI:
# - Darwin arm64 / SysV x86_64: zeroext i8 & zeroext i1
# - Linux AArch64 (AAPCS64):    bare i8 & bare i1 (no zeroext)
# - Windows x64 (MSVC):         bare i8 & zeroext i1
cat > "$TMP_DIR/t30b_cabi_char_bool.sdr" << 'EOF'
extern "c_host_dirty_u8" def cHostDirtyU8(x: Int): Char
pub extern "sdr_test_ret_char_ff" def retCharFF(x: Char): Char = {
    let n = charToInt(x);
    intToChar(n + 256)
}
pub extern "sdr_test_ret_bool" def retBoolNot(b: Bool): Bool = !b
pub extern "sdr_test_read_dirty_u8" def readDirtyU8(x: Int): Int = charToInt(cHostDirtyU8(x))
def main(): Void = ()
EOF
cat > "$TMP_DIR/t30b_cabi_char_bool_host.c" << 'EOF'
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
unsigned char c_host_dirty_u8(int64_t x) { return (unsigned char)x; }
extern unsigned char sdr_test_ret_char_ff(unsigned char x);
extern bool sdr_test_ret_bool(bool b);
extern int64_t sdr_test_read_dirty_u8(int64_t x);
int main(void) {
    unsigned char r = sdr_test_ret_char_ff(0xFFu);
    int promoted = (int)r;
    bool b1 = sdr_test_ret_bool(false);
    bool b2 = sdr_test_ret_bool(true);
    int64_t d = sdr_test_read_dirty_u8(511);
    printf("%d|%d|%d|%lld\n", promoted, b1 ? 1 : 0, b2 ? 1 : 0, (long long)d);
    return 0;
}
EOF
"$SIDRA_BIN" --no-main -e "$TMP_DIR/t30b_cabi_char_bool.sdr" -o "$TMP_DIR/t30b_cabi_char_bool.ll"
HOST_UNAME_S="$(uname -s)"
HOST_UNAME_M="$(uname -m)"
case "$HOST_UNAME_S:$HOST_UNAME_M" in
    Darwin:arm64|Darwin:aarch64|Darwin:x86_64|Linux:x86_64|Linux:amd64)
        grep -q "define zeroext i8 @sdr_test_ret_char_ff(i8 zeroext %" "$TMP_DIR/t30b_cabi_char_bool.ll" || fail "cabi_char_zeroext_ir" "missing zeroext i8 on sdr_test_ret_char_ff"
        grep -q "define zeroext i1 @sdr_test_ret_bool(i1 zeroext %" "$TMP_DIR/t30b_cabi_char_bool.ll" || fail "cabi_bool_zeroext_ir" "missing zeroext i1 on sdr_test_ret_bool"
        ;;
    Linux:aarch64|Linux:arm64)
        grep -q "define i8 @sdr_test_ret_char_ff(i8 %" "$TMP_DIR/t30b_cabi_char_bool.ll" || fail "cabi_char_bare_ir" "expected bare i8 (no zeroext) on Linux AArch64"
        grep -q "define i1 @sdr_test_ret_bool(i1 %" "$TMP_DIR/t30b_cabi_char_bool.ll" || fail "cabi_bool_bare_ir" "expected bare i1 (no zeroext) on Linux AArch64"
        ;;
    MINGW*|MSYS*|CYGWIN*)
        grep -q "define i8 @sdr_test_ret_char_ff(i8 %" "$TMP_DIR/t30b_cabi_char_bool.ll" || fail "cabi_char_win_ir" "expected bare i8 (no zeroext) on Windows x64"
        grep -q "define zeroext i1 @sdr_test_ret_bool(i1 zeroext %" "$TMP_DIR/t30b_cabi_char_bool.ll" || fail "cabi_bool_win_ir" "missing zeroext i1 on Windows x64"
        ;;
esac
"$SIDRA_BIN" --no-main -c -O2 "$TMP_DIR/t30b_cabi_char_bool.sdr" -o "$TMP_DIR/t30b_cabi_char_bool.o"
"$CC" $HOST_CC_TARGET -O2 $HOST_CC_PTHREAD "$TMP_DIR/t30b_cabi_char_bool_host.c" "$TMP_DIR/t30b_cabi_char_bool.o" "$SIDRA_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/t30b_cabi_char_bool$EXE_EXT"
assert_eq "cabi_char_bool_zeroext" "255|1|0|255" "$("$TMP_DIR/t30b_cabi_char_bool$EXE_EXT")"

# Negative test: Proxy-based Generic deriving must NOT leak private fields of an opaque ADT outside its defining module
mkdir -p "$TMP_DIR/t30b_opaque_pkg/src"
cat > "$TMP_DIR/t30b_opaque_pkg/sidra.toml" << 'EOF'
name = "t30b_opaque_pkg"
version = "0.1.0"
EOF
cat > "$TMP_DIR/t30b_opaque_pkg/src/secret.sdr" << 'EOF'
pub opaque data Secret { token: Int }
pub def makeSecret(n: Int): Secret = Secret { token: n }
EOF
cat > "$TMP_DIR/t30b_opaque_pkg/src/main.sdr" << 'EOF'
use std.generic.{Proxy, Datatype, Field, labelName, proxyDatatype, proxyDatatypeLabel, proxyField, proxyFieldLabel}
use secret.{Secret}

concept Leak a { def leak(p: Proxy a): String }
instance Leak Int { def leak(_) = "Int" }
instance (KnownLabel l, Leak a) => Leak (Field l a) { def leak(p) = labelName(proxyFieldLabel(p)) + ":" + leak(proxyField(p)) }
instance (KnownLabel l, Leak a) => Leak (Datatype l a) { def leak(p) = labelName(proxyDatatypeLabel(p)) + ":" + leak(proxyDatatype(p)) }
instance Leak Secret

def main(): Void = {
    let p: Proxy Secret = Proxy;
    printLn(leak(p))
}
EOF
if "$SIDRA_BIN" --src-root "$TMP_DIR/t30b_opaque_pkg/src" check "$TMP_DIR/t30b_opaque_pkg/src/main.sdr" >/dev/null 2>"$TMP_DIR/t30b_opaque_err.txt"; then
    echo "FAIL [generic_proxy_opaque_reject]: expected opaque Proxy deriving outside defining module to fail" >&2
    exit 1
fi
if ! grep -q "opaque type 'secret.Secret'" "$TMP_DIR/t30b_opaque_err.txt"; then
    echo "FAIL [generic_proxy_opaque_reject]: unexpected error: $(cat "$TMP_DIR/t30b_opaque_err.txt")" >&2
    exit 1
fi
# Positive counterpart: deriving a Proxy concept on an opaque ADT INSIDE its defining module succeeds
cat > "$TMP_DIR/t30b_opaque_pkg/src/secret_ok.sdr" << 'EOF'
use std.generic.{Proxy, Datatype, Field, labelName, proxyDatatype, proxyDatatypeLabel, proxyField, proxyFieldLabel}
pub opaque data SecretOk { token: Int }
pub concept Desc a { def desc(p: Proxy a): String }
instance Desc Int { def desc(_) = "Int" }
instance (KnownLabel l, Desc a) => Desc (Field l a) { def desc(p) = labelName(proxyFieldLabel(p)) + ":" + desc(proxyField(p)) }
instance (KnownLabel l, Desc a) => Desc (Datatype l a) { def desc(p) = labelName(proxyDatatypeLabel(p)) + "(" + desc(proxyDatatype(p)) + ")" }
pub instance Desc SecretOk
def main(): Void = {
    let p: Proxy SecretOk = Proxy;
    printLn(desc(p))
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t30b_opaque_ok$EXE_EXT" "$TMP_DIR/t30b_opaque_pkg/src/secret_ok.sdr"
assert_eq "generic_proxy_opaque_same_mod" "SecretOk(token:Int)" "$("$TMP_DIR/t30b_opaque_ok$EXE_EXT")"

# Negative test: user shadowing `labelName` must not be hijacked by `__labelName`
cat > "$TMP_DIR/t30b_label_shadow.sdr" << 'EOF'
use std.generic.{Proxy}
def labelName(p: Proxy a): String = "custom"
def main(): Void = {
    let p: Proxy Int = Proxy;
    printLn(labelName(p))
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t30b_label_shadow$EXE_EXT" "$TMP_DIR/t30b_label_shadow.sdr"
assert_eq "generic_label_shadow" "custom" "$("$TMP_DIR/t30b_label_shadow$EXE_EXT")"

# Negative tests (Astra Round 1 P1/P2): cyclic transparent newtype deriving & nested selfTv in unsupported positions
for cyc_case in \
    "direct:data Loop(Loop) : Name" \
    "mutual:data A(B) : Name
data B(A) : Name" \
    "wrap_cycle:data Wrap a (a)
instance (Name a) => Name (Wrap a)
data C(Wrap C) : Name"
do
    cyc_tag="${cyc_case%%:*}"
    cyc_body="${cyc_case#*:}"
    cat > "$TMP_DIR/t30b_cyc_${cyc_tag}.sdr" << EOF
use std.generic.Proxy
concept Name a { def name(p: Proxy a): String }
${cyc_body}
def main(): Void = ()
EOF
    if "$SIDRA_BIN" check "$TMP_DIR/t30b_cyc_${cyc_tag}.sdr" >/dev/null 2>"$TMP_DIR/t30b_cyc_${cyc_tag}.err"; then
        echo "FAIL [generic_proxy_cycle_${cyc_tag}]: expected cyclic transparent newtype deriving to be rejected" >&2
        exit 1
    fi
    if ! grep -q "cyclic transparent newtype" "$TMP_DIR/t30b_cyc_${cyc_tag}.err"; then
        echo "FAIL [generic_proxy_cycle_${cyc_tag}]: unexpected error: $(cat "$TMP_DIR/t30b_cyc_${cyc_tag}.err")" >&2
        exit 1
    fi
done

# Negative test (Astra Round 2 P1): bodyless Generic deriving on std.generic rep combinators (Unit/Datatype/Field/Ctor/Prod/Sum) must be rejected
for rep_case in \
    "unit:instance Name Unit" \
    "datatype:instance (Name a) => Name (Datatype l a)" \
    "field:instance (Name a) => Name (Field l a)" \
    "prod:instance (Name a, Name b) => Name (Prod a b)"
do
    rep_tag="${rep_case%%:*}"
    rep_body="${rep_case#*:}"
    cat > "$TMP_DIR/t30b_rep_${rep_tag}.sdr" << EOF
use std.generic.{Proxy, Unit, Prod, Field, Datatype}
concept Name a { def name(p: Proxy a): String }
${rep_body}
def main(): Void = ()
EOF
    if "$SIDRA_BIN" check "$TMP_DIR/t30b_rep_${rep_tag}.sdr" >/dev/null 2>"$TMP_DIR/t30b_rep_${rep_tag}.err"; then
        echo "FAIL [generic_rep_derive_${rep_tag}]: expected deriving on std.generic rep type to be rejected" >&2
        exit 1
    fi
    if ! grep -q "Generic representation type" "$TMP_DIR/t30b_rep_${rep_tag}.err"; then
        echo "FAIL [generic_rep_derive_${rep_tag}]: unexpected error: $(cat "$TMP_DIR/t30b_rep_${rep_tag}.err")" >&2
        exit 1
    fi
done
if ! grep "^  hint:" "$TMP_DIR/t30b_rep_field.err" | grep -q "Name (std\.generic\.Field l a)"; then
    echo "FAIL [generic_rep_derive_field_hint]: expected parameterized hint 'Name (std.generic.Field l a)', got: $(cat "$TMP_DIR/t30b_rep_field.err")" >&2
    exit 1
fi

# Positive test (Astra Round 3): 130-layer acyclic chain of distinct newtypes must succeed (never mislabeled as cycle)
{
    printf 'use std.generic.Proxy\nconcept Name a { def name(p: Proxy a): String }\ninstance Name Int { def name(_) = "Int" }\ndata W1(Int) : Name\n'
    i=2
    while [ "$i" -le 130 ]; do
        prev=$((i - 1))
        printf 'data W%d(W%d) : Name\n' "$i" "$prev"
        i=$((i + 1))
    done
    printf 'def main(): Void = { let p: Proxy W130 = Proxy; printLn(name(p)) }\n'
} > "$TMP_DIR/t30b_chain130.sdr"
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t30b_chain130$EXE_EXT" "$TMP_DIR/t30b_chain130.sdr"
assert_eq "generic_proxy_chain130" "Int" "$("$TMP_DIR/t30b_chain130$EXE_EXT")"

# Negative test (Astra Round 3): exponential non-regular newtype expansion (`Dup a (Dup (Pair a a))`) must stop fast with expansion-limit error (not OOM or "cyclic")
cat > "$TMP_DIR/t30b_exp_dup.sdr" << 'EOF'
use std.generic.Proxy
concept Name a { def name(p: Proxy a): String }
data Pair a b { l: a, r: b }
data Dup a (Dup (Pair a a)) : Name
def main(): Void = ()
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t30b_exp_dup.sdr" >/dev/null 2>"$TMP_DIR/t30b_exp_dup.err"; then
    echo "FAIL [generic_proxy_exp_dup]: expected exponential non-regular newtype expansion to be rejected" >&2
    exit 1
fi
if ! grep -q "expansion limit exceeded" "$TMP_DIR/t30b_exp_dup.err"; then
    echo "FAIL [generic_proxy_exp_dup]: expected expansion limit diagnostic, got: $(cat "$TMP_DIR/t30b_exp_dup.err")" >&2
    exit 1
fi

# Positive tests (Astra Round 4): large phantom type arg (>256 AST nodes) on record and manual-terminal newtype must NOT trigger expansion limit;
# and specialized rep hint (`instance Weight (Field l Int)`) must preserve concrete arg `Int`
cat > "$TMP_DIR/t30b_large_phantom.sdr" << 'EOF'
use std.generic.{Field, Proxy}
type B0 = Int
type B1 = (B0, B0)
type B2 = (B1, B1)
type B3 = (B2, B2)
type B4 = (B3, B3)
type B5 = (B4, B4)
type B6 = (B5, B5)
type B7 = (B6, B6)
concept Weight a { def weight(x: a): String }
instance Weight Int { def weight(_) = "seven" }
instance (Weight a) => Weight (Field l a) { def weight(x) = match x { Field(v) -> weight(v) } }
data Ticket a { code: Int }
instance Weight (Ticket B7)
data Leaf a (Int)
instance Weight (Leaf B7) { def weight(_) = "leaf" }
data Hold a (Leaf a)
instance Weight (Hold B7)
data Wrap a (a)
instance (Weight a) => Weight (Wrap a)
data Pass a (a)
instance (Weight a) => Weight (Pass a)
data WrapPass a (Pass a)
instance (Weight a) => Weight (WrapPass a)
data Total (Wrap (Wrap (Leaf B7))) : Weight
data TotalInterleaved (WrapPass (WrapPass (Leaf B7))) : Weight
def main(): Void = {
    let t: Ticket B7 = Ticket { code: 7 };
    let h: Hold B7 = Hold(Leaf(7));
    let tot = Total(Wrap(Wrap(Leaf(7))));
    let totI = TotalInterleaved(WrapPass(Pass(WrapPass(Pass(Leaf(7))))));
    printLn(weight(t) + "|" + weight(h) + "|" + weight(tot) + "|" + weight(totI))
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t30b_large_phantom$EXE_EXT" "$TMP_DIR/t30b_large_phantom.sdr"
assert_eq "generic_large_phantom_ok" "seven|leaf|leaf|leaf" "$("$TMP_DIR/t30b_large_phantom$EXE_EXT")"

# Positive test (Astra Round 7): 40-layer finite chain sharing a large 6-level phantom prefix (`Lk(Box Block6 L{k-1})`)
{
    printf 'type P a = (a, a)\ntype Block6 = P (P (P (P (P (P Int)))))\ndata Pass a (a)\ninstance (Eq a) => Eq (Pass a)\ndata Box p a (Pass a)\ninstance (Eq a) => Eq (Box p a)\ndata L0(Int) : Eq\n'
    i=1
    while [ "$i" -le 40 ]; do
        prev=$((i - 1))
        printf 'data L%d(Box Block6 L%d) : Eq\n' "$i" "$prev"
        i=$((i + 1))
    done
    printf 'def main(): Void = {\n    let x = L0(7);\n'
    i=1
    while [ "$i" -le 40 ]; do
        printf '    let x = L%d(Box(Pass(x)));\n' "$i"
        i=$((i + 1))
    done
    printf '    if (x == x) printLn("equal") else printLn("wrong")\n}\n'
} > "$TMP_DIR/t30b_shared_prefix40.sdr"
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t30b_shared_prefix40$EXE_EXT" "$TMP_DIR/t30b_shared_prefix40.sdr"
assert_eq "generic_shared_prefix40_ok" "equal" "$("$TMP_DIR/t30b_shared_prefix40$EXE_EXT")"

# Negative test (Astra Round 7): 64-parameter cyclic rotation must report exact `cyclic transparent newtype` (not budget/expansion limit)
{
    printf 'use std.generic.Proxy\nconcept Name a { def name(p: Proxy a): String }\n'
    params=""
    rotated=""
    i=0
    while [ "$i" -lt 64 ]; do
        params="${params} a${i}"
        if [ "$i" -gt 0 ]; then rotated="${rotated} a${i}"; fi
        i=$((i + 1))
    done
    rotated="${rotated} a0"
    printf 'data Ring64%s (Ring64%s)\n' "$params" "$rotated"
    printf 'instance Name (Ring64%s)\n' "$params"
    printf 'def main(): Void = ()\n'
} > "$TMP_DIR/t30b_ring64.sdr"
if "$SIDRA_BIN" check "$TMP_DIR/t30b_ring64.sdr" >/dev/null 2>"$TMP_DIR/t30b_ring64.err"; then
    echo "FAIL [generic_ring64_cyclic]: expected 64-param cyclic newtype to be rejected" >&2
    exit 1
fi
if ! grep -q "cyclic transparent newtype" "$TMP_DIR/t30b_ring64.err"; then
    echo "FAIL [generic_ring64_cyclic]: expected 'cyclic transparent newtype', got: $(cat "$TMP_DIR/t30b_ring64.err")" >&2
    exit 1
fi

# Positive test (Astra Round 8): declaration order independence with 240 unrelated Spare newtypes before a 200-step chain
{
    printf 'use std.generic.Proxy\nconcept Name a { def name(p: Proxy a): String }\ninstance Name Int { def name(_) = "Int" }\n'
    i=1
    while [ "$i" -le 240 ]; do
        printf 'data Spare%d(Int) : Name\n' "$i"
        i=$((i + 1))
    done
    printf 'data W1(Int) : Name\n'
    i=2
    while [ "$i" -le 200 ]; do
        prev=$((i - 1))
        printf 'data W%d(W%d) : Name\n' "$i" "$prev"
        i=$((i + 1))
    done
    printf 'def main(): Void = { let p: Proxy W200 = Proxy; printLn(name(p)) }\n'
} > "$TMP_DIR/t30b_order_spare240.sdr"
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t30b_order_spare240$EXE_EXT" "$TMP_DIR/t30b_order_spare240.sdr"
assert_eq "generic_order_spare240_ok" "Int" "$("$TMP_DIR/t30b_order_spare240$EXE_EXT")"

# Positive test (Astra Round 9): permutation invariance across same-head specialized instances (`Used` before vs after `Spare`)
for perm in "used_first" "used_last"; do
    {
        printf 'use std.generic.Proxy\nconcept Name a { def name(p: Proxy a): String }\ninstance Name Int { def name(_) = "Int" }\n'
        printf 'type Pair a = (a, a)\ntype Block = Pair (Pair (Pair (Pair (Pair (Pair (Pair (Pair (Pair (Pair Int)))))))))\n'
        printf 'data Box p tag a (a)\ndata Used { Used }\ndata Spare { Spare }\n'
        if [ "$perm" = "used_first" ]; then
            printf 'instance (Name a) => Name (Box Block Used a)\ninstance (Name a) => Name (Box Block Spare a)\n'
        else
            printf 'instance (Name a) => Name (Box Block Spare a)\ninstance (Name a) => Name (Box Block Used a)\n'
        fi
        printf 'data W1(Box Block Used Int) : Name\n'
        i=2
        while [ "$i" -le 16 ]; do
            prev=$((i - 1))
            printf 'data W%d(Box Block Used W%d) : Name\n' "$i" "$prev"
            i=$((i + 1))
        done
        printf 'def main(): Void = { let p: Proxy W16 = Proxy; printLn(name(p)) }\n'
    } > "$TMP_DIR/t30b_samehead_${perm}.sdr"
    "$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t30b_samehead_${perm}$EXE_EXT" "$TMP_DIR/t30b_samehead_${perm}.sdr"
    assert_eq "generic_samehead_${perm}_ok" "Int" "$("$TMP_DIR/t30b_samehead_${perm}$EXE_EXT")"
done

cat > "$TMP_DIR/t30b_rep_spec_hint.sdr" << 'EOF'
use std.generic.Field
concept Weight a { def weight(x: a): String }
instance Weight (Field l Int)
def main(): Void = ()
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t30b_rep_spec_hint.sdr" >/dev/null 2>"$TMP_DIR/t30b_rep_spec_hint.err"; then
    echo "FAIL [generic_rep_spec_hint]: expected bodyless Field l Int deriving to be rejected" >&2
    exit 1
fi
if ! grep "^  hint:" "$TMP_DIR/t30b_rep_spec_hint.err" | grep -q "Weight (std\.generic\.Field l Int)"; then
    echo "FAIL [generic_rep_spec_hint]: expected exact target hint 'Weight (std.generic.Field l Int)', got: $(cat "$TMP_DIR/t30b_rep_spec_hint.err")" >&2
    exit 1
fi

# Positive counterparts: explicit instance breaks mutual transparent newtype cycle, shrinking Wrap(Wrap Int),
# finite multi-hop chains reusing polymorphic Wrap (`Outer -> Wrap Inner -> Inner -> Wrap Int -> Int`) for both Eq & Proxy
cat > "$TMP_DIR/t30b_cyc_ok.sdr" << 'EOF'
use std.generic.Proxy
concept Name a { def name(p: Proxy a): String }
instance Name Int { def name(_) = "Int" }
data Wrap a (a)
instance (Name a) => Name (Wrap a)
instance (Eq a) => Eq (Wrap a)
data Deep(Wrap (Wrap Int)) : Name
data Inner(Wrap Int) : Eq, Name
data Outer(Wrap Inner) : Eq, Name
data Term(Int)
instance Name Term { def name(_) = "Leaf" }
data Mid(Wrap Term) : Name
data Top(Wrap Mid) : Name
data A(B) : Name
data B(A)
instance Name B { def name(_) = "Berry" }
def main(): Void = {
    let pA: Proxy A = Proxy;
    let pD: Proxy Deep = Proxy;
    let pO: Proxy Outer = Proxy;
    let pT: Proxy Top = Proxy;
    let o1 = Outer(Wrap(Inner(Wrap(42))));
    let o2 = Outer(Wrap(Inner(Wrap(42))));
    let o3 = Outer(Wrap(Inner(Wrap(99))));
    let eqStr = if (o1 == o2 && !(o1 == o3)) "eq" else "neq";
    printLn(name(pA) + "|" + name(pD) + "|" + name(pO) + "|" + name(pT) + "|" + eqStr)
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t30b_cyc_ok$EXE_EXT" "$TMP_DIR/t30b_cyc_ok.sdr"
assert_eq "generic_proxy_cycle_ok" "Berry|Int|Int|Leaf|eq" "$("$TMP_DIR/t30b_cyc_ok$EXE_EXT")"

# Negative test: nested selfTv in unsupported param/return positions reports clear method/parameter error
cat > "$TMP_DIR/t30b_nested_self.sdr" << 'EOF'
use std.generic.Proxy
concept Bad a { def describe(p: Proxy a, xs: List a): String }
data Item : Bad { x: Int }
def main(): Void = ()
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t30b_nested_self.sdr" >/dev/null 2>"$TMP_DIR/t30b_nested_self.err"; then
    echo "FAIL [generic_nested_self_param]: expected nested selfTv parameter deriving to fail" >&2
    exit 1
fi
if ! grep -q "Cannot derive method 'describe' of concept 'Bad': parameter #2 has unsupported nested occurrence" "$TMP_DIR/t30b_nested_self.err"; then
    echo "FAIL [generic_nested_self_param]: unexpected error: $(cat "$TMP_DIR/t30b_nested_self.err")" >&2
    exit 1
fi

# 31. Agent Tooling: `sidra guide`, `sidra doc`, `sidra check` (--json), & `file:line:col` Caret Diagnostics
GUIDE_OUT="$("$SIDRA_BIN" guide)"
if ! printf '%s' "$GUIDE_OUT" | grep -q "Top LLM Pitfalls"; then
    echo "FAIL [sidra_guide]: expected embedded Agent Guide output" >&2
    exit 1
fi
DOC_LIST="$("$SIDRA_BIN" doc)"
if ! printf '%s' "$DOC_LIST" | grep -q "std.option" || ! printf '%s' "$DOC_LIST" | grep -q "sys.fs"; then
    echo "FAIL [sidra_doc_list]: expected std.option and sys.fs in module list" >&2
    exit 1
fi
DOC_OPT="$("$SIDRA_BIN" doc std.option)"
if ! printf '%s' "$DOC_OPT" | grep -q "pub verified def unwrapOr"; then
    echo "FAIL [sidra_doc_builtin]: expected pub verified def unwrapOr in std.option" >&2
    exit 1
fi
cat > "$TMP_DIR/t31_doc_sample.sdr" << 'EOF'
/// Adds two integers together.
pub def addNums(a: Int, b: Int): Int = a + b

def secretHelper(x: Int): Int = x
EOF
DOC_FILE_PUB="$("$SIDRA_BIN" doc "$TMP_DIR/t31_doc_sample.sdr")"
if ! printf '%s' "$DOC_FILE_PUB" | grep -q "/// Adds two integers together." || ! printf '%s' "$DOC_FILE_PUB" | grep -q "pub def addNums" || printf '%s' "$DOC_FILE_PUB" | grep -q "secretHelper"; then
    echo "FAIL [sidra_doc_file]: expected doc comment + pub def only" >&2
    exit 1
fi
DOC_FILE_ALL="$("$SIDRA_BIN" doc "$TMP_DIR/t31_doc_sample.sdr" --all)"
if ! printf '%s' "$DOC_FILE_ALL" | grep -q "def secretHelper"; then
    echo "FAIL [sidra_doc_all]: expected private def with --all" >&2
    exit 1
fi

cat > "$TMP_DIR/t31_ok.sdr" << 'EOF'
def main(): Void = printLn("ok")
EOF
CHK_OK="$("$SIDRA_BIN" check --json "$TMP_DIR/t31_ok.sdr")"
if ! printf '%s' "$CHK_OK" | grep -q '"ok":true'; then
    echo "FAIL [sidra_check_ok]: expected ok:true json, got: $CHK_OK" >&2
    exit 1
fi

cat > "$TMP_DIR/t31_bad_type.sdr" << 'EOF'
def main(): Void = {
    let x: Int = "wrong";
    ()
}
EOF
set +e
CHK_BAD="$("$SIDRA_BIN" check "$TMP_DIR/t31_bad_type.sdr" 2>&1)"
CHK_BAD_RC=$?
CHK_BAD_JSON="$("$SIDRA_BIN" check --json "$TMP_DIR/t31_bad_type.sdr")"
CHK_BAD_JSON_RC=$?
set -e
if [ "$CHK_BAD_RC" -eq 0 ] || [ "$CHK_BAD_JSON_RC" -eq 0 ]; then
    echo "FAIL [sidra_check_bad_rc]: expected non-zero exit code on type error" >&2
    exit 1
fi
if ! printf '%s' "$CHK_BAD" | grep -q 't31_bad_type.sdr:2:18: error\[type\]: `"wrong"` has type `String`, expected `Int`' || ! printf '%s' "$CHK_BAD" | grep -q 'line 2: let x: Int = "wrong";'; then
    echo "FAIL [sidra_diag_1d]: expected inline term + expected/found + line output, got: $CHK_BAD" >&2
    exit 1
fi
if ! printf '%s' "$CHK_BAD_JSON" | grep -q '"ok":false' || ! printf '%s' "$CHK_BAD_JSON" | grep -q 't31_bad_type.sdr:2:18'; then
    echo "FAIL [sidra_check_bad_json]: expected ok:false json with line:col, got: $CHK_BAD_JSON" >&2
    exit 1
fi

# Verify per-argument term pinpointing on function calls
cat > "$TMP_DIR/t31_bad_call.sdr" << 'EOF'
def add2(a: Int, b: Int): Int = a + b
def main(): Void = {
    let _ = add2(1, "oops");
    ()
}
EOF
set +e
CHK_CALL="$("$SIDRA_BIN" check "$TMP_DIR/t31_bad_call.sdr" 2>&1)"
CHK_CALL_RC=$?
set -e
if [ "$CHK_CALL_RC" -eq 0 ] || ! printf '%s' "$CHK_CALL" | grep -q 't31_bad_call.sdr:3:21: error\[type\]: `"oops"` has type `String`, expected `Int`'; then
    echo "FAIL [sidra_diag_call_arg]: expected exact argument term pinpointing, got: $CHK_CALL" >&2
    exit 1
fi

# Verify actionable hint on common pitfall (missing parens in `if` condition)
cat > "$TMP_DIR/t31_bad_if.sdr" << 'EOF'
def main(): Void = {
    if true printLn("hi")
}
EOF
set +e
CHK_IF="$("$SIDRA_BIN" check "$TMP_DIR/t31_bad_if.sdr" 2>&1)"
CHK_IF_RC=$?
set -e
if [ "$CHK_IF_RC" -eq 0 ] || ! printf '%s' "$CHK_IF" | grep -q 'hint: conditions require parentheses'; then
    echo "FAIL [sidra_diag_hint]: expected actionable parens hint, got: $CHK_IF" >&2
    exit 1
fi
echo "PASS [agent_tooling_and_diagnostics]: sidra guide, doc, check (--json), and 1D file:line:col + near + hint diagnostics verified"
PASS=$((PASS + 1))

# 32. Script Mode: shebang, top-level statements, cached `sidra run`, `sidra eval`
SCRIPT_HOME="$TMP_DIR/script_home"
mkdir -p "$SCRIPT_HOME"

# 32a: Top-level script without `def main()` + helper def + `use` + direct arg passthrough + warm cache
cat > "$TMP_DIR/t32_helper.sdr" << 'EOF'
pub def tag(): String = "v1"
EOF

cat > "$TMP_DIR/t32_script.sdr" << 'EOF'
#!/usr/bin/env -S sidra run
use std.str.intToStr
use sys.env.{argCount, argAt}
use t32_helper.tag

def twice(n: Int): Int = n * 2

let n = 21
let arg1 = if (argCount() > 1) argAt(1) else "none"
printLn(tag() + ":" + intToStr(twice(n)) + ":" + arg1)
n + 1
EOF

OUT_S1="$(HOME="$SCRIPT_HOME" "$SIDRA_BIN" run --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t32_script.sdr" --flag42)"
if [ "$OUT_S1" != "v1:42:--flag42" ]; then
    echo "FAIL [script_mode_cold]: expected 'v1:42:--flag42', got '$OUT_S1'" >&2
    exit 1
fi
# Warm cache hit (with different arg)
OUT_S2="$(HOME="$SCRIPT_HOME" "$SIDRA_BIN" run --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t32_script.sdr" --warm)"
if [ "$OUT_S2" != "v1:42:--warm" ]; then
    echo "FAIL [script_mode_warm]: expected 'v1:42:--warm', got '$OUT_S2'" >&2
    exit 1
fi
# Direct executable shebang invocation (`./t32_script.sdr`) — Unix only
if [ "$IS_WIN" = "0" ]; then
    chmod +x "$TMP_DIR/t32_script.sdr"
    SCRIPT_BIN_DIR="$TMP_DIR/script_bin"
    mkdir -p "$SCRIPT_BIN_DIR"
    ln -sf "$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")" "$SCRIPT_BIN_DIR/sidra"
    OUT_SHEBANG="$(HOME="$SCRIPT_HOME" PATH="$SCRIPT_BIN_DIR:$PATH" SIDRA_RUNTIME="$SIDRA_RUNTIME" "$TMP_DIR/t32_script.sdr" --shebang)"
    if [ "$OUT_SHEBANG" != "v1:42:--shebang" ]; then
        echo "FAIL [script_mode_shebang]: expected 'v1:42:--shebang', got '$OUT_SHEBANG'" >&2
        exit 1
    fi
fi
# Modify imported local dependency -> cache must automatically invalidate!
cat > "$TMP_DIR/t32_helper.sdr" << 'EOF'
pub def tag(): String = "v2"
EOF
OUT_S3="$(HOME="$SCRIPT_HOME" "$SIDRA_BIN" run --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t32_script.sdr" --after-edit)"
if [ "$OUT_S3" != "v2:42:--after-edit" ]; then
    echo "FAIL [script_mode_dep_invalidation]: expected 'v2:42:--after-edit', got '$OUT_S3'" >&2
    exit 1
fi

# 32b: `sidra eval` inline snippet with args
OUT_EVAL="$(HOME="$SCRIPT_HOME" "$SIDRA_BIN" eval --runtime "$SIDRA_RUNTIME" 'use sys.env.argAt; let x = "ok"; printLn(x + ":" + argAt(1))' hello)"
if [ "$OUT_EVAL" != "ok:hello" ]; then
    echo "FAIL [sidra_eval]: expected 'ok:hello', got '$OUT_EVAL'" >&2
    exit 1
fi

# 32c: Mixing top-level script statements and explicit `def main()` must error cleanly
cat > "$TMP_DIR/t32_mix_err.sdr" << 'EOF'
printLn("top")
def main(): Void = printLn("main")
EOF
set +e
MIX_ERR="$("$SIDRA_BIN" check "$TMP_DIR/t32_mix_err.sdr" 2>&1)"
MIX_RC=$?
set -e
if [ "$MIX_RC" -eq 0 ] || ! printf '%s' "$MIX_ERR" | grep -q 'cannot mix top-level script statements'; then
    echo "FAIL [script_mode_mix_err]: expected error when mixing top-level stmts and def main, got: $MIX_ERR" >&2
    exit 1
fi

# 32d: Top-level `?` error propagation (Result/Option) and explicit `def main(): Int` exit code
cat > "$TMP_DIR/t32_try_ok.sdr" << 'EOF'
use std.str.{parseInt, intToStr}
let a = parseInt("20")?
let b = parseInt("22")?
printLn(intToStr(a + b))
EOF
OUT_TRY_OK="$(HOME="$SCRIPT_HOME" "$SIDRA_BIN" run --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t32_try_ok.sdr")"
if [ "$OUT_TRY_OK" != "42" ]; then
    echo "FAIL [script_try_ok]: expected '42', got '$OUT_TRY_OK'" >&2
    exit 1
fi

cat > "$TMP_DIR/t32_try_err.sdr" << 'EOF'
use std.str.parseInt
let a = parseInt("not_a_number")?
printLn("unreachable")
EOF
set +e
OUT_TRY_ERR="$(HOME="$SCRIPT_HOME" "$SIDRA_BIN" run --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t32_try_err.sdr" 2>&1)"
RC_TRY_ERR=$?
set -e
if [ "$RC_TRY_ERR" -eq 0 ] || ! printf '%s' "$OUT_TRY_ERR" | grep -q 'error:'; then
    echo "FAIL [script_try_err]: expected non-zero exit + 'error:' on stderr, got rc=$RC_TRY_ERR out='$OUT_TRY_ERR'" >&2
    exit 1
fi

# Trailing explicit Err in a `?` script must NOT be discarded
cat > "$TMP_DIR/t32_try_tail_err.sdr" << 'EOF'
let x = Ok(1)?
if (x == 1) Err("tail-boom") else Ok(())
EOF
set +e
OUT_TAIL_ERR="$(HOME="$SCRIPT_HOME" "$SIDRA_BIN" run --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t32_try_tail_err.sdr" 2>&1)"
RC_TAIL_ERR=$?
set -e
if [ "$RC_TAIL_ERR" -eq 0 ] || ! printf '%s' "$OUT_TAIL_ERR" | grep -q 'error: tail-boom'; then
    echo "FAIL [script_try_tail_err]: expected rc!=0 + 'error: tail-boom', got rc=$RC_TAIL_ERR out='$OUT_TAIL_ERR'" >&2
    exit 1
fi

# Explicit `def main(): Int` sets process exit code
set +e
HOME="$SCRIPT_HOME" "$SIDRA_BIN" eval --runtime "$SIDRA_RUNTIME" 'def main(): Int = 7'
RC_MAIN_INT=$?
set -e
if [ "$RC_MAIN_INT" -ne 7 ]; then
    echo "FAIL [main_int_exit]: expected exit code 7, got $RC_MAIN_INT" >&2
    exit 1
fi

# 32e: `sidra run -` and `sidra eval -` reading from stdin with args + `--dev`/`--no-cache`
OUT_RUN_STDIN="$(printf 'use sys.env.argAt\nprintLn("run:" + argAt(1))\n' | HOME="$SCRIPT_HOME" "$SIDRA_BIN" run --runtime "$SIDRA_RUNTIME" - stdinarg)"
if [ "$OUT_RUN_STDIN" != "run:stdinarg" ]; then
    echo "FAIL [run_stdin]: expected 'run:stdinarg', got '$OUT_RUN_STDIN'" >&2
    exit 1
fi
OUT_EVAL_STDIN="$(printf 'use sys.env.argAt\nprintLn("eval:" + argAt(1))\n' | HOME="$SCRIPT_HOME" "$SIDRA_BIN" eval --dev --no-cache --runtime "$SIDRA_RUNTIME" - evalarg)"
if [ "$OUT_EVAL_STDIN" != "eval:evalarg" ]; then
    echo "FAIL [eval_stdin]: expected 'eval:evalarg', got '$OUT_EVAL_STDIN'" >&2
    exit 1
fi

# 32f: Standalone script and `sidra eval` inside a `sidra.toml` project auto-attach project & deps
T32_PROJ="$TMP_DIR/t32_proj"
mkdir -p "$T32_PROJ/src" "$T32_PROJ/scripts" "$TMP_DIR/t32_dep/src"
cat > "$TMP_DIR/t32_dep/sidra.toml" << 'EOF'
name = "t32dep"
version = "0.1.0"
EOF
cat > "$TMP_DIR/t32_dep/src/t32dep.sdr" << 'EOF'
pub def depVal(): String = "from-dep"
EOF
cat > "$T32_PROJ/sidra.toml" << EOF
name = "t32proj"
version = "0.1.0"

[deps]
t32dep = { path = "$TMP_DIR/t32_dep" }
EOF
cat > "$T32_PROJ/src/t32proj.sdr" << 'EOF'
use t32dep.depVal
pub def projVal(): String = "from-proj+" + depVal()
EOF
cat > "$T32_PROJ/scripts/check_proj.sdr" << 'EOF'
use t32proj.projVal
printLn(projVal())
EOF
OUT_PROJ_SCR="$(HOME="$SCRIPT_HOME" "$SIDRA_BIN" run --runtime "$SIDRA_RUNTIME" "$T32_PROJ/scripts/check_proj.sdr")"
if [ "$OUT_PROJ_SCR" != "from-proj+from-dep" ]; then
    echo "FAIL [script_proj_auto]: expected 'from-proj+from-dep', got '$OUT_PROJ_SCR'" >&2
    exit 1
fi
ABS_SIDRA_32="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT_32="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
OUT_PROJ_EVAL="$(cd "$T32_PROJ" && HOME="$SCRIPT_HOME" "$ABS_SIDRA_32" eval --runtime "$ABS_RT_32" 'use t32proj.projVal; printLn(projVal())')"
if [ "$OUT_PROJ_EVAL" != "from-proj+from-dep" ]; then
    echo "FAIL [eval_proj_auto]: expected 'from-proj+from-dep', got '$OUT_PROJ_EVAL'" >&2
    exit 1
fi
set +e
(cd "$T32_PROJ" && HOME="$SCRIPT_HOME" "$ABS_SIDRA_32" eval --no-project --runtime "$ABS_RT_32" 'use t32proj.projVal; printLn(projVal())' >/dev/null 2>&1)
RC_NO_PROJ=$?
set -e
if [ "$RC_NO_PROJ" -eq 0 ]; then
    echo "FAIL [eval_no_project]: expected --no-project to isolate eval from enclosing sidra.toml" >&2
    exit 1
fi

# 321. Script cache eviction (`SIDRA_SCRIPT_CACHE_MAX`) & buffered I/O
SCRIPT_HOME="$TMP_DIR/script_home"
mkdir -p "$SCRIPT_HOME"
EVICT_HOME="$TMP_DIR/evict_home"
mkdir -p "$EVICT_HOME/.sidra/cache/p/fake_pkg"
printf 'keep' > "$EVICT_HOME/.sidra/cache/p/fake_pkg/marker.txt"
for k in 1 2 3 4 5 6; do
    HOME="$EVICT_HOME" SIDRA_SCRIPT_CACHE_MAX=4 "$SIDRA_BIN" eval --dev --native --runtime "$SIDRA_RUNTIME" "printLn(\"k$k\")" >/dev/null
done
EVICT_CNT=$(find "$EVICT_HOME/.sidra/cache/scripts" -maxdepth 1 -type f -name 'e_*' ! -name '*.deps' | wc -l | tr -d ' ')
if [ "$EVICT_CNT" -gt 4 ]; then
    echo "FAIL [script_cache_evict]: expected <= 4 cached binaries under SIDRA_SCRIPT_CACHE_MAX=4, got $EVICT_CNT" >&2
    exit 1
fi
CACHE_ST="$(HOME="$EVICT_HOME" "$SIDRA_BIN" cache status)"
if ! printf '%s' "$CACHE_ST" | grep -q 'scripts:'; then
    echo "FAIL [cache_status]: expected scripts summary, got: $CACHE_ST" >&2
    exit 1
fi
HOME="$EVICT_HOME" "$SIDRA_BIN" cache clean >/dev/null
if [ -d "$EVICT_HOME/.sidra/cache/scripts" ] || [ ! -f "$EVICT_HOME/.sidra/cache/p/fake_pkg/marker.txt" ]; then
    echo "FAIL [cache_clean]: expected scripts/ removed and cache/p/ preserved" >&2
    exit 1
fi

# 32h: Buffered `sys.io.readLine()` interleaved with `readStdin` / `readStdinAll` + >4KB line
cat > "$TMP_DIR/t32_buf_io.sdr" << 'EOF'
use sys.io.{readLine, readStdin, readStdinAll}
use std.str.intToStr
let l1 = match readLine() { Some(s) -> s, None -> "NONE" }
let l2 = match readLine() { Some(s) -> s, None -> "NONE" }
let chunk = readStdin(4)?
let rest = readStdinAll()?
printLn(l1 + "|" + intToStr(strLen(l2)) + "|" + chunk + "|" + rest)
EOF
OUT_BUF_IO="$("$PYTHON" -c 'import sys; sys.stdout.buffer.write(b"first\r\n" + (b"x" * 5000) + b"\r\nABCDtail\r")' | HOME="$SCRIPT_HOME" "$SIDRA_BIN" run --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t32_buf_io.sdr")"
EXP_BUF_IO="$(printf 'first|5000|ABCD|tail\r')"
if [ "$OUT_BUF_IO" != "$EXP_BUF_IO" ]; then
    echo "FAIL [buffered_readline]: expected '$EXP_BUF_IO', got '$OUT_BUF_IO'" >&2
    exit 1
fi

# 322. Script Mode Astra Round 1 regressions & JS exit/error parity
SCRIPT_HOME="$TMP_DIR/script_home"
mkdir -p "$SCRIPT_HOME"
OUT_OPT_TRY="$(HOME="$SCRIPT_HOME" "$SIDRA_BIN" eval --runtime "$SIDRA_RUNTIME" 'let a = Some(1)?; printLn("opt-ok")')"
if [ "$OUT_OPT_TRY" != "opt-ok" ]; then
    echo "FAIL [astra_opt_try]: expected 'opt-ok', got '$OUT_OPT_TRY'" >&2
    exit 1
fi
OUT_OK_SHADOW="$(HOME="$SCRIPT_HOME" "$SIDRA_BIN" eval --runtime "$SIDRA_RUNTIME" 'use std.str.parseInt; let Ok = (v: Void) -> 3; let a = parseInt("1")?; printLn("shadow-ok")')"
if [ "$OUT_OK_SHADOW" != "shadow-ok" ]; then
    echo "FAIL [astra_ok_shadow]: expected 'shadow-ok', got '$OUT_OK_SHADOW'" >&2
    exit 1
fi
set +e
OUT_VAR_ERR="$(HOME="$SCRIPT_HOME" "$SIDRA_BIN" eval --runtime "$SIDRA_RUNTIME" 'use std.str.parseInt; let a = parseInt("1")?; let e: Result Int String = Err("var-boom"); e' 2>&1)"
RC_VAR_ERR=$?
set -e
if [ "$RC_VAR_ERR" -eq 0 ] || ! printf '%s' "$OUT_VAR_ERR" | grep -q 'error: var-boom'; then
    echo "FAIL [astra_trailing_err_var]: expected rc!=0 + 'error: var-boom', got rc=$RC_VAR_ERR out='$OUT_VAR_ERR'" >&2
    exit 1
fi
OUT_PHANTOM_TRY="$(HOME="$SCRIPT_HOME" "$SIDRA_BIN" eval --runtime "$SIDRA_RUNTIME" 'let a = Ok(1)?; printLn("phantom-ok")')"
if [ "$OUT_PHANTOM_TRY" != "phantom-ok" ]; then
    echo "FAIL [astra_phantom_err_try]: expected 'phantom-ok', got '$OUT_PHANTOM_TRY'" >&2
    exit 1
fi
# 326. Script cache max=1 eviction (`SIDRA_SCRIPT_CACHE_MAX=1 --dev --native`)
MAX1_HOME="$TMP_DIR/max1_home"
OUT_MAX1_A="$(HOME="$MAX1_HOME" SIDRA_SCRIPT_CACHE_MAX=1 "$SIDRA_BIN" eval --dev --native --runtime "$SIDRA_RUNTIME" 'printLn("m1a")')"
OUT_MAX1_B="$(HOME="$MAX1_HOME" SIDRA_SCRIPT_CACHE_MAX=1 "$SIDRA_BIN" eval --dev --native --runtime "$SIDRA_RUNTIME" 'printLn("m1b")')"
if [ "$OUT_MAX1_A" != "m1a" ] || [ "$OUT_MAX1_B" != "m1b" ]; then
    echo "FAIL [astra_cache_max1]: expected 'm1a'/'m1b', got '$OUT_MAX1_A'/'$OUT_MAX1_B'" >&2
    exit 1
fi
# 325. Script Mode concurrency readLine, NUL-before-CR, & JS exit/error parity
SCRIPT_HOME="$TMP_DIR/script_home_325"
mkdir -p "$SCRIPT_HOME"
OUT_SEND_RL="$(printf 'from-bg\n' | HOME="$SCRIPT_HOME" "$SIDRA_BIN" eval --runtime "$SIDRA_RUNTIME" 'use sys.io.readLine; use std.task.{spawn, await}; let t = spawn(() -> readLine()); match await(t) { Some(s) -> printLn(s), None -> printLn("NONE") }')"
if [ "$OUT_SEND_RL" != "from-bg" ]; then
    echo "FAIL [astra_send_readline]: expected 'from-bg', got '$OUT_SEND_RL'" >&2
    exit 1
fi
OUT_NUL_CR="$("$PYTHON" -c 'import sys; sys.stdout.buffer.write(b"a\r\x00b\n")' | HOME="$SCRIPT_HOME" "$SIDRA_BIN" eval --runtime "$SIDRA_RUNTIME" 'use sys.io.readLine; use std.str.intToStr; match readLine() { Some(s) -> printLn(intToStr(strLen(s)) + ":" + intToStr(strByteAt(s, 0)) + "," + intToStr(strByteAt(s, 1)) + "," + intToStr(strByteAt(s, 2)) + "," + intToStr(strByteAt(s, 3))), None -> printLn("NONE") }')"
if [ "$OUT_NUL_CR" != "4:97,13,0,98" ]; then
    echo "FAIL [astra_nul_before_cr]: expected '4:97,13,0,98', got '$OUT_NUL_CR'" >&2
    exit 1
fi
if command -v node >/dev/null 2>&1; then
    cat > "$TMP_DIR/t32_js_int.sdr" << 'EOF'
def main(): Int = 7
EOF
    "$SIDRA_BIN" --target js "$TMP_DIR/t32_js_int.sdr" -o "$TMP_DIR/t32_js_int.mjs" >/dev/null
    set +e
    node "$TMP_DIR/t32_js_int.mjs"
    RC_JS_INT=$?
    set -e
    if [ "$RC_JS_INT" -ne 7 ]; then
        echo "FAIL [astra_js_main_int]: expected Node exit code 7, got $RC_JS_INT" >&2
        exit 1
    fi
    cat > "$TMP_DIR/t32_js_err.sdr" << 'EOF'
def main(): Result Int String = Err("js-last")
EOF
    "$SIDRA_BIN" --target js "$TMP_DIR/t32_js_err.sdr" -o "$TMP_DIR/t32_js_err.mjs" >/dev/null
    set +e
    OUT_JS_ERR="$(node "$TMP_DIR/t32_js_err.mjs" 2>&1)"
    RC_JS_ERR=$?
    set -e
    if [ "$RC_JS_ERR" -ne 1 ] || ! printf '%s' "$OUT_JS_ERR" | grep -q 'error: js-last'; then
        echo "FAIL [astra_js_main_err]: expected rc=1 + 'error: js-last', got rc=$RC_JS_ERR out='$OUT_JS_ERR'" >&2
        exit 1
    fi
fi
# 324. Script cache C-header tracking & explicit iOS target ABI regressions
SCRIPT_HOME="$TMP_DIR/script_home"
mkdir -p "$SCRIPT_HOME"
ABS_SIDRA_322="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT_322="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
mkdir -p "$TMP_DIR/t322_optinc/src"
cat > "$TMP_DIR/t322_optinc/sidra.toml" << 'EOF'
[package]
name = "t322_optinc"
version = "0.1.0"

[[target.native.when]]
compiler = "clang"
c_sources = ["unit.c"]
EOF
cat > "$TMP_DIR/t322_optinc/src/main.sdr" << 'EOF'
def main(): Void = ()
EOF
cat > "$TMP_DIR/t322_optinc/unit.c" << 'EOF'
#if !defined(__OPTIMIZE__) && __has_include("optional.h")
#include "optional.h"
#else
#define ANSWER 11
#endif
long unit_value_322(void) { return ANSWER; }
EOF
cat > "$TMP_DIR/t322_optinc/check.sdr" << 'EOF'
use std.str.intToStr
extern "unit_value_322" def value(): Int
printLn(intToStr(value()))
EOF
OUT_OPTINC_1="$(cd "$TMP_DIR/t322_optinc" && HOME="$SCRIPT_HOME" "$ABS_SIDRA_322" run -O2 --runtime "$ABS_RT_322" check.sdr)"
assert_eq "astra_r2_optinc_before" "11" "$OUT_OPTINC_1"
printf '#define ANSWER 22\n' > "$TMP_DIR/t322_optinc/optional.h"
OUT_OPTINC_2="$(cd "$TMP_DIR/t322_optinc" && HOME="$SCRIPT_HOME" "$ABS_SIDRA_322" run -O2 --runtime "$ABS_RT_322" check.sdr)"
OUT_OPTINC_NC="$(cd "$TMP_DIR/t322_optinc" && HOME="$SCRIPT_HOME" "$ABS_SIDRA_322" run --no-cache -O2 --runtime "$ABS_RT_322" check.sdr)"
assert_eq "astra_r2_optinc_after" "$OUT_OPTINC_NC" "$OUT_OPTINC_2"
assert_eq "astra_r2_optinc_value" "22" "$OUT_OPTINC_2"

mkdir -p "$TMP_DIR/t322_ios_abi/src"
cat > "$TMP_DIR/t322_ios_abi/sidra.toml" << 'EOF'
[package]
name = "t322_ios_abi"
version = "0.1.0"
EOF
cat > "$TMP_DIR/t322_ios_abi/src/main.sdr" << 'EOF'
pub extern data CGPoint { x: Float, y: Float }
pub extern data CGSize { w: Float, h: Float }
pub extern data CGRect { origin: CGPoint, size: CGSize }
pub extern "sdr_scale_rect" def scaleRect(r: CGRect, k: Float): CGRect =
    CGRect {
        origin: CGPoint { x: r.origin.x * k, y: r.origin.y * k },
        size: CGSize { w: r.size.w * k, h: r.size.h * k },
    }
def main(): Void = ()
EOF
(cd "$TMP_DIR/t322_ios_abi" && SIDRA_TARGET_ARCH=x86_64 "$ABS_SIDRA_322" build --target ios -e -o "$TMP_DIR/t322_ios_proj.ll")
(cd "$TMP_DIR/t322_ios_abi" && SIDRA_TARGET_ARCH=x86_64 "$ABS_SIDRA_322" --target ios -e src/main.sdr -o "$TMP_DIR/t322_ios_direct.ll")
SIG_IOS_PROJ="$(grep '^define .*@sdr_scale_rect(' "$TMP_DIR/t322_ios_proj.ll")"
SIG_IOS_DIRECT="$(grep '^define .*@sdr_scale_rect(' "$TMP_DIR/t322_ios_direct.ll")"
assert_eq "astra_r2_ios_emit_ir_abi_parity" "$SIG_IOS_DIRECT" "$SIG_IOS_PROJ"
case "$SIG_IOS_PROJ" in
    *'define [4 x double] @sdr_scale_rect([4 x double]'*) ;;
    *) echo "FAIL [astra_r2_ios_emit_ir_arm64]: expected arm64 HFA [4 x double], got: $SIG_IOS_PROJ" >&2; exit 1 ;;
esac

# 323. Core IR interpreter `sidra eval` auto-print & stateful `sidra repl`
SCRIPT_HOME="$TMP_DIR/script_home"
mkdir -p "$SCRIPT_HOME"
OUT_EVAL_EXPR="$(HOME="$SCRIPT_HOME" "$SIDRA_BIN" eval '1 + 2')"
if [ "$OUT_EVAL_EXPR" != "3" ]; then
    echo "FAIL [m2_eval_autoprint]: expected '3', got '$OUT_EVAL_EXPR'" >&2
    exit 1
fi
OUT_EVAL_ADT="$(HOME="$SCRIPT_HOME" "$SIDRA_BIN" eval 'data Pt { x: Int, y: Int }; Pt { x: 3, y: 4 }')"
if [ "$OUT_EVAL_ADT" != "Pt { x: 3, y: 4 }" ]; then
    echo "FAIL [m2_eval_adt_print]: expected 'Pt { x: 3, y: 4 }', got '$OUT_EVAL_ADT'" >&2
    exit 1
fi
OUT_EVAL_LIST="$(HOME="$SCRIPT_HOME" "$SIDRA_BIN" eval 'Some([1, 2, 3])')"
if [ "$OUT_EVAL_LIST" != "Some([1, 2, 3])" ]; then
    echo "FAIL [m2_eval_list_print]: expected 'Some([1, 2, 3])', got '$OUT_EVAL_LIST'" >&2
    exit 1
fi
OUT_EVAL_I32="$(HOME="$SCRIPT_HOME" "$SIDRA_BIN" eval 'let a = intToI32(42); let b = i32ToInt(a); let c = i64ToI32(i32ToI64(a)); let d = floatToI32(i32ToFloat(c) + 0.5); (b, i32ToInt(d))')"
if [ "$OUT_EVAL_I32" != "(42, 42)" ]; then
    echo "FAIL [m2_eval_i32_whitelist]: expected '(42, 42)', got '$OUT_EVAL_I32'" >&2
    exit 1
fi
I32_EDGE_CODE='use std.str.intToStr
let c = cell intToI32(2147483647); let ovf = @c + intToI32(1); let ushr = intToI32(-1) >>> 1; let shl = intToI32(1) << 32; let negMin = -ovf; let divMin = ovf / intToI32(-1); let remMin = ovf % intToI32(-1); printLn((if (ovf < intToI32(0)) "1" else "0") + "|" + intToStr(i32ToInt(ushr)) + "|" + intToStr(i32ToInt(shl)) + "|" + intToStr(i32ToInt(negMin)) + "|" + intToStr(i32ToInt(divMin)) + "|" + intToStr(i32ToInt(remMin)))'
OUT_EVAL_I32_INTERP="$(HOME="$SCRIPT_HOME" "$SIDRA_BIN" eval "$I32_EDGE_CODE")"
OUT_EVAL_I32_NATIVE="$(HOME="$SCRIPT_HOME" "$SIDRA_BIN" eval --native "$I32_EDGE_CODE")"
if [ "$OUT_EVAL_I32_INTERP" != "1|2147483647|1|-2147483648|-2147483648|0" ] || [ "$OUT_EVAL_I32_INTERP" != "$OUT_EVAL_I32_NATIVE" ]; then
    echo "FAIL [m2_eval_i32_semantics]: interp='$OUT_EVAL_I32_INTERP' native='$OUT_EVAL_I32_NATIVE'" >&2
    exit 1
fi
mkdir -p "$TMP_DIR/user_simd_adt"
cat > "$TMP_DIR/user_simd_adt/user.sdr" << 'EOF'
pub data Simd a b { Empty, Full(String) }
EOF
cat > "$TMP_DIR/user_simd_adt/main.sdr" << 'EOF'
use std.simd.{L4, I32}
use user.{Simd, Empty, Full}
def inspect(x: Simd L4 I32): String = match x { Empty -> "empty", Full(s) -> s }
def main(): Void = printLn(inspect(Full("ok")))
EOF
"$SIDRA_BIN" --src-root "$TMP_DIR/user_simd_adt" -o "$TMP_DIR/user_simd_adt/bin" "$TMP_DIR/user_simd_adt/main.sdr"
OUT_USER_SIMD="$("$TMP_DIR/user_simd_adt/bin")"
if [ "$OUT_USER_SIMD" != "ok" ]; then
    echo "FAIL [user_simd_adt_not_vector]: expected 'ok', got '$OUT_USER_SIMD'" >&2
    exit 1
fi
OUT_REPL="$(printf '1 + 2\nit * 10\nlet c = cellNew(0)\ncellSet(c, 99)\ncellGet(c)\ndata Box { val: Int }\nBox { val: 7 }\ndef sq(n: Int): Int = n * n\nsq(6)\ndef sq(n: Int): Int = n * n * n\nsq(3)\n{\n  let a = 10;\n  a + 5\n}\n:t [1, 2, 3]\n:i Box\n:env\nunknown_sym_should_fail\ncellGet(c)\n:reset\n:q\n' | HOME="$SCRIPT_HOME" "$SIDRA_BIN" repl 2>/dev/null)"
for expect in "=> 3 : Int" "=> 30 : Int" "let c : Cell Int = Cell(0)" "=> 99 : Int" "=> Box { val: 7 } : Box" "=> 36 : Int" "=> 27 : Int" "=> 15 : Int" "[1, 2, 3] : List Int" "data Box" "Session reset."; do
    if ! printf '%s' "$OUT_REPL" | grep -Fq "$expect"; then
        echo "FAIL [m2_repl]: missing expected output '$expect' in:\n$OUT_REPL" >&2
        exit 1
    fi
done
# Verify REPL handles desugared cell/@/<- both directly and via imported modules
mkdir -p "$TMP_DIR/repl_cell_mod"
cat > "$TMP_DIR/repl_cell_mod/cellhelper.sdr" << 'EOF'
pub def bumpCell(x: Int): Int = {
    let c = cell x;
    c <- @c + 10;
    @c
}
EOF
OUT_REPL_CELL="$(SIDRA_ABS="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"; cd "$TMP_DIR/repl_cell_mod" && printf 'use cellhelper.bumpCell\nbumpCell(32)\nlet d = cell 5\nd <- @d + 2\n@d\n:q\n' | HOME="$SCRIPT_HOME" "$SIDRA_ABS" repl 2>/dev/null)"
for expect in "=> 42 : Int" "=> 7 : Int"; do
    if ! printf '%s' "$OUT_REPL_CELL" | grep -Fq "$expect"; then
        echo "FAIL [m2_repl_cell_sugar]: missing expected output '$expect' in:\n$OUT_REPL_CELL" >&2
        exit 1
    fi
done

echo "PASS [script_mode]: shebang, top-level statements & ?, stdin, project auto-deps, cache clean/evict, buffered readLine, Core IR interp & REPL verified"
PASS=$((PASS + 1))

# 33. Shadowed heap Cell write-barrier soundness + >4KB large-object GC survival + gc_set_mem_limit
cat > "$TMP_DIR/t33_gc_shadow_wb.sdr" << 'EOF'
use std.str.intToStr

extern "gc_collect_major" def gcCollectMajor(): Void
extern "gc_set_mem_limit" def gcSetMemLimit(bytes: Int64): Void

def makeHeapCell(init: String): Cell String = cellNew(init)

def mutateShadowed(x: Cell String, n: Int): Int = {
    // Mutate old-gen heap Cell `x` with a freshly allocated young String:
    cellSet(x, "young-" + intToStr(n) + "-" + intToStr(n * 3));
    // Shadow `x` with a pure non-escaping local Cell in the same function:
    let x = cellNew(n + 10);
    cellSet(x, cellGet(x) + 1);
    cellGet(x)
}

def main(): Void = {
    gcSetMemLimit(intToI64(16 * 1024 * 1024));
    let oldCell = makeHeapCell("initial");
    // Promote `oldCell` + a >4KB large Array into Old generation
    let big = arrayNew(2048, "seed");
    arraySet(big, 1023, "mid-" + intToStr(1023));
    gcCollectMajor();

    let r = mutateShadowed(oldCell, 77);
    // Churn nursery to trigger Minor GCs without touching `oldCell` directly on stack
    let i = cellNew(0);
    while (cellGet(i) < 20000) {
        let k = cellGet(i);
        let _tmp = "churn-" + intToStr(k);
        cellSet(i, k + 1)
    };
    printLn(cellGet(oldCell) + "|" + arrayGet(big, 1023) + "|" + intToStr(r))
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t33_gc_shadow_wb" "$TMP_DIR/t33_gc_shadow_wb.sdr"
OUT_T33="$(SIDRA_GC_HEAP_WORDS=8192 "$TMP_DIR/t33_gc_shadow_wb")"
assert_eq "gc_shadow_wb_and_large_obj" "young-77-231|mid-1023|88" "$OUT_T33"
echo "PASS [gc_shadow_wb_and_large_obj]: shadowed heap Cell write barrier, >4KB large object survival, and gc_set_mem_limit verified"
PASS=$((PASS + 1))

# 34. Pure C ABI unified `extern` exports, `extern data` (ARM64 HFA & x86_64 SysV), `cFnPtr`, `extern ptr`, `extern init`, & `sys.ffi`
cat > "$TMP_DIR/t34_cabi_host.c" << 'EOF'
#include <stdint.h>
#include <stdio.h>

typedef struct { double x; double y; } CGPoint;
typedef struct { double w; double h; } CGSize;
typedef struct { CGPoint origin; CGSize size; } CGRect;
typedef struct { int64_t a; double b; } Mixed;
typedef struct { int64_t a; int64_t b; int64_t c; } Big3;

/* Pure C ABI exports from Sidra (NO trailing `void *fv`!) */
extern int64_t sdr_pure_add(int64_t a, int64_t b);
extern int64_t defaultNameMul(int64_t a, int64_t b);
extern CGRect sdr_scale_rect(CGRect r, double k);
extern Big3 sdr_bump_big3(Big3 v);
extern Mixed sdr_bump_mixed(Mixed m);

CGRect c_make_rect(CGPoint p, CGSize s) {
    CGRect r;
    r.origin = p;
    r.size = s;
    return r;
}

double c_rect_sum(CGRect r) {
    return r.origin.x + r.origin.y + r.size.w + r.size.h;
}

Big3 c_add_big3(Big3 x, Big3 y) {
    Big3 out;
    out.a = x.a + y.a;
    out.b = x.b + y.b;
    out.c = x.c + y.c;
    return out;
}

Mixed c_make_mixed(int64_t a, double b) {
    Mixed m;
    m.a = a;
    m.b = b;
    return m;
}

double c_apply_rect_cb(double (*cb)(CGRect, int64_t), CGRect r, int64_t bonus) {
    return cb(r, bonus);
}

int64_t c_check_exports(void) {
    int64_t s = sdr_pure_add(19, 23);
    int64_t p = defaultNameMul(6, 7);
    CGRect r0 = { { 1.0, 2.0 }, { 3.0, 4.0 } };
    CGRect r1 = sdr_scale_rect(r0, 2.0);
    Big3 b0 = { 10, 20, 30 };
    Big3 b1 = sdr_bump_big3(b0);
    Mixed m0 = { 5, 2.5 };
    Mixed m1 = sdr_bump_mixed(m0);
    int32_t ok = (s == 42)
        && (p == 42)
        && (r1.origin.x == 2.0 && r1.origin.y == 4.0 && r1.size.w == 6.0 && r1.size.h == 8.0)
        && (b1.a == 11 && b1.b == 22 && b1.c == 33)
        && (m1.a == 6 && m1.b == 5.0);
    return ok ? 1 : 0;
}
EOF

cat > "$TMP_DIR/t34_cabi.sdr" << 'EOF'
use std.str.intToStr
use std.option.{Option, Some, None}
use std.sync.{Chan, chanNew, chanSend, chanRecv}
use sys.ffi.{dlOpenSelf, dlSym}

extern "gc_collect_major" def gcCollectMajor(): Void
extern "gc_trim" def gcTrim(): Void

pub extern data CGPoint { x: Float, y: Float }
pub extern data CGSize { w: Float, h: Float }
pub extern data CGRect { origin: CGPoint, size: CGSize }
pub extern data Mixed { a: Int, b: Float }
pub extern data Big3 { a: Int64, b: Int64, c: Int64 }

extern "c_make_rect" def cMakeRect(p: CGPoint, s: CGSize): CGRect
extern "c_rect_sum" def cRectSum(r: CGRect): Float
extern "c_add_big3" def cAddBig3(x: Big3, y: Big3): Big3
extern "c_make_mixed" def cMakeMixed(a: Int, b: Float): Mixed
extern "c_apply_rect_cb" def cApplyRectCb(cb: Ptr, r: CGRect, bonus: Int): Float
extern "c_check_exports" def cCheckExports(): Int
extern ptr def callRectSumPtr(fnPtr: Ptr, r: CGRect): Float

// Verify `@` remains an ordinary infix operator without newline ambiguity
def (@)(a: Int, b: Int): Int = a * 10 + b

def gCtorLog: Cell Int = cellNew(0)
def gCtorChan: Chan String = chanNew(8)
def gCtorItems: Cell (List String) = cellNew(["boot-seed"])

extern init(200) def initSecond(): Void = {
    cellSet(gCtorLog, cellGet(gCtorLog) * 10 + 2);
    let _ = chanSend(gCtorChan, "ctor-second");
    cellSet(gCtorItems, Cons("second", cellGet(gCtorItems)))
}

extern init(100) def initFirst(): Void = {
    cellSet(gCtorLog, cellGet(gCtorLog) * 10 + 1);
    let _ = chanSend(gCtorChan, "ctor-first");
    cellSet(gCtorItems, Cons("first", cellGet(gCtorItems)))
}

pub extern "sdr_pure_add" def pureAdd(a: Int, b: Int): Int = a + b
pub extern def defaultNameMul(a: Int, b: Int): Int = a * b

pub extern "sdr_scale_rect" def scaleRect(r: CGRect, k: Float): CGRect =
    CGRect {
        origin: CGPoint { x: r.origin.x * k, y: r.origin.y * k },
        size: CGSize { w: r.size.w * k, h: r.size.h * k },
    }

pub extern "sdr_bump_big3" def bumpBig3(v: Big3): Big3 =
    Big3 { a: v.a + intToI64(1), b: v.b + intToI64(2), c: v.c + intToI64(3) }

pub extern "sdr_bump_mixed" def bumpMixed(m: Mixed): Mixed =
    Mixed { a: m.a + 1, b: m.b * 2.0 }

def rectCallback(r: CGRect, bonus: Int): Float =
    r.origin.x + r.origin.y + r.size.w + r.size.h + intToFloat(bonus)

def main(): Void = {
    let r = cMakeRect(CGPoint { x: 1.5, y: 2.5 }, CGSize { w: 10.0, h: 20.0 });
    let s1 = floatToInt(cRectSum(r));
    let s2 = floatToInt(callRectSumPtr(cFnPtrRaw(cFnPtrTyped(cRectSum)), r));
    let cbRes = floatToInt(cApplyRectCb(cFnPtrRaw(cFnPtrTyped(rectCallback)), r, 8));
    let b = cAddBig3(
        Big3 { a: intToI64(10), b: intToI64(20), c: intToI64(30) },
        Big3 { a: intToI64(1), b: intToI64(2), c: intToI64(3) }
    );
    let bSum = i64ToInt(b.a + b.b + b.c);
    let m = cMakeMixed(7, 3.0);
    let mSum = m.a + floatToInt(m.b);
    let expOk = cCheckExports();
    let atOp = 3 @ 7;
    let sdrCallMul = defaultNameMul(3, 4);
    let dlOk = match dlOpenSelf() {
        Some(h) -> match dlSym(h, "strlen") {
            Some(_) -> 1,
            None -> 0,
        },
        None -> 0,
    };
    // Force multiple Minor & Major GC sweeps after `extern init` + `gc_init_with_stack`
    // to verify global roots (`gCtorChan`, `gCtorItems`, `gCtorLog`) survive intact.
    let churn = cellNew(0);
    while (cellGet(churn) < 2000) {
        let k = cellGet(churn);
        let _ = "churn-heap-payload-" + intToStr(k);
        cellSet(churn, k + 1)
    };
    gcCollectMajor();
    gcTrim();
    let ch1 = match chanRecv(gCtorChan) { Some(s) -> s, None -> "missing1" };
    let ch2 = match chanRecv(gCtorChan) { Some(s) -> s, None -> "missing2" };
    let itemsDesc = match cellGet(gCtorItems) {
        Cons(a, Cons(b, Cons(c, Nil))) -> a + "," + b + "," + c,
        _ -> "bad-items",
    };
    printLn(
        intToStr(cellGet(gCtorLog)) + "|"
        + intToStr(s1) + "|" + intToStr(s2) + "|" + intToStr(cbRes) + "|"
        + intToStr(bSum) + "|" + intToStr(mSum) + "|" + intToStr(expOk) + "|" + intToStr(dlOk) + "|" + intToStr(atOp) + "|" + intToStr(sdrCallMul) + "|"
        + ch1 + "+" + ch2 + "|" + itemsDesc
    )
}
EOF
"$SIDRA_BIN" -e -o "$TMP_DIR/t34_cabi.ll" "$TMP_DIR/t34_cabi.sdr"
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module $HOST_CC_PTHREAD \
    -x ir "$TMP_DIR/t34_cabi.ll" -x c "$TMP_DIR/t34_cabi_host.c" -x none "$SIDRA_RUNTIME" $HOST_CC_LIBS \
    -o "$TMP_DIR/t34_cabi$EXE_EXT"
assert_eq "cabi_cstruct_export_ctor_cfnptr" "12|34|34|42|66|10|1|1|37|12|ctor-first+ctor-second|second,first,boot-seed" "$(SIDRA_GC_HEAP_WORDS=4096 "$TMP_DIR/t34_cabi$EXE_EXT")"

# Verify `--no-main` C-exported library initializes globals lazily & thread-safely even when C pthreads call exports without `__sidra_init()`
cat > "$TMP_DIR/t34_lazy_glob.sdr" << 'EOF'
use std.str.intToStr
use std.sync.{AtomicInt, atomicNew, atomicAdd, atomicLoad}

extern "gc_collect_major" def gcCollectMajor(): Void

def makeHeavySeed(): String = {
    let i = cellNew(0);
    let acc = cellNew("lazy");
    while (cellGet(i) < 600) {
        let k = cellGet(i);
        cellSet(acc, "seed-" + intToStr(k));
        cellSet(i, k + 1)
    };
    gcCollectMajor();
    cellGet(acc)
}

def gLazySeed: String = makeHeavySeed()
def gLazyHits: AtomicInt = atomicNew(0)

pub extern "sdr_lazy_ping" def lazyPing(delta: Int): Int = {
    let _ = atomicAdd(gLazyHits, delta);
    strLen(gLazySeed)
}

pub extern "sdr_lazy_total" def lazyTotal(): Int = atomicLoad(gLazyHits)
EOF
cat > "$TMP_DIR/t34_lazy_glob_host.c" << 'EOF'
#include <stdint.h>
#include <stdio.h>
#include "sdr_os_thread.h"

extern int32_t sdr_lazy_ping(int32_t delta);
extern int32_t sdr_lazy_total(void);

static volatile int g_go = 0;
static int32_t g_lens[4] = {0, 0, 0, 0};

static void *worker_fn(void *arg) {
    int32_t idx = (int32_t)(intptr_t)arg;
    while (!__atomic_load_n(&g_go, __ATOMIC_ACQUIRE)) {}
    g_lens[idx] = sdr_lazy_ping(idx + 1);
    return NULL;
}

int main(void) {
    sdr_thread_t th[4];
    for (int i = 0; i < 4; i++) {
        sdr_thread_create(&th[i], worker_fn, (void *)(intptr_t)i, false);
    }
    __atomic_store_n(&g_go, 1, __ATOMIC_RELEASE);
    int32_t lens_ok = 1;
    for (int i = 0; i < 4; i++) {
        sdr_thread_join(th[i]);
        if (g_lens[i] != 8) lens_ok = 0;
    }
    printf("%d|%d\n", lens_ok, (int)sdr_lazy_total());
    return 0;
}
EOF
"$SIDRA_BIN" -e --no-main -o "$TMP_DIR/t34_lazy_glob.ll" "$TMP_DIR/t34_lazy_glob.sdr"
if ! awk '/^define .*@sdr_lazy_ping\(/,/^}/' "$TMP_DIR/t34_lazy_glob.ll" | grep -q 'call i64 @gc_host_enter_atomic('; then
    echo "FAIL [cabi_no_main_host_enter_atomic]: expected sdr_lazy_ping to use gc_host_enter_atomic" >&2
    exit 1
fi
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module -Iruntime/include $HOST_CC_PTHREAD \
    -x ir "$TMP_DIR/t34_lazy_glob.ll" -x c "$TMP_DIR/t34_lazy_glob_host.c" -x none "$SIDRA_RUNTIME" $HOST_CC_LIBS \
    -o "$TMP_DIR/t34_lazy_glob$EXE_EXT"
assert_eq "cabi_no_main_concurrent_lazy_globals" "1|10" "$(SIDRA_GC_HEAP_WORDS=4096 "$TMP_DIR/t34_lazy_glob$EXE_EXT")"

# Negative checks for `extern data`, `extern init`, and `cFnPtr`
cat > "$TMP_DIR/t34_bad_cstruct.sdr" << 'EOF'
extern data Bad { s: String }
def main(): Void = ()
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t34_bad_cstruct.sdr" >/dev/null 2>&1; then
    echo "FAIL [bad_cstruct_rejected]: extern data with String field should be rejected" >&2
    exit 1
fi

cat > "$TMP_DIR/t34_bad_ctor.sdr" << 'EOF'
extern init def badInit(x: Int): Int = x
def main(): Void = ()
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t34_bad_ctor.sdr" >/dev/null 2>&1; then
    echo "FAIL [bad_ctor_rejected]: extern init with non-()->Void signature should be rejected" >&2
    exit 1
fi

cat > "$TMP_DIR/t34_bad_cfnptr.sdr" << 'EOF'
def main(): Void = {
    let f = (x: Int) -> x + 1;
    let _ = cFnPtrTyped(f);
    ()
}
EOF
if "$SIDRA_BIN" -e "$TMP_DIR/t34_bad_cfnptr.sdr" >/dev/null 2>&1; then
    echo "FAIL [bad_cfnptr_rejected]: cFnPtrTyped on local closure should be rejected" >&2
    exit 1
fi
echo "PASS [cabi_primitives]: unified extern export, extern data (HFA/SysV/sret), cFnPtr, extern ptr, extern init, sys.ffi, & negative checks verified"
PASS=$((PASS + 1))

# 34b. Typed GCHandle + slot|generation checks, transparent newtype extern ABI, typed CFnPtr, unused Result diagnostics, & Apple entitlements guard
cat > "$TMP_DIR/t34b_ffi_safety.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr
use sys.gc.tryDeref as gcTryDeref

data Handle(Ptr)
data Sel(Ptr)
data StatusCode(Int)

extern data CGPoint { x: Float, y: Float }
extern data CGSize { w: Float, h: Float }
extern data CGRect { origin: CGPoint, size: CGSize }

def objcDrawImp(self: Handle, _cmd: Sel, rect: CGRect, prio: Float32, flag: Bool): StatusCode = {
    let _ = self;
    let _ = _cmd;
    let sum = floatToInt(rect.origin.x + rect.origin.y + rect.size.w + rect.size.h) + f32ToInt(prio);
    StatusCode(if (flag) sum + 1 else sum)
}

extern ptr def callTypedImp(
    fp: CFnPtr ((Handle, Sel, CGRect, Float32, Bool) -> StatusCode),
    self: Handle,
    _cmd: Sel,
    rect: CGRect,
    prio: Float32,
    flag: Bool
): StatusCode

def main(): Void = {
    // 1. Typed GCHandle + slot reuse generation safety
    let h1: GCHandle String = gcPin("alpha");
    let v1 = gcDeref(h1);
    let ok1 = gcHandleIsValid(h1);
    gcUnpin(h1);
    let ok1After = gcHandleIsValid(h1);
    let h2: GCHandle String = gcPin("beta");
    let staleOpt = gcTryDeref(h1);
    let liveOpt = gcTryDeref(h2);
    let staleTag = match staleOpt { None -> "none", Some(s) -> s };
    let liveTag = match liveOpt { None -> "none", Some(s) -> s };
    gcUnpin(h2);

    // 2. Typed CFnPtr + transparent newtype extern ptr call
    let fp = cFnPtrTyped(objcDrawImp);
    let rect = CGRect { origin: CGPoint { x: 1.0, y: 2.0 }, size: CGSize { w: 10.0, h: 20.0 } };
    let dummy = ptrAllocBytes(8);
    let StatusCode(st) = callTypedImp(fp, Handle(dummy), Sel(dummy), rect, intToF32(7), true);

    printLn(v1 + "|" + (if (ok1 && !ok1After) "genok" else "genbad") + "|" + staleTag + "|" + liveTag + "|" + intToStr(st))
}
EOF
"$SIDRA_BIN" "$TMP_DIR/t34b_ffi_safety.sdr" -o "$TMP_DIR/t34b_ffi_safety"
T34B_OUT=$("$TMP_DIR/t34b_ffi_safety")
T34B_EXP="alpha|genok|none|beta|41"
if [ "$T34B_OUT" != "$T34B_EXP" ]; then
    echo "FAIL [ffi_safety]: got '$T34B_OUT', expected '$T34B_EXP'" >&2
    exit 1
fi

# Runtime UAF trap test (reused slot with stale generation must trap deterministically)
cat > "$TMP_DIR/t34b_uaf.sdr" << 'EOF'
def main(): Void = {
    let h1 = gcPin("first");
    gcUnpin(h1);
    let h2 = gcPin("second");
    let _ = gcDeref(h1);
    gcUnpin(h2)
}
EOF
"$SIDRA_BIN" "$TMP_DIR/t34b_uaf.sdr" -o "$TMP_DIR/t34b_uaf"
T34B_UAF_ERR=$("$TMP_DIR/t34b_uaf" 2>&1 || true)
if "$TMP_DIR/t34b_uaf" >/dev/null 2>&1 || ! echo "$T34B_UAF_ERR" | grep -q "use-after-free"; then
    echo "FAIL [gchandle_uaf_trap]: expected deterministic use-after-free trap, got: $T34B_UAF_ERR" >&2
    exit 1
fi

# Runtime double-free trap test
cat > "$TMP_DIR/t34b_dfree.sdr" << 'EOF'
def main(): Void = {
    let h = gcPin("once");
    gcUnpin(h);
    gcUnpin(h)
}
EOF
"$SIDRA_BIN" "$TMP_DIR/t34b_dfree.sdr" -o "$TMP_DIR/t34b_dfree"
T34B_DF_ERR=$("$TMP_DIR/t34b_dfree" 2>&1 || true)
if "$TMP_DIR/t34b_dfree" >/dev/null 2>&1 || ! echo "$T34B_DF_ERR" | grep -q "double-free"; then
    echo "FAIL [gchandle_double_free_trap]: expected deterministic double-free trap, got: $T34B_DF_ERR" >&2
    exit 1
fi

# Negative compile checks: CFnPtr extern ptr signature mismatch, unused Result hint
cat > "$TMP_DIR/t34b_bad_extptr.sdr" << 'EOF'
extern ptr def badCall(fp: CFnPtr (Int -> Int), x: Float): Int
def main(): Void = ()
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t34b_bad_extptr.sdr" >/dev/null 2>&1; then
    echo "FAIL [bad_cfnptr_extern_ptr]: mismatched CFnPtr signature in extern ptr should be rejected" >&2
    exit 1
fi

cat > "$TMP_DIR/t34b_unused_res.sdr" << 'EOF'
use std.result.{Result, Ok}
def fallible(): Result Int String = Ok(1)
def main(): Void = {
    fallible();
    ()
}
EOF
T34B_URES=$("$SIDRA_BIN" check "$TMP_DIR/t34b_unused_res.sdr" 2>&1 || true)
if "$SIDRA_BIN" check "$TMP_DIR/t34b_unused_res.sdr" >/dev/null 2>&1 || ! echo "$T34B_URES" | grep -q "unused 'Result' value"; then
    echo "FAIL [unused_result_stmt]: expected unused Result diagnostic, got: $T34B_URES" >&2
    exit 1
fi

cat > "$TMP_DIR/t34b_unused_res_let.sdr" << 'EOF'
use std.result.{Result, Ok}
def fallible(): Result Int String = Ok(1)
def main(): Void = {
    let r = fallible();
    ()
}
EOF
T34B_ULET=$("$SIDRA_BIN" check "$TMP_DIR/t34b_unused_res_let.sdr" 2>&1)
if ! echo "$T34B_ULET" | grep -q "warning\[unused-result\]"; then
    echo "FAIL [unused_result_let]: expected warning[unused-result], got: $T34B_ULET" >&2
    exit 1
fi

# Deprecation & style lint warnings + hard-removed legacy syntax/APIs + opaque stdlib enforcement:
cat > "$TMP_DIR/t34b_deprecations.sdr" << 'EOF'
use std.task.sleepMs
use sys.ffi.gcTryDeref
use std.str.{strHash, i64ToHex16, floatToHex16}

data LegacyBox { MkLegacyBox(Int) }

def main(): Void = {
    let h = gcPin(42);
    let _ = gcTryDeref(h);
    gcUnpin(h);
    let _ = (strHash("a"), i64ToHex16(intToI64(1)), floatToHex16(1.0), MkLegacyBox(1));
    sleepMs(0)
}
EOF
T34B_DEP=$("$SIDRA_BIN" check "$TMP_DIR/t34b_deprecations.sdr" 2>&1)
for pat in "'std.task.sleepMs' is deprecated" "'sys.ffi.gcTryDeref' is deprecated" "'std.str.strHash' is deprecated" "'std.str.i64ToHex16' is deprecated" "'std.str.floatToHex16' is deprecated" "warning\[style\]: ADT constructor 'MkLegacyBox'"; do
    if ! echo "$T34B_DEP" | grep -q "$pat"; then
        echo "FAIL [deprecations_lint]: expected '$pat', got: $T34B_DEP" >&2
        exit 1
    fi
done

# Stage 1A: `type Int64 = Int` transparent alias, `i64` suffix strict Int, 64-bit Hash Int, and `*64` deprecation warnings:
cat > "$TMP_DIR/t34b_int64_unify.sdr" << 'EOF'
use std.show.show
use std.hash.hash
use std.str.{i64ToStr, parseInt64}
use std.bits.popCount64

def addUnified(a: Int64, b: Int): Int = a + b + 5i64

def main(): Void = {
    let x: Int64 = 10;
    let y: Int = addUnified(x, 20i64);
    let _ = (i64ToStr(intToI64(y)), parseInt64("42"), bitAnd64(i64ToInt(x), 7), popCount64(x));
    let hLo = hash(1);
    let hHi = hash(1 + (1 << 40));
    printLn(show(y) + "|" + (if (hLo != hHi) "diff64" else "same"))
}
EOF
T34B_I64_CHK=$("$SIDRA_BIN" check "$TMP_DIR/t34b_int64_unify.sdr" 2>&1)
for pat in "'intToI64' is deprecated" "'i64ToInt' is deprecated" "'std.str.i64ToStr' is deprecated" "'std.str.parseInt64' is deprecated" "'bitAnd64' is deprecated" "'std.bits.popCount64' is deprecated"; do
    if ! echo "$T34B_I64_CHK" | grep -q "$pat"; then
        echo "FAIL [int64_deprecations]: expected '$pat', got: $T34B_I64_CHK" >&2
        exit 1
    fi
done
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t34b_int64_unify$EXE_EXT" "$TMP_DIR/t34b_int64_unify.sdr"
assert_eq "int64_unify_run" "35|diff64" "$("$TMP_DIR/t34b_int64_unify$EXE_EXT")"
cat > "$TMP_DIR/t34b_i64_not_i32.sdr" << 'EOF'
def main(): Void = { let _x: Int32 = 10i64; () }
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t34b_i64_not_i32.sdr" >/dev/null 2>&1; then
    echo "FAIL [i64_not_i32]: 10i64 must not coerce to Int32" >&2
    exit 1
fi

# Astra PR #119 regressions:
# (a) Entry `type Int = Bool` must not capture built-in `Int64` (direct, generic alias, or instance method) in another module
SHADOW_I64_DIR="$TMP_DIR/t34b_int_shadow_mod"
mkdir -p "$SHADOW_I64_DIR"
cat > "$SHADOW_I64_DIR/library.sdr" << 'EOF'
pub type Identity a = a
pub concept Check a {
    def passes(x: a): Bool
}
pub instance Check Int64 {
    def passes(x) = x == 10i64
}
pub def isTen(x: Int64): Bool = x == 10i64
pub def keep(v: Identity Int64): Identity Int64 = v
EOF
cat > "$SHADOW_I64_DIR/main.sdr" << 'EOF'
use library.{isTen, keep, passes}
type Int = Bool
def main(): Void = printLn(if (isTen(keep(10i64)) && passes(10i64)) "pass" else "fail")
EOF
"$SIDRA_BIN" --src-root "$SHADOW_I64_DIR" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t34b_int_shadow$EXE_EXT" "$SHADOW_I64_DIR/main.sdr"
assert_eq "int64_not_captured_by_user_type_int" "pass" "$("$TMP_DIR/t34b_int_shadow$EXE_EXT")"
cat > "$SHADOW_I64_DIR/main_bad.sdr" << 'EOF'
use library.keep
type Int = Bool
def main(): Void = { let _ = keep(true); () }
EOF
if "$SIDRA_BIN" check --src-root "$SHADOW_I64_DIR" "$SHADOW_I64_DIR/main_bad.sdr" >/dev/null 2>&1; then
    echo "FAIL [int64_generic_alias_reject_bool]: expected keep(true) to fail when entry defines type Int = Bool" >&2
    exit 1
fi
cat > "$SHADOW_I64_DIR/library_bad_inst.sdr" << 'EOF'
pub concept CheckBad a {
    def passesBad(x: a): Bool
}
pub instance CheckBad Int64 {
    def passesBad(x) = if (x) true else false
}
EOF
cat > "$SHADOW_I64_DIR/main_bad_inst.sdr" << 'EOF'
use library_bad_inst.passesBad
type Int = Bool
def main(): Void = { let _ = passesBad(10i64); () }
EOF
if "$SIDRA_BIN" check --src-root "$SHADOW_I64_DIR" "$SHADOW_I64_DIR/main_bad_inst.sdr" >/dev/null 2>&1; then
    echo "FAIL [int64_instance_method_reject_bool]: expected instance CheckBad Int64 with if (x) to fail when entry defines type Int = Bool" >&2
    exit 1
fi

# (b) Local/top-level shadowed `intToI64` must not trigger deprecation warning
cat > "$TMP_DIR/t34b_shadow_inttoi64.sdr" << 'EOF'
def main(): Void = {
    let intToI64 = (n: Int) -> n + 9;
    let _ = intToI64(5);
    ()
}
EOF
T34B_SHDW_CHK=$("$SIDRA_BIN" check "$TMP_DIR/t34b_shadow_inttoi64.sdr" 2>&1)
if echo "$T34B_SHDW_CHK" | grep -q "warning\[deprecated\]"; then
    echo "FAIL [shadow_inttoi64_no_warn]: shadowed local intToI64 must not emit deprecation warning, got: $T34B_SHDW_CHK" >&2
    exit 1
fi

# (c) User directory named `cache/p/local` & `..` traversal out of SIDRA_HOME/cache/p still warn;
#     symlink / relative SIDRA_HOME still suppress cached package warnings
mkdir -p "$TMP_DIR/cache/p/local"
cat > "$TMP_DIR/cache/p/local/warn.sdr" << 'EOF'
def main(): Void = { let _ = bitNot64(1); () }
EOF
T34B_CACHEP_CHK=$("$SIDRA_BIN" check "$TMP_DIR/cache/p/local/warn.sdr" 2>&1)
if ! echo "$T34B_CACHEP_CHK" | grep -q "'bitNot64' is deprecated"; then
    echo "FAIL [local_cache_p_still_warns]: user file under cache/p/local must still warn, got: $T34B_CACHEP_CHK" >&2
    exit 1
fi
T34B_HOME_REAL="$TMP_DIR/t34b_ghome_real"
mkdir -p "$T34B_HOME_REAL/cache/p/dep-0.1.0-abc/src" "$TMP_DIR/t34b_user_proj"
cat > "$T34B_HOME_REAL/cache/p/dep-0.1.0-abc/src/dep.sdr" << 'EOF'
pub def oldDep(): Int = bitNot64(1)
EOF
cat > "$TMP_DIR/t34b_user_proj/main.sdr" << 'EOF'
use dep.oldDep
def main(): Void = { let _ = oldDep(); () }
EOF
cat > "$TMP_DIR/t34b_user_proj/local_warn.sdr" << 'EOF'
def main(): Void = { let _ = bitNot64(1); () }
EOF
if [ -z "$EXE_EXT" ]; then
    ln -s "$T34B_HOME_REAL" "$TMP_DIR/t34b_ghome_link"
    T34B_LINK_CHK=$(SIDRA_HOME="$TMP_DIR/t34b_ghome_link" "$SIDRA_BIN" check --pkg "dep=$T34B_HOME_REAL/cache/p/dep-0.1.0-abc/src" "$TMP_DIR/t34b_user_proj/main.sdr" 2>&1)
    if echo "$T34B_LINK_CHK" | grep -q "warning\[deprecated\]"; then
        echo "FAIL [sidra_home_symlink_cache_suppress]: symlink SIDRA_HOME should suppress cached dep warning, got: $T34B_LINK_CHK" >&2
        exit 1
    fi
    T34B_BS_DIR="$T34B_HOME_REAL/cache/p\\local"
    mkdir -p "$T34B_BS_DIR"
    cat > "$T34B_BS_DIR/warn.sdr" << 'EOF'
def main(): Void = { let _ = bitNot64(1); () }
EOF
    T34B_BS_CHK=$(SIDRA_HOME="$T34B_HOME_REAL" "$SIDRA_BIN" check "$T34B_BS_DIR/warn.sdr" 2>&1)
    if ! echo "$T34B_BS_CHK" | grep -q "'bitNot64' is deprecated"; then
        echo "FAIL [posix_backslash_dir_still_warns]: POSIX dir p\\local must still warn, got: $T34B_BS_CHK" >&2
        exit 1
    fi
fi
T34B_ABS_BIN="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
T34B_REL_CHK=$(cd "$TMP_DIR" && SIDRA_HOME="t34b_ghome_real" "$T34B_ABS_BIN" check --pkg "dep=$T34B_HOME_REAL/cache/p/dep-0.1.0-abc/src" "$TMP_DIR/t34b_user_proj/main.sdr" 2>&1)
if echo "$T34B_REL_CHK" | grep -q "warning\[deprecated\]"; then
    echo "FAIL [sidra_home_relative_cache_suppress]: relative SIDRA_HOME should suppress cached dep warning, got: $T34B_REL_CHK" >&2
    exit 1
fi
T34B_DOTDOT_CHK=$(SIDRA_HOME="$T34B_HOME_REAL" "$SIDRA_BIN" check "$T34B_HOME_REAL/cache/p/../../../t34b_user_proj/local_warn.sdr" 2>&1)
if ! echo "$T34B_DOTDOT_CHK" | grep -q "'bitNot64' is deprecated"; then
    echo "FAIL [cache_p_dotdot_escape_still_warns]: user file reached via cache/p/../../.. must still warn, got: $T34B_DOTDOT_CHK" >&2
    exit 1
fi
PASS=$((PASS + 1))

# Verify removed legacy syntax & stdlib/builtin items + opaque stdlib containers are rejected:
cat > "$TMP_DIR/t34b_rm_open.sdr" << 'EOF'
open std.option
def main(): Void = ()
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t34b_rm_open.sdr" >/dev/null 2>&1; then
    echo "FAIL [removed_open_rejected]: open should be rejected" >&2
    exit 1
fi

cat > "$TMP_DIR/t34b_rm_ensures.sdr" << 'EOF'
def inc(x: Int): Int
    ensures |r| r == x + 1
= x + 1
def main(): Void = ()
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t34b_rm_ensures.sdr" >/dev/null 2>&1; then
    echo "FAIL [removed_ensures_pipe_rejected]: ensures |r| should be rejected" >&2
    exit 1
fi

cat > "$TMP_DIR/t34b_rm_strmap.sdr" << 'EOF'
use std.map.{StrMap, strMapNew}
def main(): Void = { let _m: StrMap Int = strMapNew(); () }
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t34b_rm_strmap.sdr" >/dev/null 2>&1; then
    echo "FAIL [removed_strmap_rejected]: StrMap should be rejected" >&2
    exit 1
fi

cat > "$TMP_DIR/t34b_rm_gchandle.sdr" << 'EOF'
def main(): Void = { let _ = gcHandleNew(42); () }
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t34b_rm_gchandle.sdr" >/dev/null 2>&1; then
    echo "FAIL [removed_gchandle_rejected]: gcHandleNew should be rejected" >&2
    exit 1
fi

cat > "$TMP_DIR/t34b_opaque_vec.sdr" << 'EOF'
use std.vec.Vec
def main(): Void = { let _ = Vec { arr: cellNew(arrayNew(1, 0)), len: cellNew(0) }; () }
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t34b_opaque_vec.sdr" >/dev/null 2>&1; then
    echo "FAIL [opaque_vec_construct_rejected]: Vec construction outside std.vec should be rejected" >&2
    exit 1
fi

cat > "$TMP_DIR/t34b_opaque_map_field.sdr" << 'EOF'
use std.map.{Map, mapNew}
def main(): Void = { let m: Map Int Int = mapNew(); let _ = m.counts; () }
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t34b_opaque_map_field.sdr" >/dev/null 2>&1; then
    echo "FAIL [opaque_map_field_rejected]: Map.counts field access outside std.map should be rejected" >&2
    exit 1
fi

# Astra PR #118 review regressions:
# (1) `Child` is opaque outside `sys.proc`
cat > "$TMP_DIR/t34b_opaque_child.sdr" << 'EOF'
use sys.proc.Child
def main(): Void = { let _ = Child { pid: 1, ownGroup: false, stdin: None, stdout: None, stderr: None }; () }
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t34b_opaque_child.sdr" >/dev/null 2>&1; then
    echo "FAIL [opaque_child_rejected]: Child construction outside sys.proc should be rejected" >&2
    exit 1
fi

# (2) `foo.sdr` and `foo/mod.sdr` coexist cleanly in package discovery (`sidra verify` & `sidra doc`)
MOD_COEX_DIR="$TMP_DIR/t34b_mod_coexist"
mkdir -p "$MOD_COEX_DIR/src/foo"
cat > "$MOD_COEX_DIR/sidra.toml" << 'EOF'
name = "modcoex"
version = "0.1.0"
EOF
cat > "$MOD_COEX_DIR/src/foo.sdr" << 'EOF'
pub verified def okId(x: Int): Int
    ensures r -> r == x
= x
EOF
cat > "$MOD_COEX_DIR/src/foo/mod.sdr" << 'EOF'
pub verified def badId(x: Int): Int
    ensures r -> r == x
= x + 1
EOF
ABS_SIDRA_MC="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
MC_DOC="$(cd "$MOD_COEX_DIR" && "$ABS_SIDRA_MC" doc 2>&1)"
if ! printf '%s\n' "$MC_DOC" | grep -q "foo\.mod"; then
    echo "FAIL [mod_coexist_doc]: expected 'foo.mod' in sidra doc output, got: $MC_DOC" >&2
    exit 1
fi
if command -v z3 >/dev/null 2>&1; then
    if (cd "$MOD_COEX_DIR" && "$ABS_SIDRA_MC" verify >/dev/null 2>&1); then
        echo "FAIL [mod_coexist_verify]: package sidra verify must not skip src/foo/mod.sdr failing contract" >&2
        exit 1
    fi
fi

# (3) `scripts/bench_scope_alloc/workload.sdr` must stay valid under `sidra check`
if ! "$SIDRA_BIN" check scripts/bench_scope_alloc/workload.sdr >/dev/null 2>&1; then
    echo "FAIL [bench_scope_alloc_check]: scripts/bench_scope_alloc/workload.sdr failed sidra check" >&2
    exit 1
fi

# (4) Ordinary identifiers `open` and `mod` preserve indentation in `sidra fmt`
cat > "$TMP_DIR/t34b_fmt_open_mod.sdr" << 'EOF'
def open(mod: Int): Int = mod
def caller(): Int =
    open(1)
def main(): Void = ()
EOF
FMT_OPEN_MOD="$("$SIDRA_BIN" fmt --stdout "$TMP_DIR/t34b_fmt_open_mod.sdr")"
if ! printf '%s\n' "$FMT_OPEN_MOD" | grep -q '^    open(1)$'; then
    echo "FAIL [fmt_open_indent]: expected indented '    open(1)', got: $FMT_OPEN_MOD" >&2
    exit 1
fi

# (5) JSON bench preserves inherited stdin (parity with text bench)
cat > "$TMP_DIR/t34b_bench_stdin.sdr" << 'EOF'
use std.bench.bench
use sys.io.readLine

def main(): Void = {
    let label = match readLine() { Some(s) -> s, None -> "EOF" };
    let _ = bench(label, () -> ());
    ()
}
EOF
BENCH_JSON_STDIN="$(printf 'fixture\n' | "$SIDRA_BIN" bench "$TMP_DIR/t34b_bench_stdin.sdr" --iters 5 --warmup 1 --rounds 1 --json --runtime "$SIDRA_RUNTIME" 2>&1)"
if ! printf '%s\n' "$BENCH_JSON_STDIN" | grep -q '"name":"fixture"'; then
    echo "FAIL [bench_json_stdin]: expected inherited stdin 'fixture', got: $BENCH_JSON_STDIN" >&2
    exit 1
fi

# (5b) `spawn` & `runCapture` sign-extend absent int32 `-1` fds to `None` across Inherit/Null/single-pipe combinations
cat > "$TMP_DIR/t34b_proc_absent_fds.sdr" << 'EOF'
use sys.proc.{Inherit, Null, Piped, command, cmdStdio, spawn, childStdin, childStdout, childStderr, childWait, runCapture}
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}

def tagOpt(o: Option a): String = match o { Some(_) -> "S", None -> "N" }

def main(): Void = {
    let r1 = match spawn(command("true", [])) {
        Ok(c) -> {
            let s = tagOpt(childStdin(c)) + tagOpt(childStdout(c)) + tagOpt(childStderr(c));
            let _ = childWait(c);
            s
        },
        Err(e) -> "ERR1:" + e,
    };
    let r2 = match spawn(cmdStdio(command("true", []), Null, Piped, Null)) {
        Ok(c) -> {
            let s = tagOpt(childStdin(c)) + tagOpt(childStdout(c)) + tagOpt(childStderr(c));
            let _ = childWait(c);
            s
        },
        Err(e) -> "ERR2:" + e,
    };
    let r3 = match runCapture(cmdStdio(command("sh", ["-c", "printf fixture"]), Inherit, Piped, Null)) {
        Ok(out) -> out.stdout + ":" + out.stderr,
        Err(e) -> "ERR3:" + e,
    };
    let r4 = match runCapture(cmdStdio(command("sh", ["-c", "printf err >&2"]), Null, Null, Piped)) {
        Ok(out) -> out.stdout + ":" + out.stderr,
        Err(e) -> "ERR4:" + e,
    };
    printLn(r1 + "|" + r2 + "|" + r3 + "|" + r4)
}
EOF
if [ "$IS_WIN" = "0" ]; then
    "$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t34b_proc_absent_fds$EXE_EXT" "$TMP_DIR/t34b_proc_absent_fds.sdr"
    assert_eq "proc_absent_fds_sign_extend" "NNN|NSN|fixture:|:err" "$("$TMP_DIR/t34b_proc_absent_fds$EXE_EXT")"
fi

# (6) Vec Foldable re-entrant mutation contract (snapshots len, reads live Vec via vecGet)
cat > "$TMP_DIR/t34b_vec_reentrant.sdr" << 'EOF'
use std.vec.{vecNew, vecPush, vecSet}
use std.control.forEach
use std.str.intToStr

def main(): Void = {
    let v = vecNew();
    let i = cell 0;
    while (@i < 8) { vecPush(v, @i); i <- @i + 1 };
    let sum = cell 0;
    let first = cell true;
    forEach(v, x -> {
        sum <- @sum + x;
        if (@first) {
            first <- false;
            vecPush(v, 999);
            vecSet(v, 1, 99)
        }
    });
    printLn(intToStr(@sum))
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t34b_vec_reentrant$EXE_EXT" "$TMP_DIR/t34b_vec_reentrant.sdr"
assert_eq "vec_foldable_reentrant_live" "126" "$("$TMP_DIR/t34b_vec_reentrant$EXE_EXT")"

cat > "$TMP_DIR/t34b_array_hint.sdr" << 'EOF'
def f(a: Array Int): Int = arrayLen(a)
def main(): Void = ()
EOF
T34B_ARRH=$("$SIDRA_BIN" check "$TMP_DIR/t34b_array_hint.sdr" 2>&1 || true)
if "$SIDRA_BIN" check "$TMP_DIR/t34b_array_hint.sdr" >/dev/null 2>&1 || ! echo "$T34B_ARRH" | grep -q "MutArray"; then
    echo "FAIL [array_mutarray_hint]: expected MutArray hint, got: $T34B_ARRH" >&2
    exit 1
fi

# Astra Round 1 regression checks:
# 1. Nested GCHandle, gcPin(()), gcPin(ptrNull()), atomic gcTryDeref, nested CFnPtr extern ptr,
#    boxed >64B transparent newtype export, & generic Wrap Float CStruct HFA
cat > "$TMP_DIR/t34b_r2_reg.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr
use sys.gc.tryDeref as gcTryDeref

data Wrap a (a)
data Result(Int)

extern data Big9 { a0: Int64, a1: Int64, a2: Int64, a3: Int64, a4: Int64, a5: Int64, a6: Int64, a7: Int64, a8: Int64 }
data WrapBig(Big9)

pub extern "sdr_test_wrap_big_id" def wrapBigId(w: WrapBig): WrapBig = w

extern data GenericPt { x: Wrap Float, y: Wrap Float }
pub extern "sdr_test_generic_pt_sum" def genericPtSum(p: GenericPt): Float =
    match (p.x, p.y) { (Wrap(a), Wrap(b)) -> a + b }

def idInt(x: Int): Int = x
def applyNestedCb(cb: CFnPtr (Int -> Int), x: Int): Int = { let _ = cb; x + 1 }
extern ptr def callNestedFp(fp: CFnPtr ((CFnPtr (Int -> Int), Int) -> Int), cb: CFnPtr (Int -> Int), x: Int): Int

def main(): Void = {
    // Nested GCHandle + Void + Option Ptr (None)
    let hInner = gcPin(37);
    let hOuter = gcPin(hInner);
    let innerGot = gcDeref(hOuter);
    let v = gcDeref(innerGot);
    let hUnit = gcPin(());
    let uValid = gcHandleIsValid(hUnit);
    let nonePtr: Option Ptr = None;
    let hNull = gcPin(nonePtr);
    let nValid = gcHandleIsValid(hNull);
    gcUnpin(hOuter);
    gcUnpin(hInner);
    gcUnpin(hUnit);
    gcUnpin(hNull);

    // User-defined Result(Int) must not trigger std.result.Result warning
    let localRes = Result(9);

    // Nested CFnPtr extern ptr
    let nRes = callNestedFp(cFnPtrTyped(applyNestedCb), cFnPtrTyped(idInt), 41);

    printLn(intToStr(v) + "|" + (if (uValid && nValid) "ok" else "bad") + "|" + intToStr(nRes))
}
EOF
"$SIDRA_BIN" "$TMP_DIR/t34b_r2_reg.sdr" -o "$TMP_DIR/t34b_r2_reg"
T34B_R2_OUT=$("$TMP_DIR/t34b_r2_reg")
if [ "$T34B_R2_OUT" != "37|ok|42" ]; then
    echo "FAIL [ffi_safety_r2_reg]: got '$T34B_R2_OUT', expected '37|ok|42'" >&2
    exit 1
fi

# Verify GenericPt (Wrap Float fields) lowers to floating-point ABI ([2 x double] on arm64, double on SysV x86_64; indirect ptr on Win64)
"$SIDRA_BIN" -e "$TMP_DIR/t34b_r2_reg.sdr" -o "$TMP_DIR/t34b_r2_reg.ll"
if [ "$IS_WIN" = "0" ]; then
    if ! grep -q "define .*@sdr_test_generic_pt_sum.*double" "$TMP_DIR/t34b_r2_reg.ll"; then
        echo "FAIL [generic_wrap_float_cabi]: expected double/HFA ABI for GenericPt in LLVM IR" >&2
        exit 1
    fi
else
    if ! grep -q "define .*@sdr_test_generic_pt_sum(ptr " "$TMP_DIR/t34b_r2_reg.ll"; then
        echo "FAIL [generic_wrap_float_cabi_win64]: expected indirect ptr ABI for 16B GenericPt on Win64" >&2
        exit 1
    fi
fi

# Polymorphic NoScoped escape through generic wrapper must be rejected
cat > "$TMP_DIR/t34b_poly_noscoped.sdr" << 'EOF'
def wrapPin(x: a): GCHandle a = gcPin(x)
def main(): Void = withAlloca(16, (sp) -> { let h = wrapPin(sp); gcUnpin(h) })
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t34b_poly_noscoped.sdr" >/dev/null 2>&1; then
    echo "FAIL [poly_noscoped_rejected]: polymorphic wrapPin(ScopedPtr) should be rejected" >&2
    exit 1
fi

# Polymorphic extern ptr & polymorphic cFnPtrTyped must be rejected at frontend
cat > "$TMP_DIR/t34b_poly_extptr.sdr" << 'EOF'
extern ptr def polyCall(fp: CFnPtr (a -> a), x: a): a
def main(): Void = ()
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t34b_poly_extptr.sdr" >/dev/null 2>&1; then
    echo "FAIL [poly_extptr_rejected]: polymorphic extern ptr should be rejected" >&2
    exit 1
fi

cat > "$TMP_DIR/t34b_poly_cfnptr.sdr" << 'EOF'
def identity(x: a): a = x
def main(): Void = { let _ = cFnPtrTyped(identity); () }
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t34b_poly_cfnptr.sdr" >/dev/null 2>&1; then
    echo "FAIL [poly_cfnptr_rejected]: polymorphic cFnPtrTyped(identity) should be rejected" >&2
    exit 1
fi

# WasmGC must explicitly reject GCHandle primitives (including gcHandleRaw) with a GCHandle diagnostic
cat > "$TMP_DIR/t34b_wgc_handle.sdr" << 'EOF'
def main(): Void = { let h = gcPin(37); let _ = gcHandleRaw(h); gcUnpin(h) }
EOF
WGC_H_ERR=$("$SIDRA_BIN" --target wasm-gc "$TMP_DIR/t34b_wgc_handle.sdr" -o "$TMP_DIR/t34b_wgc_handle.wasm" 2>&1 || true)
if "$SIDRA_BIN" --target wasm-gc "$TMP_DIR/t34b_wgc_handle.sdr" -o "$TMP_DIR/t34b_wgc_handle.wasm" >/dev/null 2>&1 || ! echo "$WGC_H_ERR" | grep -q "GCHandle"; then
    echo "FAIL [wasmgc_gchandle_rejected]: expected GCHandle unsupported error on wasm-gc, got: $WGC_H_ERR" >&2
    exit 1
fi

# Astra Round 2 regressions:
# 1. gcPin used as a first-class function value must retain NoScoped
cat > "$TMP_DIR/t34b_gcpin_fnval.sdr" << 'EOF'
def main(): Void = withAlloca(16, (sp) -> { let f = gcPin; let h = f(sp); gcUnpin(h) })
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t34b_gcpin_fnval.sdr" >/dev/null 2>&1; then
    echo "FAIL [gcpin_fnval_noscoped]: gcPin aliased to local var should still reject ScopedPtr" >&2
    exit 1
fi

# 2. Boxed >64B newtype inside extern data must be rejected at frontend
cat > "$TMP_DIR/t34b_boxed_cstruct_field.sdr" << 'EOF'
extern data Big9 { a0: Int64, a1: Int64, a2: Int64, a3: Int64, a4: Int64, a5: Int64, a6: Int64, a7: Int64, a8: Int64 }
data WrapBig(Big9)
extern data Envelope { w: WrapBig, tail: Int64 }
def main(): Void = ()
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t34b_boxed_cstruct_field.sdr" >/dev/null 2>&1; then
    echo "FAIL [boxed_newtype_cstruct_field_rejected]: >64B boxed newtype inside extern data should be rejected" >&2
    exit 1
fi

# 3. Real C round-trip through ordinary WrapBig constructor (fields 1..9 must come back 1..9, not shifted by ADT tag)
cat > "$TMP_DIR/t34b_wrapbig_rt.sdr" << 'EOF'
extern data Big9 { a0: Int64, a1: Int64, a2: Int64, a3: Int64, a4: Int64, a5: Int64, a6: Int64, a7: Int64, a8: Int64 }
data WrapBig(Big9)
pub extern "sdr_test_wrapbig_roundtrip" def wrapBigRoundtrip(w: WrapBig): WrapBig = match w {
    WrapBig(b) -> WrapBig(Big9 {
        a0: b.a0, a1: b.a1, a2: b.a2, a3: b.a3, a4: b.a4,
        a5: b.a5, a6: b.a6, a7: b.a7, a8: b.a8
    })
}
EOF
cat > "$TMP_DIR/t34b_wrapbig_host.c" << 'EOF'
#include <stdint.h>
#include <stdio.h>
typedef struct { int64_t a[9]; } Big9;
extern Big9 sdr_test_wrapbig_roundtrip(Big9 in);
int main(void) {
    Big9 in = {{1, 2, 3, 4, 5, 6, 7, 8, 9}};
    Big9 out = sdr_test_wrapbig_roundtrip(in);
    for (int i = 0; i < 9; i++) {
        if (out.a[i] != in.a[i]) {
            fprintf(stderr, "mismatch at %d: got %lld expected %lld\n", i, (long long)out.a[i], (long long)in.a[i]);
            return 1;
        }
    }
    printf("wrapbig_ok\n");
    return 0;
}
EOF
"$SIDRA_BIN" --no-main -e "$TMP_DIR/t34b_wrapbig_rt.sdr" -o "$TMP_DIR/t34b_wrapbig_rt.ll"
$CC $HOST_CC_TARGET -O2 -Wno-override-module -x ir "$TMP_DIR/t34b_wrapbig_rt.ll" -x c "$TMP_DIR/t34b_wrapbig_host.c" -x none "$SIDRA_RUNTIME" $HOST_CC_PTHREAD $HOST_CC_LIBS -o "$TMP_DIR/t34b_wrapbig_host$EXE_EXT"
T34B_WB_OUT=$("$TMP_DIR/t34b_wrapbig_host$EXE_EXT")
if [ "$T34B_WB_OUT" != "wrapbig_ok" ]; then
    echo "FAIL [wrapbig_c_roundtrip]: expected wrapbig_ok, got '$T34B_WB_OUT'" >&2
    exit 1
fi

echo "PASS [ffi_safety]: GCHandle slot|generation UAF/double-free traps, transparent newtype extern ABI, typed CFnPtr, & unused Result checks verified"
PASS=$((PASS + 1))

# 35. Direct C/ObjC Runtime interop (`extern data`, multi-sig `extern`, `extern init`, `cFnPtr`) & Apple `.app`/`.appex` Bundles (macOS only)
if [ "$(uname -s)" = "Darwin" ]; then
    MAC_APP_DIR="$TMP_DIR/pure_objc_app"
    mkdir -p "$MAC_APP_DIR/src"
    cat > "$MAC_APP_DIR/sidra.toml" << 'EOF'
name = "pure_objc_app"
version = "0.2.0"
entry = "src/main.sdr"

[target.macos]
bundle_id    = "com.sidra.test.pureobjc"
bundle_name  = "PureObjcTest"
min_os       = "14.0"
frameworks   = ["Foundation", "AppKit"]
link_flags   = ["-lobjc"]
lsui_element = true
codesign     = "-"
EOF
    cat > "$MAC_APP_DIR/src/main.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr

extern data CGPoint { x: Float, y: Float }
extern data CGSize { w: Float, h: Float }
extern data CGRect { origin: CGPoint, size: CGSize }

extern "objc_getClass" def objcGetClass(name: String): Ptr
extern "sel_registerName" def selReg(name: String): Ptr
extern "objc_allocateClassPair" def objcAllocClass(sup: Ptr, name: String, extra: Int64): Option Ptr
extern "class_addMethod" def classAddMethod(cls: Ptr, sel: Ptr, imp: Ptr, enc: String): Bool
extern "objc_registerClassPair" def objcRegClass(cls: Ptr): Void
extern "objc_autoreleasePoolPush" def arPush(): Ptr
extern "objc_autoreleasePoolPop" def arPop(p: Ptr): Void

extern "objc_msgSend" def msgSend0(obj: Ptr, sel: Ptr): Ptr
extern "objc_msgSend" def msgSendStr(obj: Ptr, sel: Ptr, s: String): Ptr
extern "objc_msgSend" def msgSendInt0(obj: Ptr, sel: Ptr): Int
extern "objc_msgSend" def msgSendValueWithRect(cls: Ptr, sel: Ptr, rect: CGRect): Ptr
extern "objc_msgSend" def msgSendRectValue(obj: Ptr, sel: Ptr): CGRect

def gBonus: Cell Int = cellNew(32)

def customComputeImp(self: Ptr, _cmd: Ptr): Int = {
    let _ = self;
    let _ = _cmd;
    cellSet(gBonus, cellGet(gBonus) + 10);
    cellGet(gBonus)
}

extern init def registerSidraObjcClass(): Void = {
    let sup = objcGetClass("NSObject");
    match objcAllocClass(sup, "SidraNativeTestObj", intToI64(0)) {
        Some(cls) -> {
            let _ = classAddMethod(cls, selReg("computeValue"), cFnPtrRaw(cFnPtrTyped(customComputeImp)), "i@:");
            objcRegClass(cls)
        },
        None -> (),
    }
}

def main(): Void = {
    let pool = arPush();

    // 1. NSString UTF-8 round-trip via direct `objc_msgSend`
    let nsStrCls = objcGetClass("NSString");
    let ns = msgSendStr(nsStrCls, selReg("stringWithUTF8String:"), "句序-Slate-Talus");
    let roundtrip = ptrToString(msgSend0(ns, selReg("UTF8String")));

    // 2. CGRect HFA pass & return through real Apple Foundation `NSValue` via multi-sig `objc_msgSend`
    let nsValCls = objcGetClass("NSValue");
    let inRect = CGRect { origin: CGPoint { x: 12.0, y: 34.0 }, size: CGSize { w: 100.0, h: 200.0 } };
    let valObj = msgSendValueWithRect(nsValCls, selReg("valueWithRect:"), inRect);
    let outRect = msgSendRectValue(valObj, selReg("rectValue"));
    let rectSum = floatToInt(outRect.origin.x + outRect.origin.y + outRect.size.w + outRect.size.h);

    // 3. Dynamic ObjC subclass registered in `extern init`
    let testCls = objcGetClass("SidraNativeTestObj");
    let inst = msgSend0(msgSend0(testCls, selReg("alloc")), selReg("init"));
    let computed = msgSendInt0(inst, selReg("computeValue"));

    printLn(roundtrip + "|" + intToStr(rectSum) + "|" + intToStr(computed));
    arPop(pool)
}
EOF
    ABS_SIDRA_BIN="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
    ABS_SIDRA_RT="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
    (cd "$MAC_APP_DIR" && "$ABS_SIDRA_BIN" build --target macos-app --runtime "$ABS_SIDRA_RT")
    APP_BUNDLE="$MAC_APP_DIR/build/PureObjcTest.app"
    if [ ! -f "$APP_BUNDLE/Contents/Info.plist" ] || [ ! -x "$APP_BUNDLE/Contents/MacOS/PureObjcTest" ]; then
        echo "FAIL [macos_app_bundle]: missing Info.plist or executable in $APP_BUNDLE" >&2
        exit 1
    fi
    plutil -lint "$APP_BUNDLE/Contents/Info.plist" >/dev/null
    codesign --verify "$APP_BUNDLE"
    OUT_MAC_APP="$("$APP_BUNDLE/Contents/MacOS/PureObjcTest")"
    assert_eq "pure_sidra_objc_macos_app" "句序-Slate-Talus|346|42" "$OUT_MAC_APP"
    echo "PASS [pure_sidra_objc_macos_app]: zero-.m pure Sidra macOS .app bundle + NSString + CGRect objc_msgSend + extern init subclass verified!"
    PASS=$((PASS + 1))

    # Verify wildcard keychain-access-groups in entitlements is rejected statically (prevents -34018)
    cat > "$MAC_APP_DIR/bad.entitlements" << 'EOF'
<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0"><dict>
  <key>keychain-access-groups</key>
  <array><string>LBDWT733YM.*</string></array>
</dict></plist>
EOF
    cat >> "$MAC_APP_DIR/sidra.toml" << 'EOF'
entitlements = "bad.entitlements"
EOF
    BAD_ENT_OUT=$( (cd "$MAC_APP_DIR" && "$ABS_SIDRA_BIN" build --target macos-app --runtime "$ABS_SIDRA_RT") 2>&1 || true )
    if (cd "$MAC_APP_DIR" && "$ABS_SIDRA_BIN" build --target macos-app --runtime "$ABS_SIDRA_RT") >/dev/null 2>&1 || ! echo "$BAD_ENT_OUT" | grep -q -- "-34018"; then
        echo "FAIL [apple_wildcard_entitlements_rejected]: expected static rejection with -34018 hint, got: $BAD_ENT_OUT" >&2
        exit 1
    fi
    echo "PASS [apple_wildcard_entitlements_rejected]: wildcard keychain-access-groups rejected before codesign"
    PASS=$((PASS + 1))

    # Verify XML comment containing wildcard does not cause false-positive rejection
    cat > "$MAC_APP_DIR/comment.entitlements" << 'EOF'
<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0"><dict>
  <key>keychain-access-groups</key>
  <array>
    <!-- Do not use LBDWT733YM.* here -->
    <string>LBDWT733YM.com.sidra.test</string>
  </array>
</dict></plist>
EOF
    sed -i '' 's/bad\.entitlements/comment.entitlements/' "$MAC_APP_DIR/sidra.toml"
    (cd "$MAC_APP_DIR" && "$ABS_SIDRA_BIN" build --target macos-app --runtime "$ABS_SIDRA_RT")
    echo "PASS [apple_comment_entitlements_ok]: XML comment with wildcard ignored cleanly"
    PASS=$((PASS + 1))

    # Verify XML entity wildcard `&#42;` is decoded and rejected, while empty `<array/>` + unrelated key wildcard passes
    cat > "$MAC_APP_DIR/entity.entitlements" << 'EOF'
<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0"><dict>
  <key>keychain-access-groups</key>
  <array><string>LBDWT733YM.&#42;</string></array>
</dict></plist>
EOF
    sed -i '' 's/comment\.entitlements/entity.entitlements/' "$MAC_APP_DIR/sidra.toml"
    ENT_ENT_OUT=$( (cd "$MAC_APP_DIR" && "$ABS_SIDRA_BIN" build --target macos-app --runtime "$ABS_SIDRA_RT") 2>&1 || true )
    if (cd "$MAC_APP_DIR" && "$ABS_SIDRA_BIN" build --target macos-app --runtime "$ABS_SIDRA_RT") >/dev/null 2>&1 || ! echo "$ENT_ENT_OUT" | grep -q -- "-34018"; then
        echo "FAIL [apple_entity_wildcard_rejected]: expected XML entity wildcard rejection, got: $ENT_ENT_OUT" >&2
        exit 1
    fi
    cat > "$MAC_APP_DIR/empty_arr.entitlements" << 'EOF'
<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0"><dict>
  <key>keychain-access-groups</key>
  <array/>
  <key>com.example.other</key>
  <array><string>com.example.*</string></array>
</dict></plist>
EOF
    sed -i '' 's/entity\.entitlements/empty_arr.entitlements/' "$MAC_APP_DIR/sidra.toml"
    (cd "$MAC_APP_DIR" && "$ABS_SIDRA_BIN" build --target macos-app --runtime "$ABS_SIDRA_RT")
    echo "PASS [apple_plutil_entitlements_edges]: XML entity wildcard rejected & empty keychain array with unrelated wildcard allowed"
    PASS=$((PASS + 1))

    # Also verify pure-Sidra iOS Simulator `.appex` extension packaging when iOS sim runtime is built
    if [ -f "build/libsidra_runtime_ios_sim.a" ]; then
        ABS_IOS_SIM_RT="$(pwd)/build/libsidra_runtime_ios_sim.a"
        IOS_EXT_DIR="$TMP_DIR/pure_ios_ext"
        mkdir -p "$IOS_EXT_DIR/src"
        cat > "$IOS_EXT_DIR/sidra.toml" << 'EOF'
name = "pure_ios_ext"
version = "0.1.0"
entry = "src/main.sdr"

[target.ios]
bundle_id       = "com.sidra.test.keyboard"
bundle_name     = "SidraKeyboard"
min_os          = "16.0"
frameworks      = ["Foundation", "UIKit"]
link_flags      = ["-lobjc"]
is_extension    = true
extension_point = "com.apple.keyboard-service"
principal_class = "SidraKeyboardController"
codesign        = "-"
EOF
        cat > "$IOS_EXT_DIR/src/main.sdr" << 'EOF'
use std.option.{Option, Some, None}
extern "objc_getClass" def objcGetClass(name: String): Ptr
extern "objc_allocateClassPair" def objcAllocClass(sup: Ptr, name: String, extra: Int64): Option Ptr
extern "objc_registerClassPair" def objcRegClass(cls: Ptr): Void

extern init def registerKeyboardController(): Void = {
    let sup = objcGetClass("UIInputViewController");
    match objcAllocClass(sup, "SidraKeyboardController", intToI64(0)) {
        Some(cls) -> objcRegClass(cls),
        None -> (),
    }
}
EOF
        (cd "$IOS_EXT_DIR" && "$ABS_SIDRA_BIN" build --target ios-sim-app --runtime "$ABS_IOS_SIM_RT")
        EXT_BUNDLE="$IOS_EXT_DIR/build/SidraKeyboard.appex"
        if [ ! -f "$EXT_BUNDLE/Info.plist" ] || [ ! -x "$EXT_BUNDLE/SidraKeyboard" ]; then
            echo "FAIL [ios_sim_appex_bundle]: missing Info.plist or binary in $EXT_BUNDLE" >&2
            exit 1
        fi
        plutil -lint "$EXT_BUNDLE/Info.plist" >/dev/null
        if ! grep -q "SidraKeyboardController" "$EXT_BUNDLE/Info.plist" || ! grep -q "com.apple.keyboard-service" "$EXT_BUNDLE/Info.plist"; then
            echo "FAIL [ios_sim_appex_plist]: missing NSExtensionPrincipalClass or NSExtensionPointIdentifier in Info.plist" >&2
            exit 1
        fi
        echo "PASS [ios_sim_appex_bundle]: pure Sidra iOS Simulator .appex extension with extern init UIInputViewController subclass built and signed!"
        PASS=$((PASS + 1))
    fi
fi

# 36. Radix/Separator Literals (`0x`/`0o`/`0b`/`_`), `sys.fs` Atomic Writes, `sys.proc` Subprocesses, `toml.patch`, & `sidra.local.toml` Target Overrides
cat > "$TMP_DIR/t36_sys_and_toml.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.str.{intToStr, strStartsWith}
use sys.fs.{
    readFile, writeFileAtomic, writeFileAtomicMode, renameFile, chmod, fileMtimeMs
}
use sys.proc.{
    Stdio, Null, Piped, EnvMode, ReplaceEnv, Signal, SigTerm,
    ExitStatus, Exited, Signaled, Output,
    command, cmdCwd, cmdEnv, cmdEnvMode, cmdStdio, cmdOwnGroup,
    spawn, childWait, childSignal, childStdin, childStdout, pipeWrite, pipeClose, pipeReadAll,
    run, runTimeout
}

def hasSubstr(hay: String, needle: String): Bool = {
    let hl = strLen(hay);
    let nl = strLen(needle);
    if (nl == 0) true
    else if (nl > hl) false
    else {
        let limit = hl - nl;
        let i = cellNew(0);
        let found = cellNew(false);
        while (cellGet(i) <= limit && !cellGet(found)) {
            let cur = cellGet(i);
            if (strStartsWith(strSlice(hay, cur, cur + nl), needle)) {
                cellSet(found, true)
            } else {
                cellSet(i, cur + 1)
            }
        };
        cellGet(found)
    }
}

def classifyMode(m: Int): String = match m {
    0o600 -> "priv",
    0o755 -> "exec",
    -0x80 -> "neg128",
    _ -> "other",
}

def main(): Result Void String = {
    // 1. Radix & `_`-separated numeric literals + pattern matching
    let hexMask = 0x_DEAD_BEEF;
    let hi16 = (hexMask >>> 16) & 0xFFFF;
    let octPerm = 0o600;
    let binBits = 0b_1010_0101;
    let decSep = 1_000_000;
    let minI32 = -0x8000_0000;
    let fltSep = 1_000.25_0 + 1.5e1_0 - 1.5e10;
    let patRes = classifyMode(0o600) + ":" + classifyMode(0o755) + ":" + classifyMode(-0x80);

    // 2. `sys.fs`: atomic write with explicit 0o600, mode preservation on overwrite, chmod, rename, mtime
    let baseDir = sysArgv(1);
    let secretPath = baseDir + "/secret.toml";
    let movedPath = baseDir + "/secret_moved.toml";
    writeFileAtomicMode(secretPath, "token = 1\n", 0o600)?;
    writeFileAtomic(secretPath, "token = 2\n")?;
    let secretText = readFile(secretPath)?;
    let mtime = fileMtimeMs(secretPath)?;
    let execPath = baseDir + "/script.sh";
    writeFileAtomic(execPath, "#!/bin/sh\nexit 0\n")?;
    chmod(execPath, 0o755)?;
    renameFile(secretPath, movedPath)?;
    let movedText = readFile(movedPath)?;

    // 3. `sys.proc`:
    // 3a. `run` with `cmdCwd`, `OverrideEnv`, empty arg `""`, and >128KB simultaneous stdout+stderr (no deadlock!)
    let pyDual =
        "import os, sys; "
        + "a1 = sys.argv[1]; a2 = sys.argv[2]; "
        + "cwd_base = os.path.basename(os.getcwd()); "
        + "ev = os.environ.get('SDR_TEST_VAR', ''); "
        + "sys.stdout.write(cwd_base + '|' + str(len(a1)) + '|' + a2 + '|' + ev + '|'); "
        + " chunk = 'O' * 4096; echunk = 'E' * 4096;\n"
        + "for _ in range(36):\n"
        + "    sys.stdout.write(chunk); sys.stdout.flush()\n"
        + "    sys.stderr.write(echunk); sys.stderr.flush()\n";
    let pyBin = match sys.env.getEnv("SIDRA_TEST_PYTHON") {
        Some(p) if (strLen(p) > 0) -> p,
        _ -> "python3",
    };
    let cmd1 = cmdEnv(cmdCwd(command(pyBin, ["-c", pyDual, "", "arg2"]), baseDir), [("SDR_TEST_VAR", "override_val")]);
    let out1 = run(cmd1)?;
    let dualOk =
        out1.status == Exited(0)
        && strLen(out1.stderr) == 147456
        && hasSubstr(out1.stdout, "t36_work|0|arg2|override_val|")
        && strLen(out1.stdout) > 147456;

    // 3b. `ReplaceEnv` clean environment check
    let outClean = run(cmdEnvMode(
        command(pyBin, ["-c", "import os; print(os.environ.get('ONLY_KEY','') + ':' + str(len(os.environ)))"]),
        ReplaceEnv([("ONLY_KEY", "pure")])
    ))?;

    // 3c. Streaming `spawn` + `stdin` pipe write + `stdout` read + `childWait`
    let catChild = spawn(cmdStdio(command("cat", []), Piped, Piped, Null))?;
    let pipeOut = match (childStdin(catChild), childStdout(catChild)) {
        (Some(pin), Some(pout)) -> {
            pipeWrite(pin, "hello-sidra-pipe")?;
            pipeClose(pin);
            pipeReadAll(pout)?
        },
        _ -> "missing_pipes",
    };
    let catSt = childWait(catChild)?;

    // 3d. `runTimeout` killing entire process group cleanly (`Ok(None)`)
    let toRes = runTimeout(command("sh", ["-c", "sleep 30"]), 80)?;
    let timeoutOk = match toRes {
        None -> true,
        Some(_) -> false,
    };

    // 3e. `childSignal` with `SigTerm`
    let sigChild = spawn(cmdOwnGroup(cmdStdio(command("sleep", ["30"]), Null, Null, Null), true))?;
    childSignal(sigChild, SigTerm)?;
    let sigSt = childWait(sigChild)?;
    let sigOk = sigSt == Signaled(15);

    printLn(
        intToStr(hi16) + "|"
        + intToStr(octPerm) + "|"
        + intToStr(binBits) + "|"
        + intToStr(decSep) + "|"
        + (if (minI32 == -2147483647 - 1) "minOk" else "minBad") + "|"
        + intToStr(floatToInt(fltSep * 4.0)) + "|"
        + patRes + "|"
        + (if (secretText == "token = 2\n" && movedText == "token = 2\n" && mtime > intToI64(0)) "fsOk" else "fsBad") + "|"
        + (if (dualOk) "dualOk" else "dualBad") + "|"
        + (if (hasSubstr(outClean.stdout, "pure:")) "envOk" else "envBad") + "|"
        + pipeOut + ":" + (if (catSt == Exited(0)) "0" else "1") + "|"
        + (if (timeoutOk && sigOk) "sigToOk" else "sigToBad")
    );
    Ok(())
}
EOF
mkdir -p "$TMP_DIR/t36_work"
"$SIDRA_BIN" -o "$TMP_DIR/t36_sys_and_toml" "$TMP_DIR/t36_sys_and_toml.sdr"
T36_OUT="$("$TMP_DIR/t36_sys_and_toml" "$TMP_DIR/t36_work")"
assert_eq "literals_sysfs_sysproc" "57005|384|165|1000000|minOk|4001|priv:exec:neg128|fsOk|dualOk|envOk|hello-sidra-pipe:0|sigToOk" "$T36_OUT"

cat > "$TMP_DIR/t36_toml_patch.sdr" << 'EOF'
use std.result.{Result, Ok, Err}
use std.str.strContains
use std.codec.{Value, VBool, VInt, VFloat, VStr, VArr, VObj}
use toml.{parse as tomlParse, patch as tomlPatch}

def main(): Result Void String = {
    let origToml =
        "# User custom header comment\n"
        + "modifiers = [\"option\"]\n\n"
        + "[layout]\n"
        + "# Keep golden ratio\n"
        + "master_ratio = 0.6 # inline note\n"
        + "obsolete_key = 99\n\n"
        + "[deps]\n"
        + "# Core UI\n"
        + "crema = { git = \"github.com/sidra-lang/crema\", version = \"0.1.0\" }\n\n"
        + "[rules.app_workspaces]\n"
        + "\"com.tencent.xinWeChat\" = \"聊天\"\n\n"
        + "[[rules.float_windows]]\n"
        + "# WeChat viewer rule\n"
        + "app = \"com.tencent.xinWeChat\"\n"
        + "titles = [\"图片\"]\n";

    let targetVal = VObj([
        ("modifiers", VArr([VStr("option"), VStr("command")])),
        ("layout", VObj([
            ("master_ratio", VFloat(0.55)),
            ("outer_gap", VInt(intToI64(8))),
        ])),
        ("deps", VObj([
            ("crema", VObj([("git", VStr("github.com/sidra-lang/crema")), ("version", VStr("0.2.0"))])),
            ("objc", VObj([("git", VStr("github.com/sidra-lang/objc.sdr")), ("version", VStr("0.1.0"))])),
        ])),
        ("rules", VObj([
            ("app_workspaces", VObj([
                ("com.tencent.xinWeChat", VStr("聊天")),
            ])),
            ("float_windows", VArr([
                VObj([("app", VStr("com.tencent.xinWeChat")), ("titles", VArr([VStr("图片"), VStr("视频")]))]),
                VObj([("app", VStr("com.apple.Finder")), ("titles", VArr([VStr("简介")]))]),
            ])),
        ])),
        ("extra", VObj([("enabled", VBool(true))])),
    ]);

    let patchedToml = tomlPatch(origToml, targetVal)?;
    let reparsed = tomlParse(patchedToml)?;
    let commentsKept =
        strContains(patchedToml, "# User custom header comment")
        && strContains(patchedToml, "# Keep golden ratio")
        && strContains(patchedToml, "master_ratio = 0.55 # inline note")
        && strContains(patchedToml, "# Core UI")
        && strContains(patchedToml, "# WeChat viewer rule")
        && !strContains(patchedToml, "obsolete_key");
    let idempToml = tomlPatch(patchedToml, reparsed)?;
    printLn(if (commentsKept && (idempToml == patchedToml)) "tomlPatchOk" else "tomlPatchBad");
    Ok(())
}
EOF
"$SIDRA_BIN" --pkg "toml=$TOML_PKG_SRC" --pkg "parsec=$PARSEC_PKG_SRC" --dep "toml:parsec=parsec" -o "$TMP_DIR/t36_toml_patch" "$TMP_DIR/t36_toml_patch.sdr"
assert_eq "pkg_toml_patch" "tomlPatchOk" "$("$TMP_DIR/t36_toml_patch")"

# Verify exact POSIX file modes on disk (0o600 preserved across writeFileAtomic + rename, and 0o755 via chmod)
if [ "$IS_WIN" = "0" ]; then
    MODES_OUT="$("$PYTHON" - "$TMP_DIR/t36_work/secret_moved.toml" "$TMP_DIR/t36_work/script.sh" << 'PY'
import os, sys
m1 = oct(os.stat(sys.argv[1]).st_mode & 0o777)
m2 = oct(os.stat(sys.argv[2]).st_mode & 0o777)
print(f"{m1}|{m2}")
PY
)"
    assert_eq "sysfs_atomic_mode_and_chmod_bits" "0o600|0o755" "$MODES_OUT"
fi

# Negative lex/parse checks for malformed radix & separator literals
for bad_lit in "0x" "0o78" "0b102" "123_" "0x1_0000_0000_0000_0000" "0x1_0000_0000i32"; do
    cat > "$TMP_DIR/t36_bad_lit.sdr" << EOF
def main(): Int = $bad_lit
EOF
    if "$SIDRA_BIN" check "$TMP_DIR/t36_bad_lit.sdr" >/dev/null 2>&1; then
        echo "FAIL [bad_numeric_literal]: '$bad_lit' should be rejected" >&2
        exit 1
    fi
done

# Verify `sidra add` / `sidra remove` comment preservation & `sidra.local.toml` `[target.*]` overrides
LOCAL_OVR_PROJ="$TMP_DIR/t36_local_ovr"
mkdir -p "$LOCAL_OVR_PROJ/src" "$LOCAL_OVR_PROJ/native" "$TMP_DIR/t36_dep_lib/src"
cat > "$TMP_DIR/t36_dep_lib/sidra.toml" << 'EOF'
name = "t36_dep_lib"
version = "0.1.0"
EOF
cat > "$TMP_DIR/t36_dep_lib/src/t36_dep_lib.sdr" << 'EOF'
pub def bonus(): Int = 0x2A
EOF
cat > "$LOCAL_OVR_PROJ/native/val.c" << 'EOF'
#include <stdint.h>
#ifndef LOCAL_OVR_NUM
#define LOCAL_OVR_NUM 0
#endif
int32_t c_local_ovr_num(void) { return LOCAL_OVR_NUM; }
EOF
cat > "$LOCAL_OVR_PROJ/sidra.toml" << 'EOF'
# Top project comment preserved across sidra add/remove
name = "t36_local_ovr"
version = "0.1.0"

[target.native]
# Native C helper comment
c_sources = ["native/val.c"]
EOF
cat > "$LOCAL_OVR_PROJ/sidra.local.toml" << 'EOF'
[target.native]
c_flags = ["-DLOCAL_OVR_NUM=777"]
EOF
cat > "$LOCAL_OVR_PROJ/src/main.sdr" << 'EOF'
use std.str.intToStr
use t36_dep_lib.bonus

extern "c_local_ovr_num" def localNum(): Int

def main(): Void = printLn(intToStr(localNum() + bonus()))
EOF
ABS_SIDRA_36="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT_36="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
(cd "$LOCAL_OVR_PROJ" && "$ABS_SIDRA_36" add --path "$TMP_DIR/t36_dep_lib" --as t36_dep_lib >/dev/null)
if ! grep -q "# Top project comment preserved" "$LOCAL_OVR_PROJ/sidra.toml" || ! grep -q "# Native C helper comment" "$LOCAL_OVR_PROJ/sidra.toml"; then
    echo "FAIL [sidra_add_preserves_comments]: comments lost in sidra.toml after sidra add" >&2
    exit 1
fi
T36_PROJ_BIN="$(cd "$LOCAL_OVR_PROJ" && "$ABS_SIDRA_36" build --runtime "$ABS_RT_36" >/dev/null && ./build/t36_local_ovr)"
assert_eq "sidra_local_toml_target_override" "819" "$T36_PROJ_BIN"
(cd "$LOCAL_OVR_PROJ" && "$ABS_SIDRA_36" remove t36_dep_lib >/dev/null)
if ! grep -q "# Top project comment preserved" "$LOCAL_OVR_PROJ/sidra.toml" || grep -q "t36_dep_lib" "$LOCAL_OVR_PROJ/sidra.toml"; then
    echo "FAIL [sidra_remove_preserves_comments]: comments lost or dep remained after sidra remove" >&2
    exit 1
fi
echo "PASS [syslib_literals_toml_patch]: 0x/0o/0b/_ literals, sys.fs atomic writes, sys.proc poll/timeout/signals, toml.patch, & sidra.local.toml verified"
PASS=$((PASS + 1))

# 38. DWARF Debug Info (`-g` / `--debug`, `-O0`, LLVM 20 verifier, macOS dSYM / Linux ELF, LLDB + sidra_lldb.py)
cat > "$TMP_DIR/t37_dwarf.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.str.intToStr
use std.vec.{Vec, vecNew, vecPush, vecLen}

data Pair {
    MkPair { px: Int, py: Int },
}

data Shape {
    Circle(Int),
    Rect(Int, Int),
}

def makeAdder(base: Int): Int -> Int = {
    let offset = base + 1;
    (x: Int) -> x + offset
}

def fact(n: Int): Int = {
    if (n <= 1) 1
    else {
        let sub = fact(n - 1);
        n * sub
    }
}

def shapeArea(sh: Shape): Int = match sh {
    Circle(r) -> r * r,
    Rect(w, h) -> {
        let area = w * h;
        area
    },
}

def inspectAll(
    p: Pair,
    s: String,
    sh: Shape,
    v: Vec Int,
    vp: Vec (Int, Int),
    optSome: Option Int,
    optNone: Option Int,
    xs: List Int,
    resOpt: Result Int (Option String)
): Int = {
    let f = makeAdder(10);
    let y = f(5);
    let n = vecLen(v) + vecLen(vp);
    let f4 = fact(4);
    let (da, db) = (11, 22);
    let a = shapeArea(Rect(3, 4));
    let _ = (optSome, optNone, xs, resOpt);
    p.px + p.py + y + n + f4 + da + db + a
}

def main(): Void = {
    let p = MkPair { px: 10, py: 20 };
    let msg = "hello sidra";
    let sh = Circle(7);
    let v = vecNew();
    vecPush(v, 4294967297);
    vecPush(v, 200);
    vecPush(v, 300);
    let vp: Vec (Int, Int) = vecNew();
    vecPush(vp, (1, 2));
    vecPush(vp, (3, 4));
    let resOpt: Result Int (Option String) = Ok(42);
    let ans = inspectAll(p, msg, sh, v, vp, Some(42), None, [4294967297, 2, 3], resOpt);
    printLn(msg + ":" + intToStr(ans))
}
EOF
"$SIDRA_BIN" -e -o "$TMP_DIR/t37_nodbg.ll" "$TMP_DIR/t37_dwarf.sdr"
if grep -q "!DICompileUnit" "$TMP_DIR/t37_nodbg.ll"; then
    echo "FAIL [dwarf_opt_in]: unexpected DWARF metadata emitted without -g" >&2
    exit 1
fi
"$SIDRA_BIN" -g -e -o "$TMP_DIR/t37_dbg.ll" "$TMP_DIR/t37_dwarf.sdr"
for tok in "!DICompileUnit" "!DISubprogram" "!DILocation" "@llvm.dbg.declare" "!DILocalVariable"; do
    if ! grep -q "$tok" "$TMP_DIR/t37_dbg.ll"; then
        echo "FAIL [dwarf_ir_metadata]: missing $tok in -g IR" >&2
        exit 1
    fi
done
OPT_BIN=""
for cand in /opt/homebrew/opt/llvm@20/bin/opt /opt/homebrew/opt/llvm/bin/opt /usr/lib/llvm-20/bin/opt opt-20 opt; do
    if command -v "$cand" >/dev/null 2>&1; then
        OPT_BIN="$cand"
        break
    fi
done
if [ -n "$OPT_BIN" ]; then
    "$OPT_BIN" -passes=verify -disable-output "$TMP_DIR/t37_dbg.ll"
fi
"$SIDRA_BIN" -g --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t37_dwarf" "$TMP_DIR/t37_dwarf.sdr"
assert_eq "dwarf_debug_run" "hello sidra:120" "$("$TMP_DIR/t37_dwarf")"
if [ "$UNAME_S" = "Darwin" ] && [ ! -d "$TMP_DIR/t37_dwarf.dSYM" ]; then
    echo "FAIL [dwarf_macos_dsym]: expected $TMP_DIR/t37_dwarf.dSYM to be generated" >&2
    exit 1
fi
"$SIDRA_BIN" -g -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t37_dwarf_o2" "$TMP_DIR/t37_dwarf.sdr"
assert_eq "dwarf_debug_o2_run" "hello sidra:120" "$("$TMP_DIR/t37_dwarf_o2")"
assert_eq "dwarf_sidra_run_g" "hello sidra:120" "$("$SIDRA_BIN" run -g --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t37_dwarf.sdr")"
if [ "$IS_WIN" = "0" ] && command -v lldb >/dev/null 2>&1; then
    LLDB_SCRIPT_PATH="$(pwd)/tools/sidra_lldb.py"
    LLDB_OUT="$(lldb -b \
        -o "command script import $LLDB_SCRIPT_PATH" \
        -o "b t37_dwarf.sdr:17" \
        -o "b t37_dwarf.sdr:24" \
        -o "b t37_dwarf.sdr:32" \
        -o "b t37_dwarf.sdr:54" \
        -o "run" \
        -o "frame variable" \
        -o "c" \
        -o "frame variable" \
        -o "c" \
        -o "bt" \
        -o "frame variable" \
        -o "c" \
        -o "c" \
        -o "c" \
        -o "frame variable" \
        -o "c" \
        -o "frame variable" \
        "$TMP_DIR/t37_dwarf" 2>&1 || true)"
    for needle in \
        "t37_dwarf.sdr:24" \
        "t37_dwarf.sdr:32" \
        "t37_dwarf.sdr:54" \
        "(long) offset = 11" \
        "(long) x = 5" \
        "(long) w = 3" \
        "(long) h = 4" \
        "(long) da = 11" \
        "(long) db = 22" \
        "px = 10, py = 20" \
        "\"hello sidra\"" \
        "Vec(len=3) [4294967297, 200, 300]" \
        "Vec(len=2) [(1, 2), (3, 4)]" \
        "Shape(tag=0, payload=7)" \
        "optSome = Some(42)" \
        "Some(42)" \
        "optNone = None" \
        "None" \
        "[4294967297, 2, 3]" \
        "tag=0, payload=42"; do
        if ! printf "%s" "$LLDB_OUT" | grep -Fq "$needle"; then
            echo "FAIL [dwarf_lldb_e2e]: missing '$needle' in LLDB output:" >&2
            printf "%s\n" "$LLDB_OUT" >&2
            exit 1
        fi
    done
    if printf "%s" "$LLDB_OUT" | grep "resOpt = " | grep -Fq "= None"; then
        echo "FAIL [dwarf_lldb_e2e]: Result Int (Option String) misidentified as None!" >&2
        printf "%s\n" "$LLDB_OUT" >&2
        exit 1
    fi
    echo "PASS [dwarf_lldb_e2e]: LLDB breakpoints, recursive bt, closure captures, match PatVar bindings, Vec(Int,Int), Option/List/Result/Shape formatters verified"
    PASS=$((PASS + 1))
else
    echo "PASS [dwarf_ir_and_build]: DWARF IR metadata and debug build verified (lldb not installed)"
    PASS=$((PASS + 1))
fi

# 38b. Verify single-file vs project-mode (`sidra build -g -c`) DWARF section parity
NAT_DBG_PROJ="$TMP_DIR/t38_nat_dbg"
mkdir -p "$NAT_DBG_PROJ/src"
cat > "$NAT_DBG_PROJ/sidra.toml" << 'EOF'
name = "t38_nat_dbg"
version = "0.1.0"
EOF
cat > "$NAT_DBG_PROJ/src/main.sdr" << 'EOF'
pub def addOne(x: Int): Int = x + 1
def main(): Void = { let _ = addOne(41); () }
EOF
ABS_SIDRA_38="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
"$ABS_SIDRA_38" -g -c -o "$TMP_DIR/t38_single.o" "$NAT_DBG_PROJ/src/main.sdr"
(cd "$NAT_DBG_PROJ" && "$ABS_SIDRA_38" build -g -c -o "$TMP_DIR/t38_proj.o")
for nobj in "$TMP_DIR/t38_single.o" "$TMP_DIR/t38_proj.o"; do
    if ! grep -aq "debug_info" "$nobj" || ! grep -aq "debug_line" "$nobj"; then
        echo "FAIL [dwarf_obj_parity]: missing .debug_info/.debug_line in $nobj" >&2
        exit 1
    fi
done
echo "PASS [dwarf_obj_parity]: single-file and project-mode sidra build -g -c both emit .debug_info/.debug_line"
PASS=$((PASS + 1))

# 37. Incremental Multi-CGU Build, Content-Addressed `.o` Cache Hit/Invalidation, `c_sources` Cache & `--opt`/`--dev`/`--release`/`--single-cgu`
INC_PROJ="$TMP_DIR/t37_inc_cgu"
mkdir -p "$INC_PROJ/src" "$INC_PROJ/native" "$INC_PROJ/vendor"
T37_ORIG_CACHE_DIR="${SIDRA_CACHE_DIR:-}"
export SIDRA_CACHE_DIR="$INC_PROJ/build/cache"
cat > "$INC_PROJ/sidra.toml" << 'EOF'
name = "t37_inc_cgu"
version = "0.1.0"

[target.native]
c_sources = ["native/helper.c"]
c_flags = ["-isystem", "vendor"]
EOF
cat > "$INC_PROJ/vendor/sysval.h" << 'EOF'
#define VENDOR_SYS_BONUS 0
EOF
cat > "$INC_PROJ/native/cost\$us.def" << 'EOF'
0
EOF
cat > "$INC_PROJ/native/num.def" << 'EOF'
100
EOF
cat > "$INC_PROJ/native/helper.c" << 'EOF'
#include <stdint.h>
#include <sysval.h>
int32_t c_inc_bonus(void) {
    int32_t a =
#include "num.def"
    ;
    int32_t b =
#include "cost$us.def"
    ;
    return a + b + VENDOR_SYS_BONUS;
}
EOF
cat > "$INC_PROJ/src/types.sdr" << 'EOF'
pub data Pair {
    MkPair { a: Int, b: Int },
}
pub def pairSum(p: Pair): Int = p.a + p.b
pub def pairDiff(p: Pair): Int = p.a - p.b
pub def pairProd(p: Pair): Int = p.a * p.b
pub def pairScale(p: Pair, k: Int): Pair = MkPair { a: p.a * k, b: p.b * k }
pub def pairSwap(p: Pair): Pair = MkPair { a: p.b, b: p.a }
EOF
cat > "$INC_PROJ/src/mod_a.sdr" << 'EOF'
use types.{Pair, MkPair, pairSum, pairScale}
pub def a1(x: Int): Int = x + 1
pub def a2(x: Int): Int = a1(x) + 2
pub def a3(x: Int): Int = a2(x) + 3
pub def a4(x: Int): Int = a3(x) + 4
pub def a5(p: Pair): Int = pairSum(pairScale(p, 2)) + a4(0)
EOF
cat > "$INC_PROJ/src/mod_b.sdr" << 'EOF'
use types.{Pair, MkPair, pairSum, pairDiff, pairProd, pairSwap}
pub def b1(x: Int): Int = x + 10
pub def b2(x: Int): Int = b1(x) + 20
pub def b3(x: Int): Int = b2(x) + 30
pub def b4(x: Int): Int = b3(x) + 40
pub def b5(p: Pair): Int = pairSum(pairSwap(p)) + pairDiff(p) + pairProd(p) + b4(0)
EOF
cat > "$INC_PROJ/src/main.sdr" << 'EOF'
use std.str.intToStr
use types.{Pair, MkPair}
use mod_a.a5
use mod_b.b5

extern "c_inc_bonus" def cBonus(): Int

pub def m1(x: Int): Int = x + 1
pub def m2(x: Int): Int = m1(x) + 1
pub def m3(x: Int): Int = m2(x) + 1

def main(): Void = {
    let p = MkPair { a: 5, b: 3 };
    printLn(intToStr(a5(p) + b5(p) + cBonus() + m3(0)))
}
EOF
ABS_SIDRA_37="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT_37="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"

# 37a. Cold --dev (-O0) multi-CGU build
T37_COLD_LOG="$(cd "$INC_PROJ" && SIDRA_CACHE_STATS=1 "$ABS_SIDRA_37" build --dev --runtime "$ABS_RT_37" 2>&1)"
assert_eq "inc_cgu_cold_dev_output" "254" "$("$INC_PROJ/build/t37_inc_cgu")"
if ! echo "$T37_COLD_LOG" | grep -q "cgu_hit=0 " || ! echo "$T37_COLD_LOG" | grep -q "native_miss=1 " || ! echo "$T37_COLD_LOG" | grep -q "opt=-O0"; then
    echo "FAIL [inc_cgu_cold_stats]: unexpected stats: $T37_COLD_LOG" >&2
    exit 1
fi

# 37b. Warm unchanged repeat build -> whole-project cache hit
T37_WARM_LOG="$(cd "$INC_PROJ" && SIDRA_CACHE_STATS=1 "$ABS_SIDRA_37" build --dev --runtime "$ABS_RT_37" 2>&1)"
if ! echo "$T37_WARM_LOG" | grep -q "project_hit=1"; then
    echo "FAIL [inc_cgu_project_hit]: expected project_hit=1, got: $T37_WARM_LOG" >&2
    exit 1
fi

# 37c. Edit single module body (mod_a.sdr) -> only 1 CGU misses, all others + native C .o hit cache
cat > "$INC_PROJ/src/mod_a.sdr" << 'EOF'
use types.{Pair, MkPair, pairSum, pairScale}
pub def a1(x: Int): Int = x + 11
pub def a2(x: Int): Int = a1(x) + 2
pub def a3(x: Int): Int = a2(x) + 3
pub def a4(x: Int): Int = a3(x) + 4
pub def a5(p: Pair): Int = pairSum(pairScale(p, 2)) + a4(0)
EOF
T37_MODA_LOG="$(cd "$INC_PROJ" && SIDRA_CACHE_STATS=1 "$ABS_SIDRA_37" build --dev --runtime "$ABS_RT_37" 2>&1)"
assert_eq "inc_cgu_edit_mod_a_output" "264" "$("$INC_PROJ/build/t37_inc_cgu")"
if ! echo "$T37_MODA_LOG" | grep -q "cgu_miss=1 " || ! echo "$T37_MODA_LOG" | grep -q "native_hit=1 " || ! echo "$T37_MODA_LOG" | grep -q "native_miss=0 "; then
    echo "FAIL [inc_cgu_edit_mod_a_stats]: expected cgu_miss=1 & native_hit=1, got: $T37_MODA_LOG" >&2
    exit 1
fi

# 37d. Edit non-.h C `#include "num.def"`, `-isystem vendor/sysval.h`, & `cost$us.def` (`$$` in `.d`), plus no-.d wrapper fallback
cat > "$INC_PROJ/native/num.def" << 'EOF'
200
EOF
T37_C_LOG="$(cd "$INC_PROJ" && SIDRA_CACHE_STATS=1 "$ABS_SIDRA_37" build --dev --runtime "$ABS_RT_37" 2>&1)"
assert_eq "inc_cgu_edit_c_def_include_output" "364" "$("$INC_PROJ/build/t37_inc_cgu")"
if ! echo "$T37_C_LOG" | grep -q "cgu_miss=0 " || ! echo "$T37_C_LOG" | grep -q "native_miss=1 "; then
    echo "FAIL [inc_cgu_edit_c_def_stats]: expected cgu_miss=0 & native_miss=1 on num.def edit, got: $T37_C_LOG" >&2
    exit 1
fi
cat > "$INC_PROJ/vendor/sysval.h" << 'EOF'
#define VENDOR_SYS_BONUS 5
EOF
T37_ISYS_LOG="$(cd "$INC_PROJ" && SIDRA_CACHE_STATS=1 "$ABS_SIDRA_37" build --dev --runtime "$ABS_RT_37" 2>&1)"
assert_eq "inc_cgu_edit_isystem_header_output" "369" "$("$INC_PROJ/build/t37_inc_cgu")"
if echo "$T37_ISYS_LOG" | grep -q "project_hit=1" || ! echo "$T37_ISYS_LOG" | grep -q "cgu_miss=0 " || ! echo "$T37_ISYS_LOG" | grep -q "native_miss=1 "; then
    echo "FAIL [inc_cgu_edit_isystem_stats]: expected -isystem edit to invalidate native & project cache, got: $T37_ISYS_LOG" >&2
    exit 1
fi
cat > "$INC_PROJ/native/cost\$us.def" << 'EOF'
7
EOF
T37_DOLLAR_LOG="$(cd "$INC_PROJ" && SIDRA_CACHE_STATS=1 "$ABS_SIDRA_37" build --dev --runtime "$ABS_RT_37" 2>&1)"
assert_eq "inc_cgu_edit_dollar_def_output" "376" "$("$INC_PROJ/build/t37_inc_cgu")"
if echo "$T37_DOLLAR_LOG" | grep -q "project_hit=1" || ! echo "$T37_DOLLAR_LOG" | grep -q "cgu_miss=0 " || ! echo "$T37_DOLLAR_LOG" | grep -q "native_miss=1 "; then
    echo "FAIL [inc_cgu_edit_dollar_def_stats]: expected cost\$us.def edit to invalidate native & project cache, got: $T37_DOLLAR_LOG" >&2
    exit 1
fi
# Wrapper named `clang` that strips `-MD -MF <file>` (produces no `.d`) must never publish C .o or project cache
if [ "$IS_WIN" = "0" ]; then
    mkdir -p "$INC_PROJ/fakebin"
    cat > "$INC_PROJ/fakebin/clang" << EOF
#!/bin/sh
out=""
skip=0
set -- "\$@"
filtered=""
for a in "\$@"; do
    if [ "\$skip" = "1" ]; then skip=0; continue; fi
    if [ "\$a" = "-MD" ] || [ "\$a" = "-MMD" ]; then continue; fi
    if [ "\$a" = "-MF" ]; then skip=1; continue; fi
    exec_args="\$exec_args \$(printf '%s' "\$a" | sed "s/'/'\\\\''/g; s/^/'/; s/\$/'/")"
done
eval "exec $CC \$exec_args"
EOF
    chmod +x "$INC_PROJ/fakebin/clang"
    (cd "$INC_PROJ" && CC="$INC_PROJ/fakebin/clang" "$ABS_SIDRA_37" build --dev --runtime "$ABS_RT_37" >/dev/null)
    assert_eq "inc_cgu_nod_wrapper_build1" "376" "$("$INC_PROJ/build/t37_inc_cgu")"
    cat > "$INC_PROJ/native/num.def" << 'EOF'
201
EOF
    T37_NOD_LOG="$(cd "$INC_PROJ" && CC="$INC_PROJ/fakebin/clang" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_37" build --dev --runtime "$ABS_RT_37" 2>&1)"
    assert_eq "inc_cgu_nod_wrapper_build2" "377" "$("$INC_PROJ/build/t37_inc_cgu")"
    if echo "$T37_NOD_LOG" | grep -q "project_hit=1" || ! echo "$T37_NOD_LOG" | grep -q "native_hit=0 "; then
        echo "FAIL [inc_cgu_nod_wrapper_cache]: no-.d wrapper must skip C .o & project cache, got: $T37_NOD_LOG" >&2
        exit 1
    fi
fi
# Reset vendor/dollar/num back so subsequent 37e arithmetic stays exact (200 + 0 + 0)
cat > "$INC_PROJ/vendor/sysval.h" << 'EOF'
#define VENDOR_SYS_BONUS 0
EOF
cat > "$INC_PROJ/native/cost\$us.def" << 'EOF'
0
EOF
cat > "$INC_PROJ/native/num.def" << 'EOF'
200
EOF

# 37e. Edit shared ADT layout in types.sdr -> dependent CGUs cleanly invalidate & recompile
cat > "$INC_PROJ/src/types.sdr" << 'EOF'
pub data Pair {
    MkPair { a: Int, b: Int, c: Int },
}
pub def pairSum(p: Pair): Int = p.a + p.b + p.c
pub def pairDiff(p: Pair): Int = p.a - p.b
pub def pairProd(p: Pair): Int = p.a * p.b
pub def pairScale(p: Pair, k: Int): Pair = MkPair { a: p.a * k, b: p.b * k, c: p.c * k }
pub def pairSwap(p: Pair): Pair = MkPair { a: p.b, b: p.a, c: p.c }
EOF
cat > "$INC_PROJ/src/main.sdr" << 'EOF'
use std.str.intToStr
use types.{Pair, MkPair}
use mod_a.a5
use mod_b.b5

extern "c_inc_bonus" def cBonus(): Int

pub def m1(x: Int): Int = x + 1
pub def m2(x: Int): Int = m1(x) + 1
pub def m3(x: Int): Int = m2(x) + 1

def main(): Void = {
    let p = MkPair { a: 5, b: 3, c: 10 };
    printLn(intToStr(a5(p) + b5(p) + cBonus() + m3(0)))
}
EOF
T37_TYPE_LOG="$(cd "$INC_PROJ" && SIDRA_CACHE_STATS=1 "$ABS_SIDRA_37" build --dev --runtime "$ABS_RT_37" 2>&1)"
assert_eq "inc_cgu_edit_type_layout_output" "394" "$("$INC_PROJ/build/t37_inc_cgu")"
if echo "$T37_TYPE_LOG" | grep -q "cgu_miss=0 "; then
    echo "FAIL [inc_cgu_edit_type_invalidation]: expected CGU invalidation on ADT layout change, got: $T37_TYPE_LOG" >&2
    exit 1
fi

# 37f. --release (-O2), --dev -> --release -> --dev round-trip (must NOT false-hit stale O2 bin), --opt=1/3, --single-cgu, --opt=9/unknown-flag rejection, `sidra run --dev script.sdr`, and `sidra check`
T37_REL_LOG="$(cd "$INC_PROJ" && SIDRA_CACHE_STATS=1 "$ABS_SIDRA_37" build --release --runtime "$ABS_RT_37" 2>&1)"
assert_eq "inc_cgu_release_output" "394" "$("$INC_PROJ/build/t37_inc_cgu")"
if ! echo "$T37_REL_LOG" | grep -q "opt=-O2"; then
    echo "FAIL [inc_cgu_release_opt]: expected opt=-O2, got: $T37_REL_LOG" >&2
    exit 1
fi
T37_RT_DEV_LOG="$(cd "$INC_PROJ" && SIDRA_CACHE_STATS=1 "$ABS_SIDRA_37" build --dev --runtime "$ABS_RT_37" 2>&1)"
assert_eq "inc_cgu_roundtrip_dev_output" "394" "$("$INC_PROJ/build/t37_inc_cgu")"
if echo "$T37_RT_DEV_LOG" | grep -q "project_hit=1"; then
    echo "FAIL [inc_cgu_roundtrip_dev_false_hit]: --dev after --release must not false-hit stale O2 binary, got: $T37_RT_DEV_LOG" >&2
    exit 1
fi
if ! echo "$T37_RT_DEV_LOG" | grep -q "cgu_miss=0 " || ! echo "$T37_RT_DEV_LOG" | grep -q "opt=-O0"; then
    echo "FAIL [inc_cgu_roundtrip_dev_relink]: expected cached -O0 CGU relink (cgu_miss=0 opt=-O0), got: $T37_RT_DEV_LOG" >&2
    exit 1
fi
T37_RT_DEV2_LOG="$(cd "$INC_PROJ" && SIDRA_CACHE_STATS=1 "$ABS_SIDRA_37" build --dev --runtime "$ABS_RT_37" 2>&1)"
if ! echo "$T37_RT_DEV2_LOG" | grep -q "project_hit=1"; then
    echo "FAIL [inc_cgu_roundtrip_dev_warm]: expected project_hit=1 on consecutive --dev, got: $T37_RT_DEV2_LOG" >&2
    exit 1
fi
T37_OPT3_LOG="$(cd "$INC_PROJ" && SIDRA_CACHE_STATS=1 "$ABS_SIDRA_37" build --opt=3 --runtime "$ABS_RT_37" 2>&1)"
assert_eq "inc_cgu_opt3_output" "394" "$("$INC_PROJ/build/t37_inc_cgu")"
if ! echo "$T37_OPT3_LOG" | grep -q "opt=-O3"; then
    echo "FAIL [inc_cgu_opt3_stats]: expected opt=-O3, got: $T37_OPT3_LOG" >&2
    exit 1
fi
T37_OPTS_LOG="$(cd "$INC_PROJ" && SIDRA_CACHE_STATS=1 "$ABS_SIDRA_37" build -Os --runtime "$ABS_RT_37" 2>&1)"
assert_eq "inc_cgu_opts_output" "394" "$("$INC_PROJ/build/t37_inc_cgu")"
if ! echo "$T37_OPTS_LOG" | grep -q "opt=-Os"; then
    echo "FAIL [inc_cgu_opts_stats]: expected opt=-Os, got: $T37_OPTS_LOG" >&2
    exit 1
fi
T37_DBG_LOG="$(cd "$INC_PROJ" && SIDRA_CACHE_STATS=1 "$ABS_SIDRA_37" build --dev -g --runtime "$ABS_RT_37" 2>&1)"
assert_eq "inc_cgu_debug_flag_output" "394" "$("$INC_PROJ/build/t37_inc_cgu")"
if echo "$T37_DBG_LOG" | grep -q "project_hit=1" || ! echo "$T37_DBG_LOG" | grep -q "cgu_hit=0 "; then
    echo "FAIL [inc_cgu_debug_cache_sep]: -g must separate CGU/project cache keys from non-debug builds, got: $T37_DBG_LOG" >&2
    exit 1
fi
if [ "$(uname -s)" = "Darwin" ]; then
    T37_DSYM_DWARF="$INC_PROJ/build/t37_inc_cgu.dSYM/Contents/Resources/DWARF/t37_inc_cgu"
    if [ ! -f "$T37_DSYM_DWARF" ]; then
        echo "FAIL [inc_cgu_dsym_created]: expected $T37_DSYM_DWARF after build --dev -g" >&2
        exit 1
    fi
    rm -f "$T37_DSYM_DWARF"
    T37_DSYM_REBUILD="$(cd "$INC_PROJ" && SIDRA_CACHE_STATS=1 "$ABS_SIDRA_37" build --dev -g --runtime "$ABS_RT_37" 2>&1)"
    if echo "$T37_DSYM_REBUILD" | grep -q "project_hit=1" || ! echo "$T37_DSYM_REBUILD" | grep -q "cgu_miss=0 "; then
        echo "FAIL [inc_cgu_dsym_restore]: deleting .dSYM DWARF must bypass project_hit and relink with cgu_miss=0, got: $T37_DSYM_REBUILD" >&2
        exit 1
    fi
    if [ ! -f "$T37_DSYM_DWARF" ]; then
        echo "FAIL [inc_cgu_dsym_restored_file]: expected $T37_DSYM_DWARF to be restored" >&2
        exit 1
    fi
    T37_DSYM_WARM="$(cd "$INC_PROJ" && SIDRA_CACHE_STATS=1 "$ABS_SIDRA_37" build --dev -g --runtime "$ABS_RT_37" 2>&1)"
    if ! echo "$T37_DSYM_WARM" | grep -q "project_hit=1"; then
        echo "FAIL [inc_cgu_dsym_warm]: expected project_hit=1 once .dSYM is present, got: $T37_DSYM_WARM" >&2
        exit 1
    fi
fi
if (cd "$INC_PROJ" && "$ABS_SIDRA_37" build --opt=9 --runtime "$ABS_RT_37" >/dev/null 2>&1); then
    echo "FAIL [inc_cgu_bad_opt9]: --opt=9 should be rejected" >&2
    exit 1
fi
if (cd "$INC_PROJ" && "$ABS_SIDRA_37" build --bogus-flag --runtime "$ABS_RT_37" >/dev/null 2>&1); then
    echo "FAIL [inc_cgu_unknown_flag]: unknown --bogus-flag on build should be rejected" >&2
    exit 1
fi
cat > "$TMP_DIR/t37_script.sdr" << 'EOF'
def main(): Void = printLn("script-dev-ok")
EOF
T37_SCR_COLD="$(SIDRA_CACHE_STATS=1 "$ABS_SIDRA_37" run --dev --no-cache --runtime "$ABS_RT_37" "$TMP_DIR/t37_script.sdr" 2>&1)"
if ! echo "$T37_SCR_COLD" | grep -q "script-dev-ok" || ! echo "$T37_SCR_COLD" | grep -q "script_hit=0 opt=-O0"; then
    echo "FAIL [inc_cgu_run_dev_nocache]: expected script-dev-ok & script_hit=0 opt=-O0, got: $T37_SCR_COLD" >&2
    exit 1
fi
T37_SCR_FILL="$(SIDRA_CACHE_STATS=1 "$ABS_SIDRA_37" run --dev --runtime "$ABS_RT_37" "$TMP_DIR/t37_script.sdr" 2>&1)"
if ! echo "$T37_SCR_FILL" | grep -q "script-dev-ok" || ! echo "$T37_SCR_FILL" | grep -q "script_hit=0 opt=-O0"; then
    echo "FAIL [inc_cgu_run_dev_fill]: expected script-dev-ok & script_hit=0 opt=-O0 after --no-cache, got: $T37_SCR_FILL" >&2
    exit 1
fi
T37_SCR_WARM="$(SIDRA_CACHE_STATS=1 "$ABS_SIDRA_37" run --dev --runtime "$ABS_RT_37" "$TMP_DIR/t37_script.sdr" 2>&1)"
if ! echo "$T37_SCR_WARM" | grep -q "script-dev-ok" || ! echo "$T37_SCR_WARM" | grep -q "script_hit=1 opt=-O0"; then
    echo "FAIL [inc_cgu_run_dev_warm]: expected script-dev-ok & script_hit=1 opt=-O0, got: $T37_SCR_WARM" >&2
    exit 1
fi
T37_SCGU_LOG="$(cd "$INC_PROJ" && SIDRA_CACHE_STATS=1 "$ABS_SIDRA_37" build --single-cgu --no-cache --runtime "$ABS_RT_37" 2>&1)"
assert_eq "inc_cgu_single_cgu_output" "394" "$("$INC_PROJ/build/t37_inc_cgu")"
if ! echo "$T37_SCGU_LOG" | grep -q "cgu_total=1 "; then
    echo "FAIL [inc_cgu_single_cgu_stats]: expected cgu_total=1, got: $T37_SCGU_LOG" >&2
    exit 1
fi
(cd "$INC_PROJ" && "$ABS_SIDRA_37" check >/dev/null)
if [ -n "$T37_ORIG_CACHE_DIR" ]; then export SIDRA_CACHE_DIR="$T37_ORIG_CACHE_DIR"; else unset SIDRA_CACHE_DIR; fi
echo "PASS [incremental_cgu_cache_and_opt]: multi-CGU parallel cache, single-module & C & ADT invalidation, --dev/--release round-trip, --opt=0..3/9, run --dev, & --single-cgu verified"
PASS=$((PASS + 1))

# --- Test 37: `sidra bench` microbenchmarking framework & `std.bench` ---
ABS_SIDRA_37="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT_37="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"

# 37a: `sidra doc std.bench` exposes polymorphic blackBox, measure, bench, BenchStats
DOC_BENCH="$("$SIDRA_BIN" doc std.bench)"
for sym in "def blackBox(" "def blackBoxBarrier(" "def measure(" "def bench(" "data BenchStats" "def formatStatsJsonInFile("; do
    if ! printf '%s\n' "$DOC_BENCH" | grep -q "$sym"; then
        echo "FAIL [bench_doc]: missing '$sym' in 'sidra doc std.bench'" >&2
        exit 1
    fi
done

# 37b: Verify polymorphic `__blackBox` emits `@sdr_bench_black_box_mem` / `@sdr_bench_black_box_void`
#      and works on primitives, Tuples, Option, and custom user `data` structs without Orphan Rule issues
cat > "$TMP_DIR/t37_blackbox.sdr" << 'EOF'
use std.bench.{blackBox, blackBoxBarrier}
use std.option.{Option, Some, None}
use std.str.{intToStr, i64ToStr, boolToStr}

data PairBox {
    x: Int,
    y: Float,
}

def pureWork(n: Int): Int = {
    let acc = cellNew(0);
    let i = cellNew(1);
    while (cellGet(i) <= n) {
        cellSet(acc, cellGet(acc) + cellGet(i));
        cellSet(i, cellGet(i) + 1)
    };
    cellGet(acc)
}

def main(): Void = {
    let a = blackBox(pureWork(100));
    let b = blackBox(intToI64(42));
    let c = blackBox(3.5);
    let d = blackBox(true);
    let s = blackBox("ok");
    let o = match blackBox(Some(7)) { Some(v) -> v, None -> 0 };
    let (t1, t2) = blackBox((11, 2.5));
    let pb = blackBox(PairBox { x: 9, y: 1.5 });
    blackBoxBarrier();
    printLn(
        intToStr(a) + "|" + i64ToStr(b) + "|" + intToStr(floatToInt(c * 2.0))
        + "|" + boolToStr(d) + "|" + s + "|" + intToStr(o)
        + "|" + intToStr(t1 + floatToInt(t2 * 2.0))
        + "|" + intToStr(pb.x + floatToInt(pb.y * 2.0))
    )
}
EOF
"$SIDRA_BIN" -e -o "$TMP_DIR/t37_blackbox.ll" "$TMP_DIR/t37_blackbox.sdr"
if ! grep -q "@sdr_bench_black_box_mem" "$TMP_DIR/t37_blackbox.ll" || ! grep -q "@sdr_bench_black_box_void" "$TMP_DIR/t37_blackbox.ll"; then
    echo "FAIL [bench_blackbox_ir]: expected @sdr_bench_black_box_mem and @sdr_bench_black_box_void in LLVM IR" >&2
    exit 1
fi
"$SIDRA_BIN" -o "$TMP_DIR/t37_blackbox" "$TMP_DIR/t37_blackbox.sdr"
T37_BB_OUT="$("$TMP_DIR/t37_blackbox")"
assert_eq "bench_blackbox_values" "5050|42|7|true|ok|7|16|12" "$T37_BB_OUT"

# 37c: Standalone single-file mode with `bench_*` functions (no `main`)
cat > "$TMP_DIR/t37_standalone_fns.sdr" << 'EOF'
use std.bench.blackBox

def sumTo(n: Int): Int = {
    let acc = cellNew(0);
    let i = cellNew(1);
    while (cellGet(i) <= n) {
        cellSet(acc, cellGet(acc) + cellGet(i));
        cellSet(i, cellGet(i) + 1)
    };
    cellGet(acc)
}

def fib(n: Int): Int = if (n <= 1) n else fib(n - 1) + fib(n - 2)

def bench_sum_1000(): Void = {
    let _ = blackBox(sumTo(blackBox(1000)));
    ()
}

def bench_fib_14(): Int = blackBox(fib(blackBox(14)))
EOF
T37_TEXT="$("$SIDRA_BIN" bench "$TMP_DIR/t37_standalone_fns.sdr" --iters 30 --warmup 2 --rounds 5 --runtime "$SIDRA_RUNTIME")"
for tok in "bench_sum_1000" "bench_fib_14" "mean:" "median:" "min:" "max:" "ops/s" "30 iters x 5 rounds"; do
    if ! printf '%s\n' "$T37_TEXT" | grep -q "$tok"; then
        echo "FAIL [bench_standalone_text]: missing '$tok' in output:" >&2
        echo "$T37_TEXT" >&2
        exit 1
    fi
done

T37_JSON="$("$SIDRA_BIN" bench "$TMP_DIR/t37_standalone_fns.sdr" --iters 30 --warmup 2 --rounds 5 --json --runtime "$SIDRA_RUNTIME")"
python3 - "$T37_JSON" << 'PY'
import json, sys
data = json.loads(sys.argv[1])
assert data["ok"] is True, data
bs = data["benchmarks"]
assert len(bs) == 2, bs
assert [b["name"] for b in bs] == ["bench_sum_1000", "bench_fib_14"], bs
for b in bs:
    assert b["iters"] == 30, b
    assert b["rounds"] == 5, b
    assert b["total_ns"] > 0, b
    assert b["min_ns"] <= b["median_ns"] <= b["max_ns"], b
    assert b["mean_ns"] > 0, b
    assert b["ops_per_sec"] > 0, b
    assert b["file"].endswith("t37_standalone_fns.sdr"), b
PY

T37_FILT_JSON="$("$SIDRA_BIN" bench "$TMP_DIR/t37_standalone_fns.sdr" fib --iters 15 --warmup 1 --rounds 3 --json --runtime "$SIDRA_RUNTIME")"
python3 - "$T37_FILT_JSON" << 'PY'
import json, sys
data = json.loads(sys.argv[1])
assert data["ok"] is True
bs = data["benchmarks"]
assert len(bs) == 1 and bs[0]["name"] == "bench_fib_14", bs
assert bs[0]["iters"] == 15 and bs[0]["rounds"] == 3, bs
PY

# 37d: Standalone script with explicit `main()` calling `std.bench.{bench, benchGroup}`
cat > "$TMP_DIR/t37_standalone_main.sdr" << 'EOF'
use std.bench.{bench, benchGroup, blackBox}

def work(n: Int): Int = {
    let s = cellNew(0);
    let i = cellNew(0);
    while (cellGet(i) < n) {
        cellSet(s, cellGet(s) + cellGet(i));
        cellSet(i, cellGet(i) + 1)
    };
    cellGet(s)
}

def main(): Void = {
    let _ = bench("custom_loop", () -> { let _ = blackBox(work(blackBox(500))); () });
    let _ = benchGroup("grp", [
        ("a", () -> { let _ = blackBox(work(blackBox(200))); () }),
        ("b", () -> { let _ = blackBox(work(blackBox(400))); () }),
    ]);
    ()
}
EOF
T37_MAIN_JSON="$("$SIDRA_BIN" bench "$TMP_DIR/t37_standalone_main.sdr" --filter grp/ --iters 20 --warmup 1 --rounds 3 --json --runtime "$SIDRA_RUNTIME")"
python3 - "$T37_MAIN_JSON" << 'PY'
import json, sys
data = json.loads(sys.argv[1])
assert data["ok"] is True
bs = data["benchmarks"]
assert [b["name"] for b in bs] == ["grp/a", "grp/b"], bs
assert all(b["iters"] == 20 and b["rounds"] == 3 for b in bs), bs
PY

# 37e: Project mode (`sidra.toml` + `src/` + `benches/*.sdr`, auto-calibrated iters)
BENCH_PROJ="$TMP_DIR/t37_bench_proj"
mkdir -p "$BENCH_PROJ/src" "$BENCH_PROJ/benches"
cat > "$BENCH_PROJ/sidra.toml" << 'EOF'
name = "t37_bench_proj"
version = "0.1.0"
EOF
cat > "$BENCH_PROJ/src/t37_bench_proj.sdr" << 'EOF'
pub def triSum(n: Int): Int = {
    let acc = cellNew(0);
    let i = cellNew(1);
    while (cellGet(i) <= n) {
        cellSet(acc, cellGet(acc) + cellGet(i));
        cellSet(i, cellGet(i) + 1)
    };
    cellGet(acc)
}
EOF
cat > "$BENCH_PROJ/benches/core_bench.sdr" << 'EOF'
use t37_bench_proj.triSum
use std.bench.blackBox

def bench_tri_sum_500(): Void = {
    let _ = blackBox(triSum(blackBox(500)));
    ()
}
EOF
T37_PROJ_JSON="$(cd "$BENCH_PROJ" && "$ABS_SIDRA_37" bench --warmup 2 --rounds 5 --json --runtime "$ABS_RT_37")"
python3 - "$T37_PROJ_JSON" << 'PY'
import json, sys
data = json.loads(sys.argv[1])
assert data["ok"] is True, data
bs = data["benchmarks"]
assert len(bs) == 1 and bs[0]["name"] == "bench_tri_sum_500", bs
assert bs[0]["iters"] >= 1 and bs[0]["rounds"] == 5, bs
assert bs[0]["mean_ns"] > 0 and bs[0]["ops_per_sec"] > 0, bs
PY

# 37f: Error diagnostics line-number alignment, negative checks & `--json` error contract
cat > "$TMP_DIR/t37_line_err.sdr" << 'EOF'
#!/usr/bin/env -S sidra bench
use std.bench.blackBox

def bench_bad_type(): Int = {
    let x: Int = "not_an_int";
    blackBox(x)
}
EOF
T37_LINE_ERR="$("$SIDRA_BIN" bench "$TMP_DIR/t37_line_err.sdr" --runtime "$SIDRA_RUNTIME" 2>&1 || true)"
if ! printf '%s\n' "$T37_LINE_ERR" | grep -q "t37_line_err.sdr:5:"; then
    echo "FAIL [bench_line_alignment]: expected exact 't37_line_err.sdr:5:' diagnostic, got:" >&2
    echo "$T37_LINE_ERR" >&2
    exit 1
fi

# Reject `bench_*` with parameters
cat > "$TMP_DIR/t37_bad_param.sdr" << 'EOF'
def bench_with_arg(n: Int): Int = n + 1
EOF
if "$SIDRA_BIN" bench "$TMP_DIR/t37_bad_param.sdr" --runtime "$SIDRA_RUNTIME" >/dev/null 2>&1; then
    echo "FAIL [bench_reject_params]: expected bench_with_arg(n) to be rejected" >&2
    exit 1
fi

# Reject mixing `bench_*` with top-level script statements
cat > "$TMP_DIR/t37_mixed_script.sdr" << 'EOF'
let top = 123
def bench_never_run(): Int = top
EOF
if "$SIDRA_BIN" bench "$TMP_DIR/t37_mixed_script.sdr" --runtime "$SIDRA_RUNTIME" >/dev/null 2>&1; then
    echo "FAIL [bench_reject_mixed_script]: expected mixed top-level let + bench_* to be rejected" >&2
    exit 1
fi

# Reject unknown compiler flags on `sidra bench` (e.g. `--target wasm-gc`) + verify `--json` error contract
T37_BAD_FLAG_JSON="$("$SIDRA_BIN" bench --target wasm-gc --json --runtime "$SIDRA_RUNTIME" 2>/dev/null || true)"
python3 - "$T37_BAD_FLAG_JSON" << 'PY'
import json, sys
data = json.loads(sys.argv[1])
assert data["ok"] is False, data
assert "unknown option" in data["error"] and "--target" in data["error"], data
PY

# 37g: Explicit `main()` printing `{progress}`, non-bench JSON, plain text, control-char bench name, and >2^31 ns stats under `--json`
cat > "$TMP_DIR/t37_progress.sdr" << 'EOF'
use std.bench.{bench, blackBox, BenchStats, formatStatsJson}
use std.buf.{bufNew, bufPushStr, bufPushByte, bufToString}

def main(): Void = {
    printLn("{progress}");
    printLn("{\"msg\":\"not_a_bench\"}");
    printLn("{\"name\":\"progress\",\"mean_ns\":01,\"ops_per_sec\":0}");
    printLn("{\"name\":\"bad_num\",\"iters\":1,\"rounds\":1,\"total_ns\":1,\"mean_ns\":-01,\"median_ns\":1,\"min_ns\":1,\"max_ns\":1,\"ops_per_sec\":1}");
    printLn("plain log line");
    let b = bufNew();
    bufPushStr(b, "ctrl_");
    bufPushByte(b, 7);
    let ctrlName = bufToString(b);
    let _ = bench("ok_bench", () -> { let _ = blackBox(1 + 2); () });
    let _ = bench(ctrlName, () -> { let _ = blackBox(3 + 4); () });
    let largeStats = BenchStats {
        name: "large_2_2s",
        iters: 1,
        rounds: 1,
        totalNs: intToI64(1000000) * intToI64(2214) + intToI64(861000),
        meanNs: 2214861000.0,
        medianNs: 2214861000.0,
        minNs: 2214861000.0,
        maxNs: 2214861000.0,
        opsPerSec: 0.451495,
    };
    printLn(formatStatsJson(largeStats));
    ()
}
EOF
T37_PROG_JSON="$("$SIDRA_BIN" bench "$TMP_DIR/t37_progress.sdr" --iters 10 --warmup 1 --rounds 2 --json --runtime "$SIDRA_RUNTIME" 2>"$TMP_DIR/t37_progress.stderr")"
python3 - "$T37_PROG_JSON" "$TMP_DIR/t37_progress.stderr" << 'PY'
import json, sys
data = json.loads(sys.argv[1])
assert data["ok"] is True, data
bs = data["benchmarks"]
assert [b["name"] for b in bs] == ["ok_bench", "ctrl_\x07", "large_2_2s"], bs
lg = bs[2]
assert lg["total_ns"] == 2214861000, lg
assert lg["mean_ns"] == 2214861000.0, lg
assert lg["median_ns"] == 2214861000.0, lg
assert lg["min_ns"] == 2214861000.0, lg
assert lg["max_ns"] == 2214861000.0, lg
stderr_text = open(sys.argv[2], encoding="utf-8").read()
assert "{progress}" in stderr_text, stderr_text
assert '{"msg":"not_a_bench"}' in stderr_text, stderr_text
assert '{"name":"progress","mean_ns":01,"ops_per_sec":0}' in stderr_text, stderr_text
assert '{"name":"bad_num","iters":1,"rounds":1,"total_ns":1,"mean_ns":-01,"median_ns":1,"min_ns":1,"max_ns":1,"ops_per_sec":1}' in stderr_text, stderr_text
assert "plain log line" in stderr_text, stderr_text
PY

# 37h: Auto-discovery in `src/` must propagate span-bearing error for parameterized `bench_bad(x)` even when valid `bench_ok` exists
MIXED_SRC_PROJ="$TMP_DIR/t37_mixed_src_proj"
mkdir -p "$MIXED_SRC_PROJ/src"
cat > "$MIXED_SRC_PROJ/sidra.toml" << 'EOF'
name = "t37_mixed_src_proj"
version = "0.1.0"
EOF
cat > "$MIXED_SRC_PROJ/src/good.sdr" << 'EOF'
def bench_ok(): Int = 42
EOF
cat > "$MIXED_SRC_PROJ/src/bad.sdr" << 'EOF'
def bench_bad(x: Int): Int = x + 1
EOF
if (cd "$MIXED_SRC_PROJ" && "$ABS_SIDRA_37" bench --iters 5 --warmup 1 --rounds 1 --runtime "$ABS_RT_37" >"$TMP_DIR/t37_mixed_src.out" 2>&1); then
    echo "FAIL [bench_src_autodiscover_param_err]: expected non-zero exit when src/ contains bench_bad(x)" >&2
    exit 1
fi
T37_MIXED_ERR="$(cat "$TMP_DIR/t37_mixed_src.out")"
if ! printf '%s\n' "$T37_MIXED_ERR" | grep -q "bad.sdr:1:" || ! printf '%s\n' "$T37_MIXED_ERR" | grep -q "bench_bad"; then
    echo "FAIL [bench_src_autodiscover_param_err]: expected span diagnostic for bad.sdr:1: bench_bad, got:" >&2
    echo "$T37_MIXED_ERR" >&2
    exit 1
fi

echo "PASS [sidra_bench]: polymorphic __blackBox, standalone/project modes, line-aligned diagnostics, & --json error contract verified"
PASS=$((PASS + 1))

# 38. `sidra fmt`: Canonical formatter, comment preservation, full syntax, idempotency, `--check` & project scan
FMT_DIR="$TMP_DIR/t38_fmt"
mkdir -p "$FMT_DIR/src/sub"
cat > "$FMT_DIR/sidra.toml" << 'EOF'
name = "t37_fmt"
version = "0.1.0"
EOF

cat > "$FMT_DIR/src/main.sdr" << 'EOF'
#!/usr/bin/env -S sidra run


// Top file comment
/// Module-level doc comment
use std.option.{ Option,Some,None }
use std.result.{Result,Ok,Err}
use std.str.{intToStr,parseInt}
use std.generic.*

/* Multi-line
   block comment */
/// Record with deriving
pub data User:Eq,Ord{
name:String,
  age:Int,
}

pub data Wrapper a(a)
pub data Pipe(Int):Eq

pub data Shape{
Circle(Int),
  Rect{w:Int,h:Int},
Empty,
}

pub type PairInt=(Int,Int)

pub concept Combinable a:Eq a{
def (<+>)(x:a,y:a):a
}

pub instance Combinable Int{
def (<+>)(x,y)=x+y
}

extern "abs" def c_abs(x:Int):Int

/// Helper with match, guards, destructuring, lambdas, `?`, radix literals & inline comments
pub def compute(
xs:List (Int,String),
u:User
):Result Int String={
let acc=cellNew(0x0A_00);// trailing comment
let (a,b)=(1_000,0o10);
let mask=0b1010_0101;
let f=(v:Int)->v*2;
let i=cellNew(0);
while(cellGet(i)<2){
cellSet(acc,cellGet(acc)+f(cellGet(i)));
cellSet(i,cellGet(i)+1)
};
let v=parseInt("42")?;
let sh=Rect{w:3,h:4};
let s=match sh{
Rect{w:rw,h:rh} if(rw>0)->rw*rh,
Rect{w:_,h:_}->0,
Circle(r)->r*r,
Empty-> -1,
};
let cond=if(a>b)(if(!false)s else 0)else -1;
Ok(cellGet(acc)+a+b+mask+v+cond+c_abs(-5)+(3<+>4)+u.age)
}

def main():Void={
let u=User{name:"Ada",age:30};
let res=match compute([(1,"a")],u){
Ok(n)->intToStr(n),
Err(e)->e,
};
printLn(res)
}
EOF

# Unformatted helper in subdirectory to verify recursive project discovery
cat > "$FMT_DIR/src/sub/helper.sdr" << 'EOF'
/// Submodule helper
pub def   addPair( p: (Int,Int) ):Int={
let (x,y)=p;
x+y   /* inline */
}
EOF

# 37a. Typecheck & run BEFORE formatting
"$SIDRA_BIN" check "$FMT_DIR/src/main.sdr" >/dev/null
"$SIDRA_BIN" -o "$FMT_DIR/before_bin" "$FMT_DIR/src/main.sdr"
BEFORE_OUT="$("$FMT_DIR/before_bin")"

# 37b. `--check` must fail (non-zero) on unformatted project
ABS_SIDRA_38="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
if (cd "$FMT_DIR" && "$ABS_SIDRA_38" fmt --check >/dev/null 2>&1); then
    echo "FAIL [sidra_fmt_check_dirty]: expected non-zero exit code on unformatted project" >&2
    exit 1
fi

# 37c. Default `sidra fmt` (project scan) formats all `.sdr` files in-place
(cd "$FMT_DIR" && "$ABS_SIDRA_38" fmt)
# `--check` must now exit 0
(cd "$FMT_DIR" && "$ABS_SIDRA_38" fmt --check)

# 37d. Idempotency: second `fmt --write` produces byte-for-byte identical files
cp "$FMT_DIR/src/main.sdr" "$FMT_DIR/main.pass1.sdr"
cp "$FMT_DIR/src/sub/helper.sdr" "$FMT_DIR/helper.pass1.sdr"
"$SIDRA_BIN" fmt --write "$FMT_DIR/src/main.sdr" "$FMT_DIR/src/sub/helper.sdr"
diff -u "$FMT_DIR/main.pass1.sdr" "$FMT_DIR/src/main.sdr"
diff -u "$FMT_DIR/helper.pass1.sdr" "$FMT_DIR/src/sub/helper.sdr"

# 37e. Verify comments, shebang, radix literals, and canonical spacing were preserved/applied
python3 - "$FMT_DIR/src/main.sdr" "$FMT_DIR/src/sub/helper.sdr" << 'PY'
import sys
main_src = open(sys.argv[1], encoding="utf-8").read()
helper_src = open(sys.argv[2], encoding="utf-8").read()
required_main = [
    "#!/usr/bin/env -S sidra run",
    "// Top file comment",
    "/// Module-level doc comment",
    "use std.option.{Option, Some, None}",
    "/* Multi-line\n   block comment */",
    "pub data User : Eq, Ord {",
    "pub data Wrapper a (a)",
    "pub data Pipe(Int) : Eq",
    "pub concept Combinable a : Eq a {",
    "    def (<+>)(x: a, y: a): a",
    "    xs: List (Int, String),",
    "): Result Int String = {",
    "    let acc = cellNew(0x0A_00); // trailing comment",
    "    let (a, b) = (1_000, 0o10);",
    "    let mask = 0b1010_0101;",
    "    let f = (v: Int) -> v * 2;",
    "    while (cellGet(i) < 2) {",
    "    let cond = if (a > b) (if (!false) s else 0) else -1;",
    "    Ok(cellGet(acc) + a + b + mask + v + cond + c_abs(-5) + (3 <+> 4) + u.age)",
]
for needle in required_main:
    assert needle in main_src, f"missing expected formatted snippet in main.sdr: {needle!r}\n---\n{main_src}"
assert "\n\n\n" not in main_src, "consecutive blank lines were not collapsed"
assert "pub def addPair(p: (Int, Int)): Int = {" in helper_src, f"unexpected helper.sdr:\n{helper_src}"
assert "x + y /* inline */" in helper_src, f"inline block comment lost in helper.sdr:\n{helper_src}"
PY

# 37f. Typecheck & run AFTER formatting — must produce identical output
"$SIDRA_BIN" check "$FMT_DIR/src/main.sdr" >/dev/null
"$SIDRA_BIN" check "$FMT_DIR/src/sub/helper.sdr" >/dev/null
"$SIDRA_BIN" -o "$FMT_DIR/after_bin" "$FMT_DIR/src/main.sdr"
AFTER_OUT="$("$FMT_DIR/after_bin")"
assert_eq "sidra_fmt_semantic_equivalence" "$BEFORE_OUT" "$AFTER_OUT"

# 37g. Syntax-broken file must be rejected without modifying the file
cat > "$FMT_DIR/broken.sdr" << 'EOF'
def broken(x: Int = {
EOF
cp "$FMT_DIR/broken.sdr" "$FMT_DIR/broken.orig.sdr"
if "$SIDRA_BIN" fmt "$FMT_DIR/broken.sdr" >/dev/null 2>&1; then
    echo "FAIL [sidra_fmt_broken_rejected]: expected non-zero exit on syntax error" >&2
    exit 1
fi
diff -u "$FMT_DIR/broken.orig.sdr" "$FMT_DIR/broken.sdr"

# 37h. P0/P1/P2 regression suite: cross-line cond unary `-2147483648`, unary chains, `inType` edge cases, braceless `let`/`if`, CLI flags & atomic chmod
cat > "$FMT_DIR/edge_cases.sdr" << 'EOF'
#!/usr/bin/env -S sidra run
use std.option.{Option, Some, None}
use std.str.intToStr

pub data Database { Database(Int64) }

pub data MultiData {
EApp(
Option (List Int),
String
),
}

pub type MultiAlias =
List (Int, String)

def minI32If(flag: Bool): Int =
if (flag)
-2147483648
else 0

def unaryChains(x: Int, b: Bool): (Int, Int, Bool, Int, Bool) =
(~ -x, - -x, ! !b, ~-x, !!b)

def constrainedRet: forall a. (Eq a) => a -> Option (List a) = (x) -> Some([x])

def inc(x: Int): Int = x + 1

def applyFn(
f: Int -> Option (List Int),
x: Int
): Option (List Int) = f(x)

def singleDefLambda(x: Int): Int = ((v: Int) -> inc(v))(x)

def crossLineRet(x: Int):
Option (List Int) = Some([x])

def blockLet(x: Int): Int = {
let y = x + 1;
y * 2
}

def inlineLetIf(flag: Bool): Int = {
let pick = if (flag) 1
else 2;
pick
}

def main(): Void = {
let m = minI32If(true);
let (u1, u2, u3, u4, u5) = unaryChains(5, true);
let _ = constrainedRet(1);
let _ = applyFn((n: Int) -> crossLineRet(n), 3);
let s = singleDefLambda(10) + blockLet(4) + inlineLetIf(false);
printLn(
intToStr(m) + "|" + intToStr(u1) + "|" + intToStr(u2) + "|"
+ (if (u3 && u5) "1" else "0") + "|" + intToStr(u4) + "|" + intToStr(s)
)
}
EOF
chmod 0755 "$FMT_DIR/edge_cases.sdr"
"$SIDRA_BIN" check "$FMT_DIR/edge_cases.sdr" >/dev/null
"$SIDRA_BIN" -o "$FMT_DIR/edge_before" "$FMT_DIR/edge_cases.sdr"
EDGE_BEFORE="$("$FMT_DIR/edge_before")"

"$SIDRA_BIN" fmt --write "$FMT_DIR/edge_cases.sdr"
"$SIDRA_BIN" fmt --check "$FMT_DIR/edge_cases.sdr"
"$SIDRA_BIN" check "$FMT_DIR/edge_cases.sdr" >/dev/null
"$SIDRA_BIN" -o "$FMT_DIR/edge_after" "$FMT_DIR/edge_cases.sdr"
EDGE_AFTER="$("$FMT_DIR/edge_after")"
assert_eq "sidra_fmt_edge_semantic_equivalence" "$EDGE_BEFORE" "$EDGE_AFTER"

python3 - "$FMT_DIR/edge_cases.sdr" << 'PY'
import os, sys
p = sys.argv[1]
src = open(p, encoding="utf-8").read()
if os.name != "nt":
    mode = oct(os.stat(p).st_mode & 0o777)
    assert mode == "0o755", f"expected 0o755 preserved via writeFileAtomic, got {mode}"
required = [
    "pub data Database { Database(Int64) }",
    "        Option (List Int),\n",
    "pub type MultiAlias =\n    List (Int, String)\n",
    "    if (flag)\n        -2147483648\n    else 0\n",
    "    (~ -x, - -x, ! !b, ~-x, !!b)\n",
    "def constrainedRet: forall a. (Eq a) => a -> Option (List a) = (x) -> Some([x])",
    "    f: Int -> Option (List Int),\n",
    "def singleDefLambda(x: Int): Int = ((v: Int) -> inc(v))(x)",
    "def crossLineRet(x: Int):\n    Option (List Int) = Some([x])\n",
    "def blockLet(x: Int): Int = {\n    let y = x + 1;\n    y * 2\n}\n",
    "    let pick = if (flag) 1\n        else 2;\n",
]
for needle in required:
    assert needle in src, f"missing expected formatted edge case: {needle!r}\n---\n{src}"
PY

# `--write --stdout` must be rejected
if "$SIDRA_BIN" fmt --write --stdout "$FMT_DIR/edge_cases.sdr" >/dev/null 2>&1; then
    echo "FAIL [sidra_fmt_write_stdout_conflict]: expected error when combining --write and --stdout" >&2
    exit 1
fi

# `--stdout` on empty file must emit 0 bytes (no spurious newline)
: > "$FMT_DIR/empty.sdr"
EMPTY_BYTES="$("$SIDRA_BIN" fmt --stdout "$FMT_DIR/empty.sdr" | wc -c | tr -d ' ')"
assert_eq "sidra_fmt_stdout_empty_file" "0" "$EMPTY_BYTES"

# 37i. Adjacent postfix `?` (`Ok(nested()? ?)`) must stay separated and remain valid after formatting
cat > "$FMT_DIR/double_try.sdr" << 'EOF'
use std.result.{Result, Ok, Err}
use std.str.intToStr

def nested(): Result (Result Int String) String = Ok(Ok(42))

def unwrapTwice(): Result Int String = Ok(nested()? ?)

def main(): Void = match unwrapTwice() {
    Ok(n) -> printLn(intToStr(n)),
    Err(e) -> printLn(e),
}
EOF
"$SIDRA_BIN" check "$FMT_DIR/double_try.sdr" >/dev/null
"$SIDRA_BIN" fmt --write "$FMT_DIR/double_try.sdr"
"$SIDRA_BIN" fmt --check "$FMT_DIR/double_try.sdr"
"$SIDRA_BIN" check "$FMT_DIR/double_try.sdr" >/dev/null
python3 - "$FMT_DIR/double_try.sdr" << 'PY'
import sys
src = open(sys.argv[1], encoding="utf-8").read()
assert "Ok(nested()? ?)" in src, f"expected separated postfix '?' in:\n{src}"
assert "nested()??" not in src, f"postfix '?' merged into '??' in:\n{src}"
PY

# 37j. Directory scan must NOT follow directory/file symlinks outside target tree, and explicit unreadable dir must error
OUTSIDE_FMT_DIR="$TMP_DIR/t38_outside"
mkdir -p "$OUTSIDE_FMT_DIR"
cat > "$OUTSIDE_FMT_DIR/escape.sdr" << 'EOF'
def   outsideFn(x:Int):Int=x+1
EOF
cp "$OUTSIDE_FMT_DIR/escape.sdr" "$OUTSIDE_FMT_DIR/escape.orig.sdr"
if [ "$IS_WIN" = "0" ]; then
    ln -s "$OUTSIDE_FMT_DIR" "$FMT_DIR/src/ext_dir_link"
    ln -s "$OUTSIDE_FMT_DIR/escape.sdr" "$FMT_DIR/src/ext_file_link.sdr"
    "$SIDRA_BIN" fmt --check "$FMT_DIR/src"
    "$SIDRA_BIN" fmt "$FMT_DIR/src"
    diff -u "$OUTSIDE_FMT_DIR/escape.orig.sdr" "$OUTSIDE_FMT_DIR/escape.sdr"
    rm -f "$FMT_DIR/src/ext_dir_link" "$FMT_DIR/src/ext_file_link.sdr"

    if [ "$(id -u)" -ne 0 ]; then
        UNREADABLE_DIR="$TMP_DIR/t38_unreadable"
        mkdir -p "$UNREADABLE_DIR"
        chmod 0000 "$UNREADABLE_DIR"
        if "$SIDRA_BIN" fmt "$UNREADABLE_DIR" >/dev/null 2>&1; then
            chmod 0755 "$UNREADABLE_DIR"
            echo "FAIL [sidra_fmt_unreadable_dir]: expected error when readDir fails on explicit directory" >&2
            exit 1
        fi
        chmod 0755 "$UNREADABLE_DIR"
    fi
fi

echo "PASS [sidra_fmt_suite]: comments, full syntax, idempotency, --check, --write, --stdout, edge regressions, & semantic equivalence verified"
PASS=$((PASS + 1))

# 39. Built-in Language Server (`sidra lsp`) JSON-RPC 2.0 stdio round-trip
"$PYTHON" tests/test_lsp.py "$SIDRA_BIN"
PASS=$((PASS + 1))

# 390. File Watcher (`sidra test --watch` & `sidra run --watch`)
"$PYTHON" tests/test_watch.py "$SIDRA_BIN"
PASS=$((PASS + 1))

# 40. --target js (ES Module + .d.ts + [target.js]) & CLI Opt Contract
if command -v node >/dev/null 2>&1; then
    cat > "$TMP_DIR/t37_add.sdr" << 'EOF'
pub extern "add" def add(a: Int, b: Int): Int = a + b
def main(): Void = ()
EOF

    # 38b. --target js ES Module + .d.ts end-to-end semantics (Int32 wrap, Int64 BigInt, self-TCO, ADT/guards, closures, UTF-8, json, eval order, 1e20 float, duplicate `_` params, withAlloca, gcHandle, extern init, 100KB MRU strByteAt)
    cat > "$TMP_DIR/t37_js.sdr" << 'EOF'
use std.str.{intToStr, i64ToStr}
use std.bytes.{bytesNew, bytesPushByte, bytesPushStr, bytesToString}
use json.{parse as jsonParse, stringify as jsonStringify}
use std.result.{Result, Ok, Err}
use std.option.{Option, Some, None}

pub data Point {
    MkPoint { x: Int, y: Int },
}

pub data Shape {
    Circle(Int),
    Rect { w: Int, h: Int },
    Empty,
}

def gInitFlag: Cell Int = cellNew(0)

extern init def setupJsCtor(): Void = cellSet(gInitFlag, 77)

def sumTail(n: Int, acc: Int64): Int64 =
    if (n <= 0) acc
    else sumTail(n - 1, acc + intToI64(n))

def makeAdder(base: Int): Int -> Int =
    (x: Int) -> base + x

pub def constFirst(x: Int, _: Int, _: Int): Int = x

pub def applyStrCallback(f: String -> String): String = f("é")

pub def setFirstInt(arr: MutArray Int, v: Int): Void = arraySet(arr, 0, v)

pub def setFirstStr(arr: MutArray String, s: String): Void = arraySet(arr, 0, s)

pub def makeCounter(): () -> Int = {
    let n = cellNew(0);
    () -> {
        let next = cellGet(n) + 1;
        cellSet(n, next);
        next
    }
}

pub extern "area" def area(s: Shape): Int = match s {
    Circle(r) if (r > 0) -> r * r * 3,
    Rect { w: w, h: h } -> w * h,
    _ -> 0,
}

pub extern "makePoint" def makePoint(x: Int, y: Int): Point =
    MkPoint { x: x, y: y }

pub extern "jsonRoundtrip" def jsonRoundtrip(raw: String): String = match jsonParse(raw) {
    Ok(v) -> jsonStringify(v),
    Err(e) -> "ERR:" + e,
}

def testEvalOrder(): Int = {
    let c = cellNew(1);
    let r1 = cellGet(c) + { cellSet(c, 99); 10 };
    let c2 = cellNew(5);
    let xs = Cons(cellGet(c2), { cellSet(c2, 50); Nil });
    let r2 = match xs { Cons(h, _) -> h, Nil -> 0 };
    r1 * 100 + r2
}

def testBigFloat(): Bool = {
    let big = 1.0e20;
    big > 1.0e19 && big < 1.0e21
}

def testAllocaAndHandles(): Int = {
    let v = withAlloca(16, (p) -> {
        scopedPtrWriteI32Le(p, 0, 1234);
        scopedPtrReadI32Le(p, 0)
    });
    let h = gcPin("pin");
    let got: String = gcDeref(h);
    gcUnpin(h);
    if (got == "pin") v else -1
}

def testLargeStrLinear(): Int = {
    let b = bytesNew();
    let i = cellNew(0);
    while (cellGet(i) < 10000) {
        bytesPushStr(b, "0123456789");
        cellSet(i, cellGet(i) + 1)
    };
    let big = bytesToString(b);
    let n = strLen(big);
    let sum = cellNew(0);
    let k = cellNew(0);
    while (cellGet(k) < n) {
        cellSet(sum, cellGet(sum) + (strByteAt(big, cellGet(k)) - 48));
        cellSet(k, cellGet(k) + 1)
    };
    cellGet(sum)
}

def testUtf8RawByteSliceAndFromBytes(): String = {
    let e = "é";
    let b0 = strSlice(e, 0, 1);
    let b1 = strSlice(e, 1, 2);
    let rejoined = b0 + b1;
    let rawBuf = bytesNew();
    bytesPushByte(rawBuf, 255);
    bytesPushByte(rawBuf, 0);
    bytesPushByte(rawBuf, 65);
    let rawStr = bytesToString(rawBuf);
    intToStr(strLen(b0)) + ":"
    + (if (rejoined == e) "eq" else "neq") + ":"
    + intToStr(strLen(rawStr)) + ":"
    + intToStr(strByteAt(rawStr, 0)) + ":"
    + intToStr(strByteAt(rawStr, 1)) + ":"
    + intToStr(strByteAt(rawStr, 2))
}

def main(): Void = {
    let wrap = 9223372036854775807 + 1;
    let minDiv = (-9223372036854775807 - 1) / -1;
    let tco = sumTail(100000, intToI64(0));
    let add10 = makeAdder(10);
    let cjkBytes = strLen("你好");
    let arr = parTabulate(4, (i: Int) -> i * i);
    let p = makePoint(3, 4);
    let a = area(Rect { w: p.x, h: p.y });
    let j = jsonRoundtrip("{\"k\":[1,true,\"ok\"]}");
    let ev = testEvalOrder();
    let bf = if (testBigFloat()) "fOk" else "fBad";
    let ah = testAllocaAndHandles();
    let cf = constFirst(9, 1, 2);
    let ls = testLargeStrLinear();
    let utf8Raw = testUtf8RawByteSliceAndFromBytes();
    printLn(
        intToStr(wrap) + "|"
        + intToStr(minDiv) + "|"
        + i64ToStr(tco) + "|"
        + intToStr(add10(32)) + "|"
        + intToStr(cjkBytes) + "|"
        + intToStr(immArrayGet(arr, 3)) + "|"
        + intToStr(a) + "|"
        + j + "|"
        + intToStr(ev) + "|"
        + bf + "|"
        + intToStr(ah) + "|"
        + intToStr(cf) + "|"
        + intToStr(cellGet(gInitFlag)) + "|"
        + intToStr(ls) + "|"
        + utf8Raw
    )
}
EOF
    "$SIDRA_BIN" --target js --pkg "json=$JSON_PKG_SRC" --pkg "parsec=$PARSEC_PKG_SRC" --dep "json:parsec=parsec" -o "$TMP_DIR/t37_js.mjs" "$TMP_DIR/t37_js.sdr"
    if [ ! -f "$TMP_DIR/t37_js.d.ts" ]; then
        echo "FAIL [js_dts_missing]: expected $TMP_DIR/t37_js.d.ts" >&2
        exit 1
    fi
    if ! grep -q "export declare function area(" "$TMP_DIR/t37_js.d.ts" || ! grep -q "export declare function constFirst(x: bigint, _: bigint, __2: bigint)" "$TMP_DIR/t37_js.d.ts" || ! grep -q "export type Shape" "$TMP_DIR/t37_js.d.ts" || ! grep -q "readonly w: bigint" "$TMP_DIR/t37_js.d.ts"; then
        echo "FAIL [js_dts_content]: unexpected .d.ts content:" >&2
        cat "$TMP_DIR/t37_js.d.ts" >&2
        exit 1
    fi
    T37_JS_MAIN="$(node "$TMP_DIR/t37_js.mjs")"
    assert_eq "js_target_main_semantics" '-9223372036854775808|-9223372036854775808|5000050000|42|6|9|12|{"k":[1,true,"ok"]}|1105|fOk|1234|9|77|450000|1:eq:3:255:0:65' "$T37_JS_MAIN"

    T37_JS_EXPORTS="$(node --input-type=module -e '
        import * as mod from "'"${FILE_URL_PREFIX}$TMP_DIR"'/t37_js.mjs";
        const pt = mod.makePoint(5n, 6n);
        const a1 = mod.area({ $: 0, _0: 4n });
        const a2 = mod.area({ $: 1, w: pt.x, h: pt.y });
        const jr = mod.jsonRoundtrip("{\"msg\":\"é你好\"}");
        const cb = mod.applyStrCallback((s) => (typeof s) + ":" + s + ":" + s.length);
        const ma = [1n, 2n];
        mod.setFirstInt(ma, 42n);
        const msa = ["old"];
        mod.setFirstStr(msa, "é");
        const cnt = mod.makeCounter();
        console.log([pt.x, pt.y, a1, a2, mod.constFirst(88n, 1n, 2n), jr, cb, ma[0], msa[0], cnt(), cnt()].join("|"));
    ')"
    # Note: importing module auto-runs main() first line, so check last line
    T37_JS_EXP_LAST="$(printf "%s\n" "$T37_JS_EXPORTS" | tail -n 1)"
    assert_eq "js_target_esm_exports" '5|6|48|30|88|{"msg":"é你好"}|string:é:1|42|é|1|2' "$T37_JS_EXP_LAST"

    # 38c. Invalid opt in sidra.toml must be rejected
    BAD_OPT_PROJ="$TMP_DIR/t38_bad_opt"
    mkdir -p "$BAD_OPT_PROJ/src"
    cat > "$BAD_OPT_PROJ/sidra.toml" << 'EOF'
name = "t38_bad_opt"
version = "0.1.0"

[target.native]
opt = "bogus"
EOF
    cat > "$BAD_OPT_PROJ/src/main.sdr" << 'EOF'
def main(): Void = ()
EOF
    ABS_SIDRA_38="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
    if (cd "$BAD_OPT_PROJ" && "$ABS_SIDRA_38" build >/dev/null 2>&1); then
        echo "FAIL [toml_invalid_opt]: expected invalid opt='bogus' to be rejected" >&2
        exit 1
    fi

    # 38d. sidra.toml `[target.js]` via `sidra build --target js`
    JS_PROJ="$TMP_DIR/t37_js_proj"
    mkdir -p "$JS_PROJ/src"
    cat > "$JS_PROJ/sidra.toml" << 'EOF'
name = "t37_js_proj"
version = "0.1.0"

[target.js]
exports = ["doubleIt"]
dts = true
owns_main = true
EOF
    cat > "$JS_PROJ/src/main.sdr" << 'EOF'
pub def doubleIt(x: Int): Int = x * 2
def main(): Void = printLn("SHOULD_NOT_AUTO_RUN")
EOF
    ABS_SIDRA_37="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
    (cd "$JS_PROJ" && "$ABS_SIDRA_37" build --target js >/dev/null)
    if [ ! -f "$JS_PROJ/build/t37_js_proj.mjs" ] || [ ! -f "$JS_PROJ/build/t37_js_proj.d.ts" ]; then
        echo "FAIL [js_pkg_build]: expected build/t37_js_proj.mjs and .d.ts" >&2
        exit 1
    fi
    T37_PROJ_JS_OUT="$(node --input-type=module -e '
        import { doubleIt } from "'"${FILE_URL_PREFIX}$JS_PROJ"'/build/t37_js_proj.mjs";
        console.log(String(doubleIt(21n)));
    ')"
    assert_eq "js_pkg_build_target_js" "42" "$T37_PROJ_JS_OUT"

    # 39f. Cross-PR CLI contract: `--target js` + `-e` must error, and `-Oz` / `--opt=z` / `--dev` / `--release` accepted
    if "$SIDRA_BIN" --target js -e "$TMP_DIR/t37_js.sdr" >/dev/null 2>&1; then
        echo "FAIL [js_emit_llvm_mutex]: expected '--target js -e' to be rejected" >&2
        exit 1
    fi
    "$SIDRA_BIN" -Oz --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t39_native_oz$EXE_EXT" "$TMP_DIR/t37_add.sdr"
    "$SIDRA_BIN" --opt=z --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t39_native_optz$EXE_EXT" "$TMP_DIR/t37_add.sdr"
    "$SIDRA_BIN" --dev --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t39_native_dev$EXE_EXT" "$TMP_DIR/t37_add.sdr"
    "$SIDRA_BIN" --release --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t39_native_rel$EXE_EXT" "$TMP_DIR/t37_add.sdr"
    "$SIDRA_BIN" -O3 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t39_native_o3$EXE_EXT" "$TMP_DIR/t37_add.sdr"
    "$SIDRA_BIN" --no-main --dev --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t39_dev_lib.a" "$TMP_DIR/t37_add.sdr"
    echo "PASS [cli_opt_contract_and_js_emit_mutex]: -Oz/--opt=z/--dev/--release/-O3 (native+staticlib) and --target js -e exclusion verified"
    PASS=$((PASS + 1))
fi

# 41. Portable paths, symlink/junction-safe `removeDirAll`, POSIX `a\b` atomic write, Win64 C ABI & `gc_enter_blocking_capture` root survival
mkdir -p "$TMP_DIR/t39_outside" "$TMP_DIR/t39_fs/sub/deep/leaf" "$TMP_DIR/t39_fs/empty_dir"
printf 'keep-outside-safe' > "$TMP_DIR/t39_outside/secret.txt"
if [ "$IS_WIN" = "1" ]; then
    WIN_OUTSIDE="$(cygpath -w "$TMP_DIR/t39_outside")"
    WIN_J1="$(cygpath -w "$TMP_DIR/t39_fs/sub/link_to_outside")"
    WIN_J2="$(cygpath -w "$TMP_DIR/t39_fs/trailing_sym")"
    cmd //c mklink //J "$WIN_J1" "$WIN_OUTSIDE" >/dev/null
    cmd //c mklink //J "$WIN_J2" "$WIN_OUTSIDE" >/dev/null
else
    ln -s "$TMP_DIR/t39_outside" "$TMP_DIR/t39_fs/sub/link_to_outside"
    ln -s "$TMP_DIR/t39_outside" "$TMP_DIR/t39_fs/trailing_sym"
    ln -s "$TMP_DIR/t39_nonexistent_target_xyz" "$TMP_DIR/t39_fs/sub/dangling_link"
fi

cat > "$TMP_DIR/t39_win_prep.sdr" << 'EOF'
use std.path.{
    isAbsPath, pathDirname, pathBasename, pathJoin, pathStem, pathWithExt,
    isSepByte, hasDrivePrefix, trimTrailingSlashStyle
}
use std.result.{Ok, Err}
use sys.fs.{mkdirAll, writeFile, writeFileAtomic, readFile, fileExists, isDir, removeDir, removeDirAll}
use sys.env.{argAt, hostOs}

def b2s(b: Bool): String = if (b) "1" else "0"
def resOk(r: Result Void String): Bool = match r { Ok(()) -> true, Err(_) -> false }
def resErr(r: Result Void String): Bool = match r { Ok(()) -> false, Err(_) -> true }

def main(): Void = {
    let base = argAt(1);
    let outsideFile = argAt(2);
    let tree = pathJoin(base, "sub/deep/leaf");
    let _ = writeFile(pathJoin(tree, "hello.txt"), "ok");
    let emptyD = pathJoin(base, "empty_dir");
    let rmEmptyOk = resOk(removeDir(emptyD)) && !isDir(emptyD) && resErr(removeDir(emptyD));
    // Must remove directory symlink/junction even when passed with trailing `/` WITHOUT touching target!
    let rmTrailingSymOk = resOk(removeDirAll(pathJoin(base, "trailing_sym") + "/")) && !fileExists(pathJoin(base, "trailing_sym"));
    // Must remove directory tree + symlinks/junctions WITHOUT touching external target!
    let rmTreeOk = resOk(removeDirAll(pathJoin(base, "sub"))) && !isDir(pathJoin(base, "sub"));
    let outsideIntact = match readFile(outsideFile) {
        Ok(s) -> s == "keep-outside-safe",
        Err(_) -> false,
    };

    // POSIX legal filename containing backslash `a\b` vs Windows separator semantics
    let bsDir = pathJoin(base, "bs_test");
    let _ = mkdirAll(bsDir);
    let isWin = hostOs() == "windows";
    let bsAtomicOk =
        if (isWin) {
            let f = pathJoin(bsDir, "atomic_win.txt");
            match writeFileAtomic(f, "win-atomic-ok") {
                Ok(_) -> match readFile(f) { Ok(s) -> s == "win-atomic-ok", Err(_) -> false },
                Err(_) -> false,
            }
        } else {
            let bsFile = pathJoin(bsDir, "a\\b");
            match writeFileAtomic(bsFile, "backslash-ok") {
                Ok(_) -> match readFile(bsFile) { Ok(s) -> s == "backslash-ok", Err(_) -> false },
                Err(_) -> false,
            }
        };
    let posixBsPathOk =
        if (isWin) {
            let p1 = "C:\\Users\\dev\\app.sdr";
            isAbsPath(p1) && !isAbsPath("C:rel") && isAbsPath("\\root\\x")
            && pathDirname(p1) == "C:\\Users\\dev" && pathBasename(p1) == "app.sdr"
            && pathStem(p1) == "app" && pathWithExt(p1, "exe") == "C:\\Users\\dev\\app.exe"
        } else {
            !isAbsPath("\\root\\x") && pathDirname("a\\b") == "." && pathBasename("a\\b") == "a\\b"
        };

    // Portable style primitives (`isSepByte`, `hasDrivePrefix`, `trimTrailingSlashStyle`)
    let styleOk =
        isSepByte(true, 92) && !isSepByte(false, 92)
        && hasDrivePrefix(true, "C:\\Users") && !hasDrivePrefix(false, "C:\\Users")
        && trimTrailingSlashStyle(true, "C:\\Users\\dev\\") == "C:\\Users\\dev"
        && trimTrailingSlashStyle(true, "C:\\") == "C:\\";
    printLn(
        b2s(styleOk) + "|"
        + b2s(rmEmptyOk) + "|"
        + b2s(rmTrailingSymOk) + "|"
        + b2s(rmTreeOk) + "|"
        + b2s(outsideIntact) + "|"
        + b2s(bsAtomicOk) + "|"
        + b2s(posixBsPathOk)
    )
}
EOF
"$SIDRA_BIN" --dev -o "$TMP_DIR/t39_win_prep$EXE_EXT" "$TMP_DIR/t39_win_prep.sdr"
assert_eq "win_paths_symlink_remove_and_posix_backslash" \
    "1|1|1|1|1|1|1" \
    "$("$TMP_DIR/t39_win_prep$EXE_EXT" "$TMP_DIR/t39_fs" "$TMP_DIR/t39_outside/secret.txt")"

# 410. Relative SIDRA_HOME fetch, legacy full-slug offline recovery & `%25` URI round-trip
REL_HOME_WORK="$TMP_DIR/t39_rel_home_work"
mkdir -p "$REL_HOME_WORK/dep_repo/src" "$REL_HOME_WORK/app/src"
cat > "$REL_HOME_WORK/dep_repo/sidra.toml" << 'EOF'
name = "rel_dep"
version = "0.1.0"
EOF
cat > "$REL_HOME_WORK/dep_repo/src/rel_dep.sdr" << 'EOF'
pub def ans(): Int = 42
EOF
git -C "$REL_HOME_WORK/dep_repo" init -q
git -C "$REL_HOME_WORK/dep_repo" config user.email "ci@sidra.test"
git -C "$REL_HOME_WORK/dep_repo" config user.name "Sidra CI"
git -C "$REL_HOME_WORK/dep_repo" add .
git -C "$REL_HOME_WORK/dep_repo" commit -q -m "init"
git -C "$REL_HOME_WORK/dep_repo" tag v0.1.0
cat > "$REL_HOME_WORK/app/sidra.toml" << EOF
name = "rel_app"
version = "0.1.0"

[deps]
rel_dep = { git = "${FILE_URL_PREFIX}$REL_HOME_WORK/dep_repo", version = "0.1.0" }
EOF
cat > "$REL_HOME_WORK/app/src/main.sdr" << 'EOF'
use std.str.intToStr
use rel_dep.ans
def main(): Void = printLn(intToStr(ans()))
EOF
ABS_SIDRA_39="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT_39="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
REL_FETCH_OUT="$(cd "$REL_HOME_WORK/app" && env PWD="$TMP_DIR" SIDRA_HOME="local-cache" "$ABS_SIDRA_39" fetch >/dev/null && env PWD="$TMP_DIR" SIDRA_HOME="local-cache" "$ABS_SIDRA_39" build --dev --runtime "$ABS_RT_39" >/dev/null && "./build/rel_app$EXE_EXT")"
assert_eq "relative_sidra_home_fetch_and_build" "42" "$REL_FETCH_OUT"

# Verify upgrading to 32-char slug still reuses legacy full-slug bare repo cache offline
"${SIDRA_TEST_PYTHON:-python3}" - "$REL_HOME_WORK/app" << 'PYEOF'
import hashlib, os, re, shutil, sys
app_dir = sys.argv[1]
lock_txt = open(os.path.join(app_dir, "sidra.lock"), "r", encoding="utf-8").read()
m = re.search(r'url\s*=\s*"([^"]+)"', lock_txt)
assert m, "missing url in sidra.lock"
canon = m.group(1)
raw_slug = "".join(ch if (ch.isalnum() or ch in "-_") else "_" for ch in canon)
short_slug = raw_slug[-32:] if len(raw_slug) > 32 else raw_slug
h12 = hashlib.sha256(canon.encode("utf-8")).hexdigest()[:12]
db_root = os.path.join(app_dir, "local-cache", "git", "db")
short_dir = os.path.join(db_root, f"{short_slug}-{h12}.git")
legacy_dir = os.path.join(db_root, f"{raw_slug}-{h12}.git")
assert os.path.isdir(short_dir), f"missing short db dir: {short_dir}"
if short_dir != legacy_dir:
    shutil.move(short_dir, legacy_dir)
PYEOF
rm -rf "$REL_HOME_WORK/dep_repo" "$REL_HOME_WORK/app/local-cache/cache" "$REL_HOME_WORK/app/build"
LEGACY_OFFLINE_OUT="$(cd "$REL_HOME_WORK/app" && env PWD="$TMP_DIR" SIDRA_HOME="local-cache" "$ABS_SIDRA_39" build --dev --runtime "$ABS_RT_39" >/dev/null && "./build/rel_app$EXE_EXT")"
assert_eq "pkg_legacy_full_slug_bare_repo_offline_recovery" "42" "$LEGACY_OFFLINE_OUT"

# Verify file:// %20 percent-decoding, %25 round-trip safety, and UNC authority preservation
cat > "$TMP_DIR/t39_uri_norm.sdr" << 'EOF'
use std.result.{Ok, Err}
use std.str.strEndsWith
use pkg.normalizeGitSpec

def main(): Void = {
    let uncOk = match normalizeGitSpec("file://filesrv/share/my%20repo") {
        Ok((canon, clone)) -> canon == "file://filesrv/share/my%20repo" && clone == "//filesrv/share/my repo",
        Err(_) -> false,
    };
    let lhOk = match normalizeGitSpec("file://localhost/tmp/my%20repo") {
        Ok((canon, clone)) -> strEndsWith(canon, "/my%20repo") && strEndsWith(clone, "/my repo"),
        Err(_) -> false,
    };
    let pctRtOk = match normalizeGitSpec("file:///tmp/dep%2520one") {
        Ok((canon1, clone1)) ->
            strEndsWith(canon1, "/dep%2520one") && strEndsWith(clone1, "/dep%20one")
            && match normalizeGitSpec(canon1) {
                Ok((canon2, clone2)) -> canon2 == canon1 && clone2 == clone1,
                Err(_) -> false,
            },
        Err(_) -> false,
    };
    printLn((if (uncOk) "1" else "0") + "|" + (if (lhOk) "1" else "0") + "|" + (if (pctRtOk) "1" else "0"))
}
EOF
"$SIDRA_BIN" --dev --src-root src --pkg "parsec=$PARSEC_PKG_SRC" --pkg "toml=$TOML_PKG_SRC" --dep "toml:parsec=parsec" -o "$TMP_DIR/t39_uri_norm$EXE_EXT" "$TMP_DIR/t39_uri_norm.sdr"
assert_eq "pkg_file_uri_pct_decode_and_unc" "1|1|1" "$("$TMP_DIR/t39_uri_norm$EXE_EXT")"

# Two-repo fixture (`dep%20one` vs `dep one`): verify `sidra add file:///.../dep%2520one`
# writes round-trip-safe URI to sidra.toml and subsequent `fetch` locks `dep%20one` (not `dep one`)!
PCT_WORK="$TMP_DIR/t39_pct_roundtrip"
mkdir -p "$PCT_WORK/dep%20one/src" "$PCT_WORK/dep one/src" "$PCT_WORK/app/src"
cat > "$PCT_WORK/dep%20one/sidra.toml" << 'EOF'
name = "dep"
version = "0.1.0"
EOF
cat > "$PCT_WORK/dep%20one/src/dep.sdr" << 'EOF'
pub def val(): Int = 111
EOF
git -C "$PCT_WORK/dep%20one" init -q
git -C "$PCT_WORK/dep%20one" config user.email "ci@sidra.test"
git -C "$PCT_WORK/dep%20one" config user.name "Sidra CI"
git -C "$PCT_WORK/dep%20one" add .
git -C "$PCT_WORK/dep%20one" commit -q -m "literal percent repo"
git -C "$PCT_WORK/dep%20one" tag v0.1.0
PCT_SHA_LIT="$(git -C "$PCT_WORK/dep%20one" rev-parse HEAD)"

cat > "$PCT_WORK/dep one/sidra.toml" << 'EOF'
name = "dep"
version = "0.1.0"
EOF
cat > "$PCT_WORK/dep one/src/dep.sdr" << 'EOF'
pub def val(): Int = 222
EOF
git -C "$PCT_WORK/dep one" init -q
git -C "$PCT_WORK/dep one" config user.email "ci@sidra.test"
git -C "$PCT_WORK/dep one" config user.name "Sidra CI"
git -C "$PCT_WORK/dep one" add .
git -C "$PCT_WORK/dep one" commit -q -m "space repo"
git -C "$PCT_WORK/dep one" tag v0.1.0

cat > "$PCT_WORK/app/sidra.toml" << 'EOF'
name = "pct_app"
version = "0.1.0"
EOF
cat > "$PCT_WORK/app/src/main.sdr" << 'EOF'
use std.str.intToStr
use dep.val
def main(): Void = printLn(intToStr(val()))
EOF
PCT_OUT="$(
    cd "$PCT_WORK/app" &&
    SIDRA_HOME="$PCT_WORK/ghome" "$ABS_SIDRA_39" add "${FILE_URL_PREFIX}$PCT_WORK/dep%2520one" --as dep --version 0.1.0 >/dev/null &&
    grep -q 'dep%2520one' sidra.toml &&
    rm -f sidra.lock &&
    SIDRA_HOME="$PCT_WORK/ghome" "$ABS_SIDRA_39" fetch >/dev/null &&
    grep -q "$PCT_SHA_LIT" sidra.lock &&
    SIDRA_HOME="$PCT_WORK/ghome" "$ABS_SIDRA_39" build --dev --runtime "$ABS_RT_39" >/dev/null &&
    "./build/pct_app$EXE_EXT"
)"
assert_eq "pkg_add_file_uri_percent25_no_double_decode" "111" "$PCT_OUT"

# 411. Legacy raw-space & literal-percent sidra.lock bare repo compatibility
ABS_SIDRA_39="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT_39="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
# verify both tag-retag (A -> B without update stays pinned to A) and offline recovery!
SP_WORK="$TMP_DIR/t39_legacy_space"
mkdir -p "$SP_WORK/repo name/src" "$SP_WORK/app/src"
cat > "$SP_WORK/repo name/sidra.toml" << 'EOF'
name = "sp_dep"
version = "0.1.0"
EOF
cat > "$SP_WORK/repo name/src/sp_dep.sdr" << 'EOF'
pub def val(): Int = 100
EOF
git -C "$SP_WORK/repo name" init -q
git -C "$SP_WORK/repo name" config user.email "ci@sidra.test"
git -C "$SP_WORK/repo name" config user.name "Sidra CI"
git -C "$SP_WORK/repo name" add .
git -C "$SP_WORK/repo name" commit -q -m "commit A"
git -C "$SP_WORK/repo name" tag v0.1.0
SP_SHA_A="$(git -C "$SP_WORK/repo name" rev-parse HEAD)"

cat > "$SP_WORK/app/sidra.toml" << EOF
name = "sp_app"
version = "0.1.0"

[deps]
sp_dep = { git = "${FILE_URL_PREFIX}$SP_WORK/repo name", version = "0.1.0" }
EOF
cat > "$SP_WORK/app/src/main.sdr" << 'EOF'
use std.str.intToStr
use sp_dep.val
def main(): Void = printLn(intToStr(val()))
EOF
(cd "$SP_WORK/app" && SIDRA_HOME="$SP_WORK/ghome" "$ABS_SIDRA_39" fetch >/dev/null)

# Simulate pre-upgrade legacy sidra.lock (raw unencoded space) + legacy unencoded bare repo dir
"${SIDRA_TEST_PYTHON:-python3}" - "$SP_WORK/app" "$SP_WORK/ghome" << 'PYEOF'
import hashlib, os, re, shutil, sys, urllib.parse
app_dir, ghome = sys.argv[1], sys.argv[2]
lock_p = os.path.join(app_dir, "sidra.lock")
lock_txt = open(lock_p, "r", encoding="utf-8").read()
m = re.search(r'url\s*=\s*"([^"]+)"', lock_txt)
assert m, "missing url in sidra.lock"
enc_url = m.group(1)
raw_url = urllib.parse.unquote(enc_url)
assert raw_url != enc_url and "repo name" in raw_url, (enc_url, raw_url)
legacy_lock = re.sub(r'version\s*=\s*\d+', 'version = 1', lock_txt.replace(f'"{enc_url}"', f'"{raw_url}"'), count=1)
open(lock_p, "w", encoding="utf-8").write(legacy_lock)
open(os.path.join(app_dir, "sidra.lock.legacy"), "w", encoding="utf-8").write(legacy_lock)

def slug_of(u):
    return "".join(ch if (ch.isalnum() or ch in "-_") else "_" for ch in u)

enc_slug = slug_of(enc_url)
enc_short = enc_slug[-32:] if len(enc_slug) > 32 else enc_slug
enc_h12 = hashlib.sha256(enc_url.encode("utf-8")).hexdigest()[:12]
raw_slug = slug_of(raw_url)
raw_h12 = hashlib.sha256(raw_url.encode("utf-8")).hexdigest()[:12]
db_root = os.path.join(ghome, "git", "db")
src_db = os.path.join(db_root, f"{enc_short}-{enc_h12}.git")
dst_db = os.path.join(db_root, f"{raw_slug}-{raw_h12}.git")
assert os.path.isdir(src_db), f"missing {src_db}"
shutil.move(src_db, dst_db)
PYEOF

# 1) Retag v0.1.0 from A -> B in remote; fetch without update must stay pinned to A (100)!
cat > "$SP_WORK/repo name/src/sp_dep.sdr" << 'EOF'
pub def val(): Int = 999
EOF
git -C "$SP_WORK/repo name" add .
git -C "$SP_WORK/repo name" commit -q -m "commit B"
git -C "$SP_WORK/repo name" tag -f v0.1.0
rm -rf "$SP_WORK/ghome/cache" "$SP_WORK/app/build"
SP_RETAG_OUT="$(
    cd "$SP_WORK/app" &&
    SIDRA_HOME="$SP_WORK/ghome" "$ABS_SIDRA_39" fetch >/dev/null &&
    grep -q "$SP_SHA_A" sidra.lock &&
    SIDRA_HOME="$SP_WORK/ghome" "$ABS_SIDRA_39" build --runtime "$ABS_RT_39" >/dev/null &&
    "./build/sp_app$EXE_EXT"
)"
assert_eq "pkg_legacy_raw_space_lock_pinned_on_retag" "100" "$SP_RETAG_OUT"

# 2) Delete remote & extracted cache, restore legacy raw-space lock -> offline fetch must still recover A (100)!
rm -rf "$SP_WORK/repo name" "$SP_WORK/ghome/cache" "$SP_WORK/app/build"
cp "$SP_WORK/app/sidra.lock.legacy" "$SP_WORK/app/sidra.lock"
SP_OFFLINE_OUT="$(
    cd "$SP_WORK/app" &&
    SIDRA_HOME="$SP_WORK/ghome" "$ABS_SIDRA_39" fetch >/dev/null &&
    grep -q "$SP_SHA_A" sidra.lock &&
    SIDRA_HOME="$SP_WORK/ghome" "$ABS_SIDRA_39" build --runtime "$ABS_RT_39" >/dev/null &&
    "./build/sp_app$EXE_EXT"
)"
assert_eq "pkg_legacy_raw_space_bare_repo_offline_recovery" "100" "$SP_OFFLINE_OUT"

# Legacy literal-percent (`repo%20name`) sidra.lock + legacy unencoded bare repo compatibility:
# verify both tag-retag (A -> B without update stays pinned to A) and offline recovery!
LP_WORK="$TMP_DIR/t39_legacy_litpct"
mkdir -p "$LP_WORK/repo%20name/src" "$LP_WORK/app/src"
cat > "$LP_WORK/repo%20name/sidra.toml" << 'EOF'
name = "lp_dep"
version = "0.1.0"
EOF
cat > "$LP_WORK/repo%20name/src/lp_dep.sdr" << 'EOF'
pub def val(): Int = 300
EOF
git -C "$LP_WORK/repo%20name" init -q
git -C "$LP_WORK/repo%20name" config user.email "ci@sidra.test"
git -C "$LP_WORK/repo%20name" config user.name "Sidra CI"
git -C "$LP_WORK/repo%20name" add .
git -C "$LP_WORK/repo%20name" commit -q -m "commit A"
git -C "$LP_WORK/repo%20name" tag v0.1.0
LP_SHA_A="$(git -C "$LP_WORK/repo%20name" rev-parse HEAD)"

cat > "$LP_WORK/app/sidra.toml" << EOF
name = "lp_app"
version = "0.1.0"

[deps]
lp_dep = { git = "${FILE_URL_PREFIX}$LP_WORK/repo%2520name", version = "0.1.0" }
EOF
cat > "$LP_WORK/app/src/main.sdr" << 'EOF'
use std.str.intToStr
use lp_dep.val
def main(): Void = printLn(intToStr(val()))
EOF
(cd "$LP_WORK/app" && SIDRA_HOME="$LP_WORK/ghome" "$ABS_SIDRA_39" fetch >/dev/null)

# Simulate pre-upgrade legacy sidra.lock (`file:///.../repo%20name` unencoded) + legacy bare repo dir
"${SIDRA_TEST_PYTHON:-python3}" - "$LP_WORK/app" "$LP_WORK/ghome" << 'PYEOF'
import hashlib, os, re, shutil, sys, urllib.parse
app_dir, ghome = sys.argv[1], sys.argv[2]
lock_p = os.path.join(app_dir, "sidra.lock")
lock_txt = open(lock_p, "r", encoding="utf-8").read()
m = re.search(r'url\s*=\s*"([^"]+)"', lock_txt)
assert m, "missing url in sidra.lock"
enc_url = m.group(1)
raw_url = urllib.parse.unquote(enc_url)
assert enc_url.endswith("/repo%2520name") and raw_url.endswith("/repo%20name"), (enc_url, raw_url)
legacy_lock = re.sub(r'version\s*=\s*\d+', 'version = 1', lock_txt.replace(f'"{enc_url}"', f'"{raw_url}"'), count=1)
open(lock_p, "w", encoding="utf-8").write(legacy_lock)
open(os.path.join(app_dir, "sidra.lock.legacy"), "w", encoding="utf-8").write(legacy_lock)

def slug_of(u):
    return "".join(ch if (ch.isalnum() or ch in "-_") else "_" for ch in u)

enc_slug = slug_of(enc_url)
enc_short = enc_slug[-32:] if len(enc_slug) > 32 else enc_slug
enc_h12 = hashlib.sha256(enc_url.encode("utf-8")).hexdigest()[:12]
raw_slug = slug_of(raw_url)
raw_h12 = hashlib.sha256(raw_url.encode("utf-8")).hexdigest()[:12]
db_root = os.path.join(ghome, "git", "db")
src_db = os.path.join(db_root, f"{enc_short}-{enc_h12}.git")
dst_db = os.path.join(db_root, f"{raw_slug}-{raw_h12}.git")
assert os.path.isdir(src_db), f"missing {src_db}"
shutil.move(src_db, dst_db)
PYEOF

# 1) Retag v0.1.0 from A -> B in remote; fetch without update must stay pinned to A (300)!
cat > "$LP_WORK/repo%20name/src/lp_dep.sdr" << 'EOF'
pub def val(): Int = 888
EOF
git -C "$LP_WORK/repo%20name" add .
git -C "$LP_WORK/repo%20name" commit -q -m "commit B"
git -C "$LP_WORK/repo%20name" tag -f v0.1.0
rm -rf "$LP_WORK/ghome/cache" "$LP_WORK/app/build"
LP_RETAG_OUT="$(
    cd "$LP_WORK/app" &&
    SIDRA_HOME="$LP_WORK/ghome" "$ABS_SIDRA_39" fetch >/dev/null &&
    grep -q "$LP_SHA_A" sidra.lock &&
    SIDRA_HOME="$LP_WORK/ghome" "$ABS_SIDRA_39" build --runtime "$ABS_RT_39" >/dev/null &&
    "./build/lp_app$EXE_EXT"
)"
assert_eq "pkg_legacy_literal_pct20_lock_pinned_on_retag" "300" "$LP_RETAG_OUT"

# 2) Delete remote & extracted cache, restore legacy lock -> offline fetch must still recover A (300)!
rm -rf "$LP_WORK/repo%20name" "$LP_WORK/ghome/cache" "$LP_WORK/app/build"
cp "$LP_WORK/app/sidra.lock.legacy" "$LP_WORK/app/sidra.lock"
LP_OFFLINE_OUT="$(
    cd "$LP_WORK/app" &&
    SIDRA_HOME="$LP_WORK/ghome" "$ABS_SIDRA_39" fetch >/dev/null &&
    grep -q "$LP_SHA_A" sidra.lock &&
    SIDRA_HOME="$LP_WORK/ghome" "$ABS_SIDRA_39" build --runtime "$ABS_RT_39" >/dev/null &&
    "./build/lp_app$EXE_EXT"
)"
assert_eq "pkg_legacy_literal_pct20_bare_repo_offline_recovery" "300" "$LP_OFFLINE_OUT"

# 412. Dual-repo shared-history collision & short-path dbDir disambiguation in legacy v1 sidra.lock
ABS_SIDRA_39="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT_39="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
# `repo%20name` + 1 commit, same tag v0.1.0): verify 1st & 2nd fetches keep each package pinned!
DUAL_WORK="$TMP_DIR/t39_dual_legacy_collision"
mkdir -p "$DUAL_WORK/repo%20name/src" "$DUAL_WORK/app/src"
cat > "$DUAL_WORK/repo%20name/sidra.toml" << 'EOF'
name = "dep_pct"
version = "0.1.0"
EOF
cat > "$DUAL_WORK/repo%20name/src/dep_pct.sdr" << 'EOF'
pub def val(): Int = 202
EOF
git -C "$DUAL_WORK/repo%20name" init -q
git -C "$DUAL_WORK/repo%20name" config user.email "ci@sidra.test"
git -C "$DUAL_WORK/repo%20name" config user.name "Sidra CI"
git -C "$DUAL_WORK/repo%20name" add .
git -C "$DUAL_WORK/repo%20name" commit -q -m "pct A"
git -C "$DUAL_WORK/repo%20name" tag v0.1.0
DUAL_SHA_PCT="$(git -C "$DUAL_WORK/repo%20name" rev-parse HEAD)"

# Clone `repo name` from `repo%20name` so `DUAL_SHA_PCT` ALSO exists in `repo name`'s history!
git clone -q "$DUAL_WORK/repo%20name" "$DUAL_WORK/repo name"
git -C "$DUAL_WORK/repo name" config user.email "ci@sidra.test"
git -C "$DUAL_WORK/repo name" config user.name "Sidra CI"
rm -f "$DUAL_WORK/repo name/src/dep_pct.sdr"
cat > "$DUAL_WORK/repo name/sidra.toml" << 'EOF'
name = "dep_space"
version = "0.1.0"
EOF
cat > "$DUAL_WORK/repo name/src/dep_space.sdr" << 'EOF'
pub def val(): Int = 101
EOF
git -C "$DUAL_WORK/repo name" add -A
git -C "$DUAL_WORK/repo name" commit -q -m "space A (shared history with pct A)"
git -C "$DUAL_WORK/repo name" tag -f v0.1.0
DUAL_SHA_SP="$(git -C "$DUAL_WORK/repo name" rev-parse HEAD)"

cat > "$DUAL_WORK/app/sidra.toml" << EOF
name = "dual_app"
version = "0.1.0"

[deps]
dep_space = { git = "${FILE_URL_PREFIX}$DUAL_WORK/repo name", version = "0.1.0" }
dep_pct = { git = "${FILE_URL_PREFIX}$DUAL_WORK/repo%2520name", version = "0.1.0" }
EOF
cat > "$DUAL_WORK/app/src/main.sdr" << 'EOF'
use std.str.intToStr
use dep_space.{val as valSp}
use dep_pct.{val as valPct}
def main(): Void = printLn(intToStr(valSp()) + "|" + intToStr(valPct()))
EOF
(cd "$DUAL_WORK/app" && SIDRA_HOME="$DUAL_WORK/ghome" "$ABS_SIDRA_39" fetch >/dev/null)

# Rewrite both entries in sidra.lock & both bare repos to pre-upgrade unencoded form
"${SIDRA_TEST_PYTHON:-python3}" - "$DUAL_WORK/app" "$DUAL_WORK/ghome" << 'PYEOF'
import hashlib, os, re, shutil, sys, urllib.parse
app_dir, ghome = sys.argv[1], sys.argv[2]
lock_p = os.path.join(app_dir, "sidra.lock")
lock_txt = open(lock_p, "r", encoding="utf-8").read()
urls = re.findall(r'url\s*=\s*"([^"]+)"', lock_txt)
assert len(urls) == 2, urls

def slug_of(u):
    return "".join(ch if (ch.isalnum() or ch in "-_") else "_" for ch in u)

db_root = os.path.join(ghome, "git", "db")
# Move to temp first to avoid colliding during rename, then to legacy full-slug unencoded names
moves = []
new_lock = lock_txt
for idx, enc_url in enumerate(urls):
    raw_url = urllib.parse.unquote(enc_url)
    assert raw_url != enc_url
    new_lock = new_lock.replace(f'"{enc_url}"', f'"{raw_url}"', 1)
    enc_slug = slug_of(enc_url)
    enc_short = enc_slug[-32:] if len(enc_slug) > 32 else enc_slug
    enc_h12 = hashlib.sha256(enc_url.encode("utf-8")).hexdigest()[:12]
    raw_slug = slug_of(raw_url)
    raw_h12 = hashlib.sha256(raw_url.encode("utf-8")).hexdigest()[:12]
    src = os.path.join(db_root, f"{enc_short}-{enc_h12}.git")
    tmp = os.path.join(db_root, f"tmp_{idx}.git")
    dst = os.path.join(db_root, f"{raw_slug}-{raw_h12}.git")
    assert os.path.isdir(src), src
    shutil.move(src, tmp)
    moves.append((tmp, dst))
for tmp, dst in moves:
    shutil.move(tmp, dst)
new_lock = re.sub(r'version\s*=\s*\d+', 'version = 1', new_lock, count=1)
open(lock_p, "w", encoding="utf-8").write(new_lock)
PYEOF

rm -rf "$DUAL_WORK/ghome/cache" "$DUAL_WORK/app/build"
# 1st fetch (migration from legacy lock) + 2nd consecutive fetch (post-migration stability,
# even after remotes retag v0.1.0 to new commits!)
DUAL_OUT_1="$(
    cd "$DUAL_WORK/app" &&
    SIDRA_HOME="$DUAL_WORK/ghome" "$ABS_SIDRA_39" fetch >/dev/null &&
    grep -q "$DUAL_SHA_SP" sidra.lock &&
    grep -q "$DUAL_SHA_PCT" sidra.lock &&
    SIDRA_HOME="$DUAL_WORK/ghome" "$ABS_SIDRA_39" build --runtime "$ABS_RT_39" >/dev/null &&
    "./build/dual_app$EXE_EXT"
)"
assert_eq "pkg_legacy_dual_space_and_pct20_lock_no_collision" "101|202" "$DUAL_OUT_1"

cat > "$DUAL_WORK/repo name/src/dep_space.sdr" << 'EOF'
pub def val(): Int = 901
EOF
git -C "$DUAL_WORK/repo name" add .
git -C "$DUAL_WORK/repo name" commit -q -m "space B"
git -C "$DUAL_WORK/repo name" tag -f v0.1.0
cat > "$DUAL_WORK/repo%20name/src/dep_pct.sdr" << 'EOF'
pub def val(): Int = 902
EOF
git -C "$DUAL_WORK/repo%20name" add .
git -C "$DUAL_WORK/repo%20name" commit -q -m "pct B"
git -C "$DUAL_WORK/repo%20name" tag -f v0.1.0

rm -rf "$DUAL_WORK/ghome/cache" "$DUAL_WORK/app/build"
DUAL_OUT_2="$(
    cd "$DUAL_WORK/app" &&
    SIDRA_HOME="$DUAL_WORK/ghome" "$ABS_SIDRA_39" fetch >/dev/null &&
    grep -q "$DUAL_SHA_SP" sidra.lock &&
    grep -q "$DUAL_SHA_PCT" sidra.lock &&
    SIDRA_HOME="$DUAL_WORK/ghome" "$ABS_SIDRA_39" build --runtime "$ABS_RT_39" >/dev/null &&
    "./build/dual_app$EXE_EXT"
)"
assert_eq "pkg_legacy_dual_second_fetch_stable_after_retag" "101|202" "$DUAL_OUT_2"

# Delete both remotes & extracted cache -> two consecutive offline fetches must both preserve 101|202!
rm -rf "$DUAL_WORK/repo name" "$DUAL_WORK/repo%20name" "$DUAL_WORK/ghome/cache" "$DUAL_WORK/app/build"
DUAL_OFF_OUT="$(
    cd "$DUAL_WORK/app" &&
    SIDRA_HOME="$DUAL_WORK/ghome" "$ABS_SIDRA_39" fetch >/dev/null &&
    grep -q "$DUAL_SHA_SP" sidra.lock &&
    grep -q "$DUAL_SHA_PCT" sidra.lock &&
    rm -rf "$DUAL_WORK/ghome/cache" &&
    SIDRA_HOME="$DUAL_WORK/ghome" "$ABS_SIDRA_39" fetch >/dev/null &&
    grep -q "$DUAL_SHA_SP" sidra.lock &&
    grep -q "$DUAL_SHA_PCT" sidra.lock &&
    SIDRA_HOME="$DUAL_WORK/ghome" "$ABS_SIDRA_39" build --runtime "$ABS_RT_39" >/dev/null &&
    "./build/dual_app$EXE_EXT"
)"
assert_eq "pkg_legacy_dual_two_offline_fetches_stable" "101|202" "$DUAL_OFF_OUT"

# Short-path / occupied dbDir collision: if dbDir for `a b` (`file:///.../a%20b`) is already
# occupied by `a%20b`'s legacy bare repo, fetching `a b` MUST NOT overwrite `a%20b`'s origin!
OCC_WORK="$TMP_DIR/t39_occ_bare"
mkdir -p "$OCC_WORK/a%20b/src" "$OCC_WORK/a b/src" "$OCC_WORK/app_pct/src" "$OCC_WORK/app_sp/src"
cat > "$OCC_WORK/a%20b/sidra.toml" << 'EOF'
name = "occ_pct"
version = "0.1.0"
EOF
cat > "$OCC_WORK/a%20b/src/occ_pct.sdr" << 'EOF'
pub def val(): Int = 505
EOF
git -C "$OCC_WORK/a%20b" init -q
git -C "$OCC_WORK/a%20b" config user.email "ci@sidra.test"
git -C "$OCC_WORK/a%20b" config user.name "Sidra CI"
git -C "$OCC_WORK/a%20b" add .
git -C "$OCC_WORK/a%20b" commit -q -m "occ pct"
git -C "$OCC_WORK/a%20b" tag v0.1.0

cat > "$OCC_WORK/a b/sidra.toml" << 'EOF'
name = "occ_sp"
version = "0.1.0"
EOF
cat > "$OCC_WORK/a b/src/occ_sp.sdr" << 'EOF'
pub def val(): Int = 606
EOF
git -C "$OCC_WORK/a b" init -q
git -C "$OCC_WORK/a b" config user.email "ci@sidra.test"
git -C "$OCC_WORK/a b" config user.name "Sidra CI"
git -C "$OCC_WORK/a b" add .
git -C "$OCC_WORK/a b" commit -q -m "occ sp"
git -C "$OCC_WORK/a b" tag v0.1.0

cat > "$OCC_WORK/app_pct/sidra.toml" << EOF
name = "app_pct"
version = "0.1.0"

[deps]
occ_pct = { git = "${FILE_URL_PREFIX}$OCC_WORK/a%2520b", version = "0.1.0" }
EOF
cat > "$OCC_WORK/app_pct/src/main.sdr" << 'EOF'
use std.str.intToStr
use occ_pct.val
def main(): Void = printLn(intToStr(val()))
EOF

cat > "$OCC_WORK/app_sp/sidra.toml" << EOF
name = "app_sp"
version = "0.1.0"

[deps]
occ_sp = { git = "${FILE_URL_PREFIX}$OCC_WORK/a b", version = "0.1.0" }
EOF
cat > "$OCC_WORK/app_sp/src/main.sdr" << 'EOF'
use std.str.intToStr
use occ_sp.val
def main(): Void = printLn(intToStr(val()))
EOF

(cd "$OCC_WORK/app_pct" && SIDRA_HOME="$OCC_WORK/ghome" "$ABS_SIDRA_39" fetch >/dev/null)
# Place `a%20b`'s bare repo at the exact short-slug `dbDir` that `a b` (`file:///.../a%20b`) wants!
"${SIDRA_TEST_PYTHON:-python3}" - "$OCC_WORK/app_pct" "$OCC_WORK/ghome" << 'PYEOF'
import hashlib, os, re, shutil, sys, urllib.parse
app_dir, ghome = sys.argv[1], sys.argv[2]
lock_p = os.path.join(app_dir, "sidra.lock")
lock_txt = open(lock_p, "r", encoding="utf-8").read()
m = re.search(r'url\s*=\s*"([^"]+)"', lock_txt)
assert m, lock_txt
enc_pct = m.group(1)
raw_pct = urllib.parse.unquote(enc_pct)  # equals canonUrl of `a b`!
def slug_of(u):
    return "".join(ch if (ch.isalnum() or ch in "-_") else "_" for ch in u)
def short_slug(u):
    s = slug_of(u)
    return s[-32:] if len(s) > 32 else s
db_root = os.path.join(ghome, "git", "db")
src = os.path.join(db_root, f"{short_slug(enc_pct)}-{hashlib.sha256(enc_pct.encode()).hexdigest()[:12]}.git")
# Occupy BOTH short-slug dbDir of `a b` AND legacy full-slug dir of `a%20b`
occ_short = os.path.join(db_root, f"{short_slug(raw_pct)}-{hashlib.sha256(raw_pct.encode()).hexdigest()[:12]}.git")
occ_full = os.path.join(db_root, f"{slug_of(raw_pct)}-{hashlib.sha256(raw_pct.encode()).hexdigest()[:12]}.git")
assert os.path.isdir(src), src
if occ_short != occ_full:
    shutil.copytree(src, occ_short)
shutil.move(src, occ_full)
legacy_lock = re.sub(r'version\s*=\s*\d+', 'version = 1', lock_txt.replace(f'"{enc_pct}"', f'"{raw_pct}"'), count=1)
open(lock_p, "w", encoding="utf-8").write(legacy_lock)
PYEOF

# Now fetch `a b` in the SAME SIDRA_HOME -> must allocate disambiguated dir without clobbering `a%20b`!
OCC_SP_OUT="$(cd "$OCC_WORK/app_sp" && SIDRA_HOME="$OCC_WORK/ghome" "$ABS_SIDRA_39" fetch >/dev/null && SIDRA_HOME="$OCC_WORK/ghome" "$ABS_SIDRA_39" build --runtime "$ABS_RT_39" >/dev/null && "./build/app_sp$EXE_EXT")"
# Remove `a%20b` remote and clear extracted cache -> `app_pct` must still recover 505 offline!
rm -rf "$OCC_WORK/a%20b" "$OCC_WORK/ghome/cache" "$OCC_WORK/app_pct/build"
OCC_PCT_OUT="$(cd "$OCC_WORK/app_pct" && SIDRA_HOME="$OCC_WORK/ghome" "$ABS_SIDRA_39" fetch >/dev/null && SIDRA_HOME="$OCC_WORK/ghome" "$ABS_SIDRA_39" build --runtime "$ABS_RT_39" >/dev/null && "./build/app_pct$EXE_EXT")"
assert_eq "pkg_short_path_bare_repo_no_overwrite_offline_recovery" "606|505" "$OCC_SP_OUT|$OCC_PCT_OUT"

# 413. Legacy unencoded sidra.toml migration, git add/fetch edge cases & Win64 C ABI
ABS_SIDRA_39="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT_39="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
# `dep one` also exists on disk: 1st fetch migrates to `dep%2520one` & preserves `dep%20one` SHA,
# and 2nd consecutive fetch stays pinned to `dep%20one`!
LTM_WORK="$TMP_DIR/t39_legacy_toml_pct"
mkdir -p "$LTM_WORK/dep%20one/src" "$LTM_WORK/dep one/src" "$LTM_WORK/app/src"
cat > "$LTM_WORK/dep%20one/sidra.toml" << 'EOF'
name = "dep"
version = "0.1.0"
EOF
cat > "$LTM_WORK/dep%20one/src/dep.sdr" << 'EOF'
pub def val(): Int = 707
EOF
git -C "$LTM_WORK/dep%20one" init -q
git -C "$LTM_WORK/dep%20one" config user.email "ci@sidra.test"
git -C "$LTM_WORK/dep%20one" config user.name "Sidra CI"
git -C "$LTM_WORK/dep%20one" add .
git -C "$LTM_WORK/dep%20one" commit -q -m "litpct A"
git -C "$LTM_WORK/dep%20one" tag v0.1.0
LTM_SHA_PCT="$(git -C "$LTM_WORK/dep%20one" rev-parse HEAD)"

cat > "$LTM_WORK/dep one/sidra.toml" << 'EOF'
name = "dep"
version = "0.1.0"
EOF
cat > "$LTM_WORK/dep one/src/dep.sdr" << 'EOF'
pub def val(): Int = 808
EOF
git -C "$LTM_WORK/dep one" init -q
git -C "$LTM_WORK/dep one" config user.email "ci@sidra.test"
git -C "$LTM_WORK/dep one" config user.name "Sidra CI"
git -C "$LTM_WORK/dep one" add .
git -C "$LTM_WORK/dep one" commit -q -m "space sibling"
git -C "$LTM_WORK/dep one" tag v0.1.0

cat > "$LTM_WORK/app/sidra.toml" << EOF
# Keep this comment untouched: "file:///.../dep%20one"
name = "ltm_app"
version = "0.1.0"

[deps]
dep = { git = "${FILE_URL_PREFIX}$LTM_WORK/dep%2520one", version = "0.1.0" }
EOF
cat > "$LTM_WORK/app/src/main.sdr" << 'EOF'
use std.str.intToStr
use dep.val
def main(): Void = printLn(intToStr(val()))
EOF
(cd "$LTM_WORK/app" && SIDRA_HOME="$LTM_WORK/ghome" "$ABS_SIDRA_39" fetch >/dev/null)
# Downgrade BOTH sidra.toml and sidra.lock to legacy pre-upgrade unencoded `file:///.../dep%20one`!
"${SIDRA_TEST_PYTHON:-python3}" - "$LTM_WORK/app" "$LTM_WORK/ghome" << 'PYEOF'
import hashlib, os, re, shutil, sys, urllib.parse
app_dir, ghome = sys.argv[1], sys.argv[2]
lock_p = os.path.join(app_dir, "sidra.lock")
toml_p = os.path.join(app_dir, "sidra.toml")
lock_txt = open(lock_p, "r", encoding="utf-8").read()
m = re.search(r'url\s*=\s*"([^"]+)"', lock_txt)
assert m, lock_txt
enc_url = m.group(1)
raw_url = urllib.parse.unquote(enc_url)
assert enc_url.endswith("/dep%2520one") and raw_url.endswith("/dep%20one"), (enc_url, raw_url)
legacy_lock = re.sub(r'version\s*=\s*\d+', 'version = 1', lock_txt.replace(f'"{enc_url}"', f'"{raw_url}"'), count=1)
open(lock_p, "w", encoding="utf-8").write(legacy_lock)
open(os.path.join(app_dir, "sidra.lock.v1"), "w", encoding="utf-8").write(legacy_lock)
toml_txt = open(toml_p, "r", encoding="utf-8").read()
open(toml_p, "w", encoding="utf-8").write(toml_txt.replace("dep%2520one", "dep%20one"))
def slug_of(u):
    return "".join(ch if (ch.isalnum() or ch in "-_") else "_" for ch in u)
enc_slug = slug_of(enc_url)
enc_short = enc_slug[-32:] if len(enc_slug) > 32 else enc_slug
db_root = os.path.join(ghome, "git", "db")
src = os.path.join(db_root, f"{enc_short}-{hashlib.sha256(enc_url.encode()).hexdigest()[:12]}.git")
dst = os.path.join(db_root, f"{slug_of(raw_url)}-{hashlib.sha256(raw_url.encode()).hexdigest()[:12]}.git")
shutil.move(src, dst)
PYEOF

# Fixture 1: Read-only root sidra.toml (with comment) must stay untouched while v2 lock records raw_url!
cp "$LTM_WORK/app/sidra.toml" "$LTM_WORK/app/sidra.toml.before"
if [ "$IS_WIN" = "0" ]; then chmod 444 "$LTM_WORK/app/sidra.toml"; fi
rm -rf "$LTM_WORK/ghome/cache" "$LTM_WORK/app/build"
LTM_OUT_1="$(
    cd "$LTM_WORK/app" &&
    SIDRA_HOME="$LTM_WORK/ghome" "$ABS_SIDRA_39" fetch >/dev/null &&
    grep -q "$LTM_SHA_PCT" sidra.lock &&
    grep -q 'raw_url' sidra.lock &&
    SIDRA_HOME="$LTM_WORK/ghome" "$ABS_SIDRA_39" build --dev --runtime "$ABS_RT_39" >/dev/null &&
    "./build/ltm_app$EXE_EXT"
)"
if ! cmp -s "$LTM_WORK/app/sidra.toml.before" "$LTM_WORK/app/sidra.toml"; then
    echo "FAIL [pkg_legacy_readonly_toml_untouched]: sidra.toml was modified!" >&2
    exit 1
fi
echo "PASS [pkg_legacy_readonly_toml_untouched]: sidra.toml byte-for-byte untouched"
PASS=$((PASS + 1))
# Retag dep%20one to B and run 2nd fetch with read-only sidra.toml -> must stay pinned to A (707)!
cat > "$LTM_WORK/dep%20one/src/dep.sdr" << 'EOF'
pub def val(): Int = 999
EOF
git -C "$LTM_WORK/dep%20one" add .
git -C "$LTM_WORK/dep%20one" commit -q -m "litpct B"
git -C "$LTM_WORK/dep%20one" tag -f v0.1.0
rm -rf "$LTM_WORK/ghome/cache" "$LTM_WORK/app/build"
LTM_OUT_2="$(
    cd "$LTM_WORK/app" &&
    SIDRA_HOME="$LTM_WORK/ghome" "$ABS_SIDRA_39" fetch >/dev/null &&
    grep -q "$LTM_SHA_PCT" sidra.lock &&
    SIDRA_HOME="$LTM_WORK/ghome" "$ABS_SIDRA_39" build --dev --runtime "$ABS_RT_39" >/dev/null &&
    "./build/ltm_app$EXE_EXT"
)"
if [ "$IS_WIN" = "0" ]; then chmod 644 "$LTM_WORK/app/sidra.toml"; fi
assert_eq "pkg_legacy_toml_and_v1_lock_litpct_with_space_sibling" "707|707" "$LTM_OUT_1|$LTM_OUT_2"

# Fixture 2: Transitive dependency `mid_pkg` whose immutable sidra.toml references `file:///.../dep%20one`
mkdir -p "$LTM_WORK/mid_pkg/src" "$LTM_WORK/trans_app/src"
cat > "$LTM_WORK/mid_pkg/sidra.toml" << EOF
name = "mid_pkg"
version = "0.1.0"

[deps]
dep = { git = "${FILE_URL_PREFIX}$LTM_WORK/dep%20one", version = "0.1.0" }
EOF
cat > "$LTM_WORK/mid_pkg/src/mid_pkg.sdr" << 'EOF'
use dep.val
pub def midVal(): Int = val() + 1
EOF
git -C "$LTM_WORK/mid_pkg" init -q
git -C "$LTM_WORK/mid_pkg" config user.email "ci@sidra.test"
git -C "$LTM_WORK/mid_pkg" config user.name "Sidra CI"
git -C "$LTM_WORK/mid_pkg" add .
git -C "$LTM_WORK/mid_pkg" commit -q -m "mid init"
git -C "$LTM_WORK/mid_pkg" tag v0.1.0
cat > "$LTM_WORK/trans_app/sidra.toml" << EOF
name = "trans_app"
version = "0.1.0"

[deps]
mid_pkg = { git = "${FILE_URL_PREFIX}$LTM_WORK/mid_pkg", version = "0.1.0" }
EOF
cat > "$LTM_WORK/trans_app/src/main.sdr" << 'EOF'
use std.str.intToStr
use mid_pkg.midVal
def main(): Void = printLn(intToStr(midVal()))
EOF
# Seed v1 lock containing `dep%20one` (at A = 707) -> 1st & 2nd fetches must both keep 708 (not 809)!
cp "$LTM_WORK/app/sidra.lock.v1" "$LTM_WORK/trans_app/sidra.lock"
LTM_TRANS_OUT="$(
    cd "$LTM_WORK/trans_app" &&
    SIDRA_HOME="$LTM_WORK/ghome" "$ABS_SIDRA_39" fetch >/dev/null &&
    grep -q "$LTM_SHA_PCT" sidra.lock &&
    rm -rf "$LTM_WORK/ghome/cache" &&
    SIDRA_HOME="$LTM_WORK/ghome" "$ABS_SIDRA_39" fetch >/dev/null &&
    grep -q "$LTM_SHA_PCT" sidra.lock &&
    SIDRA_HOME="$LTM_WORK/ghome" "$ABS_SIDRA_39" build --dev --runtime "$ABS_RT_39" >/dev/null &&
    "./build/trans_app$EXE_EXT"
)"
assert_eq "pkg_legacy_transitive_litpct_two_fetches_stable" "708" "$LTM_TRANS_OUT"

# Fixture 3: Extracted-cache-only (`cache/p/...`) recovery when remote `dep%20one` & `git/db` are
# both deleted, v1 lock is restored, and sibling `dep one` (808) still sits on disk!
rm -rf "$LTM_WORK/dep%20one" "$LTM_WORK/ghome/git" "$LTM_WORK/app/build"
cp "$LTM_WORK/app/sidra.lock.v1" "$LTM_WORK/app/sidra.lock"
LTM_CACHE_ONLY_OUT="$(
    cd "$LTM_WORK/app" &&
    SIDRA_HOME="$LTM_WORK/ghome" "$ABS_SIDRA_39" fetch >/dev/null &&
    grep -q "$LTM_SHA_PCT" sidra.lock &&
    SIDRA_HOME="$LTM_WORK/ghome" "$ABS_SIDRA_39" build --dev --runtime "$ABS_RT_39" >/dev/null &&
    "./build/ltm_app$EXE_EXT"
)"
assert_eq "pkg_legacy_cache_only_litpct_ignores_space_sibling" "707" "$LTM_CACHE_ONLY_OUT"

# 4131. Legacy unencoded sidra.toml migration: scoped raw_url & sidra.local.toml stability
ABS_SIDRA_39="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT_39="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
# Fixture 4: After migrating legacy alias `literal` (`dep%20one` -> 101), adding the space repo
# via `sidra add` under a new alias `spaced` (`dep one` -> 202) MUST NOT be hijacked by `raw_url`!
SCP_WORK="$TMP_DIR/t39_scoped_raw_url"
mkdir -p "$SCP_WORK/dep%20one/src" "$SCP_WORK/dep one/src" "$SCP_WORK/app/src"
cat > "$SCP_WORK/dep%20one/sidra.toml" << 'EOF'
name = "lit_pkg"
version = "0.1.0"
EOF
cat > "$SCP_WORK/dep%20one/src/lit_pkg.sdr" << 'EOF'
pub def val(): Int = 101
EOF
git -C "$SCP_WORK/dep%20one" init -q
git -C "$SCP_WORK/dep%20one" config user.email "ci@sidra.test"
git -C "$SCP_WORK/dep%20one" config user.name "Sidra CI"
git -C "$SCP_WORK/dep%20one" add .
git -C "$SCP_WORK/dep%20one" commit -q -m "lit 101"
git -C "$SCP_WORK/dep%20one" tag v0.1.0
SCP_SHA_LIT="$(git -C "$SCP_WORK/dep%20one" rev-parse HEAD)"

cat > "$SCP_WORK/dep one/sidra.toml" << 'EOF'
name = "sp_pkg"
version = "0.1.0"
EOF
cat > "$SCP_WORK/dep one/src/sp_pkg.sdr" << 'EOF'
pub def val(): Int = 202
EOF
git -C "$SCP_WORK/dep one" init -q
git -C "$SCP_WORK/dep one" config user.email "ci@sidra.test"
git -C "$SCP_WORK/dep one" config user.name "Sidra CI"
git -C "$SCP_WORK/dep one" add .
git -C "$SCP_WORK/dep one" commit -q -m "sp 202"
git -C "$SCP_WORK/dep one" tag v0.1.0
SCP_SHA_SP="$(git -C "$SCP_WORK/dep one" rev-parse HEAD)"

cat > "$SCP_WORK/app/sidra.toml" << EOF
name = "scp_app"
version = "0.1.0"

[deps]
literal = { git = "${FILE_URL_PREFIX}$SCP_WORK/dep%2520one", version = "0.1.0" }
EOF
cat > "$SCP_WORK/app/src/main.sdr" << 'EOF'
use std.str.intToStr
use literal.val
def main(): Void = printLn(intToStr(val()))
EOF
(cd "$SCP_WORK/app" && SIDRA_HOME="$SCP_WORK/ghome" "$ABS_SIDRA_39" fetch >/dev/null)
# Downgrade `literal` to legacy unencoded `dep%20one` in sidra.toml + v1 lock, then migrate
"${SIDRA_TEST_PYTHON:-python3}" - "$SCP_WORK/app" << 'PYEOF'
import os, re, sys, urllib.parse
app_dir = sys.argv[1]
lock_p = os.path.join(app_dir, "sidra.lock")
toml_p = os.path.join(app_dir, "sidra.toml")
lock_txt = open(lock_p, "r", encoding="utf-8").read()
m = re.search(r'url\s*=\s*"([^"]+)"', lock_txt)
enc_url = m.group(1)
raw_url = urllib.parse.unquote(enc_url)
open(lock_p, "w", encoding="utf-8").write(
    re.sub(r'version\s*=\s*\d+', 'version = 1', lock_txt.replace(f'"{enc_url}"', f'"{raw_url}"'), count=1)
)
toml_txt = open(toml_p, "r", encoding="utf-8").read()
open(toml_p, "w", encoding="utf-8").write(toml_txt.replace("dep%2520one", "dep%20one"))
PYEOF
(cd "$SCP_WORK/app" && SIDRA_HOME="$SCP_WORK/ghome" "$ABS_SIDRA_39" fetch >/dev/null)
# Now add the space repo under new alias `spaced` via `sidra add`!
(cd "$SCP_WORK/app" && SIDRA_HOME="$SCP_WORK/ghome" "$ABS_SIDRA_39" add "${FILE_URL_PREFIX}$SCP_WORK/dep%20one" --as spaced --version 0.1.0 >/dev/null)
cat > "$SCP_WORK/app/src/main.sdr" << 'EOF'
use std.str.intToStr
use literal.{val as valLit}
use spaced.{val as valSp}
def main(): Void = printLn(intToStr(valLit()) + "|" + intToStr(valSp()))
EOF
SCP_OUT="$(
    cd "$SCP_WORK/app" &&
    SIDRA_HOME="$SCP_WORK/ghome" "$ABS_SIDRA_39" fetch >/dev/null &&
    grep -q "$SCP_SHA_LIT" sidra.lock &&
    grep -q "$SCP_SHA_SP" sidra.lock &&
    SIDRA_HOME="$SCP_WORK/ghome" "$ABS_SIDRA_39" build --dev --runtime "$ABS_RT_39" >/dev/null &&
    "./build/scp_app$EXE_EXT"
)"
assert_eq "pkg_legacy_raw_url_scoped_no_hijack_new_add_spaced" "101|202" "$SCP_OUT"

# Also verify the direct upgrade order WITHOUT prior `sidra fetch` (`v1 lock -> direct sidra add`):
mkdir -p "$SCP_WORK/app_direct/src"
cat > "$SCP_WORK/app_direct/sidra.toml" << EOF
name = "scp_app_direct"
version = "0.1.0"

[deps]
literal = { git = "${FILE_URL_PREFIX}$SCP_WORK/dep%2520one", version = "0.1.0" }
EOF
cat > "$SCP_WORK/app_direct/src/main.sdr" << 'EOF'
use std.str.intToStr
use literal.{val as valLit}
use spaced.{val as valSp}
def main(): Void = printLn(intToStr(valLit()) + "|" + intToStr(valSp()))
EOF
(cd "$SCP_WORK/app_direct" && SIDRA_HOME="$SCP_WORK/ghome_dir" "$ABS_SIDRA_39" fetch >/dev/null)
"${SIDRA_TEST_PYTHON:-python3}" - "$SCP_WORK/app_direct" << 'PYEOF'
import os, re, sys, urllib.parse
app_dir = sys.argv[1]
lock_p = os.path.join(app_dir, "sidra.lock")
toml_p = os.path.join(app_dir, "sidra.toml")
lock_txt = open(lock_p, "r", encoding="utf-8").read()
m = re.search(r'url\s*=\s*"([^"]+)"', lock_txt)
enc_url = m.group(1)
raw_url = urllib.parse.unquote(enc_url)
open(lock_p, "w", encoding="utf-8").write(
    re.sub(r'version\s*=\s*\d+', 'version = 1', lock_txt.replace(f'"{enc_url}"', f'"{raw_url}"'), count=1)
)
toml_txt = open(toml_p, "r", encoding="utf-8").read()
open(toml_p, "w", encoding="utf-8").write(toml_txt.replace("dep%2520one", "dep%20one"))
PYEOF
# Directly run `sidra add` as the FIRST post-upgrade command (NO prior `sidra fetch`!)
SCP_DIRECT_OUT="$(
    cd "$SCP_WORK/app_direct" &&
    SIDRA_HOME="$SCP_WORK/ghome_dir" "$ABS_SIDRA_39" add "${FILE_URL_PREFIX}$SCP_WORK/dep%20one" --as spaced --version 0.1.0 >/dev/null &&
    grep -q "$SCP_SHA_LIT" sidra.lock &&
    grep -q "$SCP_SHA_SP" sidra.lock &&
    SIDRA_HOME="$SCP_WORK/ghome_dir" "$ABS_SIDRA_39" fetch >/dev/null &&
    grep -q "$SCP_SHA_LIT" sidra.lock &&
    grep -q "$SCP_SHA_SP" sidra.lock &&
    SIDRA_HOME="$SCP_WORK/ghome_dir" "$ABS_SIDRA_39" build --dev --runtime "$ABS_RT_39" >/dev/null &&
    "./build/scp_app_direct$EXE_EXT"
)"
assert_eq "pkg_legacy_v1_direct_add_spaced_no_prior_fetch" "101|202" "$SCP_DIRECT_OUT"

# Also verify `sidra add <dep one> --as literal` (upserting/replacing an existing migrated alias)
# bypasses stale `raw_from` and switches `literal` cleanly from 101 -> 202!
cat > "$SCP_WORK/app/src/main.sdr" << 'EOF'
use std.str.intToStr
use literal.val
def main(): Void = printLn(intToStr(val()))
EOF
SCP_UPSERT_OUT="$(
    cd "$SCP_WORK/app" &&
    SIDRA_HOME="$SCP_WORK/ghome" "$ABS_SIDRA_39" add "$SCP_WORK/dep one" --as literal --version 0.1.0 >/dev/null &&
    grep -q "$SCP_SHA_SP" sidra.lock &&
    SIDRA_HOME="$SCP_WORK/ghome" "$ABS_SIDRA_39" fetch >/dev/null &&
    SIDRA_HOME="$SCP_WORK/ghome" "$ABS_SIDRA_39" build --dev --runtime "$ABS_RT_39" >/dev/null &&
    "./build/scp_app$EXE_EXT"
)"
assert_eq "pkg_legacy_add_upsert_replaces_migrated_alias" "202" "$SCP_UPSERT_OUT"

# Also verify BOTH paths when a comment-only `sidra.local.toml` exists (so `sidra.lock` is NOT
# rewritten by `add`/`fetch`): explicit `add` marks `url_encoding = "pct"` in `sidra.toml` so
# subsequent `fetch`/`build` keep 101|202 (new alias) and 202 (upsert) while leaving `sidra.lock` untouched!
mkdir -p "$SCP_WORK/app_local/src"
cat > "$SCP_WORK/app_local/sidra.toml" << EOF
name = "scp_app_local"
version = "0.1.0"

[deps]
literal = { git = "${FILE_URL_PREFIX}$SCP_WORK/dep%2520one", version = "0.1.0" }
EOF
cat > "$SCP_WORK/app_local/src/main.sdr" << 'EOF'
use std.str.intToStr
use literal.{val as valLit}
use spaced.{val as valSp}
def main(): Void = printLn(intToStr(valLit()) + "|" + intToStr(valSp()))
EOF
(cd "$SCP_WORK/app_local" && SIDRA_HOME="$SCP_WORK/ghome_loc" "$ABS_SIDRA_39" fetch >/dev/null)
"${SIDRA_TEST_PYTHON:-python3}" - "$SCP_WORK/app_local" << 'PYEOF'
import os, re, sys, urllib.parse
app_dir = sys.argv[1]
lock_p = os.path.join(app_dir, "sidra.lock")
toml_p = os.path.join(app_dir, "sidra.toml")
lock_txt = open(lock_p, "r", encoding="utf-8").read()
m = re.search(r'url\s*=\s*"([^"]+)"', lock_txt)
enc_url = m.group(1)
raw_url = urllib.parse.unquote(enc_url)
open(lock_p, "w", encoding="utf-8").write(
    re.sub(r'version\s*=\s*\d+', 'version = 1', lock_txt.replace(f'"{enc_url}"', f'"{raw_url}"'), count=1)
)
toml_txt = open(toml_p, "r", encoding="utf-8").read()
open(toml_p, "w", encoding="utf-8").write(toml_txt.replace("dep%2520one", "dep%20one"))
PYEOF
cp "$SCP_WORK/app_local/sidra.lock" "$SCP_WORK/app_local/sidra.lock.before"
printf "# comment-only local override file\n" > "$SCP_WORK/app_local/sidra.local.toml"
SCP_LOC_ADD_OUT="$(
    cd "$SCP_WORK/app_local" &&
    SIDRA_HOME="$SCP_WORK/ghome_loc" "$ABS_SIDRA_39" add "$SCP_WORK/dep one" --as spaced --version 0.1.0 >/dev/null &&
    SIDRA_HOME="$SCP_WORK/ghome_loc" "$ABS_SIDRA_39" fetch >/dev/null &&
    cmp -s sidra.lock.before sidra.lock &&
    SIDRA_HOME="$SCP_WORK/ghome_loc" "$ABS_SIDRA_39" build --dev --runtime "$ABS_RT_39" >/dev/null &&
    "./build/scp_app_local$EXE_EXT"
)"
assert_eq "pkg_legacy_local_toml_direct_add_spaced_stable" "101|202" "$SCP_LOC_ADD_OUT"

cat > "$SCP_WORK/app_local/src/main.sdr" << 'EOF'
use std.str.intToStr
use literal.val
def main(): Void = printLn(intToStr(val()))
EOF
SCP_LOC_UPSERT_OUT="$(
    cd "$SCP_WORK/app_local" &&
    SIDRA_HOME="$SCP_WORK/ghome_loc" "$ABS_SIDRA_39" add "$SCP_WORK/dep one" --as literal --version 0.1.0 >/dev/null &&
    SIDRA_HOME="$SCP_WORK/ghome_loc" "$ABS_SIDRA_39" fetch >/dev/null &&
    cmp -s sidra.lock.before sidra.lock &&
    SIDRA_HOME="$SCP_WORK/ghome_loc" "$ABS_SIDRA_39" build --dev --runtime "$ABS_RT_39" >/dev/null &&
    "./build/scp_app_local$EXE_EXT"
)"
assert_eq "pkg_legacy_local_toml_upsert_replaces_alias_stable" "202" "$SCP_LOC_UPSERT_OUT"

# 4132. POSIX literal-backslash bare repo & Win64 C ABI lowering
ABS_SIDRA_39="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT_39="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
# POSIX filename with literal backslash (`dep\one`) must NOT be mangled by winSlashNorm
if [ "$IS_WIN" = "0" ]; then
    BS_WORK="$TMP_DIR/t39_posix_bs"
    mkdir -p "$BS_WORK/dep\\one/src" "$BS_WORK/app/src"
    cat > "$BS_WORK/dep\\one/sidra.toml" << 'EOF'
name = "bs_dep"
version = "0.1.0"
EOF
    cat > "$BS_WORK/dep\\one/src/bs_dep.sdr" << 'EOF'
pub def val(): Int = 404
EOF
    git -C "$BS_WORK/dep\\one" init -q
    git -C "$BS_WORK/dep\\one" config user.email "ci@sidra.test"
    git -C "$BS_WORK/dep\\one" config user.name "Sidra CI"
    git -C "$BS_WORK/dep\\one" add .
    git -C "$BS_WORK/dep\\one" commit -q -m "bs A"
    git -C "$BS_WORK/dep\\one" tag v0.1.0
    BS_SHA_A="$(git -C "$BS_WORK/dep\\one" rev-parse HEAD)"

    cat > "$BS_WORK/app/sidra.toml" << EOF
name = "bs_app"
version = "0.1.0"

[deps]
bs_dep = { git = 'file://$BS_WORK/dep\one', version = "0.1.0" }
EOF
    cat > "$BS_WORK/app/src/main.sdr" << 'EOF'
use std.str.intToStr
use bs_dep.val
def main(): Void = printLn(intToStr(val()))
EOF
    (cd "$BS_WORK/app" && SIDRA_HOME="$BS_WORK/ghome" "$ABS_SIDRA_39" fetch >/dev/null)
    "${SIDRA_TEST_PYTHON:-python3}" - "$BS_WORK/app" << 'PYEOF'
import os, re, sys
lock_p = os.path.join(sys.argv[1], "sidra.lock")
lock_txt = open(lock_p, "r", encoding="utf-8").read()
open(lock_p, "w", encoding="utf-8").write(re.sub(r'version\s*=\s*\d+', 'version = 1', lock_txt, count=1))
PYEOF
    cat > "$BS_WORK/dep\\one/src/bs_dep.sdr" << 'EOF'
pub def val(): Int = 999
EOF
    git -C "$BS_WORK/dep\\one" add .
    git -C "$BS_WORK/dep\\one" commit -q -m "bs B"
    git -C "$BS_WORK/dep\\one" tag -f v0.1.0
    rm -rf "$BS_WORK/ghome/cache" "$BS_WORK/app/build"
    BS_OUT="$(
        cd "$BS_WORK/app" &&
        SIDRA_HOME="$BS_WORK/ghome" "$ABS_SIDRA_39" fetch >/dev/null &&
        grep -q "$BS_SHA_A" sidra.lock &&
        SIDRA_HOME="$BS_WORK/ghome" "$ABS_SIDRA_39" build --dev --runtime "$ABS_RT_39" >/dev/null &&
        "./build/bs_app$EXE_EXT"
    )"
    assert_eq "pkg_posix_backslash_repo_v1_lock_pinned" "404" "$BS_OUT"
fi

# 4133. Win64 C ABI struct lowering & zero raw `_setjmp` in emitted LLVM IR
cat > "$TMP_DIR/t39_win64_abi.sdr" << 'EOF'
use std.option.None
use std.result.{Ok, Err}
use loader.{loadSingleSourceProgramWithPkgsNamed, MkPkgSpec}
use infer.inferProgram
use core.pipeline.lowerToCore
use codegen.emitProgramLlvmIrForTarget

def containsSub(hay: String, needle: String): Bool = {
    let hn = strLen(hay);
    let nn = strLen(needle);
    if (nn == 0) true
    else if (nn > hn) false
    else {
        let i = cellNew(0);
        let found = cellNew(false);
        while (cellGet(i) <= hn - nn && !cellGet(found)) {
            if (strSlice(hay, cellGet(i), cellGet(i) + nn) == needle) cellSet(found, true)
            else cellSet(i, cellGet(i) + 1)
        };
        cellGet(found)
    }
}

def main(): Void = {
    let src =
        "extern data Box8 { x: Float }\n"
        + "extern data Vec3 { a: Int, b: Int, c: Int }\n"
        + "extern data Pair16 { x: Float, y: Float }\n"
        + "extern \"c_box8\" def c_box8(v: Box8): Box8\n"
        + "extern \"c_vec3\" def c_vec3(v: Vec3): Vec3\n"
        + "extern \"c_pair16\" def c_pair16(v: Pair16): Pair16\n"
        + "def main(): Void = {\n"
        + "    let _ = c_box8(Box8 { x: 1.0 });\n"
        + "    let _ = c_vec3(Vec3 { a: 1, b: 2, c: 3 });\n"
        + "    let _ = c_pair16(Pair16 { x: 1.0, y: 2.0 });\n"
        + "    ()\n"
        + "}\n";
    let spec = MkPkgSpec { pkgId: "", pkgName: "", srcRoots: Nil, deps: Nil };
    match loadSingleSourceProgramWithPkgsNamed("win64.sdr", src, spec, Nil, Nil) {
        Err(e) -> printLn("LOAD_ERR:" + e),
        Ok(defs) -> match inferProgram(defs) {
            Err(e) -> printLn("INF_ERR:" + e),
            Ok(inf) -> match lowerToCore(inf) {
                Err(e) -> printLn("CORE_ERR:" + e),
                Ok(cp) -> {
                    let ir = emitProgramLlvmIrForTarget(cp, "x86_64", "windows", Nil, false, None);
                    let okBox8 = containsSub(ir, "declare i64 @c_box8(i64)");
                    let okVec3 = containsSub(ir, "declare void @c_vec3(ptr sret({ i64, i64, i64 }) align 8, ptr)");
                    let okPair16 = containsSub(ir, "declare void @c_pair16(ptr sret({ double, double }) align 8, ptr)");
                    let noByval = !containsSub(ir, "byval(");
                    let noSetjmp = !containsSub(ir, "@_setjmp");
                    let hasCapture = containsSub(ir, "call void @gc_enter_blocking_capture()");
                    printLn(
                        (if (okBox8) "1" else "0") + "|"
                        + (if (okVec3) "1" else "0") + "|"
                        + (if (okPair16) "1" else "0") + "|"
                        + (if (noByval) "1" else "0") + "|"
                        + (if (noSetjmp) "1" else "0") + "|"
                        + (if (hasCapture) "1" else "0")
                    )
                },
            },
        },
    }
}
EOF
"$SIDRA_BIN" --dev --src-root src --pkg "parsec=$PARSEC_PKG_SRC" --pkg "json=$JSON_PKG_SRC" --pkg "toml=$TOML_PKG_SRC" --dep "json:parsec=parsec" --dep "toml:parsec=parsec" -o "$TMP_DIR/t39_win64_abi" "$TMP_DIR/t39_win64_abi.sdr"
assert_eq "win64_c_abi_and_blocking_capture" "1|1|1|1|1|1" "$("$TMP_DIR/t39_win64_abi")"

# 414. Blocking capture callee-saved register GC roots under -O2 across a blocking FFI call + major GC
cat > "$TMP_DIR/t39_blocking_roots.c" << 'EOF'
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "gc.h"
#include "sdr_os_thread.h"

static void *collector_thread(void *arg)
{
    (void)arg;
    gc_thread_attach(__builtin_frame_address(0));
    gc_collect_major();
    gc_collect_major();
    gc_thread_detach();
    return NULL;
}

__attribute__((noinline)) static void blocking_ffi_clobber_below_sp(void)
{
    /* Overwrite 512 bytes of stack below caller SP_F while another thread runs major GC */
    volatile uint64_t scratch[64];
    for (int i = 0; i < 64; i++) scratch[i] = 0xDEADBEEFCAFEBABEULL;
    sdr_thread_t t;
    if (sdr_thread_create(&t, collector_thread, NULL, false) == 0) {
        sdr_thread_join(t);
    }
    (void)scratch[0];
}

__attribute__((noinline)) static int test_reg_roots(void)
{
    /* Allocate 4 distinct heap objects whose only live references are kept in callee-saved GPRs */
    uint64_t *a = (uint64_t *)gc_alloc_atomic(32);
    uint64_t *b = (uint64_t *)gc_alloc_atomic(32);
    uint64_t *c = (uint64_t *)gc_alloc_atomic(32);
    uint64_t *d = (uint64_t *)gc_alloc_atomic(32);
    a[0] = 0x1111222233334444ULL;
    b[0] = 0x5555666677778888ULL;
    c[0] = 0x9999AAAABBBBCCCCULL;
    d[0] = 0xDDDDEEEEFFFF0001ULL;

    /* Force pointers into registers across the blocking capture + FFI call */
    __asm__ volatile("" : "+r"(a), "+r"(b), "+r"(c), "+r"(d) :: "memory");
    gc_enter_blocking_capture();
    blocking_ffi_clobber_below_sp();
    gc_leave_blocking();

    int ok = gc_is_obj_marked(a) && gc_is_obj_marked(b) && gc_is_obj_marked(c) && gc_is_obj_marked(d)
          && a[0] == 0x1111222233334444ULL
          && b[0] == 0x5555666677778888ULL
          && c[0] == 0x9999AAAABBBBCCCCULL
          && d[0] == 0xDDDDEEEEFFFF0001ULL;
    return ok ? 1 : 0;
}

int main(void)
{
    uint64_t anchor = 0;
    gc_init_with_stack(131072, &anchor);
    gc_enable_generational();
    int ok = test_reg_roots();
    printf("%d\n", ok);
    return ok ? 0 : 1;
}
EOF
"$CC" $HOST_CC_TARGET -O2 -Iruntime/include $HOST_CC_PTHREAD "$TMP_DIR/t39_blocking_roots.c" "$SIDRA_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/t39_blocking_roots$EXE_EXT"
assert_eq "blocking_capture_callee_saved_roots_O2" "1" "$("$TMP_DIR/t39_blocking_roots$EXE_EXT")"

# 420. Numeric parsing/round-trip, IntMap avalanche, NaN != NaN, JS sys/path externs & zeroed arrayNew
cat > "$TMP_DIR/t41_semantics.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.str.{parseInt, parseInt64, parseFloat, floatToStr, i64ToStr, intToStr, boolToStr}
use std.map.{Map, mapNew, mapInsert, mapGet}
use std.codec.{Value, VFloat, VInt, VObj}
use json.{parse as jsonParse, stringify as jsonStringify}
use toml.{parse as tomlParse, stringify as tomlStringify}
use std.path.pathJoin
use sys.io.{print, eprint}

def isErrRes(r: Result a b): Bool = match r {
    Err(_) -> true,
    Ok(_) -> false,
}

def main(): Void = {
    // 1. Strict Int64 & Int overflow checks (including 2^64 wrap-to-zero regression)
    let ov1 = isErrRes(parseInt64("9223372036854775808"));
    let ov2 = isErrRes(parseInt64("-9223372036854775809"));
    let ov3 = isErrRes(parseInt64("18446744073709551616"));
    let ov4 = isErrRes(parseInt("18446744073709551616"));
    let ov5 = isErrRes(jsonParse("18446744073709551616"));
    let ov6 = isErrRes(tomlParse("x = 18446744073709551616\n"));
    let ov7 = isErrRes(tomlParse("x = 0x1_0000_0000_0000_0000\n"));
    let okMin = match parseInt64("-9223372036854775808") {
        Ok(v) -> i64ToStr(v) == "-9223372036854775808",
        Err(_) -> false,
    };
    let okMax = match parseInt64("9223372036854775807") {
        Ok(v) -> i64ToStr(v) == "9223372036854775807",
        Err(_) -> false,
    };

    // 2. Float lossless round-trip (tiny, >= 2^31, 0.1+0.2, -0.0) & JSON non-finite handling
    let tiny = 0.0000001;
    let huge = 1234567890123.5;
    let ulp = 0.1 + 0.2;
    let negZ = -0.0;
    let rtTiny = match jsonParse(jsonStringify(VFloat(tiny))) {
        Ok(VFloat(x)) -> floatToBits64(x) == floatToBits64(tiny),
        _ -> false,
    };
    let rtHuge = match jsonParse(jsonStringify(VFloat(huge))) {
        Ok(VFloat(x)) -> floatToBits64(x) == floatToBits64(huge),
        _ -> false,
    };
    let rtUlp = match parseFloat(floatToStr(ulp)) {
        Ok(x) -> floatToBits64(x) == floatToBits64(ulp),
        _ -> false,
    };
    let rtNegZ = floatToStr(negZ) == "-0.0";
    let nanVal = mathSqrt(-1.0);
    let jsonNan = jsonStringify(VFloat(nanVal)) == "null" && isErrRes(jsonParse("1e500"));
    let tomlRt = match tomlParse(tomlStringify(VObj([("a", VFloat(tiny)), ("b", VFloat(huge)), ("c", VFloat(nanVal))]))) {
        Ok(VObj(Cons((_, VFloat(a)), Cons((_, VFloat(b)), Cons((_, VFloat(c)), Nil))))) ->
            floatToBits64(a) == floatToBits64(tiny) && floatToBits64(b) == floatToBits64(huge) && (c != c),
        _ -> false,
    };

    // 3. IEEE-754 NaN != NaN & NaN == NaN consistency across backends
    let nanOk = (nanVal != nanVal) && !(nanVal == nanVal);
    let nan32 = floatToF32(nanVal);
    let nan32Ok = (nan32 != nan32) && !(nan32 == nan32);

    // 4. Map Int hash distribution on consecutive & stride-16 keys
    let mp: Map Int Int = mapNew();
    let i = cellNew(0);
    while (cellGet(i) < 1024) {
        let k = cellGet(i) * 16;
        mapInsert(mp, k, cellGet(i) + 1);
        cellSet(i, cellGet(i) + 1)
    };
    let mapOk = match (mapGet(mp, 0), mapGet(mp, 16368), mapGet(mp, 16384)) {
        (Some(1), Some(1024), None) -> true,
        _ -> false,
    };

    // 5. arrayNew zero-bit-pattern specialization (small + large > 4096B) & -0.0 preservation
    let smallZ = arrayNew(16, 0);
    let largeZ = arrayNew(2048, intToI64(0));
    let negZeroArr = arrayNew(4, -0.0);
    let arrOk =
        arrayGet(smallZ, 0) == 0 && arrayGet(smallZ, 15) == 0
        && arrayGet(largeZ, 0) == intToI64(0) && arrayGet(largeZ, 2047) == intToI64(0)
        && floatToBits64(arrayGet(negZeroArr, 3)) == floatToBits64(-0.0);

    // 6. std.path & sys.io across native and JS targets
    let pOk = strLen(pathJoin("a", "b")) == 3;
    let allOk =
        ov1 && ov2 && ov3 && ov4 && ov5 && ov6 && ov7 && okMin && okMax
        && rtTiny && rtHuge && rtUlp && rtNegZ && jsonNan && tomlRt
        && nanOk && nan32Ok && mapOk && arrOk && pOk;
    eprint("");
    print(boolToStr(allOk) + "\n")
}
EOF
"$SIDRA_BIN" --src-root src --pkg "parsec=$PARSEC_PKG_SRC" --pkg "json=$JSON_PKG_SRC" --pkg "toml=$TOML_PKG_SRC" --dep "json:parsec=parsec" --dep "toml:parsec=parsec" -o "$TMP_DIR/t41_semantics" "$TMP_DIR/t41_semantics.sdr"
assert_eq "semantics_native_O2" "true" "$("$TMP_DIR/t41_semantics")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --src-root src --pkg "parsec=$PARSEC_PKG_SRC" --pkg "json=$JSON_PKG_SRC" --pkg "toml=$TOML_PKG_SRC" --dep "json:parsec=parsec" --dep "toml:parsec=parsec" --target js -o "$TMP_DIR/t41_semantics.mjs" "$TMP_DIR/t41_semantics.sdr"
    assert_eq "semantics_js_esm" "true" "$(node "$TMP_DIR/t41_semantics.mjs")"
fi

# 421. CLI run/eval exit code propagation, decoded sys.proc.shell, parTabulate & Core leaf inlining / SIMD fabs
ABS_SIDRA_42="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT_42="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
cat > "$TMP_DIR/t42_exit7.sdr" << 'EOF'
use sys.proc.{exit, shell}
use std.str.intToStr

def main(): Void = {
    let shCode = shell("exit 7");
    if (shCode != 7) {
        printLn("bad-shell:" + intToStr(shCode));
        exit(99)
    } else {
        exit(7)
    }
}
EOF
set +e
SIDRA_HOME="$TMP_DIR/ghome_exit" SIDRA_RUNTIME="$ABS_RT_42" "$ABS_SIDRA_42" run "$TMP_DIR/t42_exit7.sdr"
RC_SCRIPT_COLD=$?
SIDRA_HOME="$TMP_DIR/ghome_exit" SIDRA_RUNTIME="$ABS_RT_42" "$ABS_SIDRA_42" run "$TMP_DIR/t42_exit7.sdr"
RC_SCRIPT_HOT=$?
SIDRA_HOME="$TMP_DIR/ghome_exit" SIDRA_RUNTIME="$ABS_RT_42" "$ABS_SIDRA_42" run -g "$TMP_DIR/t42_exit7.sdr"
RC_SCRIPT_DBG=$?
SIDRA_HOME="$TMP_DIR/ghome_exit" SIDRA_RUNTIME="$ABS_RT_42" "$ABS_SIDRA_42" eval 'use sys.proc.exit; exit(7)'
RC_EVAL_7=$?
mkdir -p "$TMP_DIR/proj_exit7/src"
cat > "$TMP_DIR/proj_exit7/sidra.toml" << 'EOF'
name = "proj_exit7"
version = "0.1.0"
EOF
cp "$TMP_DIR/t42_exit7.sdr" "$TMP_DIR/proj_exit7/src/main.sdr"
(cd "$TMP_DIR/proj_exit7" && SIDRA_HOME="$TMP_DIR/ghome_exit" SIDRA_RUNTIME="$ABS_RT_42" "$ABS_SIDRA_42" run)
RC_PROJ_7=$?
set -e
assert_eq "cli_exit_codes_and_shell_decoded" "7|7|7|7|7" "$RC_SCRIPT_COLD|$RC_SCRIPT_HOT|$RC_SCRIPT_DBG|$RC_EVAL_7|$RC_PROJ_7"

cat > "$TMP_DIR/t42_rt_perf.sdr" << 'EOF'
use std.str.intToStr

def main(): Void = {
    // Exercise small parTabulate fast path (n < 64) + GC slab page coalesced release
    let sum = cellNew(0);
    let r = cellNew(0);
    while (cellGet(r) < 500) {
        let arr = parTabulate(8, (i) -> i + 1);
        cellSet(sum, cellGet(sum) + immArrayGet(arr, 7));
        let k = cellNew(0);
        while (cellGet(k) < 64) {
            let tmp = arrayNew(256, cellGet(k));
            cellSet(sum, cellGet(sum) + arrayGet(tmp, 0) - cellGet(k));
            cellSet(k, cellGet(k) + 1)
        };
        cellSet(r, cellGet(r) + 1)
    };
    gcTrim();
    printLn(intToStr(cellGet(sum)))
}
EOF
"$ABS_SIDRA_42" --runtime "$ABS_RT_42" -o "$TMP_DIR/t42_rt_perf" "$TMP_DIR/t42_rt_perf.sdr"
assert_eq "par_tabulate_small_and_gc_coalesce" "4000" "$("$TMP_DIR/t42_rt_perf")"

echo "[Test 43] Strict 64-bit Int literal diagnostics & cross-module Core leaf inlining / SIMD fabs..."
cat > "$TMP_DIR/t43_bad_int1.sdr" << 'EOF'
def main(): Void = { let x = 9223372036854775808; let _ = x; () }
EOF
cat > "$TMP_DIR/t43_bad_int2.sdr" << 'EOF'
def main(): Void = { let x = 18446744073709551616; let _ = x; () }
EOF
cat > "$TMP_DIR/t43_bad_int3.sdr" << 'EOF'
def main(): Void = { let x = -9223372036854775809; let _ = x; () }
EOF
for bf in "$TMP_DIR/t43_bad_int1.sdr" "$TMP_DIR/t43_bad_int2.sdr" "$TMP_DIR/t43_bad_int3.sdr"; do
    set +e
    T43_ERR="$("$SIDRA_BIN" check "$bf" 2>&1)"
    T43_RC=$?
    set -e
    if [ "$T43_RC" -eq 0 ] || ! printf "%s" "$T43_ERR" | grep -q "out of 64-bit"; then
        echo "FAIL [strict_int64_literal_diag]: expected 64-bit range error for $bf, got rc=$T43_RC: $T43_ERR" >&2
        exit 1
    fi
done
echo "PASS [strict_int64_literal_diag]: out-of-range decimal integer literals rejected with span hint"
PASS=$((PASS + 1))

cat > "$TMP_DIR/t43_leaf_simd.sdr" << 'EOF'
use std.math.{abs, fma}
use std.bits.popCount
use std.option.{Option, Some, None, unwrapOr}
use std.str.{intToStr, floatToStr}

def clampF(x: Float, lo: Float, hi: Float): Float =
    if (x < lo) lo else if (x > hi) hi else x

def stepMetric(x: Float): Float = clampF(fma(abs(x), 1.0, 0.0), 0.0, 100.0)

def sumAbsArr(arr: MutArray Float, n: Int): Float = {
    let acc = cellNew(0.0);
    let i = cellNew(0);
    while (cellGet(i) < n) {
        let idx = cellGet(i);
        cellSet(acc, cellGet(acc) + abs(arrayGet(arr, idx)));
        cellSet(i, idx + 1)
    };
    cellGet(acc)
}

def main(): Void = {
    let min32 = -2147483648;
    let max32 = 2147483647;
    let arr = arrayNew(64, -2.5);
    arraySet(arr, 7, 12.5);
    let s = sumAbsArr(arr, 64);
    let m = stepMetric(-150.0) + stepMetric(42.5);
    let pc = popCount(255) + unwrapOr(Some(10), 0) + unwrapOr(None, 5) + (min32 + max32);
    printLn(floatToStr(s) + "|" + floatToStr(m) + "|" + intToStr(pc))
}
EOF
"$SIDRA_BIN" -e -o "$TMP_DIR/t43_leaf_simd.ll" "$TMP_DIR/t43_leaf_simd.sdr"
T43_REL_FN="$(sed -n '/^define .*@sumAbsArr(/,/^}/p' "$TMP_DIR/t43_leaf_simd.ll")"
if [ -z "$T43_REL_FN" ] || printf "%s\n" "$T43_REL_FN" | grep -q '@std\.math\.abs' || ! printf "%s\n" "$T43_REL_FN" | grep -q '@llvm\.fabs\.f64'; then
    echo "FAIL [leaf_inline_std_math_abs]: expected std.math.abs to inline to @llvm.fabs.f64 in sumAbsArr IR" >&2
    exit 1
fi
if printf "%s\n" "$T43_REL_FN" | grep -q '@gc_safepoint_slow'; then
    echo "FAIL [leaf_inline_no_loop_safepoint]: expected zero @gc_safepoint_slow in inlined sumAbsArr loop" >&2
    exit 1
fi
"$SIDRA_BIN" -g -e -o "$TMP_DIR/t43_leaf_dbg.ll" "$TMP_DIR/t43_leaf_simd.sdr"
T43_DBG_FN="$(sed -n '/^define .*@sumAbsArr(/,/^}/p' "$TMP_DIR/t43_leaf_dbg.ll")"
if [ -z "$T43_DBG_FN" ] || ! printf "%s\n" "$T43_DBG_FN" | grep -q '@std\.math\.abs'; then
    echo "FAIL [leaf_inline_disabled_in_debug]: expected -g debug build to preserve @std.math.abs call" >&2
    exit 1
fi
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t43_leaf_simd$EXE_EXT" "$TMP_DIR/t43_leaf_simd.sdr"
assert_eq "leaf_inline_native_run" "170.0|142.5|22" "$("$TMP_DIR/t43_leaf_simd$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t43_leaf_simd.mjs" "$TMP_DIR/t43_leaf_simd.sdr"
    assert_eq "leaf_inline_js_run" "170.0|142.5|22" "$(node "$TMP_DIR/t43_leaf_simd.mjs")"
fi

# 44. `--target wasm-gc`: Direct Sidra Core IR -> WasmGC binary (zero linear memory, structs/enums/closures/strings/arrays/JSON/GC stress + size comparison)
if command -v node >/dev/null 2>&1; then
cat > "$TMP_DIR/t44_wasmgc.sdr" << 'EOF'
use std.str.{intToStr, i64ToStr}
use std.buf.{bufNew, bufPushStr, bufToString}
use std.result.{Ok, Err}
use std.codec.{Value, VBool, VInt, VStr, VArr, VObj, object, (:=), at, list, int, run}

pub data Point { x: Int, y: Int }

pub data Color { Red, Green, Blue }

pub data Expr {
    ELit(Int),
    EAdd(Expr, Expr),
    EMul(Expr, Expr),
}

def gBootFlag: Cell Int = cellNew(0)
extern init def initWgcFlag(): Void = cellSet(gBootFlag, 77)

def colorVal(c: Color): Int = match c {
    Red -> 1,
    Green -> 2,
    Blue -> 3,
}

def evalExpr(e: Expr): Int = match e {
    ELit(n) if (n < 0) -> 0 - n,
    ELit(n) -> n,
    EAdd(a, b) -> evalExpr(a) + evalExpr(b),
    EMul(a, b) -> evalExpr(a) * evalExpr(b),
}

def sumTail(n: Int, acc: Int64): Int64 =
    if (n <= 0) acc
    else sumTail(n - 1, acc + intToI64(n))

def makeAdder(base: Int): Int -> Int =
    (x: Int) -> base + x

def applyTwice(f: Int -> Int, x: Int): Int = f(f(x))

def makeCounter(): () -> Int = {
    let c = cellNew(0);
    () -> {
        let next = cellGet(c) + 1;
        cellSet(c, next);
        next
    }
}

pub def gcStress(n: Int): Int = {
    let acc = cellNew(0);
    let i = cellNew(0);
    while (cellGet(i) < n) {
        let p = Point { x: cellGet(i), y: 1 };
        let xs = Cons(p.x, Cons(p.y, Nil));
        let v = match xs {
            Cons(h, Cons(t, Nil)) -> h + t,
            _ -> 0,
        };
        cellSet(acc, (cellGet(acc) + v) & 65535);
        cellSet(i, cellGet(i) + 1)
    };
    cellGet(acc)
}

pub def greet(name: String): String = "Hello, " + name + "!"

pub def add(a: Int, b: Int): Int = a + b

def main(): Void = {
    let p = Point { x: 10, y: 20 };
    let cv = colorVal(Red) + colorVal(Green) + colorVal(Blue);
    let ev = evalExpr(EAdd(EMul(ELit(-6), ELit(7)), ELit(p.x + p.y)));
    let tail = sumTail(100000, intToI64(0));
    let add5 = makeAdder(5);
    let clsRes = applyTwice(add5, 32);
    let ctr = makeCounter();
    let csum = ctr() + ctr() + ctr();
    let arr = parTabulate(5, (i: Int) -> i * i);
    let arrSum = immArrayGet(arr, 4) + immArrayGet(arr, 3);
    let b = bufNew();
    bufPushStr(b, "wa");
    bufPushStr(b, "smgc");
    let s = bufToString(b);
    let cObj = object(["a" := VArr([VInt(intToI64(1)), VBool(true), VStr("ok")]), "nums" := [10, 20, 30]]);
    let j = match run(at("nums", list(int)), cObj) {
        Ok(Cons(a0, Cons(a1, Cons(a2, Nil)))) -> intToStr(a0 + a1 + a2),
        Ok(_) -> "bad-len",
        Err(e) -> "ERR:" + e.message,
    };
    let gc = gcStress(50000);
    printLn(
        intToStr(cv) + "|"
        + intToStr(ev) + "|"
        + i64ToStr(tail) + "|"
        + intToStr(clsRes) + "|"
        + intToStr(csum) + "|"
        + intToStr(arrSum) + "|"
        + s + ":" + intToStr(strLen(s)) + "|"
        + j + "|"
        + intToStr(gc) + "|"
        + intToStr(cellGet(gBootFlag))
    )
}
EOF
"$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t44_wasmgc.wasm" "$TMP_DIR/t44_wasmgc.sdr"
if [ ! -f "$TMP_DIR/t44_wasmgc.wasm" ] || [ ! -f "$TMP_DIR/t44_wasmgc.mjs" ] || [ ! -f "$TMP_DIR/t44_wasmgc.d.ts" ]; then
    echo "FAIL [wasmgc_outputs]: expected .wasm, .mjs, and .d.ts outputs" >&2
    exit 1
fi
WGC_OUT="$(node --input-type=module -e '
import fs from "node:fs";
import { pathToFileURL } from "node:url";
const { add, greet, gcStress } = await import(pathToFileURL(process.argv[1]).href);
const bytes = fs.readFileSync(process.argv[2]);
const mod = new WebAssembly.Module(bytes);
const memExports = WebAssembly.Module.exports(mod).filter(e => e.kind === "memory");
const memImports = WebAssembly.Module.imports(mod).filter(i => i.kind === "memory");
if (memExports.length !== 0 || memImports.length !== 0) {
    throw new Error("Expected zero linear memory in WasmGC module");
}
console.log(add(19n, 23n) + "|" + greet("WasmGC") + "|" + gcStress(10000n));
' "$TMP_DIR/t44_wasmgc.mjs" "$TMP_DIR/t44_wasmgc.wasm")"
WGC_MAIN_LINE="$(printf '%s\n' "$WGC_OUT" | sed -n '1p')"
WGC_HOST_LINE="$(printf '%s\n' "$WGC_OUT" | sed -n '2p')"
assert_eq "wasmgc_full_e2e_main" '6|72|5000050000|42|6|25|wasmgc:6|60|56872|77' "$WGC_MAIN_LINE"
assert_eq "wasmgc_full_e2e_host" '42|Hello, WasmGC!|1032' "$WGC_HOST_LINE"

# Verify --no-dts skips .d.ts and .d.mts
"$SIDRA_BIN" --target wasm-gc --no-dts -o "$TMP_DIR/t44_nodts.wasm" "$TMP_DIR/t44_wasmgc.sdr"
if [ -f "$TMP_DIR/t44_nodts.d.ts" ] || [ -f "$TMP_DIR/t44_nodts.d.mts" ]; then
    echo "FAIL [wasmgc_no_dts]: expected --no-dts to omit .d.ts and .d.mts" >&2
    exit 1
fi

# Verify project-mode `sidra build --target wasm-gc` + zero-import raw WebAssembly.Instance
WGC_PROJ="$TMP_DIR/t44_wgc_proj"
mkdir -p "$WGC_PROJ/src"
cat > "$WGC_PROJ/sidra.toml" << 'EOF'
name = "wgc_bench"
version = "0.1.0"

[target.wasm-gc]
exports = ["runBench"]
owns_main = true
EOF
cat > "$WGC_PROJ/src/main.sdr" << 'EOF'
pub data Point { x: Int, y: Int }
pub data Color { Red, Green, Blue }
pub data Tree { Leaf(Int), Node(Tree, Tree) }

def makeTree(depth: Int, v: Int): Tree =
    if (depth <= 0) Leaf(v)
    else Node(makeTree(depth - 1, v + 1), makeTree(depth - 1, v + 2))

def sumTree(t: Tree): Int = match t {
    Leaf(n) -> n,
    Node(l, r) -> sumTree(l) + sumTree(r),
}

pub def runBench(n: Int): Int = {
    let p = Point { x: n, y: 3 };
    let c = match Red { Red -> 1, Green -> 2, Blue -> 3 };
    let f = (k: Int) -> k + p.x + c;
    sumTree(makeTree(6, f(p.y)))
}

def main(): Void = { let _ = runBench(5); () }
EOF
ABS_SIDRA_44="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
(cd "$WGC_PROJ" && "$ABS_SIDRA_44" build --target wasm-gc)
WGC_RAW_VAL="$(node -e "
const fs = require('fs');
const bytes = fs.readFileSync('$WGC_PROJ/build/wgc_bench.wasm');
const mod = new WebAssembly.Module(bytes);
const inst = new WebAssembly.Instance(mod);
console.log(String(inst.exports.runBench(5n)));
")"
assert_eq "wasmgc_proj_raw_instance" "1152" "$WGC_RAW_VAL"
WGC_MOD_RES="$(node --input-type=module -e "
import fs from 'fs';
import { pathToFileURL } from 'url';
const mod = await import(pathToFileURL('$WGC_PROJ/build/wgc_bench.mjs').href);
const wasmMod = new WebAssembly.Module(fs.readFileSync('$WGC_PROJ/build/wgc_bench.wasm'));
mod.instantiateSync(wasmMod);
const r1 = mod.runBench(5n);
await mod.instantiate(wasmMod);
const r2 = mod.runBench(5n);
console.log(r1 + '|' + r2 + '|' + (mod.wasmExports !== null));
")"
assert_eq "wasmgc_module_instantiate" "1152|1152|true" "$WGC_MOD_RES"

# 44b. WasmGC regression tests: i64 foreignPtrAlloc/arenaAlloc, extern init printLn ordering, and unsupported extern compile error
cat > "$TMP_DIR/t44_reg.sdr" << 'EOF'
use std.str.intToStr
use std.sync.{atomicNew, atomicCas, atomicLoad}

extern init def bootPrint(): Void = printLn("boot text")

pub def testForeignAndArena(): Int = {
    let fp = foreignPtrAlloc(intToI64(8));
    let v1 = withForeignPtr(fp, (p: ScopedPtr) -> {
        scopedPtrWriteI32Le(p, 0, 111);
        scopedPtrWriteI32Le(p, 4, 222);
        scopedPtrReadI32Le(p, 0) + scopedPtrReadI32Le(p, 4)
    });
    let v2 = withAlloca(8, (sp: ScopedPtr) -> {
        scopedPtrWriteI32Le(sp, 0, 1000);
        scopedPtrWriteI32Le(sp, 4, 234);
        scopedPtrReadI32Le(sp, 0) + scopedPtrReadI32Le(sp, 4)
    });
    v1 + v2
}

pub def testNegAlloc64(): Int = {
    let _ = foreignPtrAlloc(intToI64(-1));
    0
}

pub def testExtraBuiltins(): Int = {
    let p = ptrAllocBytes(16);
    ptrWriteU16Le(p, 0, 51321);
    let u16v = ptrReadU16Le(p, 0);
    ptrWriteF64Le64(p, intToI64(8), 12.5);
    let f64v = floatToInt(ptrReadF64Le64(p, intToI64(8)));
    let a = atomicNew(10);
    let ok1 = if (atomicCas(a, 10, 42)) 1 else 0;
    let ok2 = if (atomicCas(a, 10, 99)) 1 else 0;
    u16v + f64v + atomicLoad(a) + ok1 * 10 + ok2
}

def main(): Void = {
    printLn("main text");
    printLn(intToStr(testForeignAndArena()) + "|" + intToStr(testExtraBuiltins()))
}
EOF
"$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t44_reg.wasm" "$TMP_DIR/t44_reg.sdr"
WGC_REG_OUT="$(node --input-type=module -e '
import { pathToFileURL } from "node:url";
const { testNegAlloc64 } = await import(pathToFileURL(process.argv[1]).href);
let trapped = false;
try { testNegAlloc64(); } catch (e) { trapped = true; }
console.log("trap:" + trapped);
' "$TMP_DIR/t44_reg.mjs")"
WGC_REG_L1="$(printf '%s\n' "$WGC_REG_OUT" | sed -n '1p')"
WGC_REG_L2="$(printf '%s\n' "$WGC_REG_OUT" | sed -n '2p')"
WGC_REG_L3="$(printf '%s\n' "$WGC_REG_OUT" | sed -n '3p')"
WGC_REG_L4="$(printf '%s\n' "$WGC_REG_OUT" | sed -n '4p')"
assert_eq "wasmgc_extern_init_print_order_1" "boot text" "$WGC_REG_L1"
assert_eq "wasmgc_extern_init_print_order_2" "main text" "$WGC_REG_L2"
assert_eq "wasmgc_foreign_arena_and_builtins" "1567|51385" "$WGC_REG_L3"
assert_eq "wasmgc_neg_i64_alloc_traps" "trap:true" "$WGC_REG_L4"

cat > "$TMP_DIR/t44_bad_extern.sdr" << 'EOF'
use sys.io.readStdin
def main(): Void = { let _ = readStdin(16); () }
EOF
WGC_BAD_EXT_ERR="$("$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t44_bad_extern.wasm" "$TMP_DIR/t44_bad_extern.sdr" 2>&1 || true)"
if "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t44_bad_extern.wasm" "$TMP_DIR/t44_bad_extern.sdr" >/dev/null 2>&1; then
    echo "FAIL [wasmgc_reject_unsupported_stdlib_extern]: expected stdlib extern 'sdr_pipe_read' to fail compilation" >&2
    exit 1
fi
if ! printf '%s\n' "$WGC_BAD_EXT_ERR" | grep -q "WasmGC target does not support extern 'sdr_sys_stdin_read'"; then
    echo "FAIL [wasmgc_reject_unsupported_stdlib_extern_diag]: unexpected error output: $WGC_BAD_EXT_ERR" >&2
    exit 1
fi
echo "PASS [wasmgc_reject_unsupported_stdlib_extern]: rejected unsupported stdlib extern 'sdr_sys_stdin_read'"
PASS=$((PASS + 1))

cat > "$TMP_DIR/t44_bad_extern_type.sdr" << 'EOF'
extern "host_ptr" def hostPtr(p: Ptr): Ptr
use sys.ffi.allocBytes
def main(): Void = { let _ = hostPtr(allocBytes(8)); () }
EOF
WGC_BAD_TY_ERR="$("$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t44_bad_extern_type.wasm" "$TMP_DIR/t44_bad_extern_type.sdr" 2>&1 || true)"
if "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t44_bad_extern_type.wasm" "$TMP_DIR/t44_bad_extern_type.sdr" >/dev/null 2>&1; then
    echo "FAIL [wasmgc_reject_unsupported_extern_type]: expected Ptr host extern to fail compilation" >&2
    exit 1
fi
if ! printf '%s\n' "$WGC_BAD_TY_ERR" | grep -q "unsupported parameter type in WasmGC host extern"; then
    echo "FAIL [wasmgc_reject_unsupported_extern_type_diag]: unexpected error: $WGC_BAD_TY_ERR" >&2
    exit 1
fi
echo "PASS [wasmgc_reject_unsupported_extern_type]: rejected unsupported Ptr parameter in WasmGC host extern"
PASS=$((PASS + 1))

cat > "$TMP_DIR/t44_bad_extern_conflict.sdr" << 'EOF'
extern "dup_host" def dupA(x: Int): Int
extern "dup_host" def dupB(x: Float): Float
def main(): Void = { let _ = dupA(1); let _ = dupB(1.0); () }
EOF
WGC_CONF_ERR="$("$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t44_bad_extern_conflict.wasm" "$TMP_DIR/t44_bad_extern_conflict.sdr" 2>&1 || true)"
if "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t44_bad_extern_conflict.wasm" "$TMP_DIR/t44_bad_extern_conflict.sdr" >/dev/null 2>&1; then
    echo "FAIL [wasmgc_reject_conflicting_extern_sig]: expected conflicting duplicate extern link to fail" >&2
    exit 1
fi
if ! printf '%s\n' "$WGC_CONF_ERR" | grep -q "conflicting signatures"; then
    echo "FAIL [wasmgc_reject_conflicting_extern_sig_diag]: unexpected error: $WGC_CONF_ERR" >&2
    exit 1
fi
echo "PASS [wasmgc_reject_conflicting_extern_sig]: rejected conflicting duplicate WasmGC host extern link"
PASS=$((PASS + 1))

# 44b2. WasmGC user custom `extern` host imports (scalars, String, MutArray/ImmArray) + std.math.{acos,atan2}
WGC_HOST_PROJ="$TMP_DIR/t44_host_proj"
mkdir -p "$WGC_HOST_PROJ/src"
cat > "$WGC_HOST_PROJ/sidra.toml" << 'EOF'
name = "wgc_host"
version = "0.1.0"
entry = "src/main.sdr"

[target.wasm-gc]
exports = ["runHostBridge", "runMath"]
owns_main = true
EOF
cat > "$WGC_HOST_PROJ/src/main.sdr" << 'EOF'
use std.math.{acos, atan2, acosF32, atan2F32}

extern "host_present" def hostPresent(
    words: MutArray Int,
    wordCount: Int32,
    strs: MutArray String,
    strCount: Int32,
    flag: Bool,
    ch: Char,
    fx: Float,
    fy: Float32
): String
extern "host_abs" def hostAbs(x: Int): Int
extern "host_abs" def hostAbsAlias(x: Int): Int
extern "host_sum_f64" def hostSumF64(xs: ImmArray Float): Float
extern "host_is_even" def hostIsEven(n: Int32): Bool
extern "host_tick" def hostTick(): Int

pub def runHostBridge(prefix: String): String = {
    let words = arrayNew(3, 0);
    arraySet(words, 0, 10);
    arraySet(words, 1, -20);
    arraySet(words, 2, hostAbs(-30) + hostAbsAlias(-5));
    let strs = arrayNew(2, "");
    arraySet(strs, 0, prefix);
    arraySet(strs, 1, "世界");
    let fs = arrayNew(2, 0.0);
    arraySet(fs, 0, 1.5);
    arraySet(fs, 1, 2.25);
    let total = hostSumF64(arrayFreeze(fs));
    let even = hostIsEven(4i32);
    let tick = hostTick();
    hostPresent(words, 3i32, strs, 2i32, even, 'Z', total + intToFloat(tick), 2.5f32)
}

pub def runMath(): Int = {
    let a = acos(0.0);
    let b = atan2(1.0, 1.0);
    let af = f32ToFloat(acosF32(0.0f32));
    let bf = f32ToFloat(atan2F32(1.0f32, 1.0f32));
    let s = (a + b + af + bf) * 100.0;
    floatToInt(s)
}

def main(): Void = ()
EOF
(cd "$WGC_HOST_PROJ" && "$ABS_SIDRA_44" build --target wasm-gc)
WGC_HOST_RES="$(node --input-type=module -e '
import { pathToFileURL } from "node:url";
const mod = await import(pathToFileURL(process.argv[1]).href);
if (mod.wasmExports !== null) throw new Error("expected deferred instantiation when owns_main=true with user env imports");
await mod.instantiate(undefined, {
  env: {
    host_abs: (x) => x < 0n ? -x : x,
    host_sum_f64: (xs) => {
      if (!(xs instanceof Float64Array)) throw new Error("expected Float64Array");
      return xs[0] + xs[1];
    },
    host_is_even: (n) => (n % 2) === 0,
    host_tick: () => 7n,
    host_present: (words, wc, strs, sc, flag, ch, fx, fy) => {
      if (!(words instanceof BigInt64Array)) throw new Error("expected BigInt64Array");
      if (!Array.isArray(strs)) throw new Error("expected string array");
      return `${words[0]},${words[1]},${words[2]}|${wc}|${strs.join("+")}|${sc}|${flag}|${String.fromCharCode(ch)}|${fx.toFixed(2)}|${fy.toFixed(1)}`;
    },
  },
});
const out = mod.runHostBridge("hi");
const m = mod.runMath();
// Verify missing import throws clear error
await mod.instantiate(undefined, { env: {} });
let missingErr = "";
try { mod.runHostBridge("x"); } catch (e) { missingErr = String(e.message || e); }
console.log(out + "::" + m + "::" + (missingErr.includes("missing host import '\''env.host_abs'\''") ? "ok" : missingErr));
' "$WGC_HOST_PROJ/build/wgc_host.mjs")"
assert_eq "wasmgc_user_host_extern_and_math" "10,-20,35|3|hi+世界|2|true|Z|10.75|2.5::471::ok" "$WGC_HOST_RES"

# 44b2b. WasmGC batch linear-memory array/string interop (>64 KiB memory.grow, empty arrays, all scalar tags, packed String arrays, large JS->Wasm string)
WGC_BATCH_PROJ="$TMP_DIR/t44_batch_proj"
mkdir -p "$WGC_BATCH_PROJ/src"
cat > "$WGC_BATCH_PROJ/sidra.toml" << 'EOF'
name = "wgc_batch"
version = "0.1.0"
entry = "src/main.sdr"

[target.wasm-gc]
exports = ["runBatch", "roundtripStr"]
owns_main = true
EOF
cat > "$WGC_BATCH_PROJ/src/main.sdr" << 'EOF'
use std.bytes.{bytesNew, bytesPushByte, bytesPushStr, bytesToString}

extern "host_check_batch" def hostCheckBatch(
    f32s: MutArray Float32,
    i32s: MutArray Int32,
    chars: MutArray Char,
    bools: MutArray Bool,
    strs: MutArray String,
    emptyF32: MutArray Float32,
    emptyStrs: MutArray String
): String

pub def runBatch(): String = {
    let n = 20000;
    let f32s = arrayNew(n, 0.0f32);
    let i = cell 0;
    while (@i < n) {
        arraySet(f32s, @i, floatToF32(intToFloat(@i) * 0.5));
        i <- @i + 1
    };
    let i32s = arrayNew(4, 0i32);
    arraySet(i32s, 0, -7i32);
    arraySet(i32s, 1, 0i32);
    arraySet(i32s, 2, 42i32);
    arraySet(i32s, 3, 2147483647i32);
    let chars = arrayNew(3, 'a');
    arraySet(chars, 0, 'X');
    arraySet(chars, 1, 'Y');
    arraySet(chars, 2, 'Z');
    let bools = arrayNew(3, false);
    arraySet(bools, 0, true);
    arraySet(bools, 1, false);
    arraySet(bools, 2, true);
    let bomBuf = bytesNew();
    bytesPushByte(bomBuf, 0xEF);
    bytesPushByte(bomBuf, 0xBB);
    bytesPushByte(bomBuf, 0xBF);
    bytesPushStr(bomBuf, "bom");
    let strs = arrayNew(4, "");
    arraySet(strs, 0, "");
    arraySet(strs, 1, "hello");
    arraySet(strs, 2, "手冲咖啡");
    arraySet(strs, 3, bytesToString(bomBuf));
    let emptyF32: MutArray Float32 = arrayNew(0, 0.0f32);
    let emptyStrs: MutArray String = arrayNew(0, "");
    hostCheckBatch(f32s, i32s, chars, bools, strs, emptyF32, emptyStrs)
}

pub def roundtripStr(s: String): Int = strLen(s)

def main(): Void = ()
EOF
(cd "$WGC_BATCH_PROJ" && "$ABS_SIDRA_44" build --target wasm-gc)
WGC_BATCH_RES="$(node --input-type=module -e '
import { pathToFileURL } from "node:url";
const mod = await import(pathToFileURL(process.argv[1]).href);
await mod.instantiate(undefined, {
  env: {
    host_check_batch: (f32s, i32s, chars, bools, strs, emptyF32, emptyStrs) => {
      if (!(f32s instanceof Float32Array) || f32s.length !== 20000) throw new Error("bad f32s");
      if (f32s[0] !== 0 || f32s[1] !== 0.5 || f32s[19999] !== 9999.5) throw new Error("bad f32 vals");
      if (!(i32s instanceof Int32Array) || Array.from(i32s).join(",") !== "-7,0,42,2147483647") throw new Error("bad i32s");
      if (!(chars instanceof Uint8Array) || String.fromCharCode(...chars) !== "XYZ") throw new Error("bad chars");
      if (!Array.isArray(bools) || bools.join(",") !== "true,false,true") throw new Error("bad bools");
      if (!Array.isArray(strs) || strs.length !== 4 || strs[0] !== "" || strs[1] !== "hello" || strs[2] !== "手冲咖啡" || strs[3].charCodeAt(0) !== 0xFEFF || strs[3].slice(1) !== "bom") throw new Error("bad strs: " + JSON.stringify(strs));
      if (!(emptyF32 instanceof Float32Array) || emptyF32.length !== 0) throw new Error("bad emptyF32");
      if (!Array.isArray(emptyStrs) || emptyStrs.length !== 0) throw new Error("bad emptyStrs");
      return "ok:" + f32s.length + ":" + strs[2];
    },
  },
});
const res = mod.runBatch();
const bigStr = "A".repeat(70000) + "手";
const bigLen = mod.roundtripStr(bigStr);
const pages = mod.wasmExports.__sidra_mem ? (mod.wasmExports.__sidra_mem.buffer.byteLength / 65536) : 0;
console.log(res + "|" + bigLen + "|" + (pages >= 2 ? "grew" : "nogrow"));
' "$WGC_BATCH_PROJ/build/wgc_batch.mjs")"
assert_eq "wasmgc_batch_mem_interop" "ok:20000:手冲咖啡|70003|grew" "$WGC_BATCH_RES"

cat > "$TMP_DIR/t44_math_all.sdr" << 'EOF'
use std.math.{acos, atan2, acosF32, atan2F32}
use std.str.intToStr
def main(): Void = {
    let v = floatToInt((acos(0.0) + atan2(1.0, 1.0) + f32ToFloat(acosF32(0.0f32)) + f32ToFloat(atan2F32(1.0f32, 1.0f32))) * 100.0);
    printLn(intToStr(v))
}
EOF
"$SIDRA_BIN" "$TMP_DIR/t44_math_all.sdr" -o "$TMP_DIR/t44_math_native"
assert_eq "math_acos_atan2_native" "471" "$("$TMP_DIR/t44_math_native")"
"$SIDRA_BIN" --target js "$TMP_DIR/t44_math_all.sdr" -o "$TMP_DIR/t44_math.mjs"
assert_eq "math_acos_atan2_js" "471" "$(node "$TMP_DIR/t44_math.mjs")"
assert_eq "math_acos_atan2_interp" "471" "$("$SIDRA_BIN" eval 'use std.math.{acos, atan2, acosF32, atan2F32}; floatToInt((acos(0.0) + atan2(1.0, 1.0) + f32ToFloat(acosF32(0.0f32)) + f32ToFloat(atan2F32(1.0f32, 1.0f32))) * 100.0)')"

# 44b3. Astra PR #125 regressions: user extern "write"/"strtod"/"toString" (no runtime hijack & hasOwnProperty),
# __math* internal-only guard, MutArray vs ImmArray conflict, failed init rollback, and leading U+FEFF preservation.
cat > "$TMP_DIR/t44_internal_math_reject.sdr" << 'EOF'
def main(): Void = { let _ = __mathAcos(0.0); () }
EOF
WGC_IMATH_ERR="$("$SIDRA_BIN" check "$TMP_DIR/t44_internal_math_reject.sdr" 2>&1 || true)"
if "$SIDRA_BIN" check "$TMP_DIR/t44_internal_math_reject.sdr" >/dev/null 2>&1 || ! printf '%s\n' "$WGC_IMATH_ERR" | grep -q "internal math intrinsic"; then
    echo "FAIL [internal_math_intrinsic_rejected]: expected __mathAcos rejected in user code, got: $WGC_IMATH_ERR" >&2
    exit 1
fi
echo "PASS [internal_math_intrinsic_rejected]: rejected direct user call to __mathAcos"
PASS=$((PASS + 1))

cat > "$TMP_DIR/t44_mut_vs_imm_conflict.sdr" << 'EOF'
extern "shared_arr" def takeMut(xs: MutArray Int): Void
extern "shared_arr" def takeImm(xs: ImmArray Int): Void
def main(): Void = {
    let a = arrayNew(1, 1);
    takeMut(a);
    takeImm(arrayFreeze(a))
}
EOF
WGC_MUTIMM_ERR="$("$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t44_mut_vs_imm_conflict.wasm" "$TMP_DIR/t44_mut_vs_imm_conflict.sdr" 2>&1 || true)"
if "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t44_mut_vs_imm_conflict.wasm" "$TMP_DIR/t44_mut_vs_imm_conflict.sdr" >/dev/null 2>&1 || ! printf '%s\n' "$WGC_MUTIMM_ERR" | grep -q "conflicting signatures"; then
    echo "FAIL [wasmgc_mut_vs_imm_conflict]: expected MutArray vs ImmArray same-link conflict, got: $WGC_MUTIMM_ERR" >&2
    exit 1
fi
echo "PASS [wasmgc_mut_vs_imm_conflict]: rejected MutArray vs ImmArray signature conflict on same extLink"
PASS=$((PASS + 1))

WGC_A1_PROJ="$TMP_DIR/t44_astra_r1"
mkdir -p "$WGC_A1_PROJ/src"
cat > "$WGC_A1_PROJ/sidra.toml" << 'EOF'
name = "wgc_a1"
version = "0.1.0"
entry = "src/main.sdr"

[target.wasm-gc]
exports = ["runWriteAndStrtod", "callToString", "callProto", "getBootVal", "checkBom"]
owns_main = true
EOF
cat > "$WGC_A1_PROJ/src/main.sdr" << 'EOF'
extern "write" def customWrite(x: Int): Int
extern "strtod" def customStrtod(s: String): Float
extern "toString" def hostToString(): String
extern "__proto__" def hostProto(s: String): String
extern "boot_val" def bootVal(): String
extern "echo_strs" def echoStrs(xs: MutArray String): String

def gBoot: String = bootVal()

pub def runWriteAndStrtod(): Int = customWrite(21) + floatToInt(customStrtod("23"))
pub def callToString(): String = hostToString()
pub def callProto(s: String): String = hostProto(s)
pub def getBootVal(): String = gBoot
pub def checkBom(s: String): String = {
    let arr = arrayNew(1, s);
    echoStrs(arr)
}
def main(): Void = ()
EOF
(cd "$WGC_A1_PROJ" && "$ABS_SIDRA_44" build --target wasm-gc)
WGC_A1_RES="$(node --input-type=module -e '
import { pathToFileURL } from "node:url";
const mod = await import(pathToFileURL(process.argv[1]).href);
let strtodCalls = 0;
const envObj = {
  write: (x) => x * 2n,
  strtod: (_s) => { strtodCalls++; return 999.0; },
  boot_val: () => "first-ok",
  echo_strs: (xs) => xs[0],
};
Object.defineProperty(envObj, "__proto__", {
  value: (s) => "proto:" + s,
  enumerable: true,
  configurable: true,
});
await mod.instantiate(undefined, { env: envObj });
const sum = mod.runWriteAndStrtod();
let protoErr = "";
try { mod.callToString(); } catch (e) { protoErr = String(e.message || e); }
const protoRes = mod.callProto("ok");
const bomOut = mod.checkBom("\uFEFF世界");
const bomHex = bomOut.codePointAt(0).toString(16);
let initFailed = false;
try {
  await mod.instantiate(undefined, {
    env: {
      write: (x) => x,
      strtod: () => 0.0,
      boot_val: () => { throw new Error("boom-init"); },
      echo_strs: (xs) => xs[0],
    },
  });
} catch (e) {
  initFailed = String(e.message || e).includes("boom-init");
}
const retained = mod.getBootVal();
console.log(`${sum}|${strtodCalls}|${protoErr.includes("missing host import '\''env.toString'\''")}|${protoRes}|${bomHex}|${initFailed}|${retained}`);
' "$WGC_A1_PROJ/build/wgc_a1.mjs")"
assert_eq "wasmgc_astra_r1_regressions" "1041|1|true|proto:ok|feff|true|first-ok" "$WGC_A1_RES"

# 44c. WasmGC edge regressions: ptrOffset64/scopedPtrOffset64 overflow trap, raw fd_write UTF-8 byte preservation, reserved export collision diag, and #/% output filenames
cat > "$TMP_DIR/t44_edge.sdr" << 'EOF'
extern "sdr_sys_fd_write" def raw_write(fd: Int32, buf: String, n: Int64): Int64

pub def testOffset64Valid(): Int = {
    let p = ptrAllocBytes(16);
    let p1 = ptrOffset64(p, intToI64(8));
    ptrWriteU32Le(p1, 0, 777);
    let p0 = ptrOffset64(p1, intToI64(-8));
    ptrReadU32Le(p0, 8)
}

pub def testPtrOffset64Overflow(): Int = {
    let p = ptrAllocBytes(16);
    let _ = ptrOffset64(p, bitShl64(intToI64(1), 32));
    0
}

pub def testScopedOffset64Overflow(): Int = {
    let fp = foreignPtrAlloc(intToI64(16));
    withForeignPtr(fp, (sp: ScopedPtr) -> {
        let _ = scopedPtrOffset64(sp, bitShl64(intToI64(1), 31));
        0
    })
}

pub def writeHalfUtf8(): Int64 = raw_write(1i32, "é", intToI64(1))

def main(): Void = ()
EOF
"$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/test#output%20.wasm" "$TMP_DIR/t44_edge.sdr"
WGC_EDGE_RES="$(node --input-type=module -e '
import { pathToFileURL } from "node:url";
const { testOffset64Valid, testPtrOffset64Overflow, testScopedOffset64Overflow } = await import(pathToFileURL(process.argv[1]).href);
let t1 = false, t2 = false;
try { testPtrOffset64Overflow(); } catch (e) { t1 = true; }
try { testScopedOffset64Overflow(); } catch (e) { t2 = true; }
console.log(testOffset64Valid() + "|" + t1 + "|" + t2);
' "$TMP_DIR/test#output%20.mjs")"
assert_eq "wasmgc_offset64_and_special_filename" "777|true|true" "$WGC_EDGE_RES"

WGC_RAW_BYTE_RES="$(node --input-type=module -e '
import { pathToFileURL } from "node:url";
const { writeHalfUtf8 } = await import(pathToFileURL(process.argv[1]).href);
const rc = writeHalfUtf8();
if (rc !== 1n) { process.stderr.write("BAD_RC=" + rc); process.exit(1); }
' "$TMP_DIR/test#output%20.mjs" | od -An -tx1 | tr -d ' \n')"
assert_eq "wasmgc_fd_write_raw_utf8_byte" "c3" "$WGC_RAW_BYTE_RES"

cat > "$TMP_DIR/t44_bad_exp1.sdr" << 'EOF'
pub def __sidra_init(): Int = 1
def main(): Void = ()
EOF
if "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t44_bad_exp1.wasm" "$TMP_DIR/t44_bad_exp1.sdr" >/dev/null 2>&1; then
    echo "FAIL [wasmgc_reject_reserved_export_init]: expected reserved export '__sidra_init' to fail" >&2
    exit 1
fi
cat > "$TMP_DIR/t44_bad_exp2.sdr" << 'EOF'
pub def instantiate(): Int = 1
def main(): Void = ()
EOF
if "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t44_bad_exp2.wasm" "$TMP_DIR/t44_bad_exp2.sdr" >/dev/null 2>&1; then
    echo "FAIL [wasmgc_reject_reserved_export_inst]: expected reserved export 'instantiate' to fail" >&2
    exit 1
fi
echo "PASS [wasmgc_reject_reserved_exports]: rejected reserved exports '__sidra_init' and 'instantiate'"
PASS=$((PASS + 1))

cat > "$TMP_DIR/t44_alias_exp.sdr" << 'EOF'
pub def default(): Int = 101
pub def _sdr_exp(): Int = 202
pub def URL(s: String): String = "url:" + s
pub extern "feature-v2" def feature(): Int = 9
def main(): Void = ()
EOF
"$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t44_alias_exp.wasm" "$TMP_DIR/t44_alias_exp.sdr"
if [ ! -f "$TMP_DIR/t44_alias_exp.d.mts" ] || [ ! -f "$TMP_DIR/t44_alias_exp.d.ts" ]; then
    echo "FAIL [wasmgc_dmts_missing]: expected both .d.mts and .d.ts outputs" >&2
    exit 1
fi
WGC_ALIAS_RES="$(node --input-type=module -e '
import { pathToFileURL } from "node:url";
const m = await import(pathToFileURL(process.argv[1]).href);
console.log(m.default() + "|" + m._sdr_exp() + "|" + m.URL("ok") + "|" + m["feature-v2"]());
' "$TMP_DIR/t44_alias_exp.mjs")"
assert_eq "wasmgc_esm_alias_exports" "101|202|url:ok|9" "$WGC_ALIAS_RES"
fi

# ---- Test 45: UTF-8 paths/argv/env, worker thread stack reservation & strict ownGroup signal check ----
cat > "$TMP_DIR/t45_proc_wait.py" << 'PYEOF'
import os, subprocess, sys, time

mode = sys.argv[1]
pid = int(sys.argv[2])
timeout_s = float(sys.argv[3]) if len(sys.argv) > 3 else 5.0
deadline = time.monotonic() + timeout_s

def is_exited_or_zombie(p: int) -> bool:
    if os.name == "nt":
        import ctypes
        kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
        SYNCHRONIZE = 0x00100000
        ERROR_INVALID_PARAMETER = 87
        h = kernel32.OpenProcess(SYNCHRONIZE, False, p)
        if not h:
            return ctypes.get_last_error() == ERROR_INVALID_PARAMETER
        try:
            rc = kernel32.WaitForSingleObject(h, 0)
            return rc == 0
        finally:
            kernel32.CloseHandle(h)
    else:
        try:
            os.kill(p, 0)
        except ProcessLookupError:
            return True
        except PermissionError:
            return False
        out = subprocess.run(["ps", "-o", "stat=", "-p", str(p)], capture_output=True, text=True)
        st = out.stdout.strip()
        return (not st) or st.startswith("Z")

while time.monotonic() < deadline:
    if is_exited_or_zombie(pid):
        sys.exit(0)
    time.sleep(0.05)

sys.exit(1)
PYEOF

cat > "$TMP_DIR/t45_utf8_and_group.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.path.pathJoin
use std.str.strTrim
use sys.env.{argAt, getEnv}
use sys.fs.{writeFile, readFile, fileExists, removeFile}
use std.task.{sleepMs, spawn as spawnTask, await as awaitTask}
use sys.proc.{
    Stdio, Null, Signal, SigTerm, ExitStatus, Exited,
    command, cmdStdio, cmdOwnGroup, spawn, run as procRun, childSignal, childWait
}

def b2s(b: Bool): String = if (b) "1" else "0"

def deepRec(n: Int, acc: Cell Int): Int =
    if (n <= 0) cellGet(acc)
    else {
        let r = deepRec(n - 1, acc);
        cellSet(acc, cellGet(acc) + 1);
        r + 1
    }

def waitFileText(path: String, maxTries: Int): Option String = {
    let i = cellNew(0);
    let res: Cell (Option String) = cellNew(None);
    while (cellGet(i) < maxTries && match cellGet(res) { None -> true, Some(_) -> false }) {
        if (fileExists(path)) {
            match readFile(path) {
                Ok(s) if (strLen(strTrim(s)) > 0) -> cellSet(res, Some(strTrim(s))),
                _ -> (),
            }
        } else ();
        if (match cellGet(res) { None -> true, Some(_) -> false }) {
            sleepMs(50);
            cellSet(i, cellGet(i) + 1)
        } else ()
    };
    cellGet(res)
}

def runChecks(): Result String String = {
    let dir = argAt(1);
    let utf8Arg = argAt(2);
    let waitHelper = argAt(3);
    let envOk = match getEnv("SDR_UTF8_TEST") {
        Some(v) -> v == "你好Sidra",
        None -> false,
    };
    let argOk = utf8Arg == "参数_λ";
    let fp = pathJoin(dir, "测试_αβγ.txt");
    writeFile(fp, "内容-UTF8")?;
    let fsOk = fileExists(fp) && match readFile(fp) {
        Ok(s) -> s == "内容-UTF8",
        Err(_) -> false,
    } && match removeFile(fp) { Ok(()) -> true, Err(_) -> false } && !fileExists(fp);

    // Worker thread stack reservation & on-demand growth test
    let t = spawnTask(() -> {
        let acc = cellNew(0);
        deepRec(4000, acc)
    });
    let thrOk = awaitTask(t) == 4000;

    // Leader spawns a sleeping grandchild that writes its PID to readyFile,
    // waits for readyFile, writes leaderPidFile, and exits naturally with code 7.
    // After confirming leader exited, childSignal MUST return Ok(()) and kill the
    // surviving grandchild BEFORE childWait (not via childWait's KILL_ON_JOB_CLOSE)!
    let pyBin = match getEnv("SIDRA_TEST_PYTHON") {
        Some(p) if (strLen(p) > 0) -> p,
        _ -> "python3",
    };
    let readyFile = pathJoin(dir, "gc_ready.pid");
    let leaderFile = pathJoin(dir, "leader.pid");
    let gcCode = "import os, sys, time; p = sys.argv[1]; t = p + '.tmp'; open(t, 'w').write(str(os.getpid())); os.replace(t, p); time.sleep(30)";
    let leaderCode = "import os, subprocess, sys, time\nrf, lf, gc = sys.argv[1], sys.argv[2], sys.argv[3]\nsubprocess.Popen([sys.executable, '-c', gc, rf])\ndeadline = time.monotonic() + 5.0\n"
        + "while not os.path.exists(rf) and time.monotonic() < deadline: time.sleep(0.02)\n"
        + "lt = lf + '.tmp'\nopen(lt, 'w').write(str(os.getpid()))\nos.replace(lt, lf)\nsys.exit(7)";
    let c = spawn(cmdOwnGroup(cmdStdio(command(pyBin, ["-c", leaderCode, readyFile, leaderFile, gcCode]), Null, Null, Null), true))?;

    let gcPid = match waitFileText(readyFile, 100) { Some(s) -> s, None -> "" };
    let ldrPid = match waitFileText(leaderFile, 100) { Some(s) -> s, None -> "" };

    // 1) Confirm leader has already exited/zombie before calling childSignal
    let ldrExited = if (strLen(ldrPid) > 0) {
        let o = procRun(command(pyBin, [waitHelper, "leader", ldrPid, "5.0"]))?;
        o.status == Exited(0)
    } else false;

    // 2) childSignal must return Ok(())
    let sigOk = match childSignal(c, SigTerm) {
        Ok(_) -> true,
        Err(_) -> false,
    };

    // 3) BEFORE childWait(c), confirm grandchild actually exited from childSignal!
    let gcKilledBeforeWait = if (strLen(gcPid) > 0) {
        let o = procRun(command(pyBin, [waitHelper, "grandchild", gcPid, "5.0"]))?;
        o.status == Exited(0)
    } else false;

    // 4) Finally childWait(c) must preserve leader's natural Exited(7)
    let st = childWait(c)?;
    let grpOk = ldrExited && sigOk && gcKilledBeforeWait && st == Exited(7);
    Ok(b2s(envOk) + "|" + b2s(argOk) + "|" + b2s(fsOk) + "|" + b2s(thrOk) + "|" + b2s(grpOk))
}

def main(): Void = match runChecks() {
    Ok(s) -> printLn(s),
    Err(e) -> printLn("ERR:" + e),
}
EOF
mkdir -p "$TMP_DIR/t45_work"
"$SIDRA_BIN" -o "$TMP_DIR/t45_utf8_and_group$EXE_EXT" "$TMP_DIR/t45_utf8_and_group.sdr"
assert_eq "utf8_paths_argv_env_and_own_group_signal" "1|1|1|1|1" "$(SDR_UTF8_TEST="你好Sidra" "$TMP_DIR/t45_utf8_and_group$EXE_EXT" "$TMP_DIR/t45_work" "参数_λ" "$TMP_DIR/t45_proc_wait.py")"

# 46. Static Documentation Site Generator (`sidra doc --html/--out/--json`) & Doctest (`sidra test --doc`)
T44_PROJ="$TMP_DIR/t44_doc_proj"
mkdir -p "$T44_PROJ/src"
cat > "$T44_PROJ/sidra.toml" << 'EOF'
name = "docdemo"
version = "2.4.0"
EOF
cat > "$T44_PROJ/src/types.sdr" << 'EOF'
/// Core geometry types for docdemo.

/// A 2D integer point.
pub data Point {
    x: Int,
    y: Int,
}

/// Pair type alias.
pub type IntPair = (Int, Int)
EOF
cat > "$T44_PROJ/src/math.sdr" << 'EOF'
/// Arithmetic helpers for docdemo.

use types.Point

/// Adds two integers.
///
/// ```sidra
/// use docdemo.math.add
/// use std.str.intToStr
/// printLn(intToStr(add(4, 5)))
/// // expect: 9
/// ```
///
/// Default unlabeled fence also runs as a Sidra doctest:
/// ```
/// use docdemo.math.add
/// use sys.proc.exit
/// if (add(10, 20) != 30) exit(1) else ()
/// ```
pub def add(a: Int, b: Int): Int = a + b

/// Builds a `Point` and demonstrates `no_run`, `compile_fail`, and `ignore`.
///
/// ```sidra,no_run
/// use docdemo.math.mkPoint
/// use sys.proc.exit
/// let _ = mkPoint(1, 2);
/// exit(99)
/// ```
///
/// ```sidra,compile_fail
/// use docdemo.math.add
/// let _: Int = add(1, "bad");
/// ()
/// ```
///
/// ```sidra,ignore
/// intentionally invalid syntax @@@
/// ```
pub def mkPoint(x: Int, y: Int): Point = Point { x: x, y: y }
EOF

# 44a: Static HTML site generation (`--out` + `--json`) + default `build/doc` (`--html`)
T44_SIDRA_BIN="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
T44_SIDRA_RT="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
T44_SITE="$TMP_DIR/t44_site_out"
(cd "$T44_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_SITE" --json) >/dev/null
for f in index.html style.css app.js search-index.json search-index.js doc.json modules/docdemo.math.html modules/docdemo.types.html modules/std.str.html src/docdemo.math.html; do
    if [ ! -f "$T44_SITE/$f" ]; then
        echo "FAIL [sidra_doc_site_files]: missing generated file '$f'" >&2
        exit 1
    fi
done
if ! grep -q "docdemo" "$T44_SITE/index.html" || ! grep -q "v2.4.0" "$T44_SITE/index.html"; then
    echo "FAIL [sidra_doc_site_meta]: missing package name/version in index.html" >&2
    exit 1
fi
if ! grep -q 'href="docdemo.types.html#item-Point"' "$T44_SITE/modules/docdemo.math.html"; then
    echo "FAIL [sidra_doc_cross_link]: expected cross-module type link to Point in docdemo.math.html" >&2
    exit 1
fi
if ! grep -q 'href="../src/docdemo.math.html#L' "$T44_SITE/modules/docdemo.math.html"; then
    echo "FAIL [sidra_doc_src_link]: expected source line jump link in docdemo.math.html" >&2
    exit 1
fi
if ! grep -q '"mkPoint"' "$T44_SITE/search-index.json" || ! grep -q '"std.str"' "$T44_SITE/search-index.json"; then
    echo "FAIL [sidra_doc_search_index]: expected project + stdlib entries in search-index.json" >&2
    exit 1
fi
if ! grep -q '"version": "2.4.0"' "$T44_SITE/doc.json"; then
    echo "FAIL [sidra_doc_json_file]: expected version 2.4.0 in doc.json" >&2
    exit 1
fi
(cd "$T44_PROJ" && "$T44_SIDRA_BIN" doc --html --no-stdlib) >/dev/null
if [ ! -f "$T44_PROJ/build/doc/index.html" ]; then
    echo "FAIL [sidra_doc_default_out]: expected default build/doc/index.html" >&2
    exit 1
fi
T44_JSON_STDOUT="$("$T44_SIDRA_BIN" doc --json "$T44_PROJ/src/types.sdr")"
if ! printf '%s' "$T44_JSON_STDOUT" | grep -q '"Point"' || ! printf '%s' "$T44_JSON_STDOUT" | grep -q '"IntPair"'; then
    echo "FAIL [sidra_doc_json_stdout]: expected Point and IntPair in --json stdout" >&2
    exit 1
fi
echo "PASS [sidra_doc_site]: HTML site, search index, cross-module links, source viewer & JSON export"
PASS=$((PASS + 1))

# 44b: `sidra test --doc` (passing, default fence, expect stdout, no_run, compile_fail, ignore)
T44_DT_OUT="$(cd "$T44_PROJ" && "$T44_SIDRA_BIN" test --doc --runtime "$T44_SIDRA_RT")"
if ! printf '%s' "$T44_DT_OUT" | grep -q "Doctest summary: 4 passed, 0 failed, 1 ignored (5 total)."; then
    echo "FAIL [sidra_doctest_pass]: unexpected summary: $T44_DT_OUT" >&2
    exit 1
fi
echo "PASS [sidra_doctest_pass]: project doctests (normal, default fence, no_run, compile_fail, ignore)"
PASS=$((PASS + 1))

# 44c: `sidra test --doc` failure diagnostics (compile error line mapping, runtime exit, unexpected compile_fail pass)
T44_BAD="$TMP_DIR/t44_bad_doctest.sdr"
cat > "$T44_BAD" << 'EOF'
/// Failing compile doctest (type error on line 5).
///
/// ```sidra
/// let a: Int = 1;
/// let b: Int = "wrong";
/// ()
/// ```
///
/// Failing runtime exit doctest (fence opens on line 9).
/// ```sidra
/// use sys.proc.exit
/// exit(3)
/// ```
///
/// Unexpectedly compiling `compile_fail` doctest (fence opens on line 15).
/// ```sidra,compile_fail
/// let ok: Int = 42;
/// ()
/// ```
pub def dummy(): Int = 0
EOF
set +e
T44_BAD_OUT="$("$SIDRA_BIN" test --doc --runtime "$SIDRA_RUNTIME" "$T44_BAD" 2>&1)"
T44_BAD_RC=$?
set -e
if [ "$T44_BAD_RC" -eq 0 ]; then
    echo "FAIL [sidra_doctest_fail_rc]: expected non-zero exit code on failing doctests" >&2
    exit 1
fi
if ! printf '%s' "$T44_BAD_OUT" | grep -q 't44_bad_doctest.sdr:5:1: error\[doctest\]: doctest failed to compile:'; then
    echo "FAIL [sidra_doctest_compile_loc]: expected exact doc line 5 diag, got: $T44_BAD_OUT" >&2
    exit 1
fi
if ! printf '%s' "$T44_BAD_OUT" | grep -q 't44_bad_doctest.sdr:10:1: error\[doctest\]: doctest exited with non-zero status 3'; then
    echo "FAIL [sidra_doctest_runtime_loc]: expected runtime failure diag at line 10, got: $T44_BAD_OUT" >&2
    exit 1
fi
if ! printf '%s' "$T44_BAD_OUT" | grep -q 't44_bad_doctest.sdr:16:1: error\[doctest\]: doctest marked `compile_fail` unexpectedly passed type/semantic check'; then
    echo "FAIL [sidra_doctest_cf_loc]: expected compile_fail failure diag at line 16, got: $T44_BAD_OUT" >&2
    exit 1
fi
echo "PASS [sidra_doctest_fail_diag]: precise diag file:line:col reporting on compile/runtime/compile_fail failures"
PASS=$((PASS + 1))

# 44d: Regression tests from review:
#   1) `compile_fail` must NOT pass when CC/toolchain fails on valid code
#   2) `/* /// ... */` block comments and string literals must NOT be executed as doctests
#   3) symlinked directories/files must NOT be traversed out of project tree
#   4) colliding type names (`alpha.Marker` vs `beta.Marker`) resolve by lexical/import scope
#   5) removing a module or dropping `--json` cleans stale generated artifacts via manifest
T44_CF_CC="$TMP_DIR/t44_cf_cc.sdr"
cat > "$T44_CF_CC" << 'EOF'
/// ```sidra,compile_fail
/// printLn("valid code")
/// ```
pub def ok(): Int = 1
EOF
set +e
T44_CF_CC_OUT="$(CC=false "$T44_SIDRA_BIN" test --doc --runtime "$T44_SIDRA_RT" "$T44_CF_CC" 2>&1)"
T44_CF_CC_RC=$?
set -e
if [ "$T44_CF_CC_RC" -eq 0 ] || ! printf '%s' "$T44_CF_CC_OUT" | grep -q 'unexpectedly passed type/semantic check'; then
    echo "FAIL [doctest_cf_immune_to_cc]: CC=false must not make valid compile_fail pass, got rc=$T44_CF_CC_RC out=$T44_CF_CC_OUT" >&2
    exit 1
fi

T44_FAKE="$TMP_DIR/t44_fake_doc.sdr"
cat > "$T44_FAKE" << 'EOF'
/*
/// ```sidra
/// use sys.proc.exit
/// exit(77)
/// ```
*/
pub def fakeStr(): String = "
/// ```sidra
/// use sys.proc.exit
/// exit(88)
/// ```
"
/// Real doctest that passes.
/// ```sidra
/// let x: Int = 1 + 1;
/// ()
/// ```
pub def realFn(): Int = 2
EOF
T44_FAKE_OUT="$("$T44_SIDRA_BIN" test --doc --runtime "$T44_SIDRA_RT" "$T44_FAKE")"
if ! printf '%s' "$T44_FAKE_OUT" | grep -q "Doctest summary: 1 passed, 0 failed, 0 ignored (1 total)."; then
    echo "FAIL [doctest_ignore_block_comment_and_string]: expected exactly 1 real doctest, got: $T44_FAKE_OUT" >&2
    exit 1
fi

T44_OUTSIDE="$TMP_DIR/t44_outside"
mkdir -p "$T44_OUTSIDE"
cat > "$T44_OUTSIDE/escape.sdr" << 'EOF'
/// ```sidra
/// use sys.proc.exit
/// exit(99)
/// ```
pub def escaped(): Int = 1
EOF
T44_SYM_PROJ="$TMP_DIR/t44_sym_proj"
mkdir -p "$T44_SYM_PROJ/src"
cat > "$T44_SYM_PROJ/sidra.toml" << 'EOF'
name = "symproj"
version = "0.1.0"
EOF
cat > "$T44_SYM_PROJ/src/alpha.sdr" << 'EOF'
/// Alpha marker.
pub data Marker { a: Int }
pub def mkAlpha(): Marker = Marker { a: 1 }
EOF
cat > "$T44_SYM_PROJ/src/beta.sdr" << 'EOF'
/// Beta marker.
pub data Marker { b: Int }
pub def mkBeta(): Marker = Marker { b: 2 }
EOF
cat > "$T44_SYM_PROJ/src/gamma.sdr" << 'EOF'
use beta.Marker
/// Uses beta.Marker explicitly.
pub def takeBeta(m: Marker): Marker = m
EOF
cat > "$T44_SYM_PROJ/src/nested.sdr" << 'EOF'
use alpha.Marker
/// Uses alpha.Marker.
pub def takeParent(m: Marker): Marker = m
EOF
T44_IS_WIN=0
case "$UNAME_S" in
    MINGW*|MSYS*|CYGWIN*|Windows_NT) T44_IS_WIN=1 ;;
esac
if [ "$T44_IS_WIN" -eq 1 ]; then
    cmd //c mklink //J "$(cygpath -w "$T44_SYM_PROJ/src/linked_dir")" "$(cygpath -w "$T44_OUTSIDE")" >/dev/null
else
    ln -s "$T44_OUTSIDE" "$T44_SYM_PROJ/src/linked_dir"
    ln -s "$T44_OUTSIDE/escape.sdr" "$T44_SYM_PROJ/src/linked_file.sdr"
fi

T44_SYM_DT="$(cd "$T44_SYM_PROJ" && "$T44_SIDRA_BIN" test --doc --runtime "$T44_SIDRA_RT")"
if ! printf '%s' "$T44_SYM_DT" | grep -q "Doctest summary: 0 passed, 0 failed, 0 ignored (0 total)."; then
    echo "FAIL [doctest_no_symlink_escape]: symlinked file/dir was traversed: $T44_SYM_DT" >&2
    exit 1
fi
set +e
(cd "$T44_SYM_PROJ" && "$T44_SIDRA_BIN" test --doc --runtime "$T44_SIDRA_RT" linked_dir.escape) >/dev/null 2>&1
T44_SYM_MOD_RC=$?
set -e
if [ "$T44_SYM_MOD_RC" -eq 0 ]; then
    echo "FAIL [doctest_no_symlink_mod_target]: explicit symlinked module target must be rejected" >&2
    exit 1
fi

T44_SCOPED_SITE="$TMP_DIR/t44_scoped_site"
(cd "$T44_SYM_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_SCOPED_SITE" --json --no-stdlib) >/dev/null
if [ -f "$T44_SCOPED_SITE/modules/symproj.linked_file.html" ] || [ -f "$T44_SCOPED_SITE/modules/symproj.linked_dir.escape.html" ]; then
    echo "FAIL [doc_no_symlink_escape]: symlinked modules must not be indexed" >&2
    exit 1
fi
if ! grep -q 'href="symproj.beta.html#item-Marker"' "$T44_SCOPED_SITE/modules/symproj.beta.html"; then
    echo "FAIL [doc_scoped_self_link]: beta.html should link Marker to symproj.beta.html#item-Marker" >&2
    exit 1
fi
if grep -q 'href="symproj.alpha.html#item-Marker"' "$T44_SCOPED_SITE/modules/symproj.beta.html"; then
    echo "FAIL [doc_scoped_no_alpha_in_beta]: beta.html must NOT link Marker to alpha" >&2
    exit 1
fi
if ! grep -q 'href="symproj.beta.html#item-Marker"' "$T44_SCOPED_SITE/modules/symproj.gamma.html" || grep -q 'href="symproj.alpha.html#item-Marker"' "$T44_SCOPED_SITE/modules/symproj.gamma.html"; then
    echo "FAIL [doc_scoped_import_link]: gamma.html should link Marker to symproj.beta.html#item-Marker" >&2
    exit 1
fi
# Scoped module link must link takeParent -> alpha
if ! grep -q 'takeParent.*href="symproj.alpha.html#item-Marker"' "$T44_SCOPED_SITE/modules/symproj.nested.html"; then
    echo "FAIL [doc_nested_parent_scope]: nested.html takeParent should link to alpha.Marker" >&2
    exit 1
fi
if grep -q 'innerHTML' "$T44_SCOPED_SITE/app.js"; then
    echo "FAIL [doc_dom_safe_search]: app.js must not use innerHTML" >&2
    exit 1
fi

# Symlinked output directory (`outDir/modules`) must be rejected
T44_SYM_OUT="$TMP_DIR/t44_sym_out"
mkdir -p "$T44_SYM_OUT"
if [ "$T44_IS_WIN" -eq 1 ]; then
    cmd //c mklink //J "$(cygpath -w "$T44_SYM_OUT/modules")" "$(cygpath -w "$T44_OUTSIDE")" >/dev/null
else
    ln -s "$T44_OUTSIDE" "$T44_SYM_OUT/modules"
fi
set +e
(cd "$T44_SYM_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_SYM_OUT" --no-stdlib) >/dev/null 2>&1
T44_SYM_OUT_RC=$?
set -e
if [ "$T44_SYM_OUT_RC" -eq 0 ]; then
    echo "FAIL [doc_refuse_symlink_outdir]: symlinked outDir/modules must be rejected" >&2
    exit 1
fi

# Delete gamma.sdr and drop --json; verify cleanup failure on both 0555 and 000 (EACCES) retains manifest entry, then succeeds when writable
rm -f "$T44_SYM_PROJ/src/gamma.sdr"
if [ "$T44_IS_WIN" -eq 0 ] && [ "$(id -u)" -ne 0 ]; then
    chmod 555 "$T44_SCOPED_SITE/modules"
    set +e
    (cd "$T44_SYM_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_SCOPED_SITE" --no-stdlib) >/dev/null 2>&1
    T44_RO_RC=$?
    set -e
    chmod 755 "$T44_SCOPED_SITE/modules"
    if [ "$T44_RO_RC" -eq 0 ] || ! grep -q 'modules/symproj.gamma.html' "$T44_SCOPED_SITE/.sidra-doc-manifest"; then
        echo "FAIL [doc_stale_cleanup_0555]: 0555 modules dir must fail and retain manifest entry" >&2
        exit 1
    fi

    # Also exercise 000 (EACCES) directly during stale cleanup with an empty project
    T44_EMPTY_PROJ="$TMP_DIR/t44_empty_proj"
    mkdir -p "$T44_EMPTY_PROJ/src"
    cat > "$T44_EMPTY_PROJ/sidra.toml" << 'EOF'
name = "emptyproj"
version = "0.1.0"
EOF
    chmod 000 "$T44_SCOPED_SITE/modules"
    set +e
    (cd "$T44_EMPTY_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_SCOPED_SITE" --no-stdlib) >/dev/null 2>&1
    T44_000_RC=$?
    set -e
    chmod 755 "$T44_SCOPED_SITE/modules"
    if [ "$T44_000_RC" -eq 0 ] || ! grep -q 'modules/symproj.gamma.html' "$T44_SCOPED_SITE/.sidra-doc-manifest"; then
        echo "FAIL [doc_stale_cleanup_000]: 000 (EACCES) modules dir must fail and retain manifest entry" >&2
        exit 1
    fi
fi
(cd "$T44_SYM_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_SCOPED_SITE" --no-stdlib) >/dev/null
if [ -f "$T44_SCOPED_SITE/modules/symproj.gamma.html" ] || [ -f "$T44_SCOPED_SITE/src/symproj.gamma.html" ] || [ -f "$T44_SCOPED_SITE/doc.json" ]; then
    echo "FAIL [doc_stale_cleanup]: stale modules/src/doc.json were not cleaned on regeneration" >&2
    exit 1
fi

# Case-only rename (`reader.sdr` -> `Reader.sdr`) on case-insensitive filesystems must keep new pages,
# and unreadable `.sidra-doc-manifest` (000) must fail without clobbering the manifest.
T44_CASE_PROJ="$TMP_DIR/t44_case_proj"
T44_CASE_SITE="$TMP_DIR/t44_case_site"
mkdir -p "$T44_CASE_PROJ/src"
cat > "$T44_CASE_PROJ/sidra.toml" << 'EOF'
name = "caseproj"
version = "0.1.0"
EOF
cat > "$T44_CASE_PROJ/src/reader.sdr" << 'EOF'
/// Lowercase reader module.
pub def oldApi(): Int = 1
EOF
(cd "$T44_CASE_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_CASE_SITE" --no-stdlib) >/dev/null
rm -f "$T44_CASE_PROJ/src/reader.sdr"
cat > "$T44_CASE_PROJ/src/Reader.sdr" << 'EOF'
/// Uppercase Reader module.
pub def newApi(): Int = 2
EOF
(cd "$T44_CASE_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_CASE_SITE" --no-stdlib) >/dev/null
if [ ! -f "$T44_CASE_SITE/modules/caseproj.Reader.html" ] || [ ! -f "$T44_CASE_SITE/src/caseproj.Reader.html" ]; then
    echo "FAIL [doc_case_rename]: expected modules/caseproj.Reader.html and src/caseproj.Reader.html after case rename" >&2
    exit 1
fi
if ! grep -q 'newApi' "$T44_CASE_SITE/modules/caseproj.Reader.html" || grep -q 'oldApi' "$T44_CASE_SITE/modules/caseproj.Reader.html" || ! grep -q 'newApi' "$T44_CASE_SITE/src/caseproj.Reader.html"; then
    echo "FAIL [doc_case_rename_content]: Reader.html/src must contain newApi (never overwritten by oldApi)" >&2
    exit 1
fi
if ! grep -q 'modules/caseproj.Reader.html' "$T44_CASE_SITE/search-index.json"; then
    echo "FAIL [doc_case_rename_index]: expected modules/caseproj.Reader.html in search-index.json" >&2
    exit 1
fi
while IFS= read -r rel_entry; do
    [ -z "$rel_entry" ] && continue
    if [ ! -f "$T44_CASE_SITE/$rel_entry" ]; then
        echo "FAIL [doc_case_rename_manifest]: manifest entry '$rel_entry' missing on disk" >&2
        exit 1
    fi
done < "$T44_CASE_SITE/.sidra-doc-manifest"
if [ "$T44_IS_WIN" -eq 0 ] && [ "$(id -u)" -ne 0 ]; then
    # Deep symlinked intermediate outDir component and symlinked target file must be rejected
    set +e
    (cd "$T44_CASE_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_SYM_OUT/modules/deep/sub" --no-stdlib) >/dev/null 2>&1
    T44_DEEP_SYM_RC=$?
    set -e
    if [ "$T44_DEEP_SYM_RC" -eq 0 ]; then
        echo "FAIL [doc_refuse_deep_symlink_outdir]: deep symlinked outDir component must be rejected" >&2
        exit 1
    fi
    T44_FILE_SYM_OUT="$TMP_DIR/t44_file_sym_out"
    mkdir -p "$T44_FILE_SYM_OUT"
    ln -s "$T44_OUTSIDE/escape.sdr" "$T44_FILE_SYM_OUT/index.html"
    set +e
    (cd "$T44_CASE_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_FILE_SYM_OUT" --no-stdlib) >/dev/null 2>&1
    T44_FILE_SYM_RC=$?
    set -e
    if [ "$T44_FILE_SYM_RC" -eq 0 ]; then
        echo "FAIL [doc_refuse_symlink_target_file]: symlinked target file index.html must not be overwritten" >&2
        exit 1
    fi
    chmod 000 "$T44_CASE_SITE/.sidra-doc-manifest"
    set +e
    (cd "$T44_CASE_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_CASE_SITE" --no-stdlib) >/dev/null 2>&1
    T44_MF_RC=$?
    set -e
    chmod 644 "$T44_CASE_SITE/.sidra-doc-manifest"
    if [ "$T44_MF_RC" -eq 0 ]; then
        echo "FAIL [doc_unreadable_manifest]: unreadable .sidra-doc-manifest must abort with error" >&2
        exit 1
    fi

    # Write failure (read-only app.js) after renaming Reader.sdr -> writer.sdr must NOT delete old Reader pages
    mv "$T44_CASE_PROJ/src/Reader.sdr" "$T44_CASE_PROJ/src/writer.sdr"
    chmod 444 "$T44_CASE_SITE/app.js"
    set +e
    (cd "$T44_CASE_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_CASE_SITE" --no-stdlib) >/dev/null 2>&1
    T44_APP_RO_RC=$?
    set -e
    chmod 644 "$T44_CASE_SITE/app.js"
    if [ "$T44_APP_RO_RC" -eq 0 ] || [ ! -f "$T44_CASE_SITE/modules/caseproj.Reader.html" ] || [ ! -f "$T44_CASE_SITE/src/caseproj.Reader.html" ]; then
        echo "FAIL [doc_write_fail_preserves_old_site]: failed write must not delete previous site pages" >&2
        exit 1
    fi
    (cd "$T44_CASE_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_CASE_SITE" --no-stdlib) >/dev/null
    if [ -f "$T44_CASE_SITE/modules/caseproj.Reader.html" ] || [ ! -f "$T44_CASE_SITE/modules/caseproj.writer.html" ]; then
        echo "FAIL [doc_post_write_cleanup]: expected Reader.html cleaned and writer.html created after recovery" >&2
        exit 1
    fi

    # Module page write failure must NOT update `index.html` with dead links
    cat > "$T44_CASE_PROJ/src/blocked.sdr" << 'EOF'
pub def blockedFn(): Int = 3
EOF
    printf 'locked' > "$T44_CASE_SITE/modules/caseproj.blocked.html"
    chmod 444 "$T44_CASE_SITE/modules/caseproj.blocked.html"
    set +e
    (cd "$T44_CASE_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_CASE_SITE" --no-stdlib) >/dev/null 2>&1
    T44_MOD_RO_RC=$?
    set -e
    chmod 644 "$T44_CASE_SITE/modules/caseproj.blocked.html"
    if [ "$T44_MOD_RO_RC" -eq 0 ] || grep -q 'caseproj.blocked.html' "$T44_CASE_SITE/index.html"; then
        echo "FAIL [doc_mod_write_fail_index_intact]: failed module write must not publish dead link in index.html" >&2
        exit 1
    fi
    rm -f "$T44_CASE_PROJ/src/blocked.sdr" "$T44_CASE_SITE/modules/caseproj.blocked.html"

    # Read-only `src/<mod>.html` during symbol update (`newApi` -> `v3Api`) must roll back `modules/<mod>.html`
    cat > "$T44_CASE_PROJ/src/writer.sdr" << 'EOF'
/// Updated writer module v3.
pub def v3Api(): Int = 3
EOF
    chmod 444 "$T44_CASE_SITE/src/caseproj.writer.html"
    set +e
    (cd "$T44_CASE_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_CASE_SITE" --no-stdlib) >/dev/null 2>&1
    T44_SRC_RO_RC=$?
    set -e
    chmod 644 "$T44_CASE_SITE/src/caseproj.writer.html"
    if [ "$T44_SRC_RO_RC" -eq 0 ] || grep -q 'v3Api' "$T44_CASE_SITE/modules/caseproj.writer.html" || ! grep -q 'newApi' "$T44_CASE_SITE/modules/caseproj.writer.html"; then
        echo "FAIL [doc_src_ro_rollback]: failed src write must roll back modules/caseproj.writer.html to previous newApi" >&2
        exit 1
    fi

    # Unlistable `modules/` (`chmod 0311`) must fail cleanly via propagated readDir error without losing manifest
    chmod 311 "$T44_CASE_SITE/modules"
    set +e
    (cd "$T44_CASE_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_CASE_SITE" --no-stdlib) >/dev/null 2>&1
    T44_311_RC=$?
    set -e
    chmod 755 "$T44_CASE_SITE/modules"
    if [ "$T44_311_RC" -eq 0 ] || ! grep -q 'modules/caseproj.writer.html' "$T44_CASE_SITE/.sidra-doc-manifest"; then
        echo "FAIL [doc_unlistable_modules_0311]: chmod 0311 modules/ must abort and preserve manifest" >&2
        exit 1
    fi

    # Read-only `.sidra-doc-manifest` (`chmod 444`) after module rename must roll back new pages and preserve old pages
    mv "$T44_CASE_PROJ/src/writer.sdr" "$T44_CASE_PROJ/src/writer2.sdr"
    chmod 444 "$T44_CASE_SITE/.sidra-doc-manifest"
    set +e
    (cd "$T44_CASE_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_CASE_SITE" --no-stdlib) >/dev/null 2>&1
    T44_MF_RO_RC=$?
    set -e
    chmod 644 "$T44_CASE_SITE/.sidra-doc-manifest"
    if [ "$T44_MF_RO_RC" -eq 0 ] || [ ! -f "$T44_CASE_SITE/modules/caseproj.writer.html" ] || [ -f "$T44_CASE_SITE/modules/caseproj.writer2.html" ] || grep -q 'caseproj.writer2.html' "$T44_CASE_SITE/index.html"; then
        echo "FAIL [doc_ro_manifest_rollback]: read-only manifest must roll back new pages and keep old pages intact" >&2
        exit 1
    fi
    (cd "$T44_CASE_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_CASE_SITE" --no-stdlib) >/dev/null
    if [ -f "$T44_CASE_SITE/modules/caseproj.writer.html" ] || [ ! -f "$T44_CASE_SITE/modules/caseproj.writer2.html" ]; then
        echo "FAIL [doc_ro_manifest_recovery]: expected clean publish after restoring manifest permissions" >&2
        exit 1
    fi

    # Short write (`RLIMIT_FSIZE` smaller than existing file!) must fail without truncating existing live files,
    # and pre-existing user file `app.js.sidra-doc-tmp` must remain untouched.
    printf 'user-owned-tmp-sentinel\n' > "$T44_CASE_SITE/app.js.sidra-doc-tmp"
    T44_ORIG_SZ="$(wc -c < "$T44_CASE_SITE/modules/caseproj.writer2.html" | tr -d ' ')"
    cat > "$T44_CASE_PROJ/src/writer2.sdr" << 'EOF'
/// Big doc update that exceeds RLIMIT_FSIZE to verify short-write rollback safety.
pub def bigFn1(): Int = 1
pub def bigFn2(): Int = 2
pub def bigFn3(): Int = 3
pub def bigFn4(): Int = 4
pub def bigFn5(): Int = 5
pub def bigFn6(): Int = 6
pub def bigFn7(): Int = 7
pub def bigFn8(): Int = 8
EOF
    T44_SW_LIMIT=$((T44_ORIG_SZ - 400))
    if [ "$T44_SW_LIMIT" -lt 1024 ]; then T44_SW_LIMIT=1024; fi
    set +e
    python3 -c 'import resource, subprocess, sys
lim = int(sys.argv[1])
resource.setrlimit(resource.RLIMIT_FSIZE, (lim, lim))
r = subprocess.run([sys.argv[2], "doc", "--out", sys.argv[3], "--no-stdlib"], cwd=sys.argv[4], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
sys.exit(r.returncode)' "$T44_SW_LIMIT" "$T44_SIDRA_BIN" "$T44_CASE_SITE" "$T44_CASE_PROJ"
    T44_SW_RC=$?
    set -e
    T44_AFTER_SZ="$(wc -c < "$T44_CASE_SITE/modules/caseproj.writer2.html" | tr -d ' ')"
    if [ "$T44_SW_RC" -eq 0 ] || [ "$T44_AFTER_SZ" != "$T44_ORIG_SZ" ] || ! grep -q 'v3Api' "$T44_CASE_SITE/modules/caseproj.writer2.html"; then
        echo "FAIL [doc_short_write_rollback]: RLIMIT_FSIZE (< orig) short write must fail without truncating live file (orig=$T44_ORIG_SZ after=$T44_AFTER_SZ rc=$T44_SW_RC)" >&2
        exit 1
    fi
    (cd "$T44_CASE_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_CASE_SITE" --no-stdlib) >/dev/null
    if [ ! -f "$T44_CASE_SITE/app.js.sidra-doc-tmp" ] || ! grep -q 'user-owned-tmp-sentinel' "$T44_CASE_SITE/app.js.sidra-doc-tmp"; then
        echo "FAIL [doc_preserve_user_tmp_file]: pre-existing app.js.sidra-doc-tmp must not be overwritten or deleted" >&2
        exit 1
    fi
    # Stale deletion failure (`chmod 555 modules/` while removing `writer2.sdr`) must roll back `src/` and `index.html` too
    rm -f "$T44_CASE_PROJ/src/writer2.sdr"
    chmod 555 "$T44_CASE_SITE/modules"
    set +e
    (cd "$T44_CASE_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_CASE_SITE" --no-stdlib) >/dev/null 2>&1
    T44_STALE_RB_RC=$?
    set -e
    chmod 755 "$T44_CASE_SITE/modules"
    if [ "$T44_STALE_RB_RC" -eq 0 ] || [ ! -f "$T44_CASE_SITE/src/caseproj.writer2.html" ] || ! grep -q 'caseproj.writer2.html' "$T44_CASE_SITE/index.html"; then
        echo "FAIL [doc_stale_del_fail_rollback]: stale deletion failure must roll back src/ and index.html" >&2
        exit 1
    fi

    # Preserving existing file permissions (0600) across regeneration + long 237-byte output filename (no ENAMETOOLONG hang)
    T44_LONG_NAME="m_$(python3 -c 'print("a" * 221)')"
    cat > "$T44_CASE_PROJ/src/${T44_LONG_NAME}.sdr" << 'EOF'
pub def longModFn(): Int = 7
EOF
    (cd "$T44_CASE_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_CASE_SITE" --no-stdlib) >/dev/null
    T44_LONG_HTML="$T44_CASE_SITE/modules/caseproj.${T44_LONG_NAME}.html"
    if [ ! -f "$T44_LONG_HTML" ]; then
        echo "FAIL [doc_long_filename_237]: expected 237-byte module filename to generate cleanly without ENAMETOOLONG" >&2
        exit 1
    fi
    chmod 600 "$T44_LONG_HTML"
    (cd "$T44_CASE_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_CASE_SITE" --no-stdlib) >/dev/null
    T44_MODE_AFTER="$(python3 -c 'import os, sys; print(oct(os.stat(sys.argv[1]).st_mode & 0o777))' "$T44_LONG_HTML")"
    if [ "$T44_MODE_AFTER" != "0o600" ]; then
        echo "FAIL [doc_preserve_file_mode]: expected 0o600 preserved on replacement, got $T44_MODE_AFTER" >&2
        exit 1
    fi
    if [ "$UNAME_S" = "Darwin" ]; then
        chmod 644 "$T44_LONG_HTML"
        if chmod +a "user:nobody deny read" "$T44_LONG_HTML" 2>/dev/null; then
            (cd "$T44_CASE_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_CASE_SITE" --no-stdlib) >/dev/null
            if ! ls -le "$T44_LONG_HTML" | grep -q "user:nobody deny read"; then
                echo "FAIL [doc_preserve_macos_acl]: expected macOS ACL 'user:nobody deny read' preserved after replacement" >&2
                exit 1
            fi
        fi
    fi
    rm -f "$T44_CASE_PROJ/src/${T44_LONG_NAME}.sdr"

    # POSIX umask 077 must be honored for brand-new generated files and match an ordinary sibling file's mode/ACL
    T44_UMASK_SITE="$TMP_DIR/t44_umask_site"
    mkdir -p "$T44_UMASK_SITE"
    (umask 077 && : > "$T44_UMASK_SITE/plain.ref" && cd "$T44_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_UMASK_SITE" --no-stdlib) >/dev/null
    T44_UMASK_REF="$(python3 -c 'import os, sys; print(oct(os.stat(sys.argv[1]).st_mode & 0o777))' "$T44_UMASK_SITE/plain.ref")"
    T44_UMASK_IDX="$(python3 -c 'import os, sys; print(oct(os.stat(sys.argv[1]).st_mode & 0o777))' "$T44_UMASK_SITE/index.html")"
    T44_UMASK_MOD="$(python3 -c 'import os, sys; print(oct(os.stat(sys.argv[1]).st_mode & 0o777))' "$T44_UMASK_SITE/modules/docdemo.math.html")"
    T44_UMASK_MF="$(python3 -c 'import os, sys; print(oct(os.stat(sys.argv[1]).st_mode & 0o777))' "$T44_UMASK_SITE/.sidra-doc-manifest")"
    if [ "$T44_UMASK_IDX" != "$T44_UMASK_REF" ] || [ "$T44_UMASK_MOD" != "$T44_UMASK_REF" ] || [ "$T44_UMASK_MF" != "$T44_UMASK_REF" ] || [ "$T44_UMASK_REF" != "0o600" ]; then
        echo "FAIL [doc_umask_077_new_files]: expected mode matching plain sibling ($T44_UMASK_REF == 0o600), got index=$T44_UMASK_IDX mod=$T44_UMASK_MOD mf=$T44_UMASK_MF" >&2
        exit 1
    fi
    if [ "$UNAME_S" = "Darwin" ]; then
        T44_INH_SITE="$TMP_DIR/t44_mac_inh_site"
        mkdir -p "$T44_INH_SITE"
        if chmod +a "user:nobody deny read,file_inherit" "$T44_INH_SITE" 2>/dev/null; then
            : > "$T44_INH_SITE/plain.ref"
            (cd "$T44_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_INH_SITE" --no-stdlib) >/dev/null
            T44_REF_ACL="$(ls -le "$T44_INH_SITE/plain.ref" | grep 'user:nobody' || true)"
            T44_DOC_ACL="$(ls -le "$T44_INH_SITE/index.html" | grep 'user:nobody' || true)"
            if [ -n "$T44_REF_ACL" ] && [ -z "$T44_DOC_ACL" ]; then
                echo "FAIL [doc_posix_inherited_acl]: expected new doc file to match sibling inherited macOS ACL" >&2
                exit 1
            fi
        fi
        # Paired old-vs-new ACL test: existing ACL-free page must NOT pick up newly added parent
        # file_inherit ACL on regeneration, while a brand-new page created in the same run MUST inherit it.
        T44_MIX_SITE="$TMP_DIR/t44_mac_mix_site"
        (cd "$T44_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_MIX_SITE" --no-stdlib) >/dev/null
        if chmod +a "user:nobody deny read,file_inherit" "$T44_MIX_SITE/modules" 2>/dev/null; then
            cat > "$T44_PROJ/src/fresh_acl_mod.sdr" << 'EOF'
/// Brand-new module for paired ACL test.
pub def freshAcl(): Int = 1
EOF
            (cd "$T44_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_MIX_SITE" --no-stdlib) >/dev/null
            rm -f "$T44_PROJ/src/fresh_acl_mod.sdr"
            T44_OLD_ACL="$(ls -le "$T44_MIX_SITE/modules/docdemo.math.html" | grep 'user:nobody' || true)"
            T44_NEW_ACL="$(ls -le "$T44_MIX_SITE/modules/docdemo.fresh_acl_mod.html" | grep 'user:nobody' || true)"
            if [ -n "$T44_OLD_ACL" ] || [ -z "$T44_NEW_ACL" ]; then
                echo "FAIL [doc_paired_old_new_acl]: old page must stay ACL-free (got '$T44_OLD_ACL') while new page inherits ACL (got '$T44_NEW_ACL')" >&2
                exit 1
            fi
        fi
    fi

    # POSIX backslash in outDir name (`notes\site`) must not be treated as a path separator when file `notes` exists
    printf 'not a dir\n' > "$TMP_DIR/notes"
    T44_BS_OUT="$TMP_DIR/notes\\site"
    (cd "$T44_CASE_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_BS_OUT" --no-stdlib) >/dev/null
    if [ ! -f "$T44_BS_OUT/index.html" ]; then
        echo "FAIL [doc_posix_backslash_outdir]: expected POSIX literal backslash outDir to succeed" >&2
        exit 1
    fi
fi
if [ "$T44_IS_WIN" -eq 1 ]; then
    # Verify Windows explicit DACL preservation across atomic replacement
    T44_WIN_HTML="$T44_CASE_SITE/modules/caseproj.Reader.html"
    T44_WIN_HTML_W="$(cygpath -w "$T44_WIN_HTML")"
    MSYS_NO_PATHCONV=1 MSYS2_ARG_CONV_EXCL="*" icacls "$T44_WIN_HTML_W" /inheritance:d >/dev/null
    MSYS_NO_PATHCONV=1 MSYS2_ARG_CONV_EXCL="*" icacls "$T44_WIN_HTML_W" /deny "*S-1-5-7:(R)" >/dev/null
    (cd "$T44_CASE_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_CASE_SITE" --no-stdlib) >/dev/null
    if ! MSYS_NO_PATHCONV=1 MSYS2_ARG_CONV_EXCL="*" icacls "$T44_WIN_HTML_W" | grep -qi "DENY"; then
        echo "FAIL [doc_preserve_win_dacl]: expected explicit Windows DACL DENY ACE preserved after replacement" >&2
        exit 1
    fi

    # Verify Windows directory writable by creator with NO inheritable ACEs falls back to creator's
    # default DACL (matching ordinary sibling file creation) and remains readable across regeneration
    T44_WIN_NOINH="$TMP_DIR/t44_win_noinh"
    mkdir -p "$T44_WIN_NOINH"
    T44_WIN_NOINH_W="$(cygpath -w "$T44_WIN_NOINH")"
    T44_WIN_ACCT="${USERNAME:-$(whoami)}"
    MSYS_NO_PATHCONV=1 MSYS2_ARG_CONV_EXCL="*" icacls "$T44_WIN_NOINH_W" /inheritance:r >/dev/null
    MSYS_NO_PATHCONV=1 MSYS2_ARG_CONV_EXCL="*" icacls "$T44_WIN_NOINH_W" /grant "${T44_WIN_ACCT}:(F)" >/dev/null
    printf 'plain\n' > "$T44_WIN_NOINH/plain.ref"
    (cd "$T44_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_WIN_NOINH" --no-stdlib) >/dev/null
    if ! grep -q 'plain' "$T44_WIN_NOINH/plain.ref" || ! grep -q 'docdemo' "$T44_WIN_NOINH/index.html"; then
        echo "FAIL [doc_win_no_inherit_dir_read]: generated index.html in non-inheriting dir must be readable like plain sibling" >&2
        exit 1
    fi
    (cd "$T44_PROJ" && "$T44_SIDRA_BIN" doc --out "$T44_WIN_NOINH" --no-stdlib) >/dev/null
    if ! grep -q 'docdemo' "$T44_WIN_NOINH/index.html"; then
        echo "FAIL [doc_win_no_inherit_dir_regen]: regeneration in non-inheriting dir must succeed and remain readable" >&2
        exit 1
    fi
fi

# 44e: Project module-name targets (`sidra test --doc docdemo.math` / `math`), `//!` module doctests, & CRLF multi-line expect
T44_MOD_DT1="$(cd "$T44_PROJ" && "$T44_SIDRA_BIN" test --doc --runtime "$T44_SIDRA_RT" docdemo.math)"
T44_MOD_DT2="$(cd "$T44_PROJ" && "$T44_SIDRA_BIN" test --doc --runtime "$T44_SIDRA_RT" math)"
if ! printf '%s' "$T44_MOD_DT1" | grep -q "Doctest summary: 4 passed, 0 failed, 1 ignored (5 total)." || ! printf '%s' "$T44_MOD_DT2" | grep -q "Doctest summary: 4 passed, 0 failed, 1 ignored (5 total)."; then
    echo "FAIL [doctest_project_module_target]: expected module target resolution (with/without pkg prefix), got: $T44_MOD_DT1 | $T44_MOD_DT2" >&2
    exit 1
fi
T44_MODDOC="$TMP_DIR/t44_moddoc_crlf.sdr"
cat > "$T44_MODDOC" << 'EOF'
//! Module-level doctest with multi-line CRLF output.
//!
//! ```sidra
//! printLn("line1\r\nline2")
//! // expect: line1
//! // expect: line2
//! ```
pub def ok(): Int = 1
EOF
T44_MODDOC_OUT="$("$T44_SIDRA_BIN" test --doc --runtime "$T44_SIDRA_RT" "$T44_MODDOC")"
if ! printf '%s' "$T44_MODDOC_OUT" | grep -q "Doctest summary: 1 passed, 0 failed, 0 ignored (1 total)."; then
    echo "FAIL [doctest_moddoc_crlf]: expected //! module doctest + CRLF expect to pass, got: $T44_MODDOC_OUT" >&2
    exit 1
fi
# Standalone `\r` inside `"A\rB"` must NOT be stripped to match `// expect: AB`
T44_BARE_CR="$TMP_DIR/t44_bare_cr.sdr"
cat > "$T44_BARE_CR" << 'EOF'
/// ```sidra
/// printLn("A\rB")
/// // expect: AB
/// ```
pub def ok(): Int = 1
EOF
set +e
"$T44_SIDRA_BIN" test --doc --runtime "$T44_SIDRA_RT" "$T44_BARE_CR" >/dev/null 2>&1
T44_BARE_CR_RC=$?
set -e
if [ "$T44_BARE_CR_RC" -eq 0 ]; then
    echo "FAIL [doctest_preserve_bare_cr]: printLn(\"A\\rB\") must NOT match // expect: AB" >&2
    exit 1
fi
echo "PASS [sidra_doc_doctest_regressions]: compile_fail CC isolation, lexer doc scan, lstat symlink guard, scoped type links, DOM search, stale cleanup, module targets, //! & CRLF"
PASS=$((PASS + 1))

# 47. Contracts (M1) & SMT Static Verifier (`sidra verify`, M2)
if [ "${SIDRA_SKIP_VERIFY:-0}" != "1" ]; then
    "$PYTHON" tests/test_verify.py "$SIDRA_BIN"
    PASS=$((PASS + 1))
fi

# ---------------------------------------------------------------------------
# 48. Hardware SIMD (`std.simd` + `std.bits` + `withStrPtr`) Across Native, Debug, JS & WasmGC
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/t48_bad_simd.sdr" << 'EOF'
def bad(x: Simd Int Int): Int = 0
def main(): Void = printLn("unreachable")
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t48_bad_simd.sdr" >"$TMP_DIR/t48_bad.out" 2>&1; then
    echo "FAIL [simd_invalid_type_rejected]: expected Simd Int Int to fail typecheck" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/t48_std_simd.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.bits.{trailingZeros64, leadingZeros, leadingZeros64, prefixXor, prefixXor64}
use std.str.{intToStr, i64ToStr, floatToStr}
use std.simd.{
    L4, L8, L16, L32, I8, U8, I16, U16, U32, U64,
    I8x16, U8x16, I16x8, U16x8, I32x4, U32x4, I64x2, U64x2, F32x4, F64x2,
    U8x32, I32x8, I64x4, U64x4, F32x8, F64x4,
    Mask, Mask8x16, Mask8x32,
    lanes, byteWidth, splat, zero, iota, extract, replace,
    bitmask, any, all, none, countTrue, firstTrue, lastTrue, select,
    (==~), (!=~), (<~), (<=~), (>~), (>=~),
    (+|), (-|), simdMin, simdMax, simdClamp, simdAbs,
    reduceAdd, reduceMin, reduceMax, reduceBitOr, reduceBitAnd, reduceAddWide,
    rotl, rotr, simdFma, simdSqrt, simdFloor, simdCeil, simdRound, simdDot,
    reverseLanes, zipLo, zipHi, unzipEven, unzipOdd,
    swizzleZero, swizzle32, prev1Byte16, prev1Byte32, shiftBytesRightZero16,
    splitHalves, concatHalves, widenLo, widenHi, narrow, narrowSat, castSimd, bitcastSimd,
    simdLoadScoped, simdStoreScoped, simdLoadStr, simdLoadStrTail,
    SimdByteSet, byteSetEmpty, byteSetAdd, byteSetAddRange, byteSetFromStr, byteSetUnion, byteSetInvert, byteSetContains,
    matchByteSet16, matchByteSet32
}

def scanQuoteOrSlash16(s: String, n: Int): Int = {
    let i = cellNew(0);
    let found = cellNew(-1);
    while (cellGet(found) < 0 && cellGet(i) + 16 <= n) {
        let off = cellGet(i);
        let v: U8x16 = simdLoadStr(s, off);
        let m = (v ==~ '"') | (v ==~ '\\') | (v <~ ' ');
        if (any(m)) {
            cellSet(found, off + firstTrue(m))
        } else {
            cellSet(i, off + 16)
        }
    };
    if (cellGet(found) >= 0) cellGet(found)
    else {
        let off = cellGet(i);
        let rem = n - off;
        if (rem <= 0) n
        else {
            let tail: U8x16 = simdLoadStrTail(s, off, rem);
            let m = (tail ==~ '"') | (tail ==~ '\\') | (tail <~ ' ');
            let hit = firstTrue(m);
            if (hit < rem) off + hit else n
        }
    }
}

def main(): Void = {
    // 1. Explicit splat arithmetic, masks, select, saturating add/sub, widen/reduceAddWide
    let seq: U8x16 = iota();
    let v1 = splat(2) * seq + splat(10);
    let m1 = (v1 >=~ 20) & (v1 <~ 30);
    let blended = select(m1, v1 +| splat(240), v1 -| splat(15));
    let sumWide: Int = reduceAdd(widenLo(blended) + widenHi(blended));
    let rw16: Int = reduceAddWide(seq);

    // 2. Float32x8 & Float64x4 arithmetic, explicit splat, FMA, dot, round
    let f8: F32x8 = iota();
    let fScaled = splat(0.5f32) * f8 + splat(1.0f32);
    let fFma = simdFma(fScaled, splat(floatToF32(2.0)), splat(floatToF32(-1.0)));
    let dot8 = simdDot(fFma, splat(floatToF32(1.0)));
    let d4: F64x4 = replace(replace(iota(), 0, -2.5), 3, 3.5);
    let dSum = reduceAdd(simdFloor(d4) + simdCeil(simdAbs(d4)) + simdRound(splat(1.5)));

    // 3. Permutations, halves, narrowSat, castSimd, bitcastSimd, rotl/rotr
    let rev4: I32x4 = reverseLanes(iota() + splat(1));
    let casted: F32x4 = castSimd(rev4);
    let back4: I32x4 = castSimd(casted * splat(2.0f32));
    let (lo16, hi16) = splitHalves(concatHalves(seq, seq + splat(100)));
    let wideLo: I16x8 = splat(-200);
    let wideHi: I16x8 = splat(300);
    let satNarrow: I8x16 = narrowSat(wideLo, wideHi);
    let uWideLo: U16x8 = splat(10);
    let uWideHi: U16x8 = splat(500);
    let uSatNarrow: U8x16 = narrowSat(uWideLo, uWideHi);
    let bigPos64 = intToI64(1000000) * intToI64(1000000);
    let bigNeg64 = intToI64(-1000000) * intToI64(1000000);
    let i64Lo: I64x2 = replace(replace(zero(), 0, bigPos64), 1, bigNeg64);
    let i64Hi: I64x2 = replace(replace(zero(), 0, intToI64(42)), 1, intToI64(-42));
    let sat64: I32x4 = narrowSat(i64Lo, i64Hi);
    let u64Lo: U64x2 = replace(replace(zero(), 0, bigPos64), 1, intToI64(123));
    let u64Hi: U64x2 = replace(replace(zero(), 0, intToI64(-1)), 1, intToI64(0));
    let uSat64: U32x4 = narrowSat(u64Lo, u64Hi);
    let sat64x8: I32x8 = narrowSat(concatHalves(i64Lo, i64Hi), concatHalves(i64Hi, i64Lo));
    let rotTest: U32x4 = rotr(rotl(splat(0x12345678), 8), 8);

    // 4. Universal 256-byte SimdByteSet (test high-rank >8 ASCII + non-ASCII bytes 0..255!)
    let bsAscii = byteSetFromStr("09azAZ!@#\n\t_~[]{}:,\"\\");
    let bsFull = byteSetAdd(byteSetAdd(bsAscii, 0xC3), 0xFF);
    let bsInv = byteSetInvert(bsFull);
    let buf256 = foreignPtrAlloc(intToI64(256));
    withForeignPtr(buf256, (p) -> {
        let b = cellNew(0);
        while (cellGet(b) < 256) {
            let k = cellGet(b);
            scopedPtrSetByte(p, k, k);
            cellSet(b, k + 1)
        }
    });
    let lutMismatch = withForeignPtr(buf256, (p) -> {
        let bad = cellNew(0);
        let blk = cellNew(0);
        while (cellGet(blk) < 256) {
            let off = cellGet(blk);
            let chunk32: U8x32 = simdLoadScoped(p, intToI64(off));
            let mFull = bitmask(matchByteSet32(bsFull, chunk32));
            let mInv = bitmask(matchByteSet32(bsInv, chunk32));
            if ((mFull ^ mInv) != 0xFFFFFFFF) cellSet(bad, cellGet(bad) + 1) else ();
            let j = cellNew(0);
            while (cellGet(j) < 32) {
                let lane = cellGet(j);
                let got = ((mFull >>> lane) & 1) != 0;
                let exp = byteSetContains(bsFull, off + lane);
                if (got != exp) cellSet(bad, cellGet(bad) + 1) else ();
                cellSet(j, lane + 1)
            };
            cellSet(blk, off + 32)
        };
        cellGet(bad)
    });

    // 5. String SIMD scanning + tail loads across short & unaligned lengths
    let s1 = "hello_world_0123456789_abcdef\"tail";
    let s2 = "short\\esc";
    let s3 = "plain_ascii_17chr";
    let p1 = scanQuoteOrSlash16(s1, strLen(s1));
    let p2 = scanQuoteOrSlash16(s2, strLen(s2));
    let p3 = scanQuoteOrSlash16(s3, strLen(s3));

    // 6. Heap / Tuple / Boxed Option / Closure / parTabulate integration
    let optVec: Option (U8x32, String) = Some((concatHalves(seq, seq + splat(16)), "ok"));
    let heapCheck = match optVec {
        Some((uv, tag)) -> extract(uv, 31) + strLen(tag),
        None -> 0,
    };
    let captured: U8x16 = splat(7);
    let parArr = parTabulate(8, (idx) -> {
        let v: U8x16 = captured + splat(idx);
        (v, idx)
    });
    let (pv7, pi7) = immArrayGet(parArr, 7);

    // 7. New std.bits operations (64-bit clz/ctz + prefixXor/prefixXor64)
    let px = prefixXor((1 << 2) | (1 << 5));
    let px64 = prefixXor64((intToI64(1) << 3) | (intToI64(1) << 40));
    let bz = trailingZeros64(intToI64(1) << 42) + leadingZeros(1 << 20) + leadingZeros64(intToI64(1) << 60);

    // 8. Route B2 numerical parity regressions (32/64-bit sat, f32 FMA, NaN min/max, f32 reduceAdd)
    let sat32Add: I32x4 = splat(65535) +| splat(1);
    let sat32Max: I32x4 = splat(2147483647) +| splat(1);
    let usat32Add: U32x4 = splat(-1) +| splat(1);
    let sat64Sub: I64x4 = splat(intToI64(65536)) -| splat(intToI64(1));
    let usat64A: U64x4 = splat(intToI64(1));
    let usat64B: U64x4 = splat(intToI64(5));
    let usat64Sub: U64x4 = usat64A -| usat64B;
    let fma32: F32x4 = simdFma(splat(floatToF32(4097.0)), splat(floatToF32(4097.0)), splat(floatToF32(-16785408.0)));
    let fma32Odd: F32x4 = simdFma(splat(floatToF32(4097.0)), splat(floatToF32(4097.0)), splat(floatToF32(1.0 / 1099511627776.0)));
    let fma32x8Odd: F32x8 = simdFma(splat(floatToF32(4097.0)), splat(floatToF32(4097.0)), splat(floatToF32(1.0 / 1099511627776.0)));
    let fma32Sub: F32x4 = simdFma(splat(floatToF32(4097.0)), splat(floatToF32(4097.0)), splat(floatToF32(0.0 - 1.0 / 1099511627776.0)));
    let fma32x8Sub: F32x8 = simdFma(splat(floatToF32(4097.0)), splat(floatToF32(4097.0)), splat(floatToF32(0.0 - 1.0 / 1099511627776.0)));
    let fma64: F64x2 = simdFma(splat(134217729.0), splat(134217729.0), splat(-18014398777917440.0));
    let fma64x4: F64x4 = simdFma(splat(134217729.0), splat(134217729.0), splat(-18014398777917440.0));
    let fma64Tie: F64x2 = simdFma(splat(134217729.0), splat(134217729.0), splat(1.0 + 1.0 / 4503599627370496.0));
    let fma64x4Tie: F64x4 = simdFma(splat(134217729.0), splat(134217729.0), splat(1.0 + 1.0 / 4503599627370496.0));
    let dblMax = 1.7976931348623157e308;
    let fma64Max: F64x2 = simdFma(splat(dblMax), splat(2.0), splat(0.0 - dblMax));
    let fma64x4Max: F64x4 = simdFma(splat(dblMax), splat(2.0), splat(0.0 - dblMax));
    let dblMinSub = 5.0e-324;
    let dblMaxSub = 2.225073858507201e-308;
    let posInf = 1.0 / 0.0;
    let negInf = -1.0 / 0.0;
    let fma64Sub: F64x2 = simdFma(splat(dblMinSub), splat(0.5), splat(dblMinSub));
    let fma64x4Sub: F64x4 = simdFma(splat(dblMinSub), splat(0.5), splat(dblMinSub));
    let fma64SubSq: F64x2 = simdFma(splat(dblMinSub), splat(dblMinSub), splat(dblMaxSub));
    let fma64x4SubSq: F64x4 = simdFma(splat(dblMinSub), splat(dblMinSub), splat(dblMaxSub));
    let fma64NegSubSq: F64x2 = simdFma(splat(0.0 - dblMinSub), splat(dblMinSub), splat(0.0 - dblMaxSub));
    let fma64x4NegSubSq: F64x4 = simdFma(splat(0.0 - dblMinSub), splat(dblMinSub), splat(0.0 - dblMaxSub));
    let fma64InfNeg: F64x2 = simdFma(splat(dblMax), splat(2.0), splat(negInf));
    let fma64x4InfNeg: F64x4 = simdFma(splat(dblMax), splat(2.0), splat(negInf));
    let fma64InfPos: F64x2 = simdFma(splat(0.0 - dblMax), splat(2.0), splat(posInf));
    let fma64x4InfPos: F64x4 = simdFma(splat(0.0 - dblMax), splat(2.0), splat(posInf));
    let nan64 = 0.0 / 0.0;
    let vNum64: F64x2 = splat(3.5);
    let minNan64 = simdMin(replace(vNum64, 0, nan64), vNum64);
    let maxNan64 = simdMax(replace(vNum64, 0, nan64), vNum64);
    let nan32 = floatToF32(0.0 / 0.0);
    let vNum32: F32x4 = splat(floatToF32(3.5));
    let minNan32 = simdMin(replace(vNum32, 0, nan32), vNum32);
    let rAddVec: F32x4 = replace(replace(replace(replace(zero(), 0, floatToF32(33554432.0)), 1, floatToF32(1.0)), 2, floatToF32(-33554432.0)), 3, floatToF32(1.0));

    printLn(
        intToStr(countTrue(m1)) + "|" +
        intToStr(firstTrue(m1)) + "|" +
        intToStr(lastTrue(m1)) + "|" +
        intToStr(sumWide) + "|" +
        intToStr(rw16) + "|" +
        floatToStr(f32ToFloat(dot8)) + "|" +
        floatToStr(dSum) + "|" +
        intToStr(extract(back4, 0)) + "|" +
        intToStr(extract(hi16, 5)) + "|" +
        intToStr(extract(satNarrow, 0) + extract(satNarrow, 15) + extract(uSatNarrow, 15)) + "|" +
        intToStr(extract(rotTest, 2)) + "|" +
        intToStr(lutMismatch) + "|" +
        intToStr(p1) + "," + intToStr(p2) + "," + intToStr(p3) + "|" +
        intToStr(heapCheck) + "|" +
        intToStr(extract(pv7, 0) + pi7) + "|" +
        intToStr(px) + "|" +
        i64ToStr(px64 >> 39) + "|" +
        intToStr(bz) + "|" +
        intToStr(extract(sat64, 0)) + "," + intToStr(extract(sat64, 1)) + "," + intToStr(extract(sat64, 2)) + "," + intToStr(extract(sat64, 3)) + "|" +
        intToStr(extract(uSat64, 0)) + "," + intToStr(extract(uSat64, 1)) + "," + intToStr(extract(uSat64, 2)) + "," + intToStr(extract(uSat64, 3)) + "|" +
        intToStr(extract(sat64x8, 0)) + "," + intToStr(extract(sat64x8, 7)) + "|" +
        intToStr(extract(sat32Add, 0)) + "," + intToStr(extract(sat32Max, 0)) + "," + intToStr(extract(usat32Add, 0)) + "|" +
        i64ToStr(extract(sat64Sub, 0)) + "," + i64ToStr(extract(usat64Sub, 0)) + "|" +
        floatToStr(f32ToFloat(extract(fma32, 0))) + "," +
        floatToStr(f32ToFloat(extract(fma32Odd, 0))) + "," +
        floatToStr(f32ToFloat(extract(fma32x8Odd, 7))) + "," +
        floatToStr(f32ToFloat(extract(fma32Sub, 0))) + "," +
        floatToStr(f32ToFloat(extract(fma32x8Sub, 7))) + "," +
        floatToStr(extract(fma64, 0)) + "," +
        floatToStr(extract(fma64x4, 3)) + "," +
        floatToStr(extract(fma64Tie, 0)) + "," +
        floatToStr(extract(fma64x4Tie, 3)) + "," +
        (if (extract(fma64Max, 0) == dblMax && extract(fma64x4Max, 3) == dblMax) "1" else "0") + "," +
        (if (extract(fma64Sub, 0) == 2.0 * dblMinSub && extract(fma64x4Sub, 3) == 2.0 * dblMinSub) "1" else "0") + "," +
        (if (extract(fma64SubSq, 0) == dblMaxSub && extract(fma64x4SubSq, 3) == dblMaxSub &&
             extract(fma64NegSubSq, 0) == 0.0 - dblMaxSub && extract(fma64x4NegSubSq, 3) == 0.0 - dblMaxSub &&
             extract(fma64InfNeg, 0) == negInf && extract(fma64x4InfNeg, 3) == negInf &&
             extract(fma64InfPos, 0) == posInf && extract(fma64x4InfPos, 3) == posInf) "1" else "0") + "|" +
        floatToStr(extract(minNan64, 0)) + "," + floatToStr(extract(maxNan64, 0)) + "," + floatToStr(f32ToFloat(extract(minNan32, 0))) + "|" +
        floatToStr(f32ToFloat(reduceAdd(rAddVec)))
    )
}
EOF

EXPECTED_SIMD="5|5|9|1399|120|36.0|21.0|8|105|254|305419896|0|29,5,17|33|21|28|1|88|2147483647,-2147483648,42,-42|4294967295,123,4294967295,0|2147483647,-2147483648|65536,2147483647,4294967295|65535,0|1.0,16785410.0,16785410.0,16785408.0,16785408.0,1.0,1.0,18014398777917444.0,18014398777917444.0,1,1,1|3.5,3.5,3.5|0.0"

"$SIDRA_BIN" -e -o "$TMP_DIR/t48_std_simd.ll" "$TMP_DIR/t48_std_simd.sdr"
T48_SCAN_FN="$(sed -n '/^define .*@scanQuoteOrSlash16(/,/^}/p' "$TMP_DIR/t48_std_simd.ll")"
if [ -z "$T48_SCAN_FN" ] || printf "%s\n" "$T48_SCAN_FN" | grep -q '@std\.simd\.any'; then
    echo "FAIL [simd_inline_scan_fn]: expected std.simd.any/firstTrue/==~ to inline in scanQuoteOrSlash16" >&2
    exit 1
fi

"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t48_std_simd$EXE_EXT" "$TMP_DIR/t48_std_simd.sdr"
assert_eq "std_simd_native" "$EXPECTED_SIMD" "$("$TMP_DIR/t48_std_simd$EXE_EXT")"

"$SIDRA_BIN" -g --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t48_std_simd_dbg$EXE_EXT" "$TMP_DIR/t48_std_simd.sdr"
assert_eq "std_simd_debug" "$EXPECTED_SIMD" "$("$TMP_DIR/t48_std_simd_dbg$EXE_EXT")"

if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t48_std_simd.mjs" "$TMP_DIR/t48_std_simd.sdr"
    assert_eq "std_simd_js" "$EXPECTED_SIMD" "$(node "$TMP_DIR/t48_std_simd.mjs")"

    cat > "$TMP_DIR/t48_js_simd_isolation.sdr" << 'EOF'
use std.simd.{U8x16, U8x32, splat, splitHalves, concatHalves, extract}

extern "js:globalThis.__sdr_test_withPart" def jsWithPart(f: () -> U8x16): Void
extern "js:globalThis.__sdr_test_mutCb" def jsMutCb(f: (Cell Int, MutArray Int) -> Void): Void
extern "js:globalThis.__sdr_test_reg" def jsReg(f: Int -> Int): Void
extern "js:globalThis.__sdr_test_unreg" def jsUnreg(f: Int -> Int): Int

def privVec: Cell U8x32 = cellNew(splat(42))
def savedHandler: Cell (Int -> Int) = cellNew((x) -> x + 1)

pub def savedHi(): U8x16 = {
    let (_, hi) = splitHalves(cellGet(privVec));
    hi
}

pub def savedTuple(): (Int, () -> U8x16) = (1, () -> savedHi())

pub def callExternCb(): Void = jsWithPart(() -> savedHi())

pub def callMutCb(): Void = jsMutCb((c, a) -> {
    cellSet(c, 42);
    arraySet(a, 0, 73)
})

pub def testHandlerIdentity(): Int = {
    let h = cellGet(savedHandler);
    jsReg(h);
    jsUnreg(h)
}

pub def storeVec(v: U8x32): Void = cellSet(privVec, v)

pub def splitOversizedHi(v: U8x32): U8x16 = {
    let (_, hi) = splitHalves(v);
    hi
}

pub def concatOversized(a: U8x16, b: U8x16): Int = extract(concatHalves(a, b), 16)

pub def readLane16(): Int = extract(cellGet(privVec), 16)
EOF
    "$SIDRA_BIN" --target js --no-main --export savedHi --export savedTuple --export callExternCb --export callMutCb --export testHandlerIdentity --export storeVec --export splitOversizedHi --export concatOversized --export readLane16 -o "$TMP_DIR/t48_js_simd_isolation.mjs" "$TMP_DIR/t48_js_simd_isolation.sdr"
    cat > "$TMP_DIR/t48_js_simd_isolation_driver.mjs" << 'EOF'
const hs = new Set();
let mutRes = "";
globalThis.__sdr_test_withPart = (f) => { f().setUint8(0, 77); };
globalThis.__sdr_test_mutCb = (f) => { const c = { v: 1 }; const a = [2]; f(c, a); mutRes = c.v + "," + a[0]; };
globalThis.__sdr_test_reg = (f) => { hs.add(f); };
globalThis.__sdr_test_unreg = (f) => { hs.delete(f); return hs.size; };
import { savedHi, savedTuple, callExternCb, callMutCb, testHandlerIdentity, storeVec, splitOversizedHi, concatOversized, readLane16 } from './t48_js_simd_isolation.mjs';
const hi = savedHi();
hi.setUint8(0, 77);
const a = readLane16();
callExternCb();
const c = readLane16();
const [, cb] = savedTuple();
cb().setUint8(0, 79);
const d = readLane16();
const buf = new Uint8Array(32).fill(99);
const dv = new DataView(buf.buffer);
storeVec(dv);
dv.setUint8(16, 11);
const b = readLane16();
callMutCb();
const rem = testHandlerIdentity();
const big = new Uint8Array(64);
for (let i = 0; i < 64; i++) big[i] = i;
const hiOver = splitOversizedHi(new DataView(big.buffer, 8, 40));
const catOver = concatOversized(new DataView(big.buffer, 0, 20), new DataView(big.buffer, 32, 20));
let shortSplitErr = 0, shortCatErr = 0;
try { splitOversizedHi(new DataView(new ArrayBuffer(31))); } catch (e) { if (e instanceof RangeError) shortSplitErr = 1; }
try { concatOversized(new DataView(new ArrayBuffer(15)), new DataView(new ArrayBuffer(16))); } catch (e) { if (e instanceof RangeError) shortCatErr = 1; }
console.log(a + '|' + c + '|' + d + '|' + b + '|' + mutRes + '|' + rem + '|' + hiOver.getUint8(0) + ',' + hiOver.byteLength + '|' + catOver + '|' + shortSplitErr + ',' + shortCatErr);
EOF
    JS_ISO_OUT="$(node "$TMP_DIR/t48_js_simd_isolation_driver.mjs")"
    assert_eq "std_simd_js_boundary_isolation" "42|42|42|99|42,73|0|24,16|32|1,1" "$JS_ISO_OUT"

    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t48_std_simd_wgc.wasm" "$TMP_DIR/t48_std_simd.sdr"
    assert_eq "std_simd_wasmgc" "$EXPECTED_SIMD" "$(node "$TMP_DIR/t48_std_simd_wgc.mjs")"

    cat > "$TMP_DIR/t48_wgc_simd_str_contracts.sdr" << 'EOF'
use std.simd.{U8x16, I32x4, iota, extract, reduceAdd, simdLoadScoped}
use std.bits.{trailingZeros64, leadingZeros, leadingZeros64}
use std.str.intToStr

def simdCheckedSum(v: I32x4): Int
    requires extract(v, 0) >= 0
    ensures r -> r >= 0
= {
    assert(extract(v, 3) >= 0);
    reduceAdd(v)
}

def main(): Void = {
    let s = "0123456789ABCDEF";
    let v: U8x16 = std.simd.simdLoadStr(s, 0);
    let sumBytes = reduceAdd(v);
    let iv: I32x4 = iota();
    let cs = simdCheckedSum(iv);
    let bz = trailingZeros64(intToI64(1) << 42) + leadingZeros(1 << 20) + leadingZeros64(intToI64(1) << 60);
    printLn(intToStr(sumBytes) + "|" + intToStr(cs) + "|" + intToStr(bz))
}
EOF
    "$SIDRA_BIN" --contracts=check --target wasm-gc -o "$TMP_DIR/t48_wgc_simd_str_contracts.wasm" "$TMP_DIR/t48_wgc_simd_str_contracts.sdr"
    assert_eq "std_simd_with_str_ptr_contracts_wasmgc" "162|6|88" "$(node "$TMP_DIR/t48_wgc_simd_str_contracts.mjs")"

    cat > "$TMP_DIR/t48_wgc_unsupported.sdr" << 'EOF'
use std.task.sleepMs
def main(): Void = sleepMs(1)
EOF
    WGC_UNSUP_ERR="$("$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t48_wgc_unsupported.wasm" "$TMP_DIR/t48_wgc_unsupported.sdr" 2>&1 || true)"
    if "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t48_wgc_unsupported.wasm" "$TMP_DIR/t48_wgc_unsupported.sdr" >/dev/null 2>&1; then
        echo "FAIL [wasmgc_unsupported_intrinsic]: expected __concSleepMs to fail codegen on wasm-gc" >&2
        exit 1
    fi
    if ! printf "%s\n" "$WGC_UNSUP_ERR" | grep -q "does not support builtin/intrinsic '__concSleepMs'"; then
        echo "FAIL [wasmgc_unsupported_intrinsic_msg]: unexpected error: $WGC_UNSUP_ERR" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
fi

# 49. Transparent Value-Type Unboxing for `Option a` & Small Non-Recursive Sum Types (`Result`, `Either`, SIMD, GC, Concurrency)
cat > "$TMP_DIR/t49_unboxed_option_result.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.simd.{U8x16, splat, extract}
use std.str.intToStr

data Span2 {
    MkSpan2 { start: Int, end: Int },
}

pub def makeOptSpan(ok: Bool, s: Int, e: Int): Option Span2 =
    if (ok) Some(MkSpan2 { start: s, end: e }) else None

pub def makeResIntStr(ok: Bool, n: Int, msg: String): Result Int String =
    if (ok) Ok(n) else Err(msg)

def classifyPtrOpt(opt: Option Ptr): Int = match opt {
    None -> 0,
    Some(_) -> 2,
}

def classifyNestedOpt(opt: Option (Option Int)): Int = match opt {
    None -> 0,
    Some(None) -> 1,
    Some(Some(x)) -> 100 + x,
}

def main(): Void = {
    // 1. Null-niche Option Ptr & nested-None soundness (`Some(None) != None`)
    let p0 = classifyPtrOpt(None);
    let p1 = classifyPtrOpt(Some(ptrAllocBytes(8)));
    let n0 = classifyNestedOpt(None);
    let n1 = classifyNestedOpt(Some(None));
    let n2 = classifyNestedOpt(Some(Some(7)));

    // 2. Unboxed Option U8x16 & Option Span2
    let ov: Option U8x16 = Some(splat(13));
    let ovVal = match ov {
        Some(v) -> extract(v, 15),
        None -> -1,
    };
    let os = match makeOptSpan(true, 10, 42) {
        Some(MkSpan2 { start, end }) -> end - start,
        None -> -1,
    };

    // 3. Generational GC survival across Cell / MutArray of unboxed Option String & Result Int String
    let arr: MutArray (Option String) = arrayNew(64, None);
    let k = cellNew(0);
    while (cellGet(k) < 64) {
        let idx = cellGet(k);
        if ((idx & 1) == 0) {
            arraySet(arr, idx, Some("item-" + intToStr(idx)))
        } else ();
        cellSet(k, idx + 1)
    };
    let resCell: Cell (Result Int String) = cellNew(Ok(123456789));
    gcTrim();
    cellSet(resCell, makeResIntStr(false, 0, "err-" + intToStr(99)));
    gcTrim();
    let arrCheck = match (arrayGet(arr, 12), arrayGet(arr, 13)) {
        (Some(s12), None) -> s12,
        _ -> "bad",
    };
    let resCheck = match cellGet(resCell) {
        Ok(n) -> "ok:" + intToStr(n),
        Err(e) -> e,
    };

    // 4. Multicore parTabulate returning unboxed Result Int Span2
    let parRes: ImmArray (Result Int Span2) = parTabulate(16, (idx) ->
        if ((idx & 1) == 0) Ok(idx * 3)
        else Err(MkSpan2 { start: idx, end: idx + 10 })
    );
    let parSum = cellNew(0);
    let m = cellNew(0);
    while (cellGet(m) < 16) {
        let j = cellGet(m);
        let v = match immArrayGet(parRes, j) {
            Ok(x) -> x,
            Err(MkSpan2 { start, end }) -> start + end,
        };
        cellSet(parSum, cellGet(parSum) + v);
        cellSet(m, j + 1)
    };

    printLn(
        intToStr(p0) + "," + intToStr(p1) + "|" +
        intToStr(n0) + "," + intToStr(n1) + "," + intToStr(n2) + "|" +
        intToStr(ovVal) + "|" +
        intToStr(os) + "|" +
        arrCheck + "|" +
        resCheck + "|" +
        intToStr(cellGet(parSum))
    )
}
EOF

EXPECTED_UNBOX49="0,2|0,1,107|13|32|item-12|err-99|376"

"$SIDRA_BIN" -e -o "$TMP_DIR/t49_unbox.ll" "$TMP_DIR/t49_unboxed_option_result.sdr"
if awk '/^define .*@makeOptSpan\(/,/^}/' "$TMP_DIR/t49_unbox.ll" | grep -q "gc_alloc\|__sdr_tlab_alloc"; then
    echo "FAIL [unbox_option_ir]: makeOptSpan should not heap-allocate Option Span2" >&2
    exit 1
fi
if awk '/^define .*@makeResIntStr\(/,/^}/' "$TMP_DIR/t49_unbox.ll" | grep -q "gc_alloc\|__sdr_tlab_alloc"; then
    echo "FAIL [unbox_result_ir]: makeResIntStr should not heap-allocate Result Int String" >&2
    exit 1
fi
echo "PASS [unbox_option_result_ir]: Option Span2 and Result Int String compiled to zero-alloc register values"
PASS=$((PASS + 1))

"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t49_unbox$EXE_EXT" "$TMP_DIR/t49_unboxed_option_result.sdr"
assert_eq "unbox_option_result_native" "$EXPECTED_UNBOX49" "$("$TMP_DIR/t49_unbox$EXE_EXT")"

"$SIDRA_BIN" -g --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t49_unbox_dbg$EXE_EXT" "$TMP_DIR/t49_unboxed_option_result.sdr"
assert_eq "unbox_option_result_debug" "$EXPECTED_UNBOX49" "$("$TMP_DIR/t49_unbox_dbg$EXE_EXT")"

if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t49_unbox.mjs" "$TMP_DIR/t49_unboxed_option_result.sdr"
    assert_eq "unbox_option_result_js" "$EXPECTED_UNBOX49" "$(node "$TMP_DIR/t49_unbox.mjs")"
fi

# 50. General Higher-Order Combinator Simplification, Case-of-Known-Ctor, Devirt & Loop Specialization
cat > "$TMP_DIR/t50_general_hof_combinator_opt.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.list.listFold
use std.str.intToStr

data Step s a {
    MkStep(s -> Option (a, s)),
}

def runStep(p: Step s a, st: s): Option (a, s) = match p {
    MkStep(f) -> f(st),
}

def stepPure(v: a): Step s a = MkStep((st) -> Some((v, st)))

def stepMap(f: a -> b, p: Step s a): Step s b = match p {
    MkStep(fp) -> MkStep((st) -> match fp(st) {
        Some((v, st1)) -> Some((f(v), st1)),
        None -> None,
    }),
}

def stepSeqRight(p: Step s a, q: Step s b): Step s b = match (p, q) {
    (MkStep(fp), MkStep(fq)) -> MkStep((st) -> match fp(st) {
        Some((_, st1)) -> fq(st1),
        None -> None,
    }),
}

def stepSeqLeft(p: Step s a, q: Step s b): Step s a = match (p, q) {
    (MkStep(fp), MkStep(fq)) -> MkStep((st) -> match fp(st) {
        Some((v, st1)) -> match fq(st1) {
            Some((_, st2)) -> Some((v, st2)),
            None -> None,
        },
        None -> None,
    }),
}

def stepBetween(openP: Step s o, closeP: Step s c, body: Step s a): Step s a =
    stepSeqRight(openP, stepSeqLeft(body, closeP))

def expectByte(src: String, want: Int): Step Int Int =
    MkStep((pos) ->
        if (pos < strLen(src) && strByteAt(src, pos) == want) Some((want, pos + 1))
        else None
    )

def parseDigitVal(src: String, scale: Int, bias: Int): Step Int Int =
    MkStep((pos) ->
        if (pos < strLen(src)) {
            let b = strByteAt(src, pos);
            if (b >= 48 && b <= 57) Some(((b - 48) * scale + bias, pos + 1))
            else None
        } else None
    )

def foldSepLoop(
    pos: Int,
    itemFn: Int -> Option (Int, Int),
    sepFn: Int -> Option (Int, Int),
    acc: Int
): Option (Int, Int) = match sepFn(pos) {
    None -> Some((acc, pos)),
    Some((_, pos1)) -> match itemFn(pos1) {
        Some((v, pos2)) -> foldSepLoop(pos2, itemFn, sepFn, acc + v),
        None -> None,
    },
}

def foldSep1(item: Step Int Int, sep: Step Int Int): Step Int Int = match (item, sep) {
    (MkStep(fi), MkStep(fs)) -> MkStep((pos) -> match fi(pos) {
        None -> None,
        Some((first, pos1)) -> foldSepLoop(pos1, fi, fs, first),
    }),
}

pub def runCombinedPipeline(src: String, scale: Int, bias: Int): Int = {
    let openP = expectByte(src, 91);
    let closeP = expectByte(src, 93);
    let comma = expectByte(src, 44);
    let item = stepMap((x) -> x + 1, parseDigitVal(src, scale, bias));
    let full = stepBetween(openP, closeP, foldSep1(item, comma));
    match runStep(full, 0) {
        Some((sum, endPos)) -> sum * 100 + endPos,
        None -> -1,
    }
}

// Shadowing + recursive local closure inside cloned higher-order helper
def applyDynamic(dynFn: Int -> Int, v: Int): Int = {
    let sh = 10;
    let shInner = {
        let sh = 20;
        sh + 4
    };
    dynFn(v) + sh - shInner + 14
}

def withTryLoopWrapper(f: Int -> Int, xs: List Int): Result Int String = {
    let runOne = (limit: Int) -> {
        let acc = cellNew(0);
        let cur = cellNew(xs);
        while (match cellGet(cur) { Nil -> false, _ -> true }) {
            match cellGet(cur) {
                Cons(h, t) -> {
                    if (h < 0) {
                        let _ = Err("neg")?;
                        ()
                    } else ();
                    let mapped = f(h);
                    let mapped = if (mapped > limit) limit else mapped;
                    cellSet(acc, cellGet(acc) + mapped);
                    cellSet(cur, t)
                },
                Nil -> (),
            }
        };
        Ok(cellGet(acc))
    };
    runOne(1000)
}

def main(): Void = {
    let r1 = runCombinedPipeline("[3,5,7]", 10, 2);
    let r2 = runCombinedPipeline("[3,5,x]", 10, 2);
    let factor = 3;
    let folded = listFold([1, 2, 3, 4], 0, (acc, x) -> acc * factor + x);
    let dynVal = applyDynamic((z) -> z * 4, 6);
    let tryRes = match withTryLoopWrapper((n) -> n * 2 + 1, [2, 4, 6]) {
        Ok(v) -> v,
        Err(_) -> -1,
    };
    let tryErr = match withTryLoopWrapper((n) -> n * 2 + 1, [2, -1, 6]) {
        Ok(v) -> v,
        Err(msg) -> if (msg == "neg") 77 else -2,
    };
    printLn(
        intToStr(r1) + "|" +
        intToStr(r2) + "|" +
        intToStr(folded) + "|" +
        intToStr(dynVal) + "|" +
        intToStr(tryRes) + "|" +
        intToStr(tryErr)
    )
}
EOF

"$SIDRA_BIN" -e -o "$TMP_DIR/t50_hof.ll" "$TMP_DIR/t50_general_hof_combinator_opt.sdr"
T50_PIPE_IR="$(awk '/^define .*@runCombinedPipeline\(/,/^}/' "$TMP_DIR/t50_hof.ll")"
if [ -z "$T50_PIPE_IR" ] || printf "%s\n" "$T50_PIPE_IR" | grep -q "gc_alloc\|__sdr_tlab_alloc"; then
    echo "FAIL [hof_combinator_zero_alloc_ir]: runCombinedPipeline should eliminate all MkStep and closure heap allocations" >&2
    exit 1
fi
if ! grep -qE '^define .*@"?foldSepLoop\$spec\$' "$TMP_DIR/t50_hof.ll"; then
    echo "FAIL [hof_loop_spec_ir]: expected specialized foldSepLoop\$spec\$ function in LLVM IR" >&2
    exit 1
fi
T50_SPEC_IR="$(awk '/^define .*@"?foldSepLoop\$spec\$/,/^}/' "$TMP_DIR/t50_hof.ll")"
if printf "%s\n" "$T50_SPEC_IR" | grep -q "gc_alloc\|__sdr_tlab_alloc" || ! printf "%s\n" "$T50_SPEC_IR" | grep -qE 'tail call .*@"?foldSepLoop\$spec\$'; then
    echo "FAIL [hof_loop_spec_tco_ir]: foldSepLoop\$spec\$ should be zero-alloc and self-tail-recursive" >&2
    exit 1
fi
if ! grep -qE '^define .*@"?std\.list\.listFold_Int_Int\$spec\$' "$TMP_DIR/t50_hof.ll"; then
    echo "FAIL [std_list_fold_spec_ir]: expected specialized std.list.listFold_Int_Int\$spec\$ in LLVM IR" >&2
    exit 1
fi
echo "PASS [hof_combinator_and_loop_spec_ir]: zero-alloc combinator fusion & tail-recursive HOF specialization verified"
PASS=$((PASS + 1))

EXPECTED_HOF50="15907|-1|58|24|27|77"

"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t50_hof$EXE_EXT" "$TMP_DIR/t50_general_hof_combinator_opt.sdr"
assert_eq "hof_combinator_opt_native" "$EXPECTED_HOF50" "$("$TMP_DIR/t50_hof$EXE_EXT")"

"$SIDRA_BIN" -g --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t50_hof_dbg$EXE_EXT" "$TMP_DIR/t50_general_hof_combinator_opt.sdr"
assert_eq "hof_combinator_opt_debug" "$EXPECTED_HOF50" "$("$TMP_DIR/t50_hof_dbg$EXE_EXT")"

if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t50_hof.mjs" "$TMP_DIR/t50_general_hof_combinator_opt.sdr"
    assert_eq "hof_combinator_opt_js" "$EXPECTED_HOF50" "$(node "$TMP_DIR/t50_hof.mjs")"
fi

# 50b. Cross-package combinator inlining + HOF specialization in --release vs cgu_miss=1 isolation in --dev
T50_PKG_DIR="$TMP_DIR/t50_cross_pkg"
mkdir -p "$T50_PKG_DIR/comb_lib/src" "$T50_PKG_DIR/comb_app/src"
cat > "$T50_PKG_DIR/comb_lib/sidra.toml" << 'EOF'
name = "comb_lib"
version = "0.1.0"
EOF
cat > "$T50_PKG_DIR/comb_lib/src/comb_lib.sdr" << 'EOF'
use std.option.{Option, Some, None}

pub data Gen a {
    MkGen(Int -> Option (a, Int)),
}

pub def runGen(g: Gen a, seed: Int): Option (a, Int) = match g {
    MkGen(f) -> f(seed),
}

pub def mapGen(f: a -> b, g: Gen a): Gen b = match g {
    MkGen(fg) -> MkGen((s) -> match fg(s) {
        Some((v, s1)) -> Some((f(v), s1)),
        None -> None,
    }),
}

def sumNLoop(rem: Int, s: Int, step: Int -> Option (Int, Int), acc: Int): Option (Int, Int) =
    if (rem <= 0) Some((acc, s))
    else match step(s) {
        Some((v, s1)) -> sumNLoop(rem - 1, s1, step, acc + v),
        None -> None,
    }

pub def sumNGen(n: Int, g: Gen Int): Gen Int = match g {
    MkGen(fg) -> MkGen((s) -> sumNLoop(n, s, fg, 0)),
}
EOF
git -C "$T50_PKG_DIR/comb_lib" init -q
git -C "$T50_PKG_DIR/comb_lib" config user.email "ci@sidra.test"
git -C "$T50_PKG_DIR/comb_lib" config user.name "Sidra CI"
git -C "$T50_PKG_DIR/comb_lib" add .
git -C "$T50_PKG_DIR/comb_lib" commit -q -m "init comb_lib"
git -C "$T50_PKG_DIR/comb_lib" tag v0.1.0

cat > "$T50_PKG_DIR/comb_app/sidra.toml" << EOF
name = "comb_app"
version = "0.1.0"

[deps]
comb_lib = { git = "${FILE_URL_PREFIX}$T50_PKG_DIR/comb_lib", version = "0.1.0" }
EOF
cat > "$T50_PKG_DIR/comb_app/src/helper.sdr" << 'EOF'
use std.option.Some
use comb_lib.{Gen, MkGen, mapGen}

pub def linearGen(mul: Int, add: Int): Gen Int =
    mapGen((x) -> x + add, MkGen((s) -> Some((s * mul, s + 1))))
EOF
cat > "$T50_PKG_DIR/comb_app/src/main.sdr" << 'EOF'
use std.option.{Some, None}
use std.str.intToStr
use comb_lib.{runGen, sumNGen}
use helper.linearGen

def main(): Void = {
    let g = sumNGen(4, linearGen(3, 2));
    let out = match runGen(g, 1) {
        Some((tot, nextSeed)) -> tot * 10 + nextSeed,
        None -> -1,
    };
    printLn(intToStr(out))
}
EOF

ABS_SIDRA_50="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT_50="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
(cd "$T50_PKG_DIR/comb_app" && SIDRA_HOME="$T50_PKG_DIR/ghome" "$ABS_SIDRA_50" fetch >/dev/null)
(cd "$T50_PKG_DIR/comb_app" && SIDRA_HOME="$T50_PKG_DIR/ghome" "$ABS_SIDRA_50" build --release --runtime "$ABS_RT_50" >/dev/null)
assert_eq "cross_pkg_combinator_release" "385" "$("$T50_PKG_DIR/comb_app/build/comb_app$EXE_EXT")"

(cd "$T50_PKG_DIR/comb_app" && SIDRA_HOME="$T50_PKG_DIR/ghome" "$ABS_SIDRA_50" build --dev --runtime "$ABS_RT_50" >/dev/null)
assert_eq "cross_pkg_combinator_dev_cold" "385" "$("$T50_PKG_DIR/comb_app/build/comb_app$EXE_EXT")"
cat > "$T50_PKG_DIR/comb_app/src/main.sdr" << 'EOF'
use std.option.{Some, None}
use std.str.intToStr
use comb_lib.{runGen, sumNGen}
use helper.linearGen

def main(): Void = {
    let g = sumNGen(5, linearGen(3, 2));
    let out = match runGen(g, 1) {
        Some((tot, nextSeed)) -> tot * 10 + nextSeed,
        None -> -1,
    };
    printLn(intToStr(out))
}
EOF
T50_DEV_EDIT_LOG="$(cd "$T50_PKG_DIR/comb_app" && SIDRA_HOME="$T50_PKG_DIR/ghome" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_50" build --dev --runtime "$ABS_RT_50" 2>&1)"
assert_eq "cross_pkg_combinator_dev_edit_output" "556" "$("$T50_PKG_DIR/comb_app/build/comb_app$EXE_EXT")"
if ! echo "$T50_DEV_EDIT_LOG" | grep -q "cgu_miss=1 "; then
    echo "FAIL [cross_pkg_combinator_dev_cgu_miss]: expected cgu_miss=1 on single-module --dev edit, got: $T50_DEV_EDIT_LOG" >&2
    exit 1
fi
PASS=$((PASS + 1))

# 50c. Adversarial HOF soundness: evaluation order, Float literal match, same-name shadowing,
#      binder collision immunity ($spec$/$flat$/$cprop$), extern alias uniformity, & WasmGC/JS/--dev parity
cat > "$TMP_DIR/t50_hof_adversarial.sdr" << 'EOF'
use std.str.intToStr

data Chain {
    End,
    Next(Chain),
}

data Box {
    MkBox(Int),
}

def pairAdd(a: Int, b: Int): Int = a + b

def pickFn(c: Cell Int): Int -> Int =
    if (cellGet(c) == 10) (x) -> 10 + x
    else (x) -> 20 + x

def specLoopColl(n: Int, f: Int -> Int, fv0_0_q: Int): Int =
    if (n <= 0) fv0_0_q
    else specLoopColl(n - 1, f, fv0_0_q + f(2))

def makeLargeFlatRes(q: Int): Int = {
    let bigCls = (u: Int) -> {
        let fv_q = 5;
        let a1 = u + 1;
        let a2 = a1 + 2;
        let a3 = a2 + 3;
        let a4 = a3 + 4;
        let a5 = a4 + 5;
        let a6 = a5 + 6;
        let a7 = a6 + 7;
        let a8 = a7 + 8;
        let a9 = a8 + 9;
        let a10 = a9 + 10;
        let a11 = a10 + 11;
        let a12 = a11 + 12;
        if (a12 > 0) q * fv_q else 0
    };
    bigCls(1)
}

def makeCpropRes(raw: Int): Int = {
    let q = MkBox(raw);
    let run = (z: Int) -> {
        let kdat_q = 12 + z;
        match q {
            MkBox(v) -> v + kdat_q,
        }
    };
    run(0)
}

def main(): Void = {
    // 1. Strict left-to-right arg & callee evaluation order
    let c1 = cellNew(10);
    let ordDir = pairAdd(cellGet(c1), {
        let v = cellGet(c1);
        cellSet(c1, 20);
        let packed = (v, 1);
        match packed { (_, d) -> d }
    });
    let c2 = cellNew(10);
    let ordCls = (pickFn(c2))({
        let prev = cellGet(c2);
        cellSet(c2, 20);
        let tup = (prev - 9, 0);
        match tup { (d, _) -> d }
    });

    // 2. Float literal match: exact match, -0.0 == 0.0, NaN != 0.0
    let f1 = match 1.25 { 1.25 -> "equal", _ -> "different" };
    let negZ = -0.0;
    let f2 = match negZ { 0.0 -> "zero", _ -> "other" };
    let zCell = cellNew(0.0);
    let nanV = 0.0 / cellGet(zCell);
    let f3 = match nanV { 0.0 -> "zero", _ -> "other" };

    // 3. Same-name let shadowing on ADT & Tuple known values
    let x = End;
    let x = Next(x);
    let shAdt = match x {
        Next(End) -> "one",
        _ -> "other",
    };
    let t = 7;
    let t = (t, 8);
    let shTup = match t { (a, b) -> a * 10 + b };

    // 4. Binder collision immunity across $spec$, $flat$, $cprop$
    let q = 3;
    let sColl = specLoopColl(2, (z) -> z * q, 9);
    let flColl = makeLargeFlatRes(3);
    let cpColl = makeCpropRes(3);

    printLn(
        intToStr(ordDir) + "|" +
        intToStr(ordCls) + "|" +
        f1 + "," + f2 + "," + f3 + "|" +
        shAdt + "|" +
        intToStr(shTup) + "|" +
        intToStr(sColl) + "|" +
        intToStr(flColl) + "|" +
        intToStr(cpColl)
    )
}
EOF

EXPECTED_ADV50="11|11|equal,zero,other|one|78|21|15|15"

"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t50_adv_rel$EXE_EXT" "$TMP_DIR/t50_hof_adversarial.sdr"
assert_eq "hof_adversarial_release" "$EXPECTED_ADV50" "$("$TMP_DIR/t50_adv_rel$EXE_EXT")"

"$SIDRA_BIN" --dev --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t50_adv_dev$EXE_EXT" "$TMP_DIR/t50_hof_adversarial.sdr"
assert_eq "hof_adversarial_dev" "$EXPECTED_ADV50" "$("$TMP_DIR/t50_adv_dev$EXE_EXT")"

if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t50_adv_rel.mjs" "$TMP_DIR/t50_hof_adversarial.sdr"
    assert_eq "hof_adversarial_js_rel" "$EXPECTED_ADV50" "$(node "$TMP_DIR/t50_adv_rel.mjs")"
    "$SIDRA_BIN" --dev --target js -o "$TMP_DIR/t50_adv_dev.mjs" "$TMP_DIR/t50_hof_adversarial.sdr"
    assert_eq "hof_adversarial_js_dev" "$EXPECTED_ADV50" "$(node "$TMP_DIR/t50_adv_dev.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t50_adv_wgc.wasm" "$TMP_DIR/t50_hof_adversarial.sdr"
    assert_eq "hof_adversarial_wasmgc" "$EXPECTED_ADV50" "$(node "$TMP_DIR/t50_adv_wgc.mjs")"
    "$SIDRA_BIN" --dev --target wasm-gc -o "$TMP_DIR/t50_adv_wgc_dev.wasm" "$TMP_DIR/t50_hof_adversarial.sdr"
    assert_eq "hof_adversarial_wasmgc_dev" "$EXPECTED_ADV50" "$(node "$TMP_DIR/t50_adv_wgc_dev.mjs")"
fi

# Trap order: non-inlined callee with side-effecting right arg must trap on left arg div-by-zero BEFORE right arg prints "B"
cat > "$TMP_DIR/t50_trap_order.sdr" << 'EOF'
use std.str.intToStr
def both(a: Int, b: Int): Int = { printLn("C"); a + b }
def main(): Void = {
    let z = cellNew(0);
    let n = both(10 / cellGet(z), { let tmp = cellGet(z); printLn("B"); tmp });
    printLn(intToStr(n))
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t50_trap_order$EXE_EXT" "$TMP_DIR/t50_trap_order.sdr"
if "$TMP_DIR/t50_trap_order$EXE_EXT" >"$TMP_DIR/t50_trap.out" 2>"$TMP_DIR/t50_trap.err"; then
    echo "FAIL [hof_trap_order]: expected non-zero exit on left-arg division by zero" >&2
    exit 1
fi
if grep -Eq "^(B|C)$" "$TMP_DIR/t50_trap.out"; then
    echo "FAIL [hof_trap_order_side_effect]: right arg or callee executed before left arg trap!" >&2
    exit 1
fi
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t50_trap_order.mjs" "$TMP_DIR/t50_trap_order.sdr"
    if node "$TMP_DIR/t50_trap_order.mjs" >"$TMP_DIR/t50_trap_js.out" 2>"$TMP_DIR/t50_trap_js.err"; then
        echo "FAIL [hof_trap_order_js]: expected non-zero exit on JS left-arg division by zero" >&2
        exit 1
    fi
    if grep -Eq "^(B|C)$" "$TMP_DIR/t50_trap_js.out"; then
        echo "FAIL [hof_trap_order_js_side_effect]: JS right arg executed before left arg trap!" >&2
        exit 1
    fi
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t50_trap_order_wgc.wasm" "$TMP_DIR/t50_trap_order.sdr"
    if node "$TMP_DIR/t50_trap_order_wgc.mjs" >"$TMP_DIR/t50_trap_wgc.out" 2>"$TMP_DIR/t50_trap_wgc.err"; then
        echo "FAIL [hof_trap_order_wgc]: expected non-zero exit on WasmGC left-arg division by zero" >&2
        exit 1
    fi
    if grep -Eq "^(B|C)$" "$TMP_DIR/t50_trap_wgc.out"; then
        echo "FAIL [hof_trap_order_wgc_side_effect]: WasmGC right arg executed before left arg trap!" >&2
        exit 1
    fi
fi
PASS=$((PASS + 1))

# Cross-pass binder allocator hygiene (two leaf-inline passes + HOF combinator pass) & mutual cycle + WasmGC contracts=check
cat > "$TMP_DIR/t50_leaf_two_pass.sdr" << 'EOF'
use std.str.intToStr
def identity(x: Int): Int = x
pub extern def late(x: Int, y: Int): Int = { let f = (v: Int) -> v * 10; f(x) + y }
def zlate(x: Int, y: Int): Int = {
    let unused = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19);
    let f = (v: Int) -> v * 10;
    f(x) + y
}
def ca(n: Int, f: Int -> Int): Int = if (n <= 0) f(0) else cb(n - 1, f)
def cb(n: Int, f: Int -> Int): Int = cc(n, f)
def cc(n: Int, f: Int -> Int): Int = cd(n, f)
def cd(n: Int, f: Int -> Int): Int = ce(n, f)
def ce(n: Int, f: Int -> Int): Int = ch(n, f)
def ch(n: Int, f: Int -> Int): Int = ci(n, f)
def ci(n: Int, f: Int -> Int): Int = cj(n, f)
def cj(n: Int, f: Int -> Int): Int = ca(n, f)
def main(): Void = {
    let c = cellNew(7);
    let saved = identity(cellGet(c));
    let r1 = late(2, saved);
    let saved2 = identity(cellGet(c));
    let r2 = zlate(2, saved2);
    let r3 = ca(10, (x) -> x + 4);
    printLn(intToStr(r1) + "|" + intToStr(r2) + "|" + intToStr(r3))
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t50_leaf2_rel$EXE_EXT" "$TMP_DIR/t50_leaf_two_pass.sdr"
assert_eq "hof_two_pass_leaf_hygiene_rel" "27|27|4" "$("$TMP_DIR/t50_leaf2_rel$EXE_EXT")"
"$SIDRA_BIN" --dev --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t50_leaf2_dev$EXE_EXT" "$TMP_DIR/t50_leaf_two_pass.sdr"
assert_eq "hof_two_pass_leaf_hygiene_dev" "27|27|4" "$("$TMP_DIR/t50_leaf2_dev$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t50_leaf2_rel.mjs" "$TMP_DIR/t50_leaf_two_pass.sdr"
    assert_eq "hof_two_pass_leaf_hygiene_js_rel" "27|27|4" "$(node "$TMP_DIR/t50_leaf2_rel.mjs")"
    "$SIDRA_BIN" --dev --target js -o "$TMP_DIR/t50_leaf2_dev.mjs" "$TMP_DIR/t50_leaf_two_pass.sdr"
    assert_eq "hof_two_pass_leaf_hygiene_js_dev" "27|27|4" "$(node "$TMP_DIR/t50_leaf2_dev.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t50_leaf2_wgc_rel.wasm" "$TMP_DIR/t50_leaf_two_pass.sdr"
    assert_eq "hof_two_pass_leaf_hygiene_wgc_rel" "27|27|4" "$(node "$TMP_DIR/t50_leaf2_wgc_rel.mjs")"
    "$SIDRA_BIN" --dev --target wasm-gc -o "$TMP_DIR/t50_leaf2_wgc_dev.wasm" "$TMP_DIR/t50_leaf_two_pass.sdr"
    assert_eq "hof_two_pass_leaf_hygiene_wgc_dev" "27|27|4" "$(node "$TMP_DIR/t50_leaf2_wgc_dev.mjs")"

    cat > "$TMP_DIR/t50_wgc_contract_bad.sdr" << 'EOF'
def checkIt(n: Int): Void = { assert(n > 0); printLn("ok") }
def main(): Void = checkIt(cellGet(cellNew(0)))
EOF
    cat > "$TMP_DIR/t50_wgc_contract_ok.sdr" << 'EOF'
def checkIt(n: Int): Void = { assert(n > 0); printLn("ok") }
def main(): Void = checkIt(cellGet(cellNew(1)))
EOF
    "$SIDRA_BIN" --contracts=check --target wasm-gc -o "$TMP_DIR/t50_wgc_cbad_rel.wasm" "$TMP_DIR/t50_wgc_contract_bad.sdr"
    if node "$TMP_DIR/t50_wgc_cbad_rel.mjs" >"$TMP_DIR/t50_wgc_cbad_rel.out" 2>"$TMP_DIR/t50_wgc_cbad_rel.err"; then
        echo "FAIL [wgc_contracts_check_rel]: expected non-zero exit on failed assert" >&2
        exit 1
    fi
    if grep -q "ok" "$TMP_DIR/t50_wgc_cbad_rel.out" || ! grep -q "Contract error: assert violated" "$TMP_DIR/t50_wgc_cbad_rel.err"; then
        echo "FAIL [wgc_contracts_check_rel_msg]: unexpected output/stderr on failed assert" >&2
        exit 1
    fi
    "$SIDRA_BIN" --dev --contracts=check --target wasm-gc -o "$TMP_DIR/t50_wgc_cbad_dev.wasm" "$TMP_DIR/t50_wgc_contract_bad.sdr"
    if node "$TMP_DIR/t50_wgc_cbad_dev.mjs" >"$TMP_DIR/t50_wgc_cbad_dev.out" 2>"$TMP_DIR/t50_wgc_cbad_dev.err"; then
        echo "FAIL [wgc_contracts_check_dev]: expected non-zero exit on failed assert in --dev" >&2
        exit 1
    fi
    if grep -q "ok" "$TMP_DIR/t50_wgc_cbad_dev.out" || ! grep -q "Contract error: assert violated" "$TMP_DIR/t50_wgc_cbad_dev.err"; then
        echo "FAIL [wgc_contracts_check_dev_msg]: unexpected output/stderr on failed assert in --dev" >&2
        exit 1
    fi
    "$SIDRA_BIN" --contracts=check --target wasm-gc -o "$TMP_DIR/t50_wgc_cok.wasm" "$TMP_DIR/t50_wgc_contract_ok.sdr"
    assert_eq "wgc_contracts_check_ok" "ok" "$(node "$TMP_DIR/t50_wgc_cok.mjs")"

    # User-declared `__sdr_contract_fail` (both String->Void and Int->Int, non-inlinable via `while`)
    # must NEVER collide with the compiler's internal `$gs$contract_fail` intrinsic on any backend/opt level.
    cat > "$TMP_DIR/t50_user_cfail_str.sdr" << 'EOF'
def __sdr_contract_fail(s: String): Void = { while (false) (); printLn(s) }
def guarded(n: Int): Void = { assert(n > 0); __sdr_contract_fail("ordinary") }
def main(): Void = guarded(cellGet(cellNew(1)))
EOF
    cat > "$TMP_DIR/t50_user_cfail_int.sdr" << 'EOF'
use std.str.intToStr
def __sdr_contract_fail(x: Int): Int = { while (false) (); x + 1 }
def main(): Void = printLn(intToStr(__sdr_contract_fail(4)))
EOF
    "$SIDRA_BIN" --contracts=erase --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t50_ucf_str_rel$EXE_EXT" "$TMP_DIR/t50_user_cfail_str.sdr"
    assert_eq "user_cfail_str_nat_rel" "ordinary" "$("$TMP_DIR/t50_ucf_str_rel$EXE_EXT")"
    "$SIDRA_BIN" --dev --contracts=check --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t50_ucf_str_dev$EXE_EXT" "$TMP_DIR/t50_user_cfail_str.sdr"
    assert_eq "user_cfail_str_nat_dev_chk" "ordinary" "$("$TMP_DIR/t50_ucf_str_dev$EXE_EXT")"
    "$SIDRA_BIN" --dev --contracts=erase --target js -o "$TMP_DIR/t50_ucf_str_dev.mjs" "$TMP_DIR/t50_user_cfail_str.sdr"
    assert_eq "user_cfail_str_js_dev" "ordinary" "$(node "$TMP_DIR/t50_ucf_str_dev.mjs")"
    "$SIDRA_BIN" --contracts=erase --target wasm-gc -o "$TMP_DIR/t50_ucf_str_wgc_rel.wasm" "$TMP_DIR/t50_user_cfail_str.sdr"
    assert_eq "user_cfail_str_wgc_rel" "ordinary" "$(node "$TMP_DIR/t50_ucf_str_wgc_rel.mjs")"
    "$SIDRA_BIN" --dev --contracts=erase --target wasm-gc -o "$TMP_DIR/t50_ucf_str_wgc_dev.wasm" "$TMP_DIR/t50_user_cfail_str.sdr"
    assert_eq "user_cfail_str_wgc_dev" "ordinary" "$(node "$TMP_DIR/t50_ucf_str_wgc_dev.mjs")"
    "$SIDRA_BIN" --dev --contracts=check --target wasm-gc -o "$TMP_DIR/t50_ucf_str_wgc_chk.wasm" "$TMP_DIR/t50_user_cfail_str.sdr"
    assert_eq "user_cfail_str_wgc_dev_chk" "ordinary" "$(node "$TMP_DIR/t50_ucf_str_wgc_chk.mjs")"
    "$SIDRA_BIN" --dev --contracts=erase --target wasm-gc -o "$TMP_DIR/t50_ucf_int_wgc_dev.wasm" "$TMP_DIR/t50_user_cfail_int.sdr"
    assert_eq "user_cfail_int_wgc_dev" "5" "$(node "$TMP_DIR/t50_ucf_int_wgc_dev.mjs")"
fi
PASS=$((PASS + 1))

# Extern local alias uniformity (no name special-casing) + --dev -e dump parity
cat > "$TMP_DIR/t50_ext_a.sdr" << 'EOF'
extern "abs" def c_exit(x: Int): Int
def wrapExt(x: Int): Int = c_exit(x)
def main(): Void = { let _ = wrapExt(-5); printLn("ok") }
EOF
cat > "$TMP_DIR/t50_ext_b.sdr" << 'EOF'
extern "abs" def c_abs(x: Int): Int
def wrapExt(x: Int): Int = c_abs(x)
def main(): Void = { let _ = wrapExt(-5); printLn("ok") }
EOF
"$SIDRA_BIN" --dump-core "$TMP_DIR/t50_ext_a.sdrcore" -e -o "$TMP_DIR/t50_ext_a.ll" "$TMP_DIR/t50_ext_a.sdr"
"$SIDRA_BIN" --dump-core "$TMP_DIR/t50_ext_b.sdrcore" -e -o "$TMP_DIR/t50_ext_b.ll" "$TMP_DIR/t50_ext_b.sdr"
if ! grep -q '(fun "wrapExt"' "$TMP_DIR/t50_ext_a.sdrcore" || ! grep -q '(fun "wrapExt"' "$TMP_DIR/t50_ext_b.sdrcore"; then
    echo "FAIL [extern_alias_uniformity]: extern local alias changed inlining eligibility!" >&2
    exit 1
fi
"$SIDRA_BIN" --dev --dump-core "$TMP_DIR/t50_dev_e.sdrcore" -e -o "$TMP_DIR/t50_dev_e.ll" "$TMP_DIR/t50_general_hof_combinator_opt.sdr"
if grep -q '\$spec\$' "$TMP_DIR/t50_dev_e.sdrcore"; then
    echo "FAIL [dev_emit_ir_no_opt]: --dev -e should disable Core HOF specialization consistently with --dev build" >&2
    exit 1
fi
{
    echo 'use std.str.intToStr'
    echo 'def repLoop(n: Int, f: Int -> Int, acc: Int): Int = if (n <= 0) acc else repLoop(n - 1, f, acc + f(1))'
    echo 'def main(): Void = {'
    echo '    let f0 = (x: Int) -> x + 100;'
    echo '    let s = cellNew(repLoop(1, f0, 0));'
    i=1
    while [ "$i" -le 64 ]; do
        echo "    cellSet(s, cellGet(s) + repLoop(1, (x) -> x + $i, 0));"
        i=$((i + 1))
    done
    echo '    let tailReuse = repLoop(2, f0, 0);'
    echo '    printLn(intToStr(cellGet(s) + tailReuse))'
    echo '}'
} > "$TMP_DIR/t50_spec_cap.sdr"
"$SIDRA_BIN" --dump-core "$TMP_DIR/t50_spec_cap.sdrcore" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t50_spec_cap$EXE_EXT" "$TMP_DIR/t50_spec_cap.sdr"
assert_eq "hof_spec_cap_reuse_run" "2447" "$("$TMP_DIR/t50_spec_cap$EXE_EXT")"
FIRST_SPEC_FN="$(grep -o 'repLoop\$spec\$[0-9]*' "$TMP_DIR/t50_spec_cap.sdrcore" | head -n 1)"
SPEC_CALL_HITS="$(grep -o "apply-dir \"$FIRST_SPEC_FN\"" "$TMP_DIR/t50_spec_cap.sdrcore" | wc -l | tr -d ' ')"
if [ "$SPEC_CALL_HITS" -lt 3 ]; then
    echo "FAIL [hof_spec_cap_reuse_ir]: expected $FIRST_SPEC_FN to be reused after 64-spec cap, got $SPEC_CALL_HITS apply-dir hits" >&2
    exit 1
fi
PASS=$((PASS + 1))

# 51. Parser Parsec Migration Regressions (CLI sibling isolation, diagnostic spans/hints, Parser compat API, & autocrlf fetch)
mkdir -p "$TMP_DIR/t51_anc/dep/src" "$TMP_DIR/t51_anc/src" "$TMP_DIR/t51_anc/scratch"
cat > "$TMP_DIR/t51_anc/sidra.toml" << 'EOF'
[package]
name = "anc_root"
version = "0.1.0"

[deps]
foo = { path = "./dep" }
EOF
cat > "$TMP_DIR/t51_anc/dep/sidra.toml" << 'EOF'
[package]
name = "foo"
version = "0.1.0"
EOF
cat > "$TMP_DIR/t51_anc/dep/src/foo.sdr" << 'EOF'
pub def label(): String = "dependency"
EOF
cat > "$TMP_DIR/t51_anc/src/main.sdr" << 'EOF'
def main(): Void = ()
EOF
cat > "$TMP_DIR/t51_anc/foo.sdr" << 'EOF'
pub def label(): String = "local-root"
EOF
cat > "$TMP_DIR/t51_anc/scratch/foo.sdr" << 'EOF'
pub def label(): String = "sibling"
EOF
cat > "$TMP_DIR/t51_anc/scratch/main.sdr" << 'EOF'
use foo.label
def main(): Void = printLn(label())
EOF
ABS_SIDRA_T51="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT_T51="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
(cd "$TMP_DIR/t51_anc/scratch" && "$ABS_SIDRA_T51" --dev --src-root . --runtime "$ABS_RT_T51" -o "$TMP_DIR/t51_sib$EXE_EXT" main.sdr)
assert_eq "cli_src_root_sibling_beats_ancestor_dep_native" "sibling" "$("$TMP_DIR/t51_sib$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    (cd "$TMP_DIR/t51_anc/scratch" && "$ABS_SIDRA_T51" --target js --src-root . -o "$TMP_DIR/t51_sib.mjs" main.sdr)
    assert_eq "cli_src_root_sibling_beats_ancestor_dep_js" "sibling" "$(node "$TMP_DIR/t51_sib.mjs")"
fi
(cd "$TMP_DIR/t51_anc/scratch" && "$ABS_SIDRA_T51" --dev --src-root "$TMP_DIR/t51_anc" --runtime "$ABS_RT_T51" -o "$TMP_DIR/t51_proj$EXE_EXT" main.sdr)
assert_eq "cli_src_root_manifest_loads_dep_native" "dependency" "$("$TMP_DIR/t51_proj$EXE_EXT")"
printf 'version = [\n' > "$TMP_DIR/t51_anc/sidra.lock"
if (cd "$TMP_DIR/t51_anc/scratch" && "$ABS_SIDRA_T51" --src-root "$TMP_DIR/t51_anc" --runtime "$ABS_RT_T51" -o "$TMP_DIR/t51_badlock$EXE_EXT" main.sdr) >/dev/null 2>&1; then
    echo "FAIL [cli_src_root_bad_lock_fail_closed]: expected failure on corrupt sidra.lock, but succeeded!" >&2
    exit 1
fi
T51_BADLOCK_JSON="$(cd "$TMP_DIR/t51_anc/scratch" && "$ABS_SIDRA_T51" check --json --src-root "$TMP_DIR/t51_anc" main.sdr || true)"
case "$T51_BADLOCK_JSON" in
    *'"ok":false'*'TOML'*) ;;
    *) echo "FAIL [cli_src_root_bad_lock_check_json]: expected ok:false TOML error, got: $T51_BADLOCK_JSON" >&2; exit 1 ;;
esac
(cd "$TMP_DIR/t51_anc/scratch" && "$ABS_SIDRA_T51" --dev --src-root . --runtime "$ABS_RT_T51" -o "$TMP_DIR/t51_sib_badlock$EXE_EXT" main.sdr)
assert_eq "cli_src_root_subdir_isolated_from_bad_lock" "sibling" "$("$TMP_DIR/t51_sib_badlock$EXE_EXT")"
(cd "$TMP_DIR/t51_anc/scratch" && "$ABS_SIDRA_T51" --dev --src-root "$TMP_DIR/t51_anc" --pkg "foo=$TMP_DIR/t51_anc/dep/src" --runtime "$ABS_RT_T51" -o "$TMP_DIR/t51_pkg_override$EXE_EXT" main.sdr)
assert_eq "cli_src_root_explicit_pkg_overrides_bad_lock" "dependency" "$("$TMP_DIR/t51_pkg_override$EXE_EXT")"
rm -f "$TMP_DIR/t51_anc/sidra.lock"

# Diagnostic spans & overflow hints: `-9223372036854775809` full span, `[1,2147483648]` `Int32` overflow hint, `open m.` EOF ident
cat > "$TMP_DIR/t51_neg_ovf.sdr" << 'EOF'
pub def x = -9223372036854775809
EOF
T51_NEG_DIAG="$("$SIDRA_BIN" check "$TMP_DIR/t51_neg_ovf.sdr" 2>&1 || true)"
case "$T51_NEG_DIAG" in
    *"near: -9223372036854775809"*) ;;
    *) echo "FAIL [neg_int_overflow_span]: expected 'near: -9223372036854775809', got: $T51_NEG_DIAG" >&2; exit 1 ;;
esac
cat > "$TMP_DIR/t51_list_ovf.sdr" << 'EOF'
pub def x: List Int32 = [1i32, 2147483648]
EOF
T51_LIST_DIAG="$("$SIDRA_BIN" check "$TMP_DIR/t51_list_ovf.sdr" 2>&1 || true)"
case "$T51_LIST_DIAG" in
    *"out of 32-bit"*) ;;
    *) echo "FAIL [list_int_overflow_hint]: expected 32-bit overflow diagnostic, got: $T51_LIST_DIAG" >&2; exit 1 ;;
esac
cat > "$TMP_DIR/t51_open_dot.sdr" << 'EOF'
use m.
EOF
T51_OPEN_DIAG="$("$SIDRA_BIN" check "$TMP_DIR/t51_open_dot.sdr" 2>&1 || true)"
case "$T51_OPEN_DIAG" in
    *"expected identifier"*|*"expected"*) ;;
    *) echo "FAIL [use_trailing_dot_diag]: expected syntax diagnostic, got: $T51_OPEN_DIAG" >&2; exit 1 ;;
esac

# 510. Public `parser` compatibility API, GC collection & cold single-file check
cat > "$TMP_DIR/t51_api_compat.sdr" << 'EOF'
use std.option.{Some, None}
use std.result.{Ok, Err}
use std.list.listLen
use std.vec.vecLen
use std.buf.{StringBuf, bufNew, bufPushStr, bufToString}
use std.str.{intToStr, i64ToStr}
use ast.emptySpan
use diag.{diagRegisterFile, diagReset, diagLastError}
use lexer.{MkToken, TkEof, tokenizeInFile}
use parser.{Parser, MkParser, newParser, parseExpr, parseDefinition, parseFileModule}

extern "gc_collect_major" def collectNow(): Void
extern "gc_heap_live_bytes" def liveNow(): Int64

type Deep = ((((((((((((((((Int))))))))))))))))

def buildDefsLoop(b: StringBuf, n: Int, i: Int): Void =
    if (i >= n) ()
    else {
        bufPushStr(b, "def x" + intToStr(i) + " = 1\n");
        buildDefsLoop(b, n, i + 1)
    }

def runDiscardedBatch(n: Int): Int = {
    let i = cellNew(0);
    let okCnt = cellNew(0);
    while (cellGet(i) < n) {
        match tokenizeInFile("def x = 1", 0) {
            Ok(ts) -> match parseDefinition(newParser(ts), None) {
                Ok(_) -> cellSet(okCnt, cellGet(okCnt) + 1),
                Err(_) -> (),
            },
            Err(_) -> (),
        };
        let _ = parseFileModule("def x = -2147483649", Nil);
        cellSet(i, cellGet(i) + 1)
    };
    cellGet(okCnt)
}

def main(): Void = {
    diagReset();
    let dsrc = "data Box a : Eq { Box(a) }";
    let pendRes = match tokenizeInFile(dsrc, 0) {
        Err(e) -> e,
        Ok(dts) -> {
            let p5 = MkParser {
                tokens: dts,
                idx: cellNew(0),
                pushedSym: cellNew(None),
                eofTok: MkToken { kind: TkEof, span: emptySpan(), hadNewline: true },
                pendingItems: cellNew(Nil),
                freshId: cellNew(0),
            };
            match parseDefinition(p5, None) {
                Ok(d) -> d.ident + ":" + intToStr(listLen(cellGet(p5.pendingItems))),
                Err(e) -> e,
            }
        },
    };
    let esrc = "1 2 +   \n// eof\n";
    let fid = diagRegisterFile("case.sdr", esrc);
    let seqRes = match tokenizeInFile(esrc, fid) {
        Err(e) -> e,
        Ok(ets) -> {
            let p = newParser(ets);
            let f1 = match parseExpr(p) {
                Ok(x) -> intToStr(x.pos.start) + ":" + intToStr(x.pos.end),
                Err(e) -> e,
            };
            let _ = parseExpr(p);
            let eofLoc = match diagLastError() {
                Some(dr) -> intToStr(dr.drStart) + ":" + intToStr(dr.drEnd),
                None -> "none",
            };
            f1 + "|" + eofLoc
        },
    };
    let mb = bufNew();
    buildDefsLoop(mb, 512, 0);
    let incRes = match tokenizeInFile(bufToString(mb), 0) {
        Err(e) -> e,
        Ok(mts) -> {
            let mp = MkParser {
                tokens: mts,
                idx: cellNew(0),
                pushedSym: cellNew(None),
                eofTok: MkToken { kind: TkEof, span: emptySpan(), hadNewline: true },
                pendingItems: cellNew(Nil),
                freshId: cellNew(0),
            };
            let limit = vecLen(mts) - 1;
            let count = cellNew(0);
            while (cellGet(mp.idx) < limit) {
                match parseDefinition(mp, None) {
                    Ok(_) -> cellSet(count, cellGet(count) + 1),
                    Err(e) -> {
                        printLn(e);
                        cellSet(mp.idx, limit)
                    },
                }
            };
            intToStr(cellGet(count))
        },
    };
    let c1 = runDiscardedBatch(64);
    collectNow();
    let live64 = liveNow();
    let c2 = runDiscardedBatch(960);
    collectNow();
    let live1024 = liveNow();
    let gcRes =
        if (c1 + c2 == 1024 && live1024 <= live64 + intToI64(4096)) "gcOk"
        else "gcLeak:" + i64ToStr(live64) + "->" + i64ToStr(live1024);
    printLn(pendRes + "|" + seqRes + "|" + incRes + "|" + gcRes)
}
EOF
if [ -n "$PARSEC_PKG_SRC" ]; then
    "$SIDRA_BIN" --dev --src-root src --pkg "parsec=$PARSEC_PKG_SRC" -o "$TMP_DIR/t51_api_compat$EXE_EXT" "$TMP_DIR/t51_api_compat.sdr"
    assert_eq "parser_public_api_and_deep_paren_type" "Box:1|0:1|16:16|512|gcOk" "$("$TMP_DIR/t51_api_compat$EXE_EXT")"
fi

# Cold `SIDRA_HOME` single-file check must NOT fetch ancestor `[deps]`, while project `check` reports corrupted `sidra.lock`
ABS_SIDRA_T51="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
mkdir -p "$TMP_DIR/t51_cold_home" "$TMP_DIR/t51_lock_proj/src" "$TMP_DIR/t51_lock_proj/sub"
cp sidra.toml sidra.lock "$TMP_DIR/t51_lock_proj/"
cat > "$TMP_DIR/t51_lock_proj/src/sidra.sdr" << 'EOF'
def main(): Void = ()
EOF
cat > "$TMP_DIR/t51_lock_proj/sub/standalone.sdr" << 'EOF'
def main(): Void = ()
EOF
(cd "$TMP_DIR/t51_lock_proj/sub" && SIDRA_HOME="$TMP_DIR/t51_cold_home" "$ABS_SIDRA_T51" check standalone.sdr >/dev/null)
if [ -d "$TMP_DIR/t51_cold_home/cache/p" ] && [ -n "$(ls -A "$TMP_DIR/t51_cold_home/cache/p" 2>/dev/null)" ]; then
    echo "FAIL [cold_single_file_no_dep_fetch]: standalone check populated $TMP_DIR/t51_cold_home/cache/p!" >&2
    exit 1
fi
printf 'version = [\n' > "$TMP_DIR/t51_lock_proj/sidra.lock"
T51_BADLOCK_OUT="$(cd "$TMP_DIR/t51_lock_proj" && "$ABS_SIDRA_T51" check 2>&1 || true)"
case "$T51_BADLOCK_OUT" in
    *"TOML"*) ;;
    *) echo "FAIL [project_corrupt_lock_error]: expected TOML error on corrupt sidra.lock, got: $T51_BADLOCK_OUT" >&2; exit 1 ;;
esac

"$SIDRA_BIN" --src-root src --pkg "parsec=$PARSEC_PKG_SRC" -o "$TMP_DIR/param_escape$EXE_EXT" tests/param_escape.sdr
assert_eq "array_get_parameter_effects" "PARAM_ESCAPE_OK" "$("$TMP_DIR/param_escape$EXE_EXT")"

# 511. Scoped array/string lowering, deep records, bootstrap IR target-independence & scanned regions
"$SIDRA_BIN" -e -o "$TMP_DIR/scope_alloc.ll" tests/scope_alloc.sdr
FIXED_SCOPE_IR="$(sed -n '/^define .*@fixedScratch(/,/^}/p' "$TMP_DIR/scope_alloc.ll")"
assert_eq "scoped_fixed_slot" 1 "$(printf '%s\n' "$FIXED_SCOPE_IR" | grep -c 'alloca \[13 x i64\]')"
"$SIDRA_BIN" --no-main --boot-sym scope_boot -e -o "$TMP_DIR/scope_boot.ll" tests/scope_alloc.sdr
BOOT_SCOPE_IR="$(sed -n '/^define .*@__sidra_init(/,/^}/p' "$TMP_DIR/scope_boot.ll")"
assert_eq "custom_boot_main_planned_storage" 1 "$(printf '%s\n' "$BOOT_SCOPE_IR" | grep -c 'alloca \[13 x i64\]')"
grep -q '^define void @scope_boot()' "$TMP_DIR/scope_boot.ll"
TAIL_SCOPE_IR="$(sed -n '/^define .*@countTail(/,/^}/p' "$TMP_DIR/scope_alloc.ll")"
if ! printf '%s\n' "$TAIL_SCOPE_IR" | grep -q 'tail call i64 @countTail('; then
    echo "FAIL [scoped_tail_call]: countTail lost its tail call" >&2
    exit 1
fi
if printf '%s\n' "$TAIL_SCOPE_IR" | grep -q '@sdr_scoped_'; then
    echo "FAIL [scoped_tail_call]: a live scoped block would have crossed the tail call" >&2
    exit 1
fi
echo "PASS [scoped_tail_call]"

SCOPED_ALLOCS="$(grep -c 'call ptr @sdr_scoped_alloc' "$TMP_DIR/scope_alloc.ll")"
SCOPED_FREES="$(grep -c 'call void @sdr_scoped_free' "$TMP_DIR/scope_alloc.ll")"
test "$SCOPED_ALLOCS" -gt 0
assert_eq "scoped_allocations_balanced" "$SCOPED_ALLOCS" "$SCOPED_FREES"
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/scope_alloc$EXE_EXT" tests/scope_alloc.sdr
assert_eq "scoped_alloc_escape_boundaries" "SCOPE_ALLOC_OK" \
    "$(SIDRA_GC_HEAP_WORDS=4096 SIDRA_THREADS=4 "$TMP_DIR/scope_alloc$EXE_EXT")"

"$SIDRA_BIN" -e -o "$TMP_DIR/pointer_scope.ll" tests/pointer_array_scope.sdr
POINTER_SCOPE_IR="$(sed -n '/^define .*@localRoots(/,/^}/p' "$TMP_DIR/pointer_scope.ll")"
assert_eq "scoped_pointer_local_alloc" 1 "$(printf '%s\n' "$POINTER_SCOPE_IR" | grep -c 'call ptr @sdr_scoped_ptr_alloc')"
assert_eq "scoped_pointer_local_free" 1 "$(printf '%s\n' "$POINTER_SCOPE_IR" | grep -c 'call void @sdr_scoped_ptr_free')"
grep -q 'private unnamed_addr constant \[2 x i32\] \[i32 16, i32 32\]' "$TMP_DIR/pointer_scope.ll"
DIRTY_AGGREGATE_IR="$(sed -n '/^define .*@dirtyAggregateSurvivesMinor(/,/^}/p' "$TMP_DIR/pointer_scope.ll")"
assert_eq "scoped_aggregate_pointer_write_barrier" 1 "$(printf '%s\n' "$DIRTY_AGGREGATE_IR" | grep -c 'call void @gc_write_barrier')"
POINTER_ESCAPE_IR="$(sed -n '/^define .*@escaping(/,/^}/p' "$TMP_DIR/pointer_scope.ll")"
assert_eq "escaping_pointer_array_keeps_gc_storage" 1 "$(printf '%s\n' "$POINTER_ESCAPE_IR" | grep -cE 'call ptr @gc_alloc(_typed_array|_typed)?\(')"
POINTER_TAIL_IR="$(sed -n '/^define .*@tail(/,/^}/p' "$TMP_DIR/pointer_scope.ll")"
printf '%s\n' "$POINTER_TAIL_IR" | grep -q 'tail call i64 @tail('
if printf '%s\n' "$POINTER_TAIL_IR" | grep -q '@sdr_scoped_ptr_'; then
    echo "FAIL [scoped_pointer_tail_call]: a live array would cross the tail call" >&2
    exit 1
fi
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/pointer_scope$EXE_EXT" tests/pointer_array_scope.sdr
assert_eq "scoped_pointer_arrays_forced_major" "POINTER_ARRAY_SCOPE_OK" \
    "$(SIDRA_GC_HEAP_WORDS=4096 SIDRA_THREADS=4 "$TMP_DIR/pointer_scope$EXE_EXT")"
# Deep records must use the same 16-byte layout for array stores and roots.
"$SIDRA_BIN" -e -o "$TMP_DIR/warm33.ll" tests/warm33.sdr
WARM33_IR="$(sed -n '/^define .*@roundTrip(/,/^}/p' "$TMP_DIR/warm33.ll")"
assert_eq "deep_pointer_array_stride" 3 "$(printf '%s\n' "$WARM33_IR" | grep -c 'call ptr @sdr_scoped_ptr_alloc(i64 [^,]*, i64 16,')"
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/warm33$EXE_EXT" tests/warm33.sdr
assert_eq "deep_pointer_array_round_trip" "WARM33_OK" \
    "$(SIDRA_GC_HEAP_WORDS=4096 "$TMP_DIR/warm33$EXE_EXT")"
PASS=$((PASS + 1))

# Bootstrap IR target-independence: zero target-specific SIMD intrinsic declarations/calls in `./build/stage2.ll`
if [ -f "./build/stage2.ll" ]; then
    if grep -q '^declare .*@llvm\.aarch64\.\|^declare .*@llvm\.x86\.' ./build/stage2.ll; then
        echo "FAIL [stage2_portable_ir_no_arch_intrinsics]: found target-specific SIMD intrinsic declaration in build/stage2.ll!" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
fi

"$SIDRA_BIN" -e -o "$TMP_DIR/owned_container.ll" tests/owned_container.sdr
OWNED_IR="$(sed -n '/^define .*@scalarGrowth(/,/^}/p' "$TMP_DIR/owned_container.ll")"
assert_eq "compact_container_slots" 1 "$(printf '%s\n' "$OWNED_IR" | grep -c 'alloca { { i64, ptr }, { i64, i64 } }')"
assert_eq "owned_container_exit_release" 1 "$(printf '%s\n' "$OWNED_IR" | grep -c 'call void @sdr_scoped_free')"
RESIZE_IR="$(sed -n '/^define .*\$gs\$owned\$0\$0\$addPocket/,/^}/p' "$TMP_DIR/owned_container.ll")"
assert_eq "owned_container_resize_release" 1 "$(printf '%s\n' "$RESIZE_IR" | grep -c 'call void @sdr_scoped_free')"
for elem in String Token; do
    VEC_RESIZE_IR="$(sed -n "/^define .*\\\$gs\\\$owned\\\$0\\\$0\\\$std.vec.vecPush_${elem}/,/^}/p" "$TMP_DIR/pointer_scope.ll")"
    assert_eq "owned_vec_${elem}_resize_release" 1 "$(printf '%s\n' "$VEC_RESIZE_IR" | grep -c 'call void @sdr_scoped_ptr_free')"
done
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/owned_container$EXE_EXT" tests/owned_container.sdr
assert_eq "owned_container_forced_major" "OWNED_CONTAINER_OK" \
    "$(SIDRA_GC_HEAP_WORDS=4096 "$TMP_DIR/owned_container$EXE_EXT")"

"$SIDRA_BIN" -e -o "$TMP_DIR/container_cert_edges.ll" tests/container_cert_edges.sdr
for caller in nestedCaller nestedRebindCaller; do
    NESTED_IR="$(sed -n "/^define .*@${caller}(/,/^}/p" "$TMP_DIR/container_cert_edges.ll")"
    assert_eq "${caller}_gc_allocation" 1 "$(printf '%s\n' "$NESTED_IR" | grep -c 'call ptr @gc_alloc_atomic_uninit')"
    assert_eq "${caller}_no_explicit_release" 0 "$(printf '%s\n' "$NESTED_IR" | grep -c 'call void @sdr_scoped_free')"
done
assert_eq "branch_bind_no_specialization" 0 "$(grep -c '^define .*\$gs\$.*\$branchTouch' "$TMP_DIR/container_cert_edges.ll")"
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/container_cert_edges$EXE_EXT" tests/container_cert_edges.sdr
assert_eq "container_cert_edges_forced_major" "CONTAINER_CERT_EDGES_OK" \
    "$(SIDRA_GC_HEAP_WORDS=4096 "$TMP_DIR/container_cert_edges$EXE_EXT")"

"$SIDRA_BIN" -e -o "$TMP_DIR/scope_region.ll" tests/scope_region.sdr
REGION_IR="$(sed -n '/^define .*\$gs\$region\$.*\$build/,/^}/p' "$TMP_DIR/scope_region.ll")"
assert_eq "out_region_caller_handle" 1 "$(printf '%s\n' "$REGION_IR" | grep -c 'call ptr @sdr_region_alloc(ptr %fvs')"
assert_eq "out_region_tail_calls" 2 "$(grep -c 'tail call ptr .*\$gs\$region.*bounce' "$TMP_DIR/scope_region.ll")"
assert_eq "region_scope_release" 1 "$(grep -q 'call void @sdr_region_release' "$TMP_DIR/scope_region.ll" && echo 1)"
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/scope_region$EXE_EXT" tests/scope_region.sdr
assert_eq "scope_region_forced_major" "SCOPE_REGION_OK" \
    "$(SIDRA_GC_HEAP_WORDS=4096 "$TMP_DIR/scope_region$EXE_EXT")"
SCANNED_IR="$(sed -n '/^define .*\$gs\$region\$.*\$scanned"/,/^}/p' "$TMP_DIR/scope_region.ll")"
assert_eq "scanned_out_region_caller_handle" 1 \
    "$(printf '%s\n' "$SCANNED_IR" | grep -c 'call ptr @sdr_region_scanned_alloc(ptr %fvs, i64 258)')"
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/scanned_region$EXE_EXT" tests/scanned_region.sdr
assert_eq "scanned_region_concurrent_collections" "SCANNED_REGION_OK" \
    "$(SIDRA_GC_HEAP_WORDS=4096 SIDRA_THREADS=4 "$TMP_DIR/scanned_region$EXE_EXT")"

# The FFI-free scanned region probe has the same result on native, JS, and WasmGC.
REGION_PORTABLE=tests/scanned_region_portable.sdr
"$SIDRA_BIN" -e -o "$TMP_DIR/portable_region.ll" "$REGION_PORTABLE"
if ! grep -q 'call ptr @sdr_region_scanned_alloc' "$TMP_DIR/portable_region.ll"; then
    echo "FAIL [portable_region_native]: expected a scanned region allocation" >&2
    exit 1
fi
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/portable_region$EXE_EXT" "$REGION_PORTABLE"
assert_eq "portable_region_native" 199 "$(SIDRA_GC_HEAP_WORDS=4096 "$TMP_DIR/portable_region$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/portable_region_js.mjs" "$REGION_PORTABLE"
    assert_eq "portable_region_js" 199 "$(node "$TMP_DIR/portable_region_js.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/portable_region_gc.wasm" "$REGION_PORTABLE"
    assert_eq "portable_region_wasmgc" 199 "$(node "$TMP_DIR/portable_region_gc.mjs")"
fi

# 512. Generic maps (collision chains, tombstones, hash parity) & ForeignPtr -> ScopedPtr auto-borrow
"$SIDRA_BIN" --contracts=check --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/generic_map$EXE_EXT" tests/generic_map.sdr
MAP_EXPECTED='1|1069304712'
assert_eq "map_native" "$MAP_EXPECTED" "$(SIDRA_GC_HEAP_WORDS=4096 "$TMP_DIR/generic_map$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --contracts=check --target js -o "$TMP_DIR/generic_map_js.mjs" tests/generic_map.sdr
    assert_eq "map_js" "$MAP_EXPECTED" "$(node "$TMP_DIR/generic_map_js.mjs")"
    "$SIDRA_BIN" --contracts=check --target wasm-gc -o "$TMP_DIR/generic_map_gc.wasm" tests/generic_map.sdr
    assert_eq "map_wasmgc" "$MAP_EXPECTED" "$(node "$TMP_DIR/generic_map_gc.mjs")"
fi

# General ForeignPtr -> ScopedPtr auto-borrow across regular Sidra functions, builtins, and transparent newtypes
"$SIDRA_BIN" -e -o "$TMP_DIR/auto_borrow.ll" tests/auto_borrow_foreign_ptr.sdr
if ! grep -q 'call void asm sideeffect "", "r,~{memory}"' "$TMP_DIR/auto_borrow.ll"; then
    echo "FAIL [auto_borrow_keepalive_ir]: expected compiler keep-alive asm barrier in LLVM IR" >&2
    exit 1
fi
echo "PASS [auto_borrow_keepalive_ir]: keep-alive barrier verified in LLVM IR"
PASS=$((PASS + 1))

"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/auto_borrow$EXE_EXT" tests/auto_borrow_foreign_ptr.sdr
assert_eq "auto_borrow_native" 1 "$(SIDRA_GC_HEAP_WORDS=4096 "$TMP_DIR/auto_borrow$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/auto_borrow_js.mjs" tests/auto_borrow_foreign_ptr.sdr
    assert_eq "auto_borrow_js" 1 "$(node "$TMP_DIR/auto_borrow_js.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/auto_borrow_gc.wasm" tests/auto_borrow_foreign_ptr.sdr
    assert_eq "auto_borrow_wasmgc" 1 "$(node "$TMP_DIR/auto_borrow_gc.mjs")"
fi

# Auto-borrow GC keep-alive stress test: temporary ForeignPtr with finalizer must stay alive across callee GC
cat > "$TMP_DIR/ab_finalizer.c" << 'EOF'
#include <stdint.h>
#include <stdlib.h>

static int32_t g_freed = 0;

static void ab_finalize(void *p) {
    if (p) {
        *(int32_t *)p = -999;
        g_freed += 1;
        free(p);
    }
}

void *ab_alloc_box(int32_t v) {
    int32_t *p = (int32_t *)malloc(sizeof(int32_t));
    *p = v;
    return p;
}

void *ab_finalizer_fn(void) {
    return (void *)&ab_finalize;
}

int32_t ab_freed_count(void) {
    return g_freed;
}
EOF
cat > "$TMP_DIR/ab_gc_keepalive.sdr" << 'EOF'
use std.str.intToStr
extern "ab_alloc_box" def abAllocBox(v: Int): Ptr
extern "ab_finalizer_fn" def abFinalizerFn(): Ptr
extern "ab_freed_count" def abFreedCount(): Int

data BoxId (ForeignPtr)
data BoxRef (ScopedPtr)

def mkTempBox(v: Int): BoxId =
    BoxId(foreignPtrNew(abAllocBox(v), abFinalizerFn(), intToI64(64)))

def churnAndRead(r: BoxRef): Int = {
    // Trigger many GC cycles while only holding the borrowed BoxRef(ScopedPtr)
    let i = cellNew(0);
    let acc = cellNew(Nil);
    while (cellGet(i) < 4000) {
        cellSet(acc, Cons(cellGet(i), Nil));
        cellSet(i, cellGet(i) + 1)
    };
    let freedBefore = abFreedCount();
    let v = match r { BoxRef(p) -> scopedPtrReadI32Le(p, 0) };
    if (freedBefore == 0) v else -1
}

def main(): Void = {
    // Pass temporary BoxId directly (no local binding in caller); auto-borrow must keep it alive!
    let v = churnAndRead(mkTempBox(12345));
    printLn(intToStr(v))
}
EOF
"$SIDRA_BIN" -e -o "$TMP_DIR/ab_gc_keepalive.ll" "$TMP_DIR/ab_gc_keepalive.sdr"
$CC $HOST_CC_TARGET -O2 -Wno-override-module -x ir "$TMP_DIR/ab_gc_keepalive.ll" -x c "$TMP_DIR/ab_finalizer.c" -x none "$SIDRA_RUNTIME" $HOST_CC_PTHREAD $HOST_CC_LIBS -o "$TMP_DIR/ab_gc_keepalive$EXE_EXT"
assert_eq "auto_borrow_gc_keepalive_stress" 12345 "$(SIDRA_GC_HEAP_WORDS=4096 "$TMP_DIR/ab_gc_keepalive$EXE_EXT")"

# Negative compile-fail tests: auto-borrowed ScopedPtr / transparent newtype / $Scoped closure cannot escape
cat > "$TMP_DIR/ab_escape_direct.sdr" << 'EOF'
def idScoped(p: ScopedPtr): ScopedPtr = p
def main(): Void = {
    let fp = foreignPtrAlloc(intToI64(16));
    let _ = idScoped(fp);
    ()
}
EOF
if "$SIDRA_BIN" check "$TMP_DIR/ab_escape_direct.sdr" >/dev/null 2>&1; then
    echo "FAIL [ab_escape_direct]: returning ScopedPtr from auto-borrowed call should be rejected" >&2
    exit 1
fi
echo "PASS [ab_escape_direct]: rejected escaping ScopedPtr from auto-borrowed call"
PASS=$((PASS + 1))

cat > "$TMP_DIR/ab_escape_offset.sdr" << 'EOF'
def main(): Void = {
    let fp = foreignPtrAlloc(intToI64(16));
    let _ = scopedPtrOffset(fp, 4);
    ()
}
EOF
if "$SIDRA_BIN" check "$TMP_DIR/ab_escape_offset.sdr" >/dev/null 2>&1; then
    echo "FAIL [ab_escape_offset]: scopedPtrOffset(fp, 4) should be rejected by NoScoped" >&2
    exit 1
fi
echo "PASS [ab_escape_offset]: rejected escaping ScopedPtr from scopedPtrOffset(fp, 4)"
PASS=$((PASS + 1))

cat > "$TMP_DIR/ab_escape_ctor.sdr" << 'EOF'
data Id a (ForeignPtr)
data ViewRef (ScopedPtr)
def main(): Void = {
    let id: Id Int = Id(foreignPtrAlloc(intToI64(16)));
    let _ = ViewRef(id);
    ()
}
EOF
if "$SIDRA_BIN" check "$TMP_DIR/ab_escape_ctor.sdr" >/dev/null 2>&1; then
    echo "FAIL [ab_escape_ctor]: ViewRef(id) should be rejected by NoScoped" >&2
    exit 1
fi
echo "PASS [ab_escape_ctor]: rejected constructing escaping ViewRef from Id"
PASS=$((PASS + 1))

cat > "$TMP_DIR/ab_escape_closure.sdr" << 'EOF'
data ViewRef (ScopedPtr)
def makeReader(v: ViewRef): () -> Int = () -> match v { ViewRef(p) -> scopedPtrReadI32Le(p, 0) }
def main(): Void = {
    let fp = foreignPtrAlloc(intToI64(16));
    let _ = makeReader(fp);
    ()
}
EOF
if "$SIDRA_BIN" check "$TMP_DIR/ab_escape_closure.sdr" >/dev/null 2>&1; then
    echo 'FAIL [ab_escape_closure]: returning $Scoped closure from auto-borrowed call should be rejected' >&2
    exit 1
fi
echo 'PASS [ab_escape_closure]: rejected escaping $Scoped closure from auto-borrowed call'
PASS=$((PASS + 1))

cat > "$TMP_DIR/ab_phantom_mismatch.sdr" << 'EOF'
data TagA { TagA }
data TagB { TagB }
data Id a (ForeignPtr)
data Ref a (ScopedPtr)
def readB(r: Ref TagB): Int = match r { Ref(p) -> scopedPtrReadI32Le(p, 0) }
def main(): Void = {
    let a: Id TagA = Id(foreignPtrAlloc(intToI64(16)));
    let _ = readB(a);
    ()
}
EOF
if "$SIDRA_BIN" check "$TMP_DIR/ab_phantom_mismatch.sdr" >/dev/null 2>&1; then
    echo "FAIL [ab_phantom_mismatch]: Id TagA should not auto-borrow as Ref TagB" >&2
    exit 1
fi
echo "PASS [ab_phantom_mismatch]: rejected mismatched phantom type tags (Id TagA -> Ref TagB)"
PASS=$((PASS + 1))

cat > "$TMP_DIR/ab_firstclass_cellset_escape.sdr" << 'EOF'
def main(): Void = {
    let fp = foreignPtrAlloc(intToI64(16));
    let _ = withForeignPtr(fp, (p) -> {
        let mk = cellNew;
        let set = cellSet;
        let c = mk(p);
        set(c, p);
        0
    });
    ()
}
EOF
if "$SIDRA_BIN" check "$TMP_DIR/ab_firstclass_cellset_escape.sdr" >/dev/null 2>&1; then
    echo "FAIL [ab_firstclass_cellset_escape]: first-class cellNew/cellSet storing ScopedPtr should be rejected" >&2
    exit 1
fi
echo "PASS [ab_firstclass_cellset_escape]: rejected first-class cellNew/cellSet storing ScopedPtr"
PASS=$((PASS + 1))

cat > "$TMP_DIR/ab_firstclass_arrayset_escape.sdr" << 'EOF'
def storeVia(setter: (MutArray a, Int, a) -> Void, arr: MutArray a, x: a): Void =
    setter(arr, 0, x)
def main(): Void = {
    let fp = foreignPtrAlloc(intToI64(16));
    let _ = withForeignPtr(fp, (p) -> {
        let mk = arrayNew;
        let arr = mk(1, p);
        storeVia(arraySet, arr, p);
        0
    });
    ()
}
EOF
if "$SIDRA_BIN" check "$TMP_DIR/ab_firstclass_arrayset_escape.sdr" >/dev/null 2>&1; then
    echo "FAIL [ab_firstclass_arrayset_escape]: first-class arrayNew/arraySet storing ScopedPtr should be rejected" >&2
    exit 1
fi
echo "PASS [ab_firstclass_arrayset_escape]: rejected first-class arrayNew/arraySet storing ScopedPtr"
PASS=$((PASS + 1))

# 513. B3: StrSpan & O(1) bounds-checked SIMD string scanning + qualified type annotations
cat > "$TMP_DIR/b3_simd_span.sdr" << 'EOF'
use std.simd.{
    U8x16, U8x32,
    StrSpan, strSpan, strSpanLen, strSpanStr, strSpanByteAt,
    simdLoadSpan, simdLoadSpanTail, simdLoadStrBounded,
    spanFindByte, spanFindByteSet16,
    byteSetFromStr, extract, any, firstTrue, (==~)
}

def main(): Void = {
    let emptySp = strSpan("");
    assert(strSpanLen(emptySp) == 0);
    assert(strSpanStr(emptySp) == "");
    assert(spanFindByte(emptySp, 0, charToInt('a')) == -1);
    let emptyTail: U8x16 = simdLoadSpanTail(emptySp, 0);
    assert(extract(emptyTail, 0) == 0 && extract(emptyTail, 15) == 0);

    let shortSp = strSpan("hello");
    assert(strSpanLen(shortSp) == 5);
    assert(strSpanByteAt(shortSp, 0) == charToInt('h') && strSpanByteAt(shortSp, 4) == charToInt('o'));
    let shortTail: U8x16 = simdLoadSpanTail(shortSp, 0);
    assert(extract(shortTail, 0) == charToInt('h') && extract(shortTail, 4) == charToInt('o') && extract(shortTail, 5) == 0);
    let pastTail: U8x16 = simdLoadSpanTail(shortSp, 10);
    assert(extract(pastTail, 0) == 0 && extract(pastTail, 15) == 0);
    assert(spanFindByte(shortSp, 0, charToInt('l')) == 2);
    assert(spanFindByte(shortSp, 3, charToInt('l')) == 3);
    assert(spanFindByte(shortSp, -5, charToInt('h')) == 0);
    assert(spanFindByte(shortSp, 5, charToInt('o')) == -1);
    assert(spanFindByte(shortSp, 0, 256) == -1);
    assert(spanFindByte(shortSp, 0, -1) == -1);
    assert(spanFindByte(shortSp, 0, 0) == -1);

    let exact16 = "0123456789abcdef";
    let sp16 = strSpan(exact16);
    assert(strSpanLen(sp16) == 16);
    let v16: U8x16 = simdLoadSpan(sp16, 0);
    assert(extract(v16, 0) == charToInt('0') && extract(v16, 15) == charToInt('f'));
    let b16: U8x16 = simdLoadStrBounded(exact16, 16, 0);
    assert(extract(b16, 0) == charToInt('0') && extract(b16, 15) == charToInt('f'));
    let t16: U8x16 = simdLoadSpanTail(sp16, 0);
    assert(extract(t16, 0) == charToInt('0') && extract(t16, 15) == charToInt('f'));
    let t16End: U8x16 = simdLoadSpanTail(sp16, 16);
    assert(extract(t16End, 0) == 0 && extract(t16End, 15) == 0);

    let longS = "0123456789abcdefGHIJKLMNOPQRSTUVwxyz!@#";
    let spLong = strSpan(longS);
    assert(strSpanLen(spLong) == 39);
    let v32: U8x32 = simdLoadSpan(spLong, 0);
    assert(extract(v32, 0) == charToInt('0') && extract(v32, 31) == charToInt('V'));
    let b32: U8x32 = simdLoadStrBounded(longS, 39, 7);
    assert(extract(b32, 0) == charToInt('7') && extract(b32, 31) == charToInt('#'));
    let t32: U8x32 = simdLoadSpanTail(spLong, 32);
    assert(extract(t32, 0) == charToInt('w') && extract(t32, 6) == charToInt('#') && extract(t32, 7) == 0 && extract(t32, 31) == 0);

    assert(spanFindByte(spLong, 0, charToInt('!')) == 36);
    assert(spanFindByte(spLong, 10, charToInt('G')) == 16);
    assert(spanFindByte(spLong, 37, charToInt('!')) == -1);

    let bs = byteSetFromStr("w!#");
    assert(spanFindByteSet16(spLong, 0, bs) == 32);
    assert(spanFindByteSet16(spLong, 33, bs) == 36);
    assert(spanFindByteSet16(spLong, 37, bs) == 38);
    assert(spanFindByteSet16(spLong, 39, bs) == -1);

    let bsZero = byteSetFromStr("z");
    assert(spanFindByteSet16(shortSp, 0, bsZero) == -1);

    printLn("B3_SIMD_SPAN_OK")
}
EOF
B3_OUT="$("$SIDRA_BIN" run --contracts=check "$TMP_DIR/b3_simd_span.sdr")"
if [ "$B3_OUT" != "B3_SIMD_SPAN_OK" ]; then
    echo "FAIL [b3_simd_span]: unexpected output: $B3_OUT" >&2
    exit 1
fi
echo "PASS [b3_simd_span]: StrSpan & bounded SIMD string scanning"
PASS=$((PASS + 1))

cat > "$TMP_DIR/b3_forge_reject.sdr" << 'EOF'
use std.simd.StrSpan
def main(): Void = {
    let _ = StrSpan { spanStr: "hi", spanLen: 9999 };
    ()
}
EOF
if "$SIDRA_BIN" check "$TMP_DIR/b3_forge_reject.sdr" >/dev/null 2>&1; then
    echo "FAIL [b3_forge_reject]: StrSpan should not be constructible outside std.simd" >&2
    exit 1
fi
echo "PASS [b3_forge_reject]: rejected forging StrSpan outside std.simd"
PASS=$((PASS + 1))

cat > "$TMP_DIR/b3_oob_span_neg.sdr" << 'EOF'
use std.simd.{U8x16, strSpan, simdLoadSpan, extract}
def main(): Void = {
    let sp = strSpan("0123456789abcdef");
    let v: U8x16 = simdLoadSpan(sp, -1);
    printLn(if (extract(v, 0) == 0) "ok" else "no")
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/b3_oob_span_neg$EXE_EXT" "$TMP_DIR/b3_oob_span_neg.sdr"
if "$TMP_DIR/b3_oob_span_neg$EXE_EXT" > "$TMP_DIR/b3_oob_span_neg.out" 2>&1; then
    echo "FAIL [b3_oob_span_neg]: expected OOB trap for simdLoadSpan(sp, -1)" >&2
    exit 1
fi
if ! grep -q "Runtime error:.*out of bounds" "$TMP_DIR/b3_oob_span_neg.out"; then
    cat "$TMP_DIR/b3_oob_span_neg.out" >&2
    echo "FAIL [b3_oob_span_neg]: expected bounds-trap diagnostic in stderr" >&2
    exit 1
fi
echo "PASS [b3_oob_span_neg]: simdLoadSpan(sp, -1) trapped cleanly"
PASS=$((PASS + 1))

cat > "$TMP_DIR/b3_oob_span_hi.sdr" << 'EOF'
use std.simd.{U8x16, strSpan, simdLoadSpan, extract}
def main(): Void = {
    let sp = strSpan("0123456789abcdef");
    let v: U8x16 = simdLoadSpan(sp, 1);
    printLn(if (extract(v, 0) == 0) "ok" else "no")
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/b3_oob_span_hi$EXE_EXT" "$TMP_DIR/b3_oob_span_hi.sdr"
if "$TMP_DIR/b3_oob_span_hi$EXE_EXT" > "$TMP_DIR/b3_oob_span_hi.out" 2>&1; then
    echo "FAIL [b3_oob_span_hi]: expected OOB trap for simdLoadSpan(sp, 1) on 16B string" >&2
    exit 1
fi
if ! grep -q "Runtime error:.*out of bounds" "$TMP_DIR/b3_oob_span_hi.out"; then
    cat "$TMP_DIR/b3_oob_span_hi.out" >&2
    echo "FAIL [b3_oob_span_hi]: expected bounds-trap diagnostic in stderr" >&2
    exit 1
fi
echo "PASS [b3_oob_span_hi]: simdLoadSpan(sp, 1) on 16B string trapped cleanly"
PASS=$((PASS + 1))

cat > "$TMP_DIR/b3_oob_tail_neg.sdr" << 'EOF'
use std.simd.{U8x16, strSpan, simdLoadSpanTail, extract}
def main(): Void = {
    let sp = strSpan("hello");
    let v: U8x16 = simdLoadSpanTail(sp, -1);
    printLn(if (extract(v, 0) == 0) "ok" else "no")
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/b3_oob_tail_neg$EXE_EXT" "$TMP_DIR/b3_oob_tail_neg.sdr"
if "$TMP_DIR/b3_oob_tail_neg$EXE_EXT" > "$TMP_DIR/b3_oob_tail_neg.out" 2>&1; then
    echo "FAIL [b3_oob_tail_neg]: expected OOB trap for simdLoadSpanTail(sp, -1)" >&2
    exit 1
fi
if ! grep -q "Runtime error:.*out of bounds" "$TMP_DIR/b3_oob_tail_neg.out"; then
    cat "$TMP_DIR/b3_oob_tail_neg.out" >&2
    echo "FAIL [b3_oob_tail_neg]: expected bounds-trap diagnostic in stderr" >&2
    exit 1
fi
echo "PASS [b3_oob_tail_neg]: simdLoadSpanTail(sp, -1) trapped cleanly"
PASS=$((PASS + 1))

cat > "$TMP_DIR/b3_oob_bounded_hi.sdr" << 'EOF'
use std.simd.{U8x16, simdLoadStrBounded, extract}
def main(): Void = {
    let s = "0123456789abcdef";
    let v: U8x16 = simdLoadStrBounded(s, 16, 1);
    printLn(if (extract(v, 0) == 0) "ok" else "no")
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/b3_oob_bounded_hi$EXE_EXT" "$TMP_DIR/b3_oob_bounded_hi.sdr"
if "$TMP_DIR/b3_oob_bounded_hi$EXE_EXT" > "$TMP_DIR/b3_oob_bounded_hi.out" 2>&1; then
    echo "FAIL [b3_oob_bounded_hi]: expected OOB trap for simdLoadStrBounded(s, 16, 1)" >&2
    exit 1
fi
if ! grep -q "Runtime error:.*out of bounds" "$TMP_DIR/b3_oob_bounded_hi.out"; then
    cat "$TMP_DIR/b3_oob_bounded_hi.out" >&2
    echo "FAIL [b3_oob_bounded_hi]: expected bounds-trap diagnostic in stderr" >&2
    exit 1
fi
echo "PASS [b3_oob_bounded_hi]: simdLoadStrBounded(s, 16, 1) trapped cleanly"
PASS=$((PASS + 1))

cat > "$TMP_DIR/b3_oob_byte_at.sdr" << 'EOF'
use std.simd.{strSpan, strSpanByteAt}
def main(): Void = {
    let sp = strSpan("hello");
    let b = strSpanByteAt(sp, 5);
    printLn(if (b == 0) "ok" else "no")
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/b3_oob_byte_at$EXE_EXT" "$TMP_DIR/b3_oob_byte_at.sdr"
if "$TMP_DIR/b3_oob_byte_at$EXE_EXT" > "$TMP_DIR/b3_oob_byte_at.out" 2>&1; then
    echo "FAIL [b3_oob_byte_at]: expected OOB trap for strSpanByteAt(sp, 5)" >&2
    exit 1
fi
if ! grep -q "Runtime error:.*out of bounds" "$TMP_DIR/b3_oob_byte_at.out"; then
    cat "$TMP_DIR/b3_oob_byte_at.out" >&2
    echo "FAIL [b3_oob_byte_at]: expected bounds-trap diagnostic in stderr" >&2
    exit 1
fi
echo "PASS [b3_oob_byte_at]: strSpanByteAt(sp, 5) trapped cleanly"
PASS=$((PASS + 1))

# Qualified type annotations (`Mod.Type` and `alias.Type`) through `pub use` re-exports
mkdir -p "$TMP_DIR/pub_use_qual_type/reexp"
cat > "$TMP_DIR/pub_use_qual_type/reexp/inner.sdr" << 'EOF'
pub data VariantInfo { MkVariantInfo { vname: String } }
pub data AdtInfo { MkAdtInfo { aname: String } }
pub data ConceptInfo { MkConceptInfo { cname: String } }
pub data InstanceInfo { MkInstanceInfo { iname: String } }
pub data InferOutput { MkInferOutput { ok: Bool } }
pub data UnboxedAdtSpec { MkUnboxedAdtSpec { size: Int } }
EOF
cat > "$TMP_DIR/pub_use_qual_type/reexp.sdr" << 'EOF'
pub use reexp.inner.{
    VariantInfo, MkVariantInfo,
    AdtInfo, MkAdtInfo,
    ConceptInfo, MkConceptInfo,
    InstanceInfo, MkInstanceInfo,
    InferOutput, MkInferOutput,
    UnboxedAdtSpec, MkUnboxedAdtSpec
}
EOF
cat > "$TMP_DIR/pub_use_qual_type/main.sdr" << 'EOF'
use reexp
use reexp.{VariantInfo, AdtInfo, MkAdtInfo, ConceptInfo, InstanceInfo, InferOutput, UnboxedAdtSpec, MkUnboxedAdtSpec}
use reexp as r

def convVariant(x: VariantInfo): reexp.VariantInfo = x
def convAdt(x: AdtInfo): reexp.AdtInfo = x
def convConcept(x: ConceptInfo): reexp.ConceptInfo = x
def convInstance(x: InstanceInfo): reexp.InstanceInfo = x
def convOutput(x: InferOutput): reexp.InferOutput = x
def convUnboxed(x: UnboxedAdtSpec): r.UnboxedAdtSpec = x

def main(): Void = {
    let a = convAdt(MkAdtInfo { aname: "ok" });
    let u = convUnboxed(MkUnboxedAdtSpec { size: 42 });
    if (u.size == 42) printLn(a.aname) else printLn("fail")
}
EOF
"$SIDRA_BIN" check --src-root "$TMP_DIR/pub_use_qual_type" "$TMP_DIR/pub_use_qual_type/main.sdr" >/dev/null
"$SIDRA_BIN" --src-root "$TMP_DIR/pub_use_qual_type" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/pub_use_qual_type_bin$EXE_EXT" "$TMP_DIR/pub_use_qual_type/main.sdr"
assert_eq "pub_use_qual_type" "ok" "$("$TMP_DIR/pub_use_qual_type_bin$EXE_EXT")"

# 514. Core drift fixes, NoScoped, instance unknown method, prelude Option/Result, TCO & sys.fs/sys.time
cat > "$TMP_DIR/t_pr1_primitives.sdr" << 'EOF'
use std.str.{intToStr, i64ToStr}
use std.codec
use std.result.{Ok, Err}

def keepNonScoped: forall a. (NoScoped a) => a -> a = (x) -> x

verified def existsArrowOk(n: Int): Bool
    requires n >= 0
    ensures exists (k: Int) -> k == n
= true

def maybePanic(flag: Bool): Int =
    if (flag) panic("boom-int") else 42

def main(): Void = {
    let big: Int64 = intToI64(1500000000) * intToI64(2);
    let neg: Int64 = -big;
    let fBig = i64ToFloat(big);
    let fNeg = i64ToFloat(neg);
    let backBig = floatToI64(fBig);
    let backNeg = floatToI64(fNeg);
    let decOk = match std.codec.run(std.codec.float, std.codec.VInt(big)) {
        Ok(v) -> floatToI64(v) == big,
        Err(_) -> false,
    };
    let ok = keepNonScoped(maybePanic(false)) == 42
        && existsArrowOk(3)
        && backBig == big
        && backNeg == neg
        && decOk;
    printLn(if (ok) "ok" else "fail")
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_pr1_primitives$EXE_EXT" "$TMP_DIR/t_pr1_primitives.sdr"
assert_eq "pr1_primitives_native" "ok" "$("$TMP_DIR/t_pr1_primitives$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t_pr1_primitives.mjs" "$TMP_DIR/t_pr1_primitives.sdr"
    assert_eq "pr1_primitives_js" "ok" "$(node "$TMP_DIR/t_pr1_primitives.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t_pr1_primitives_wgc.wasm" "$TMP_DIR/t_pr1_primitives.sdr"
    assert_eq "pr1_primitives_wasmgc" "ok" "$(node "$TMP_DIR/t_pr1_primitives_wgc.mjs")"
fi

cat > "$TMP_DIR/t_pr1_panic.sdr" << 'EOF'
def main(): Void = {
    let x: Int = panic("explicit-panic-msg");
    printLn(if (x == 0) "never" else "never")
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_pr1_panic$EXE_EXT" "$TMP_DIR/t_pr1_panic.sdr"
PANIC_OUT="$("$TMP_DIR/t_pr1_panic$EXE_EXT" 2>&1 || true)"
if echo "$PANIC_OUT" | grep -q "Panic: explicit-panic-msg"; then
    PASS=$((PASS + 1))
else
    echo "FAIL: pr1_panic_native expected 'Panic: explicit-panic-msg', got: $PANIC_OUT"
    exit 1
fi

cat > "$TMP_DIR/t_pr1_unknown_method.sdr" << 'EOF'
data Box(Int)
instance Eq Box {
    def eq(a: Box, b: Box): Bool = match (a, b) { (Box(x), Box(y)) -> x == y }
    def bogus(a: Box): Bool = true
}
def main(): Void = ()
EOF
UNK_ERR="$("$SIDRA_BIN" check "$TMP_DIR/t_pr1_unknown_method.sdr" 2>&1 || true)"
if echo "$UNK_ERR" | grep -q "defines unknown method 'bogus'"; then
    PASS=$((PASS + 1))
else
    echo "FAIL: pr1_unknown_method expected unknown method error, got: $UNK_ERR"
    exit 1
fi

cat > "$TMP_DIR/t_pr1_impure_contract.sdr" << 'EOF'
use std.sync.{atomicNew, atomicStore}
def bad(a: Int): Int
    requires { let c = atomicNew(0); atomicStore(c, a); true }
= a
def main(): Void = ()
EOF
IMP_ERR="$("$SIDRA_BIN" check "$TMP_DIR/t_pr1_impure_contract.sdr" 2>&1 || true)"
if echo "$IMP_ERR" | grep -q "impure"; then
    PASS=$((PASS + 1))
else
    echo "FAIL: pr1_impure_contract expected impure contract error, got: $IMP_ERR"
    exit 1
fi

# ---- Prelude Option/Result, -O stack-alloc TCO, sys.fs.fileSize, sys.time.sleepMs ----
cat > "$TMP_DIR/t_pr2_prelude_opt_res.sdr" << 'EOF'
use sys.fs.{writeFile, fileSize}
use sys.time.{sleepMs}

def parsePos(x: Int): Result Int String =
    if (x > 0) Ok(x) else Err("non-positive")

def wrap(x: Int): Option Int =
    match parsePos(x) {
        Ok(v) -> Some(v + 1),
        Err(_) -> None,
    }

def tryChain(x: Int): Result Int String = {
    let a = parsePos(x)?;
    Ok(a * 2)
}

def main(): Void = {
    let ok1 = match wrap(5) { Some(6) -> true, _ -> false };
    let ok2 = match wrap(0) { None -> true, _ -> false };
    let ok3 = match tryChain(4) { Ok(8) -> true, _ -> false };
    sleepMs(1);
    printLn(if (ok1 && ok2 && ok3) "ok" else "fail")
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_pr2_prelude_opt_res$EXE_EXT" "$TMP_DIR/t_pr2_prelude_opt_res.sdr"
assert_eq "pr2_prelude_option_result" "ok" "$("$TMP_DIR/t_pr2_prelude_opt_res$EXE_EXT")"

cat > "$TMP_DIR/t_pr2_shadow_opt.sdr" << 'EOF'
data Option a {
    MySome(a),
    MyNone,
}

def main(): Void = {
    let v: Option Int = MySome(7);
    match v {
        MySome(x) -> printLn(if (x == 7) "shadow-ok" else "fail"),
        MyNone -> printLn("fail"),
    }
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_pr2_shadow_opt$EXE_EXT" "$TMP_DIR/t_pr2_shadow_opt.sdr"
assert_eq "pr2_prelude_option_shadow" "shadow-ok" "$("$TMP_DIR/t_pr2_shadow_opt$EXE_EXT")"

cat > "$TMP_DIR/t_pr2_stack_tco.sdr" << 'EOF'
use std.str.intToStr

def sumWithLocalCell(n: Int, acc: Int): Int =
    if (n <= 0) acc
    else {
        let tmp = cellNew(n);
        let next = acc + cellGet(tmp);
        sumWithLocalCell(n - 1, next)
    }

def main(): Void = printLn(intToStr(sumWithLocalCell(200000, 0)))
EOF
"$SIDRA_BIN" -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_pr2_stack_tco$EXE_EXT" "$TMP_DIR/t_pr2_stack_tco.sdr"
assert_eq "pr2_stack_alloc_tco_O2" "20000100000" "$( (ulimit -s 512 2>/dev/null || true; "$TMP_DIR/t_pr2_stack_tco$EXE_EXT") )"

# 52. Multi-backend differential fuzzer & parity regressions (JS UnNeg, binop/unop diagnostic order, floatToStr parity)
"$PYTHON" tests/test_diff_fuzz.py "$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" --count 16

# Option Ptr zero-cost null-pointer niche, C ABI interop, ptrFromInt/ptrToInt, and compile/runtime null-GEP guards
cat > "$TMP_DIR/opt_ptr_niche.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr
use sys.ffi.ptrFromInt

extern noalloc "malloc" def c_malloc_opt(sz: Int64): Option Ptr
extern noalloc "free" def c_free_opt(p: Option Ptr): Void

pub def idOptPtr(p: Option Ptr): Option Ptr = p

def classifyNestedPtr(opt: Option (Option Ptr)): Int = match opt {
    None -> 0,
    Some(None) -> 1,
    Some(Some(_)) -> 2,
}

def main(): Void = {
    // 1. C ABI Option Ptr round-trip (None == NULL, Some(p) == non-null void*)
    c_free_opt(None);
    let allocRes = match c_malloc_opt(intToI64(16)) {
        None -> -1,
        Some(p) -> {
            ptrWriteI64Le64(p, intToI64(0), intToI64(123456));
            let addr = ptrToInt(p);
            let rt = match ptrFromInt(addr) {
                None -> -2,
                Some(p2) -> i64ToInt(ptrReadI64Le64(p2, intToI64(0))),
            };
            let zeroCheck = match ptrFromInt(intToI64(0)) {
                None -> 1,
                Some(_) -> 0,
            };
            c_free_opt(Some(p));
            if (zeroCheck == 1) rt else -3
        },
    };
    // 2. Nested Option (Option Ptr) preserves None != Some(None) != Some(Some(p))
    let buf = ptrAllocBytes(8);
    let n0 = classifyNestedPtr(None);
    let n1 = classifyNestedPtr(Some(None));
    let n2 = classifyNestedPtr(Some(Some(buf)));
    // 3. idOptPtr null-niche pass-through
    let passNone = match idOptPtr(None) { None -> 1, Some(_) -> 0 };
    let passSome = match idOptPtr(Some(buf)) { None -> 0, Some(_) -> 1 };
    printLn(intToStr(allocRes) + "|" + intToStr(n0) + "," + intToStr(n1) + "," + intToStr(n2) + "|" + intToStr(passNone) + "," + intToStr(passSome))
}
EOF
"$SIDRA_BIN" -e -o "$TMP_DIR/opt_ptr_niche.ll" "$TMP_DIR/opt_ptr_niche.sdr"
if ! grep -qE "define .*ptr @idOptPtr\(ptr " "$TMP_DIR/opt_ptr_niche.ll"; then
    echo "FAIL [opt_ptr_niche_ir]: expected Option Ptr to lower to bare LLVM ptr niche" >&2
    exit 1
fi
if ! grep -q "declare ptr @malloc(i64)" "$TMP_DIR/opt_ptr_niche.ll"; then
    echo "FAIL [opt_ptr_niche_cabi]: expected extern Option Ptr return to lower to C ABI ptr" >&2
    exit 1
fi
if ! grep -q "declare void @free(ptr)" "$TMP_DIR/opt_ptr_niche.ll"; then
    echo "FAIL [opt_ptr_niche_cabi_free]: expected extern Option Ptr param to lower to C ABI ptr" >&2
    exit 1
fi
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/opt_ptr_niche$EXE_EXT" "$TMP_DIR/opt_ptr_niche.sdr"
assert_eq "opt_ptr_niche_native" "123456|0,1,2|1,1" "$("$TMP_DIR/opt_ptr_niche$EXE_EXT")"

# Phase 3: ptrNull, ptrIsNull, and internal __ptrIsNull are not user-accessible builtins
cat > "$TMP_DIR/forged_null_shim.c" << 'EOF'
#include <stddef.h>
void *sdr_test_forged_null(void) { return NULL; }
EOF

cat > "$TMP_DIR/ptrnull_removed_err.sdr" << 'EOF'
def main(): Void = { let _ = ptrNull(); () }
EOF
if "$SIDRA_BIN" check "$TMP_DIR/ptrnull_removed_err.sdr" >/dev/null 2>"$TMP_DIR/ptrnull_removed_err.err"; then
    echo "FAIL [ptrnull_removed]: expected ptrNull() to be rejected as undefined" >&2
    exit 1
fi
cat > "$TMP_DIR/ptrisnull_removed_err.sdr" << 'EOF'
def main(): Void = { let _ = ptrIsNull(ptrAllocBytes(4)); () }
EOF
if "$SIDRA_BIN" check "$TMP_DIR/ptrisnull_removed_err.sdr" >/dev/null 2>"$TMP_DIR/ptrisnull_removed_err.err"; then
    echo "FAIL [ptrisnull_removed]: expected ptrIsNull() to be rejected as undefined" >&2
    exit 1
fi
cat > "$TMP_DIR/internal_ptrisnull_hidden_err.sdr" << 'EOF'
def main(): Void = { let _ = __ptrIsNull(ptrAllocBytes(4)); () }
EOF
if "$SIDRA_BIN" check "$TMP_DIR/internal_ptrisnull_hidden_err.sdr" >/dev/null 2>"$TMP_DIR/internal_ptrisnull_hidden_err.err"; then
    echo "FAIL [internal_ptrisnull_hidden]: expected __ptrIsNull() to be hidden from user code" >&2
    exit 1
fi
echo "PASS [ptrnull_ptrisnull_removed]: ptrNull, ptrIsNull, and __ptrIsNull rejected at compile time"
PASS=$((PASS + 1))

# Phase 3: internal __ptrFromIntRaw is restricted to sys.ffi.ptrFromInt
cat > "$TMP_DIR/ptrfromintraw_call_err.sdr" << 'EOF'
def main(): Void = {
    let _ = __ptrFromIntRaw(intToI64(0));
    ()
}
EOF
if "$SIDRA_BIN" check "$TMP_DIR/ptrfromintraw_call_err.sdr" >/dev/null 2>"$TMP_DIR/ptrfromintraw_call_err.err"; then
    echo "FAIL [ptrfromintraw_restricted]: expected __ptrFromIntRaw(0) to be rejected in user code" >&2
    exit 1
fi
cat > "$TMP_DIR/ptrfromintraw_ref_err.sdr" << 'EOF'
def main(): Void = {
    let f = __ptrFromIntRaw;
    let _ = f(intToI64(0));
    ()
}
EOF
if "$SIDRA_BIN" check "$TMP_DIR/ptrfromintraw_ref_err.sdr" >/dev/null 2>"$TMP_DIR/ptrfromintraw_ref_err.err"; then
    echo "FAIL [ptrfromintraw_restricted]: expected first-class __ptrFromIntRaw reference to be rejected in user code" >&2
    exit 1
fi
echo "PASS [ptrfromintraw_restricted]: __ptrFromIntRaw rejected in user code"
PASS=$((PASS + 1))

# Phase 3: foreignPtrBorrowed creates an unowned ForeignPtr without a finalizer
cat > "$TMP_DIR/foreign_ptr_borrowed.sdr" << 'EOF'
use std.str.intToStr
def main(): Void = {
    let raw = ptrAllocBytes(8);
    ptrSetByte(raw, 0, 99);
    let fp = foreignPtrBorrowed(raw);
    let b = withForeignPtr(fp, sp -> scopedPtrByteAt(sp, 0));
    printLn(intToStr(b))
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/foreign_ptr_borrowed$EXE_EXT" "$TMP_DIR/foreign_ptr_borrowed.sdr"
assert_eq "foreign_ptr_borrowed" "99" "$("$TMP_DIR/foreign_ptr_borrowed$EXE_EXT")"

# Phase 3 Round 1 regressions: user-defined __ptrIsNull cannot hijack $gs$ptr_is_null, and ptrToInt traps on forged C null
cat > "$TMP_DIR/user_ptrisnull_no_hijack.sdr" << 'EOF'
use std.str.intToStr
def __ptrIsNull(p: Ptr): Bool = { let _ = p; true }
def main(): Void = {
    let raw = ptrAllocBytes(8);
    ptrSetByte(raw, 0, 77);
    let b = ptrByteAt(raw, 0);
    let u = if (__ptrIsNull(raw)) 1 else 0;
    printLn(intToStr(b) + "|" + intToStr(u))
}
EOF
"$SIDRA_BIN" --contracts=check --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/user_ptrisnull_no_hijack$EXE_EXT" "$TMP_DIR/user_ptrisnull_no_hijack.sdr"
assert_eq "user_ptrisnull_no_hijack_native" "77|1" "$("$TMP_DIR/user_ptrisnull_no_hijack$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js --contracts=check -o "$TMP_DIR/user_ptrisnull_no_hijack.mjs" "$TMP_DIR/user_ptrisnull_no_hijack.sdr"
    assert_eq "user_ptrisnull_no_hijack_js" "77|1" "$(node "$TMP_DIR/user_ptrisnull_no_hijack.mjs")"
    "$SIDRA_BIN" --target wasm-gc --contracts=check -o "$TMP_DIR/user_ptrisnull_no_hijack_wgc.wasm" "$TMP_DIR/user_ptrisnull_no_hijack.sdr"
    assert_eq "user_ptrisnull_no_hijack_wasmgc" "77|1" "$(node "$TMP_DIR/user_ptrisnull_no_hijack_wgc.mjs")"
fi

cat > "$TMP_DIR/null_ptr_to_int_trap.sdr" << 'EOF'
extern "sdr_test_forged_null" def getNull(): Ptr
def main(): Void = {
    let _ = ptrToInt(getNull());
    ()
}
EOF
"$SIDRA_BIN" --contracts=check -e -o "$TMP_DIR/null_ptr_to_int_trap.ll" "$TMP_DIR/null_ptr_to_int_trap.sdr"
$CC $HOST_CC_TARGET -O2 -Wno-override-module -x ir "$TMP_DIR/null_ptr_to_int_trap.ll" -x c "$TMP_DIR/forged_null_shim.c" -x none "$SIDRA_RUNTIME" $HOST_CC_PTHREAD $HOST_CC_LIBS -o "$TMP_DIR/null_ptr_to_int_trap$EXE_EXT"
if "$TMP_DIR/null_ptr_to_int_trap$EXE_EXT" >/dev/null 2>"$TMP_DIR/null_ptr_to_int_trap.err"; then
    echo "FAIL [null_ptr_to_int_trap]: expected trap on ptrToInt(getNull()) under --contracts=check" >&2
    exit 1
fi
echo "PASS [null_ptr_to_int_trap]: forged C null ptrToInt trapped cleanly under --contracts=check"
PASS=$((PASS + 1))

# Runtime --contracts=check trap on forged C NULL passed to ptrOffset64
cat > "$TMP_DIR/null_gep_runtime.sdr" << 'EOF'
extern "sdr_test_forged_null" def getNull(): Ptr
def main(): Void = {
    let _ = ptrOffset64(getNull(), intToI64(8));
    ()
}
EOF
"$SIDRA_BIN" --contracts=check -e -o "$TMP_DIR/null_gep_runtime.ll" "$TMP_DIR/null_gep_runtime.sdr"
$CC $HOST_CC_TARGET -O2 -Wno-override-module -x ir "$TMP_DIR/null_gep_runtime.ll" -x c "$TMP_DIR/forged_null_shim.c" -x none "$SIDRA_RUNTIME" $HOST_CC_PTHREAD $HOST_CC_LIBS -o "$TMP_DIR/null_gep_runtime$EXE_EXT"
if "$TMP_DIR/null_gep_runtime$EXE_EXT" >/dev/null 2>"$TMP_DIR/null_gep_runtime.err"; then
    echo "FAIL [null_gep_runtime]: expected non-zero trap on forged C null ptrOffset64 under --contracts=check" >&2
    exit 1
fi
if ! grep -q "non-null ptrOffset64" "$TMP_DIR/null_gep_runtime.err"; then
    echo "FAIL [null_gep_runtime]: expected 'non-null ptrOffset64' contract failure message" >&2
    exit 1
fi
echo "PASS [null_gep_runtime]: forged C null ptrOffset64 trapped cleanly under --contracts=check"
PASS=$((PASS + 1))

# Wave 0: `?` left-to-right argument evaluation order (native + JS), `use foo.*`, `check --json` warnings,
# single-arg unparenthesized lambda `x -> e`, auto-loaded `std.generic` deriving, clean `sidra doc`, and `sys.io` stdin
cat > "$TMP_DIR/t_wave0_try_order.sdr" << 'EOF'
use std.str.intToStr

def log: Cell String = cellNew("")
def pushLog(s: String): Void = cellSet(log, cellGet(log) + s + ",")

def left(): Int = {
    pushLog("L");
    10
}

def right(fail: Bool): Result Int String = {
    pushLog("R");
    if (fail) Err("bad") else Ok(20)
}

def pairSum(a: Int, b: Int): Int = a + b

def runCase(fail: Bool): Result Int String =
    Ok(pairSum(left(), right(fail)?))

def main(): Void = {
    let r1 = match runCase(false) { Ok(v) -> "ok:" + intToStr(v), Err(e) -> "err:" + e };
    let l1 = cellGet(log);
    cellSet(log, "");
    let r2 = match runCase(true) { Ok(v) -> "ok:" + intToStr(v), Err(e) -> "err:" + e };
    let l2 = cellGet(log);
    printLn(l1 + r1 + "|" + l2 + r2)
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_wave0_try_order$EXE_EXT" "$TMP_DIR/t_wave0_try_order.sdr"
assert_eq "wave0_try_eval_order_native" "L,R,ok:30|L,R,err:bad" "$("$TMP_DIR/t_wave0_try_order$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t_wave0_try_order.mjs" "$TMP_DIR/t_wave0_try_order.sdr"
    assert_eq "wave0_try_eval_order_js" "L,R,ok:30|L,R,err:bad" "$(node "$TMP_DIR/t_wave0_try_order.mjs")"
fi

cat > "$TMP_DIR/t_wave0_syntax.sdr" << 'EOF'
use std.str.*

data Pair : Eq, Ord {
    a: Int,
    b: Int,
}

def apply(f: Int -> Int, x: Int): Int = f(x)

def main(): Void = {
    let f = x -> x + 1;
    let add = x -> y -> x + y;
    let p1 = Pair { a: 1, b: 2 };
    let p2 = Pair { a: 1, b: 3 };
    let okEq = p1 == p1 && p1 != p2 && compare(p1, p2) < 0;
    let v = apply(f, add(10)(5));
    printLn(intToStr(v) + ":" + (if (okEq) "ok" else "fail"))
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_wave0_syntax$EXE_EXT" "$TMP_DIR/t_wave0_syntax.sdr"
assert_eq "wave0_use_glob_lambda_derive" "16:ok" "$("$TMP_DIR/t_wave0_syntax$EXE_EXT")"

cat > "$TMP_DIR/t_wave0_open_warn.sdr" << 'EOF'
use std.str.{strHash, intToStr}
def main(): Void = printLn(intToStr(strHash("ok")))
EOF
W0_WARN_JSON="$("$SIDRA_BIN" check --json "$TMP_DIR/t_wave0_open_warn.sdr")"
if ! printf '%s' "$W0_WARN_JSON" | grep -q '"warnings":\[.*deprecated.*std\.str\.strHash'; then
    echo "FAIL [wave0_check_json_warnings]: expected deprecation warning in check --json output, got: $W0_WARN_JSON" >&2
    exit 1
fi
PASS=$((PASS + 1))

W0_DOC_CTRL="$("$SIDRA_BIN" doc std.control)"
if printf '%s' "$W0_DOC_CTRL" | grep -q '\$op\$'; then
    echo "FAIL [wave0_doc_op_name]: sidra doc leaked mangled \$op\$ name" >&2
    exit 1
fi
W0_DOC_VEC="$("$SIDRA_BIN" doc std.vec)"
if printf '%s' "$W0_DOC_VEC" | grep -q 'Vec (a)'; then
    echo "FAIL [wave0_doc_type_parens]: sidra doc printed redundant parens 'Vec (a)'" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/t_wave0_stdin.sdr" << 'EOF'
use sys.io.{readLine, readStdinAll}

def main(): Void = {
    let l1 = match readLine() { Some(s) -> s, None -> "<eof>" };
    let rest = match readStdinAll() { Ok(s) -> s, Err(e) -> "err:" + e };
    printLn(l1 + "|" + rest)
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_wave0_stdin$EXE_EXT" "$TMP_DIR/t_wave0_stdin.sdr"
assert_eq "wave0_sys_io_stdin" "hello|world" "$(printf 'hello\nworld' | "$TMP_DIR/t_wave0_stdin$EXE_EXT")"

# Astra PR #80 regression 1: polymorphic wrap(getNull()) consistent dev/release trap under --contracts=check
cat > "$TMP_DIR/null_poly_wrap_trap.sdr" << 'EOF'
use std.option.{Option, Some, None}
extern "sdr_test_forged_null" def getNull(): Ptr
def wrap(x: a): Option a = Some(x)
def main(): Void = {
    let _ = match wrap(getNull()) { Some(_) -> 1, None -> 0 };
    ()
}
EOF
"$SIDRA_BIN" --dev --contracts=check -e -o "$TMP_DIR/null_poly_wrap_dev.ll" "$TMP_DIR/null_poly_wrap_trap.sdr"
$CC $HOST_CC_TARGET -O0 -Wno-override-module -x ir "$TMP_DIR/null_poly_wrap_dev.ll" -x c "$TMP_DIR/forged_null_shim.c" -x none "$SIDRA_RUNTIME" $HOST_CC_PTHREAD $HOST_CC_LIBS -o "$TMP_DIR/null_poly_wrap_dev$EXE_EXT"
"$SIDRA_BIN" --contracts=check -e -o "$TMP_DIR/null_poly_wrap_opt.ll" "$TMP_DIR/null_poly_wrap_trap.sdr"
$CC $HOST_CC_TARGET -O2 -Wno-override-module -x ir "$TMP_DIR/null_poly_wrap_opt.ll" -x c "$TMP_DIR/forged_null_shim.c" -x none "$SIDRA_RUNTIME" $HOST_CC_PTHREAD $HOST_CC_LIBS -o "$TMP_DIR/null_poly_wrap_opt$EXE_EXT"
if "$TMP_DIR/null_poly_wrap_dev$EXE_EXT" >/dev/null 2>"$TMP_DIR/null_poly_wrap_dev.err"; then
    echo "FAIL [null_poly_wrap_dev]: expected trap on wrap(getNull()) under --dev --contracts=check" >&2
    exit 1
fi
if "$TMP_DIR/null_poly_wrap_opt$EXE_EXT" >/dev/null 2>"$TMP_DIR/null_poly_wrap_opt.err"; then
    echo "FAIL [null_poly_wrap_opt]: expected trap on wrap(getNull()) under -O2 --contracts=check" >&2
    exit 1
fi
echo "PASS [null_poly_wrap_trap]: polymorphic wrap(getNull()) trapped consistently in --dev and -O2 under --contracts=check"
PASS=$((PASS + 1))

# Astra PR #80 Round 2 regression 2: erase-mode --dev, -O2, and JS match identically on forged null payload
cat > "$TMP_DIR/null_erase_parity.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr
data Ref { Empty, Full { raw: Ptr } }
extern "sdr_test_forged_null" def getNull(): Ptr
def wrap(x: a): Option a = Some(x)
def main(): Void = {
    let a = match wrap(getNull()) { Some(_) -> 1, None -> 0 };
    let b = match Full { raw: getNull() } { Full { raw: _ } -> 1, Empty -> 0 };
    printLn(intToStr(a) + "|" + intToStr(b))
}
EOF
"$SIDRA_BIN" --dev --contracts=erase -e -o "$TMP_DIR/null_erase_dev.ll" "$TMP_DIR/null_erase_parity.sdr"
$CC $HOST_CC_TARGET -O0 -Wno-override-module -x ir "$TMP_DIR/null_erase_dev.ll" -x c "$TMP_DIR/forged_null_shim.c" -x none "$SIDRA_RUNTIME" $HOST_CC_PTHREAD $HOST_CC_LIBS -o "$TMP_DIR/null_erase_dev$EXE_EXT"
"$SIDRA_BIN" --contracts=erase -e -o "$TMP_DIR/null_erase_opt.ll" "$TMP_DIR/null_erase_parity.sdr"
$CC $HOST_CC_TARGET -O2 -Wno-override-module -x ir "$TMP_DIR/null_erase_opt.ll" -x c "$TMP_DIR/forged_null_shim.c" -x none "$SIDRA_RUNTIME" $HOST_CC_PTHREAD $HOST_CC_LIBS -o "$TMP_DIR/null_erase_opt$EXE_EXT"
ERASE_DEV="$("$TMP_DIR/null_erase_dev$EXE_EXT")"
ERASE_OPT="$("$TMP_DIR/null_erase_opt$EXE_EXT")"
assert_eq "null_erase_parity_dev" "0|0" "$ERASE_DEV"
assert_eq "null_erase_parity_opt" "$ERASE_DEV" "$ERASE_OPT"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js --contracts=erase -o "$TMP_DIR/null_erase_js.mjs" "$TMP_DIR/null_erase_parity.sdr"
    ERASE_JS="$(node --input-type=module -e '
        import { pathToFileURL } from "url";
        globalThis.sdr_test_forged_null = () => null;
        await import(pathToFileURL(process.argv[1]).href);
    ' "$TMP_DIR/null_erase_js.mjs")"
    assert_eq "null_erase_parity_js" "0|0" "$ERASE_JS"
fi

# Astra PR #80 regression 3: extern data struct with Option Ptr & non-generic Ref C ABI round-trip (size, align, offset)
cat > "$TMP_DIR/opt_ptr_cstruct_shim.c" << 'EOF'
#include <stddef.h>
#include <stdint.h>
typedef struct {
    int32_t kind;
    void *p;
} SdrPacket;
int32_t sdr_test_packet_check(SdrPacket pkt) {
    int32_t sz_ok = (sizeof(SdrPacket) == 16 && offsetof(SdrPacket, p) == 8) ? 100 : 0;
    int32_t null_bit = (pkt.p == NULL) ? 10 : 20;
    return sz_ok + null_bit + pkt.kind;
}
EOF
cat > "$TMP_DIR/opt_ptr_cstruct.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr

data Ref { Empty, Full(Ptr) }

extern data Packet {
    kind: Int,
    p: Option Ptr,
}

extern data PacketRef {
    kind: Int,
    r: Ref,
}

extern noalloc "sdr_test_packet_check" def c_packet_check(pkt: Packet): Int
extern noalloc "sdr_test_packet_check" def c_packet_ref_check(pkt: PacketRef): Int

def main(): Void = {
    let a = c_packet_check(Packet { kind: 3, p: None });
    let buf = ptrAllocBytes(8);
    let b = c_packet_check(Packet { kind: 4, p: Some(buf) });
    let c = c_packet_ref_check(PacketRef { kind: 5, r: Empty });
    let d = c_packet_ref_check(PacketRef { kind: 6, r: Full(buf) });
    printLn(intToStr(a) + "|" + intToStr(b) + "|" + intToStr(c) + "|" + intToStr(d))
}
EOF
"$SIDRA_BIN" -e -o "$TMP_DIR/opt_ptr_cstruct.ll" "$TMP_DIR/opt_ptr_cstruct.sdr"
$CC $HOST_CC_TARGET -O2 -Wno-override-module -x ir "$TMP_DIR/opt_ptr_cstruct.ll" -x c "$TMP_DIR/opt_ptr_cstruct_shim.c" -x none "$SIDRA_RUNTIME" $HOST_CC_PTHREAD $HOST_CC_LIBS -o "$TMP_DIR/opt_ptr_cstruct$EXE_EXT"
assert_eq "opt_ptr_cstruct_cabi" "113|124|115|126" "$("$TMP_DIR/opt_ptr_cstruct$EXE_EXT")"

# Astra PR #80 regression 4: ptrCopyBytes/ptrByteAt null traps & source-order arg evaluation on forged C null
cat > "$TMP_DIR/null_copy_and_order.sdr" << 'EOF'
extern "sdr_test_forged_null" def getNull(): Ptr
def sideIdx(): Int = { printLn("side_eval"); 0 }
def main(): Void = {
    let _ = ptrByteAt(getNull(), sideIdx());
    ()
}
EOF
"$SIDRA_BIN" --contracts=check -e -o "$TMP_DIR/null_copy_and_order.ll" "$TMP_DIR/null_copy_and_order.sdr"
$CC $HOST_CC_TARGET -O2 -Wno-override-module -x ir "$TMP_DIR/null_copy_and_order.ll" -x c "$TMP_DIR/forged_null_shim.c" -x none "$SIDRA_RUNTIME" $HOST_CC_PTHREAD $HOST_CC_LIBS -o "$TMP_DIR/null_copy_and_order$EXE_EXT"
if "$TMP_DIR/null_copy_and_order$EXE_EXT" >"$TMP_DIR/null_order.out" 2>"$TMP_DIR/null_order.err"; then
    echo "FAIL [null_arg_order]: expected trap on ptrByteAt(getNull(), sideIdx())" >&2
    exit 1
fi
if ! grep -q "side_eval" "$TMP_DIR/null_order.out"; then
    echo "FAIL [null_arg_order]: expected second arg sideIdx() to evaluate in source order before trap" >&2
    exit 1
fi
cat > "$TMP_DIR/null_copy_src.sdr" << 'EOF'
extern "sdr_test_forged_null" def getNull(): Ptr
def main(): Void = {
    let dst = ptrAllocBytes(8);
    ptrCopyBytes(dst, 0, getNull(), 0, 4);
    ()
}
EOF
"$SIDRA_BIN" --contracts=check -e -o "$TMP_DIR/null_copy_src.ll" "$TMP_DIR/null_copy_src.sdr"
$CC $HOST_CC_TARGET -O2 -Wno-override-module -x ir "$TMP_DIR/null_copy_src.ll" -x c "$TMP_DIR/forged_null_shim.c" -x none "$SIDRA_RUNTIME" $HOST_CC_PTHREAD $HOST_CC_LIBS -o "$TMP_DIR/null_copy_src$EXE_EXT"
if "$TMP_DIR/null_copy_src$EXE_EXT" >/dev/null 2>"$TMP_DIR/null_copy_src.err"; then
    echo "FAIL [null_copy_src]: expected trap on ptrCopyBytes with forged C null src" >&2
    exit 1
fi
echo "PASS [null_copy_and_order]: ptrCopyBytes forged C null trap & source-order arg evaluation verified"
PASS=$((PASS + 1))

# Astra PR #80 regression 5: local identifier named ptrNull works normally now that ptrNull is no longer a builtin
cat > "$TMP_DIR/shadow_ptrnull_ok.sdr" << 'EOF'
use std.option.{Option, Some}
use std.str.intToStr
def main(): Void = {
    let ptrNull = (n: Int) -> n + 1;
    let opt: Option Int = Some(ptrNull(6));
    match opt { Some(v) -> printLn(intToStr(v)), _ -> () }
}
EOF
"$SIDRA_BIN" check "$TMP_DIR/shadow_ptrnull_ok.sdr" >/dev/null
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/shadow_ptrnull_ok$EXE_EXT" "$TMP_DIR/shadow_ptrnull_ok.sdr"
assert_eq "shadow_ptrnull_ok" "7" "$("$TMP_DIR/shadow_ptrnull_ok$EXE_EXT")"

# Astra PR #80 regression 6: JS ptrToInt single-eval + fail on non-null
if command -v node >/dev/null 2>&1; then
    cat > "$TMP_DIR/js_ptr_to_int.sdr" << 'EOF'
def allocWithTick(c: Cell Int): Ptr = {
    cellSet(c, cellGet(c) + 1);
    ptrAllocBytes(8)
}
def main(): Void = {
    let c = cellNew(0);
    let _ = ptrToInt(allocWithTick(c));
    ()
}
EOF
    "$SIDRA_BIN" --target js -o "$TMP_DIR/js_ptr_to_int.mjs" "$TMP_DIR/js_ptr_to_int.sdr"
    if node "$TMP_DIR/js_ptr_to_int.mjs" >/dev/null 2>"$TMP_DIR/js_ptr_to_int.err"; then
        echo "FAIL [js_ptr_to_int]: expected JS ptrToInt on non-null allocation to throw" >&2
        exit 1
    fi
    if ! grep -q "ptrToInt is not supported for non-null JS buffer pointers" "$TMP_DIR/js_ptr_to_int.err"; then
        echo "FAIL [js_ptr_to_int]: unexpected JS error message" >&2
        exit 1
    fi
    echo "PASS [js_ptr_to_int]: JS ptrToInt evaluates once and rejects non-null buffer pointers"
    PASS=$((PASS + 1))
fi

# 522. Cell expression sugar (`cell e`, `@c`, `c <- e`) + unified prefix `=>` constraints (`def (C) => ...`, `concept (C) => ...`)
cat > "$TMP_DIR/t_cell_sugar_and_prefix_cs.sdr" << 'EOF'
use std.str.intToStr
use std.map.{Map, mapNew, mapInsert, mapGet}
use std.hash.Hash

pub concept (Eq a) => MyOrd a {
    myLt: (a, a) -> Bool
}

instance MyOrd Int {
    def myLt(x, y) = x < y
}

pub def (Eq a) => same(x: a, y: a): Bool = x == y

pub def MyOrd a => minOf(x: a, y: a): a = if (myLt(x, y)) x else y

pub def (Eq k, Hash k) => lookupOr(m: Map k v, key: k, fallback: v): v = match mapGet(m, key) {
    Some(v) -> v,
    None -> fallback,
}

data Counter {
    Counter { cnt: Cell Int },
}

def bump(c: Cell Int, delta: Int): Void
    requires delta >= 0
    ensures @c == old(@c) + delta
= c <- @c + delta

def sumTo(n: Int): Int = {
    let acc = cell 0;
    let i = cell 1;
    while (@i <= n) {
        acc <- @acc + @i;
        i <- @i + 1
    };
    @acc
}

def softKwsAsVarName(in: Int, forall: Int): Int = in - forall

def main(): Void = {
    let s = sumTo(10);
    let box = Counter { cnt: cell 5 };
    bump(box.cnt, 7);
    let nested = cell (cell 42);
    let flag = cell false;
    let inv = !@flag;
    let m: Map String Int = mapNew();
    mapInsert(m, "k", 99);
    let v1 = lookupOr(m, "k", 0);
    let v2 = lookupOr(m, "miss", 7);
    let eqOk = same(3, 3) && !same(3, 4);
    let mn = minOf(8, 2);
    let cv = softKwsAsVarName(10, 3);
    printLn(
        intToStr(s) + "|" + intToStr(@box.cnt) + "|" + intToStr(@@nested) + "|"
        + (if (inv && eqOk) "ok" else "bad") + "|" + intToStr(v1) + "," + intToStr(v2)
        + "|" + intToStr(mn) + "|" + intToStr(cv)
    )
}
EOF
"$SIDRA_BIN" --contracts=check --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_cell_sugar_and_prefix_cs$EXE_EXT" "$TMP_DIR/t_cell_sugar_and_prefix_cs.sdr"
assert_eq "cell_sugar_and_prefix_constraints_native" "55|12|42|ok|99,7|2|7" "$("$TMP_DIR/t_cell_sugar_and_prefix_cs$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t_cell_sugar_and_prefix_cs.mjs" "$TMP_DIR/t_cell_sugar_and_prefix_cs.sdr"
    assert_eq "cell_sugar_and_prefix_constraints_js" "55|12|42|ok|99,7|2|7" "$(node "$TMP_DIR/t_cell_sugar_and_prefix_cs.mjs")"
fi

FMT_CELL="$("$SIDRA_BIN" fmt --stdout "$TMP_DIR/t_cell_sugar_and_prefix_cs.sdr")"
if ! printf '%s' "$FMT_CELL" | grep -q 'acc <- @acc + @i'; then
    echo "FAIL [cell_sugar_fmt]: expected 'acc <- @acc + @i' to stay compact in sidra fmt" >&2
    exit 1
fi
PASS=$((PASS + 1))

DOC_CS="$("$SIDRA_BIN" doc "$TMP_DIR/t_cell_sugar_and_prefix_cs.sdr")"
if ! printf '%s' "$DOC_CS" | grep -q 'pub def (Eq a) => same(x: a, y: a): Bool'; then
    echo "FAIL [prefix_constraints_doc]: expected 'pub def (Eq a) => same(x: a, y: a): Bool' in sidra doc, got: $DOC_CS" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/t_cell_sugar_send_reject.sdr" << 'EOF'
def main(): Void = {
    let c = cell 0;
    let _ = parTabulate(4, (i) -> @c + i);
    ()
}
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t_cell_sugar_send_reject.sdr" >/dev/null 2>&1; then
    echo "FAIL [cell_sugar_send_reject]: expected parTabulate capturing cell sugar to fail Send check" >&2
    exit 1
fi
PASS=$((PASS + 1))

# Astra review regressions for #82 and #83
cat > "$TMP_DIR/t_astra_missing_ret.sdr" << 'EOF'
pub def (Eq a) => truth(x: a) = true
def main(): Void = ()
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t_astra_missing_ret.sdr" >/dev/null 2>&1; then
    echo "FAIL [astra_p0_missing_ret]: expected prefix-constrained def without return type to fail" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/t_astra_fwd_conflict.sdr" << 'EOF'
concept Flag a { flag: a -> Bool }
keep: forall a. a -> a
def (Flag a) => keep(x: a): a = x
def main(): Void = ()
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t_astra_fwd_conflict.sdr" >/dev/null 2>&1; then
    echo "FAIL [astra_p0_fwd_conflict]: expected conflicting forward decl + inline prefix constraint to fail" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/t_astra_val_no_annot.sdr" << 'EOF'
pub def (NoSuch a) => nine = 9
def main(): Void = ()
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t_astra_val_no_annot.sdr" >/dev/null 2>&1; then
    echo "FAIL [astra_p0_val_no_annot]: expected unannotated constrained val binding to fail" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/t_astra_cell_fn_and_at.sdr" << 'EOF'
use std.str.intToStr
use sys.io.readLine

def (@)(a: Int, b: Int): Int = a * 10 + b

def main(): Void = {
    let r = cell(3);
    let c = cell (4 + 1);
    let f = exists -> exists + 1;
    let g = forall -> forall + 2;
    let in = 7;
    let lineLen = match readLine() { Some(s) -> strLen(s), None -> -1 };
    printLn(intToStr(@r) + "|" + intToStr(@c) + "|" + intToStr(1 @ 2) + "|" + intToStr(f(9)) + "|" + intToStr(g(in)) + "|" + intToStr(lineLen))
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_astra_cell_fn_and_at$EXE_EXT" "$TMP_DIR/t_astra_cell_fn_and_at.sdr"
assert_eq "astra_cell_call_crlf_exists_at" "3|5|12|10|9|1" "$(printf 'A\r\n' | "$TMP_DIR/t_astra_cell_fn_and_at$EXE_EXT")"

FMT_AT="$("$SIDRA_BIN" fmt --stdout "$TMP_DIR/t_astra_cell_fn_and_at.sdr")"
if ! printf '%s' "$FMT_AT" | grep -q '1 @ 2'; then
    echo "FAIL [astra_fmt_infix_at]: expected infix '1 @ 2' to keep spaces in sidra fmt, got: $FMT_AT" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/t_astra_doc_comp.sdr" << 'EOF'
pub concept Tag a { tag: a -> Int }
pub def (Tag (List a)) => taggedLen(xs: List a): Int = tag(xs)
EOF
DOC_COMP="$("$SIDRA_BIN" doc "$TMP_DIR/t_astra_doc_comp.sdr")"
if ! printf '%s' "$DOC_COMP" | grep -q 'Tag (List a)'; then
    echo "FAIL [astra_doc_comp_constraint]: expected 'Tag (List a)' in sidra doc, got: $DOC_COMP" >&2
    exit 1
fi
PASS=$((PASS + 1))

if "$SIDRA_BIN" check -L "$TMP_DIR" --json "$TMP_DIR/t_astra_doc_comp.sdr" >/dev/null 2>&1; then
    echo "FAIL [astra_cli_l_rejected]: expected removed -L flag to fail" >&2
    exit 1
fi
PASS=$((PASS + 1))

# Phase 2a regression: empty-file mmapOpen/mmapClose (POSIX & Windows)
cat > "$TMP_DIR/mmap_empty.sdr" << 'EOF'
use std.result.{Result, Ok, Err}
use std.str.intToStr
use sys.fs.{writeFile, mmapOpen, mmapOwnerLen, mmapClose}
use sys.env.args
use sys.io.print

def main(): Void = match args() {
    Cons(_, Cons(path, _)) -> {
        match writeFile(path, "") {
            Err(e) -> print("write_err:" + e + "\n"),
            Ok(_) -> match mmapOpen(path) {
                Err(e) -> print("open_err:" + e + "\n"),
                Ok(m) -> {
                    let n = mmapOwnerLen(m);
                    mmapClose(m);
                    print(intToStr(i64ToInt(n)) + "\n")
                },
            },
        }
    },
    _ -> print("missing_arg\n"),
}
EOF
"$SIDRA_BIN" -o "$TMP_DIR/mmap_empty" "$TMP_DIR/mmap_empty.sdr"
assert_eq "mmap_empty_file_close" "0" "$("$TMP_DIR/mmap_empty" "$TMP_DIR/empty_mmap.bin")"

# Phase 2a regression: JS extern Option Ptr / custom null-niche argument + return marshaling & undefined normalization
if command -v node >/dev/null 2>&1; then
    cat > "$TMP_DIR/js_extern_opt_ptr.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr

data MaybePtr a {
    Full { raw: a },
    Empty,
}

extern "review_echo" def echoOpt(p: Option Ptr): Option Ptr
extern "review_echo" def echoPoly(p: Option t): Option t
extern "review_undef" def retUndef(): Option Ptr
extern "review_get_fn" def getEchoFn(): Ptr
extern ptr def echoViaPtr(fp: Ptr, p: Option Ptr): Option Ptr
extern "review_echo" def echoCustom(p: MaybePtr Ptr): MaybePtr Ptr
extern "strtod" def cStrtodCheck(s: String, endptr: Option Ptr): Float

def tickNone(c: Cell Int): Option Ptr = {
    cellSet(c, cellGet(c) + 1);
    None
}

pub def runCheck(): String = {
    let buf = ptrAllocBytes(4);
    ptrSetByte(buf, 0, 71);
    let r1 = match echoOpt(None) { None -> 0, Some(_) -> 1 };
    let r2 = match echoOpt(Some(buf)) { None -> 0, Some(p) -> ptrByteAt(p, 0) };
    let r3 = match retUndef() { None -> 0, Some(_) -> 1 };
    let fp = getEchoFn();
    let r4 = match echoViaPtr(fp, None) { None -> 0, Some(_) -> 1 };
    let r5 = match echoViaPtr(fp, Some(buf)) { None -> 0, Some(p) -> ptrByteAt(p, 0) };
    let r6 = match echoCustom(Empty) { Empty -> 0, Full { raw: _ } -> 1 };
    let r7 = match echoCustom(Full { raw: buf }) { Empty -> 0, Full { raw: p } -> ptrByteAt(p, 0) };
    let emptyOpt: Option Ptr = None;
    let r8 = match echoPoly(emptyOpt) { None -> 0, Some(_) -> 1 };
    let r9 = match echoPoly(Some(buf)) { None -> 0, Some(p) -> ptrByteAt(p, 0) };
    let sc = cellNew(0);
    let f = cStrtodCheck("4.0", tickNone(sc));
    let r10 = if (f == 4.0) cellGet(sc) else -1;
    intToStr(r1) + "," + intToStr(r2) + "," + intToStr(r3) + "," + intToStr(r4) + "," + intToStr(r5) + "," + intToStr(r6) + "," + intToStr(r7) + "," + intToStr(r8) + "," + intToStr(r9) + "," + intToStr(r10)
}
EOF
    "$SIDRA_BIN" --target js --no-main -o "$TMP_DIR/js_extern_opt_ptr.mjs" "$TMP_DIR/js_extern_opt_ptr.sdr"
    JS_EXT_OUT="$(node --input-type=module -e '
        import { pathToFileURL } from "url";
        let calls = 0;
        let sawNull = 0;
        globalThis.review_echo = (p) => { calls++; if (p === null) sawNull++; return p; };
        globalThis.review_undef = () => { calls++; return undefined; };
        globalThis.review_get_fn = () => (p) => { calls++; if (p === null) sawNull++; return p; };
        const mod = await import(pathToFileURL(process.argv[1]).href);
        console.log(mod.runCheck() + "|" + calls + "|" + sawNull);
    ' "$TMP_DIR/js_extern_opt_ptr.mjs")"
    assert_eq "js_extern_opt_ptr_roundtrip" "0,71,0,0,71,0,71,0,71,1|9|4" "$JS_EXT_OUT"
fi
# Canonical module exports (`sys.gc`, `sys.ffi`) + `sidra doc` coverage (and `sys.objc` removal guard)
cat > "$TMP_DIR/t_sys_gc_ffi.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.{intToStr, i64ToStr}
use sys.gc
use sys.ffi.{ptrFromInt, toInt, ptrSize, allocBytes, sliceToString, foreignAlloc, foreignBorrowed, withForeign, withStack, fnPtrTyped, fnPtrRaw}

extern data DemoPoint {
    x: Float,
    y: Float,
}

def demoCb(self: Ptr, cmd: Ptr, pt: DemoPoint, flag: Bool): Int64 =
    if (flag) intToI64(1) else intToI64(0)

def main(): Void = {
    let h = sys.gc.pin("hello-gc");
    let valid1 = sys.gc.isValid(h);
    let raw1 = sys.gc.raw(h);
    let d1 = sys.gc.deref(h);
    let td1 = match sys.gc.tryDeref(h) {
        Some(v) -> v,
        None -> "none",
    };
    sys.gc.unpin(h);
    let valid2 = sys.gc.isValid(h);
    let td2 = match sys.gc.tryDeref(h) {
        Some(v) -> v,
        None -> "none",
    };
    sys.gc.trim();
    let live = sys.gc.heapLiveBytes();
    let ext = sys.gc.externalLiveBytes();

    let fp = fnPtrTyped(demoCb);
    let rawFp = fnPtrRaw(fp);

    let n = ptrFromInt(intToI64(0));
    let nullOk = (match n { None -> true, Some(_) -> false }) && toInt(rawFp) != intToI64(0) && ptrSize() >= 4;
    let buf = allocBytes(3);
    ptrSetByte(buf, 0, 97);
    ptrSetByte(buf, 1, 98);
    ptrSetByte(buf, 2, 99);
    let sbuf = sliceToString(buf, 3);
    let fbor = foreignBorrowed(buf);
    let borByte = withForeign(fbor, sp -> scopedPtrByteAt(sp, 0));
    let fmem = foreignAlloc(intToI64(16));
    let fb = withForeign(fmem, sp -> {
        scopedPtrSetByte(sp, 0, 42);
        scopedPtrByteAt(sp, 0)
    });
    let st = withStack(8, sp -> {
        scopedPtrSetByte(sp, 0, 77);
        scopedPtrByteAt(sp, 0)
    });

    printLn(
        (if (valid1 && !valid2 && raw1 != intToI64(0) && live >= intToI64(0) && ext >= intToI64(0)) "gc_ok" else "gc_bad")
        + "|" + d1 + "|" + td1 + "|" + td2
        + "|" + (if (nullOk && borByte == 97) "ffi_ok" else "ffi_bad") + "|" + sbuf
        + "|" + intToStr(fb) + "," + intToStr(st)
    )
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_sys_gc_ffi$EXE_EXT" "$TMP_DIR/t_sys_gc_ffi.sdr"
assert_eq "sys_gc_ffi_canonical_exports" "gc_ok|hello-gc|hello-gc|none|ffi_ok|abc|42,77" "$("$TMP_DIR/t_sys_gc_ffi$EXE_EXT")"

cat > "$TMP_DIR/t_sys_objc_removed.sdr" << 'EOF'
use sys.objc.{methodEncoding}
def main(): Void = ()
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t_sys_objc_removed.sdr" >/dev/null 2>&1; then
    echo "FAIL [sys_objc_removed]: expected 'use sys.objc' to fail after compiler ObjC removal" >&2
    exit 1
fi
if "$SIDRA_BIN" doc sys.objc >/dev/null 2>&1; then
    echo "FAIL [sys_objc_doc_removed]: expected 'sidra doc sys.objc' to fail after removal" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/t_sys_gc_noscoped_reject.sdr" << 'EOF'
use sys.gc
use sys.ffi.{withStack}
def main(): Void = {
    let _ = withStack(8, sp -> sys.gc.pin(sp));
    ()
}
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t_sys_gc_noscoped_reject.sdr" >/dev/null 2>&1; then
    echo "FAIL [sys_gc_pin_noscoped_reject]: expected sys.gc.pin(ScopedPtr) to fail NoScoped check" >&2
    exit 1
fi
PASS=$((PASS + 1))

DOC_SYS_GC="$("$SIDRA_BIN" doc sys.gc)"
for sym in "pub def (NoScoped a) => pin(" "pub def deref(" "pub def tryDeref(" "pub def unpin(" "pub def isValid(" "pub def raw(" "pub def trim(" "pub def heapLiveBytes("; do
    if ! printf '%s' "$DOC_SYS_GC" | grep -q "$sym"; then
        echo "FAIL [sys_gc_doc]: missing '$sym' in 'sidra doc sys.gc'" >&2
        exit 1
    fi
done
PASS=$((PASS + 1))

# 523. Wave 1B PR B: concept default methods, instance overlap check & Option ? operator
cat > "$TMP_DIR/t_concept_defaults.sdr" << 'EOF'
use std.str.{intToStr}

pub concept Greet a {
    greet: a -> String,
    def greetLoud(x: a): String = greet(x) + "!",
    def greetTwice(x: a): String = greetLoud(x) + " " + greetLoud(x)
}

data Person { name: String }
data Robot { id: Int }
data Box a (a)

pub instance Greet Person {
    def greet(p) = "hi " + p.name
}

pub instance Greet Robot {
    def greet(r) = "unit-" + intToStr(r.id)
    def greetLoud(r) = "BEEP " + greet(r)
}

pub instance (Greet a) => Greet (Box a) {
    def greet(b) = match b { Box(x) -> "[" + greet(x) + "]" }
}

pub concept Label a {
    def label(_: a): String = "default-label"
}

pub instance Label Int {}

def main(): Void = {
    let p = Person { name: "ada" };
    let r = Robot { id: 7 };
    let b = Box(p);
    printLn(greetLoud(p) + "|" + greetTwice(p) + "|" + greetLoud(r) + "|" + greetTwice(r) + "|" + greetLoud(b) + "|" + label(42))
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_concept_defaults$EXE_EXT" "$TMP_DIR/t_concept_defaults.sdr"
assert_eq "concept_defaults_native" "hi ada!|hi ada! hi ada!|BEEP unit-7|BEEP unit-7 BEEP unit-7|[hi ada]!|default-label" "$("$TMP_DIR/t_concept_defaults$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t_concept_defaults.mjs" "$TMP_DIR/t_concept_defaults.sdr"
    assert_eq "concept_defaults_js" "hi ada!|hi ada! hi ada!|BEEP unit-7|BEEP unit-7 BEEP unit-7|[hi ada]!|default-label" "$(node "$TMP_DIR/t_concept_defaults.mjs")"
fi

DOC_DEF="$("$SIDRA_BIN" doc "$TMP_DIR/t_concept_defaults.sdr")"
if ! printf '%s' "$DOC_DEF" | grep -q 'def greetLoud(.*(default)'; then
    echo "FAIL [concept_defaults_doc]: expected greetLoud to be marked (default) in sidra doc, got: $DOC_DEF" >&2
    exit 1
fi
PASS=$((PASS + 1))

FMT_DEF1="$("$SIDRA_BIN" fmt --stdout "$TMP_DIR/t_concept_defaults.sdr")"
printf '%s\n' "$FMT_DEF1" > "$TMP_DIR/t_concept_defaults_fmt.sdr"
FMT_DEF2="$("$SIDRA_BIN" fmt --stdout "$TMP_DIR/t_concept_defaults_fmt.sdr")"
assert_eq "concept_defaults_fmt_idempotent" "$FMT_DEF1" "$FMT_DEF2"

# Instance overlap / coherence checks
cat > "$TMP_DIR/t_overlap_dup.sdr" << 'EOF'
concept Tag a { tag: a -> Int }
instance Tag Int { def tag(x) = x }
instance Tag Int { def tag(x) = x + 1 }
def main(): Void = ()
EOF
OVERLAP_DUP_ERR="$("$SIDRA_BIN" check "$TMP_DIR/t_overlap_dup.sdr" 2>&1 || true)"
if "$SIDRA_BIN" check "$TMP_DIR/t_overlap_dup.sdr" >/dev/null 2>&1 || ! printf '%s' "$OVERLAP_DUP_ERR" | grep -q 'Overlapping instance'; then
    echo "FAIL [overlap_dup_rejected]: expected duplicate instance to fail with Overlapping instance, got: $OVERLAP_DUP_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/t_overlap_poly.sdr" << 'EOF'
data Box a (a)
concept Wrap a { unwrapVal: a -> Int }
instance Wrap (Box a) { def unwrapVal(_) = 1 }
instance Wrap (Box Int) { def unwrapVal(b) = match b { Box(x) -> x } }
def main(): Void = ()
EOF
OVERLAP_POLY_ERR="$("$SIDRA_BIN" check "$TMP_DIR/t_overlap_poly.sdr" 2>&1 || true)"
if "$SIDRA_BIN" check "$TMP_DIR/t_overlap_poly.sdr" >/dev/null 2>&1 || ! printf '%s' "$OVERLAP_POLY_ERR" | grep -q 'Overlapping instance'; then
    echo "FAIL [overlap_poly_rejected]: expected overlapping generic+concrete instance to fail, got: $OVERLAP_POLY_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/t_overlap_builtin.sdr" << 'EOF'
instance Eq Int { def eq(a, b) = false }
def main(): Void = ()
EOF
OVERLAP_BI_ERR="$("$SIDRA_BIN" check "$TMP_DIR/t_overlap_builtin.sdr" 2>&1 || true)"
if "$SIDRA_BIN" check "$TMP_DIR/t_overlap_builtin.sdr" >/dev/null 2>&1 || ! printf '%s' "$OVERLAP_BI_ERR" | grep -q 'Overlapping instance'; then
    echo "FAIL [overlap_builtin_rejected]: expected user instance overlapping builtin Eq Int to fail, got: $OVERLAP_BI_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

# Option `?` operator (chaining, eval order, while, type alias, nested Result/Option lambdas)
cat > "$TMP_DIR/t_option_try.sdr" << 'EOF'
use std.str.{intToStr}

type Maybe a = Option a

def optStr(o: Option Int): String = match o {
    Some(v) -> "Some(" + intToStr(v) + ")",
    None -> "None",
}

def bump(log: Cell String, tag: String, val: Int): Int = {
    log <- @log + tag;
    val
}

def add3(a: Int, b: Int, c: Int): Int = a + b + c

def evalOrderTest(log: Cell String, mid: Option Int): Option Int =
    Some(add3(bump(log, "A", 1), mid?, bump(log, "C", 2)))

def aliasTry(a: Maybe Int, b: Maybe Int): Maybe Int = {
    let x = a?;
    let y = b?;
    Some(x * 10 + y)
}

def whileTry(n: Int, failAt: Int): Option Int = {
    let i = cell 0;
    let sum = cell 0;
    while (@i < n) {
        let step = if (@i == failAt) None else Some(@i + 1);
        sum <- @sum + step?;
        i <- @i + 1
    };
    Some(@sum)
}

def nestedTry(opt: Option Int, res: Result Int String): Option Int = {
    let f = (r: Result Int String) -> {
        let v = r?;
        Ok(v + 100)
    };
    let a = opt?;
    let b = match f(res) {
        Ok(v) -> Some(v),
        Err(_) -> None,
    }?;
    Some(a + b)
}

def main(): Void = {
    let log1 = cell "";
    let r1 = evalOrderTest(log1, None);
    let log2 = cell "";
    let r2 = evalOrderTest(log2, Some(10));
    let a1 = aliasTry(Some(3), Some(4));
    let a2 = aliasTry(Some(3), None);
    let w1 = whileTry(4, 99);
    let w2 = whileTry(4, 2);
    let n1 = nestedTry(Some(5), Ok(7));
    let n2 = nestedTry(Some(5), Err("boom"));
    printLn(
        optStr(r1) + ":" + @log1
        + "|" + optStr(r2) + ":" + @log2
        + "|" + optStr(a1) + "," + optStr(a2)
        + "|" + optStr(w1) + "," + optStr(w2)
        + "|" + optStr(n1) + "," + optStr(n2)
    )
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_option_try$EXE_EXT" "$TMP_DIR/t_option_try.sdr"
assert_eq "option_try_native" "None:A|Some(13):AC|Some(34),None|Some(10),None|Some(112),None" "$("$TMP_DIR/t_option_try$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t_option_try.mjs" "$TMP_DIR/t_option_try.sdr"
    assert_eq "option_try_js" "None:A|Some(13):AC|Some(34),None|Some(10),None|Some(112),None" "$(node "$TMP_DIR/t_option_try.mjs")"
fi

# 55. Optional `else` on `if`, Typed Numeric Literals (`i64`/`f32` + expected-type), and Opaque Types
echo "[Test 55] Optional else on if, typed numeric literals (i64/f32 + expected-type), and pub opaque data..."

# (a) Optional `else` on `if` (single, block, dangling-else, else-if, fmt, non-Void reject)
cat > "$TMP_DIR/t_opt_else.sdr" << 'EOF'
use std.str.intToStr

def main(): Void = {
    let acc = cell 0;
    if (true) acc <- @acc + 10;
    if (false) acc <- @acc + 100;
    // Dangling else attaches to inner `if`: outer is false, so inner else must NOT run
    if (false) if (true) acc <- @acc + 1 else acc <- @acc + 2;
    // Outer true, inner false -> inner else runs (+20)
    if (true) if (false) acc <- @acc + 1 else acc <- @acc + 20;
    // Standard if / else if / else still works
    let v = if (@acc == 30) 7 else if (@acc == 10) 8 else 9;
    // if / else if without final else
    if (@acc == 99) acc <- @acc + 1 else if (@acc == 30) acc <- @acc + 5;
    printLn(intToStr(@acc) + "|" + intToStr(v))
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_opt_else$EXE_EXT" "$TMP_DIR/t_opt_else.sdr"
assert_eq "opt_else_native" "35|7" "$("$TMP_DIR/t_opt_else$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t_opt_else.mjs" "$TMP_DIR/t_opt_else.sdr"
    assert_eq "opt_else_js" "35|7" "$(node "$TMP_DIR/t_opt_else.mjs")"
fi

FMT_OPT_ELSE="$("$SIDRA_BIN" fmt --stdout "$TMP_DIR/t_opt_else.sdr")"
if ! printf '%s' "$FMT_OPT_ELSE" | grep -q 'if (true) acc <- @acc + 10;'; then
    echo "FAIL [opt_else_fmt]: unexpected sidra fmt output: $FMT_OPT_ELSE" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/t_opt_else_nonvoid.sdr" << 'EOF'
def bad(b: Bool): Int = if (b) 42
def main(): Void = ()
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t_opt_else_nonvoid.sdr" >/dev/null 2>&1; then
    echo "FAIL [opt_else_nonvoid]: expected non-Void if without else to fail typecheck" >&2
    exit 1
fi
PASS=$((PASS + 1))

# (b) Numeric literal suffixes (`i64`, `f32`) & expected-type numeric literal typing
cat > "$TMP_DIR/t_typed_lits.sdr" << 'EOF'
use std.str.{intToStr, i64ToStr, floatToStr}

data Vec2F { x: Float32, y: Float32 }

def add64(a: Int64, b: Int64): Int64 = a + b + 1
def scaleF32(v: Vec2F, s: Float32): Float32 = v.x * s + v.y
def retBig64(): Int64 = 10_000_000_000
def retSmallF32(): Float32 = 2.5

def matchI64(n: Int64): String = match n {
    0 -> "zero",
    10_000_000_000i64 -> "tenB",
    -9223372036854775808i64 -> "min64",
    _ -> "other",
}

def main(): Void = {
    let a = 100i64;
    let b = 10_000_000_000i64;
    let c = -9223372036854775808i64;
    let h = 0xFFFF_FFFF_FFFFi64;
    let x: Int64 = 5;
    let big: Int64 = 10_000_000_000;
    let f1 = 1.5f32;
    let f2 = -2.5f32;
    let f3: Float32 = 1.5;
    let sum64 = add64(x, 10) + a;
    let v = Vec2F { x: 1.5, y: 2.0 };
    let sc = scaleF32(v, 2.0) + f1 + f2 + f3 + retSmallF32();
    printLn(
        i64ToStr(sum64) + "|" + i64ToStr(b) + "|" + i64ToStr(big) + "|"
        + i64ToStr(retBig64()) + "|" + i64ToStr(c) + "|" + i64ToStr(h) + "|"
        + matchI64(0) + "," + matchI64(b) + "," + matchI64(c) + "|"
        + intToStr(f32ToInt(sc))
    )
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_typed_lits$EXE_EXT" "$TMP_DIR/t_typed_lits.sdr"
assert_eq "typed_lits_native" "116|10000000000|10000000000|10000000000|-9223372036854775808|281474976710655|zero,tenB,min64|8" "$("$TMP_DIR/t_typed_lits$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t_typed_lits.mjs" "$TMP_DIR/t_typed_lits.sdr"
    assert_eq "typed_lits_js" "116|10000000000|10000000000|10000000000|-9223372036854775808|281474976710655|zero,tenB,min64|8" "$(node "$TMP_DIR/t_typed_lits.mjs")"
fi

FMT_TYPED_LITS="$("$SIDRA_BIN" fmt --stdout "$TMP_DIR/t_typed_lits.sdr")"
if ! printf '%s' "$FMT_TYPED_LITS" | grep -q '10_000_000_000i64' || ! printf '%s' "$FMT_TYPED_LITS" | grep -q '0xFFFF_FFFF_FFFFi64' || ! printf '%s' "$FMT_TYPED_LITS" | grep -q '1.5f32'; then
    echo "FAIL [typed_lits_fmt]: expected suffixes preserved by sidra fmt, got: $FMT_TYPED_LITS" >&2
    exit 1
fi
PASS=$((PASS + 1))

if command -v z3 >/dev/null 2>&1; then
    cat > "$TMP_DIR/t_typed_lits_verify.sdr" << 'EOF'
pub verified def incBig(x: Int64): Int64
    requires x >= 0i64 && x < 10_000_000_000i64
    ensures r -> r == x + 1i64 && r > 0i64
= x + 1

def main(): Void = ()
EOF
    if ! "$SIDRA_BIN" verify "$TMP_DIR/t_typed_lits_verify.sdr" >/dev/null 2>&1; then
        echo "FAIL [typed_lits_verify]: expected sidra verify to prove Int64 literal contract" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
fi

# (c) Opaque Types (`pub opaque data Foo { ... }`)
ABS_SIDRA_OPQ="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT_OPQ="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
OPAQUE_DIR="$TMP_DIR/t_opaque_mod"
mkdir -p "$OPAQUE_DIR/src"
cat > "$OPAQUE_DIR/sidra.toml" << 'EOF'
name = "opaque_test"
version = "0.1.0"
entry = "src/main_ok.sdr"
EOF
cat > "$OPAQUE_DIR/src/secret.sdr" << 'EOF'
pub opaque data Secret : Eq {
    value: Int,
}

pub opaque data UserId(Int)

pub opaque data Token a {
    TokVal(a),
    TokEmpty,
}

pub def mkSecret(v: Int): Secret = Secret { value: v }
pub def reveal(s: Secret): Int = s.value
pub def bumpSecret(s: Secret, d: Int): Secret = match s {
    Secret { value: v } -> Secret { value: v + d },
}

pub def mkUserId(n: Int): UserId = UserId(n)
pub def userIdRaw(u: UserId): Int = match u { UserId(n) -> n }

pub def mkTok(x: a): Token a = TokVal(x)
pub def readTok(t: Token Int): Int = match t {
    TokVal(n) -> n,
    TokEmpty -> -1,
}
EOF

cat > "$OPAQUE_DIR/src/main_ok.sdr" << 'EOF'
use std.str.intToStr
use secret.{Secret, UserId, Token, mkSecret, reveal, bumpSecret, mkUserId, userIdRaw, mkTok, readTok}

def main(): Void = {
    let s1: Secret = mkSecret(10);
    let s2: Secret = bumpSecret(s1, 5);
    let eqStr = if (s1 == mkSecret(10) && !(s1 == s2)) "eq" else "neq";
    let u: UserId = mkUserId(7);
    let t: Token Int = mkTok(99);
    // Contextual keyword `opaque` can still be used as a normal identifier
    let opaque = 3;
    printLn(intToStr(reveal(s2)) + "|" + eqStr + "|" + intToStr(userIdRaw(u)) + "|" + intToStr(readTok(t)) + "|" + intToStr(opaque))
}
EOF
(cd "$OPAQUE_DIR" && "$ABS_SIDRA_OPQ" build --runtime "$ABS_RT_OPQ" -o "$OPAQUE_DIR/main_ok$EXE_EXT")
assert_eq "opaque_type_native" "15|eq|7|99|3" "$("$OPAQUE_DIR/main_ok$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    (cd "$OPAQUE_DIR" && "$ABS_SIDRA_OPQ" build --target js -o "$OPAQUE_DIR/main_ok.mjs")
    assert_eq "opaque_type_js" "15|eq|7|99|3" "$(node "$OPAQUE_DIR/main_ok.mjs")"
fi

# Negative compile-fail tests for opaque type encapsulation
cat > "$OPAQUE_DIR/src/bad_struct_ctor.sdr" << 'EOF'
use secret.{Secret}
def main(): Void = { let _ = Secret { value: 1 }; () }
EOF
cat > "$OPAQUE_DIR/src/bad_field_access.sdr" << 'EOF'
use secret.{Secret, mkSecret}
def main(): Void = { let s = mkSecret(1); let _ = s.value; () }
EOF
cat > "$OPAQUE_DIR/src/bad_pat_match.sdr" << 'EOF'
use secret.{Secret, mkSecret}
def main(): Void = { let s = mkSecret(1); let _ = match s { Secret { value: v } -> v }; () }
EOF
cat > "$OPAQUE_DIR/src/bad_tuple_ctor.sdr" << 'EOF'
use secret.{UserId}
def main(): Void = { let _ = UserId(1); () }
EOF
cat > "$OPAQUE_DIR/src/bad_sum_ctor_import.sdr" << 'EOF'
use secret.{Token, TokVal}
def main(): Void = { let _: Token Int = TokVal(1); () }
EOF
for obad_pair in \
    "bad_struct_ctor:cannot construct opaque type" \
    "bad_field_access:cannot access field" \
    "bad_pat_match:cannot pattern-match opaque type" \
    "bad_tuple_ctor:cannot access constructor of opaque type" \
    "bad_sum_ctor_import:cannot import private item"; do
    obad="${obad_pair%%:*}"
    oexp="${obad_pair#*:}"
    printf 'name = "opaque_test"\nversion = "0.1.0"\nentry = "src/%s.sdr"\n' "$obad" > "$OPAQUE_DIR/sidra.toml"
    set +e
    OERR="$(cd "$OPAQUE_DIR" && "$ABS_SIDRA_OPQ" check 2>&1)"
    ORC=$?
    set -e
    if [ "$ORC" -eq 0 ] || ! printf '%s' "$OERR" | grep -q "$oexp"; then
        echo "FAIL [opaque_reject_$obad]: expected '$oexp' error, got rc=$ORC: $OERR" >&2
        exit 1
    fi
done
PASS=$((PASS + 1))

# `sidra doc` must print `pub opaque data ...` without leaking private constructors/fields
DOC_OPAQUE="$(cd "$OPAQUE_DIR" && "$ABS_SIDRA_OPQ" doc "$OPAQUE_DIR/src/secret.sdr")"
if ! printf '%s' "$DOC_OPAQUE" | grep -q 'pub opaque data Secret' || ! printf '%s' "$DOC_OPAQUE" | grep -q 'pub opaque data Token a'; then
    echo "FAIL [opaque_doc_sig]: expected pub opaque data signatures in sidra doc, got: $DOC_OPAQUE" >&2
    exit 1
fi
if printf '%s' "$DOC_OPAQUE" | grep -q 'TokVal\|value: Int'; then
    echo "FAIL [opaque_doc_no_leak]: sidra doc leaked private constructors/fields of opaque data: $DOC_OPAQUE" >&2
    exit 1
fi
PASS=$((PASS + 1))

# 551. Wave 2C: Compiler Semantic Fixes (Astra #4, #6, #7, #8) & Wave 2B Backend Capability Contracts

# (1) Astra #4: Cell expression sugar (`cell e`, `@c`, `c <- e`) cannot be hijacked by local or top-level shadowing
cat > "$TMP_DIR/t_cell_sugar_shadow.sdr" << 'EOF'
use std.str.intToStr

def cellGet(x: Int): Int = x + 900
def cellNew(x: Int): Int = x + 800
def cellSet(a: Int, b: Int): Int = a + b + 700

def testLocalShadow(): Int = {
    let cellNew = (x: Int) -> x + 100;
    let cellGet = (x: Int) -> x + 200;
    let cellSet = (a: Int, b: Int) -> a + b + 300;
    let c = cell 10;
    c <- @c + 32;
    let shadowSum = cellNew(1) + cellGet(2) + cellSet(3, 4);
    @c * 10000 + shadowSum
}

def testTopShadow(): Int = {
    let c = cell 5;
    c <- @c * 3;
    let topSum = cellNew(1) + cellGet(2) + cellSet(3, 4);
    @c * 10000 + topSum
}

def main(): Void =
    printLn(intToStr(testLocalShadow()) + "|" + intToStr(testTopShadow()))
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_cell_sugar_shadow$EXE_EXT" "$TMP_DIR/t_cell_sugar_shadow.sdr"
assert_eq "cell_sugar_shadow_native" "420610|152410" "$("$TMP_DIR/t_cell_sugar_shadow$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t_cell_sugar_shadow.mjs" "$TMP_DIR/t_cell_sugar_shadow.sdr"
    assert_eq "cell_sugar_shadow_js" "420610|152410" "$(node "$TMP_DIR/t_cell_sugar_shadow.mjs")"
fi

# Verify `old(@c)` still works under `--contracts=check` and `sidra verify`
cat > "$TMP_DIR/t_cell_sugar_old.sdr" << 'EOF'
use std.str.intToStr

pub verified def bumpCell(c: Cell Int): Void
    requires @c >= 0 && @c < 1000
    ensures _ -> @c == old(@c) + 1
= {
    c <- @c + 1
}

def main(): Void = {
    let c = cell 41;
    bumpCell(c);
    printLn(intToStr(@c))
}
EOF
"$SIDRA_BIN" --contracts=check --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_cell_sugar_old$EXE_EXT" "$TMP_DIR/t_cell_sugar_old.sdr"
assert_eq "cell_sugar_old_contracts" "42" "$("$TMP_DIR/t_cell_sugar_old$EXE_EXT")"
if command -v z3 >/dev/null 2>&1; then
    if ! "$SIDRA_BIN" verify "$TMP_DIR/t_cell_sugar_old.sdr" >/dev/null 2>&1; then
        echo "FAIL [cell_sugar_old_verify]: expected sidra verify to prove old(@c) contract" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
fi

# (2) Astra #6: Record construction preserves source-written field evaluation order
cat > "$TMP_DIR/t_struct_eval_order.sdr" << 'EOF'
use std.result.{Result, Ok, Err}
use std.str.intToStr

data Rec { a: Int, b: Int, c: Int }

def logPush(log: Cell String, tag: String, val: Int): Int = {
    let prev = @log;
    log <- (if (prev == "") tag else prev + "," + tag);
    val
}

def stepOk(log: Cell String, tag: String, val: Int): Result Int String =
    Ok(logPush(log, tag, val))

def buildPlain(log: Cell String): Rec =
    Rec {
        c: logPush(log, "c", 30),
        b: logPush(log, "b", 20),
        a: logPush(log, "a", 10),
    }

def buildWithTry(log: Cell String): Result Rec String =
    Ok(Rec {
        c: stepOk(log, "c", 3)?,
        b: logPush(log, "b", 2),
        a: logPush(log, "a", 1),
    })

def main(): Void = {
    let log1 = cell "";
    let r1 = buildPlain(log1);
    let log2 = cell "";
    let r2s = match buildWithTry(log2) {
        Ok(r) -> intToStr(r.a) + intToStr(r.b) + intToStr(r.c),
        Err(e) -> e,
    };
    printLn(@log1 + ":" + intToStr(r1.a) + "," + intToStr(r1.b) + "," + intToStr(r1.c) + "|" + @log2 + ":" + r2s)
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_struct_eval_order$EXE_EXT" "$TMP_DIR/t_struct_eval_order.sdr"
assert_eq "struct_eval_order_native" "c,b,a:10,20,30|c,b,a:123" "$("$TMP_DIR/t_struct_eval_order$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t_struct_eval_order.mjs" "$TMP_DIR/t_struct_eval_order.sdr"
    assert_eq "struct_eval_order_js" "c,b,a:10,20,30|c,b,a:123" "$(node "$TMP_DIR/t_struct_eval_order.mjs")"
fi

# (3) Astra #7: Reject `?` inside erased `assert(...)` / `assume(...)` and contract clauses, while allowing shadowed `assert`
cat > "$TMP_DIR/t_bad_assert_try.sdr" << 'EOF'
use std.result.{Result, Ok, Err}
def gate(): Result Bool String = Err("boom")
def f(): Result Int String = {
    assert(gate()?);
    Ok(42)
}
def main(): Void = ()
EOF
cat > "$TMP_DIR/t_bad_assume_try.sdr" << 'EOF'
use std.result.{Result, Ok, Err}
def gate(): Result Bool String = Err("boom")
def f(): Result Int String = {
    assume(gate()?);
    Ok(42)
}
def main(): Void = ()
EOF
cat > "$TMP_DIR/t_bad_contract_try.sdr" << 'EOF'
use std.result.{Result, Ok, Err}
def gate(): Result Bool String = Err("boom")
def f(x: Int): Result Int String
    requires gate()?
= Ok(x)
def main(): Void = ()
EOF
for bad_try_pair in \
    "t_bad_assert_try:not allowed inside \`assert(...)\`" \
    "t_bad_assume_try:not allowed inside \`assume(...)\`" \
    "t_bad_contract_try:not allowed inside contract clauses"; do
    btf="${bad_try_pair%%:*}"
    bte="${bad_try_pair#*:}"
    set +e
    BTERR="$("$SIDRA_BIN" check "$TMP_DIR/$btf.sdr" 2>&1)"
    BTRC=$?
    set -e
    if [ "$BTRC" -eq 0 ] || ! printf '%s' "$BTERR" | grep -q "$bte"; then
        echo "FAIL [reject_$btf]: expected '$bte', got rc=$BTRC: $BTERR" >&2
        exit 1
    fi
done
PASS=$((PASS + 1))

cat > "$TMP_DIR/t_shadowed_assert_try.sdr" << 'EOF'
use std.result.{Result, Ok, Err}
def gate(ok: Bool): Result Bool String = if (ok) Ok(true) else Err("boom")
def f(ok: Bool): Result Int String = {
    let assert = (b: Bool) -> if (b) () else ();
    assert(gate(ok)?);
    Ok(42)
}
def main(): Void = {
    let s1 = match f(true) { Ok(n) -> "ok", Err(e) -> e };
    let s2 = match f(false) { Ok(_) -> "ok", Err(e) -> e };
    printLn(s1 + "|" + s2)
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_shadowed_assert_try$EXE_EXT" "$TMP_DIR/t_shadowed_assert_try.sdr"
assert_eq "shadowed_assert_try_native" "ok|boom" "$("$TMP_DIR/t_shadowed_assert_try$EXE_EXT")"

# (4) Astra #8: `?` inside `match` guards (Result + Option, early-return on Err/None, fallthrough on false, native + JS)
cat > "$TMP_DIR/t_match_guard_try.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.str.intToStr

def flagRes(x: Int): Result Bool String =
    if (x < 0) Err("neg")
    else Ok(x > 10)

def flagOpt(x: Int): Option Bool =
    if (x < 0) None
    else Some(x > 10)

def testResGuard(v: Int): Result Int String =
    match v {
        x if (flagRes(x)?) -> Ok(x * 10),
        y -> Ok(y),
    }

def testRefutableResGuard(v: Option Int): Result Int String =
    match v {
        None -> Ok(0),
        Some(x) if (flagRes(x)?) -> Ok(x * 10),
        Some(x) -> Ok(x + 1),
    }

def testOptGuard(v: Int): Option Int =
    match v {
        x if (flagOpt(x)?) -> Some(x * 10),
        y -> Some(y),
    }

def testStmtMatchGuard(v: Int): Result Int String = {
    let out = cell 0;
    match v {
        x if (flagRes(x)?) -> { out <- x * 100 },
        y -> { out <- y },
    };
    Ok(@out)
}

def fmtRes(r: Result Int String): String = match r {
    Ok(n) -> "Ok(" + intToStr(n) + ")",
    Err(e) -> "Err(" + e + ")",
}

def fmtOpt(o: Option Int): String = match o {
    Some(n) -> "Some(" + intToStr(n) + ")",
    None -> "None",
}

def main(): Void = {
    let a = fmtRes(testResGuard(20)) + "," + fmtRes(testResGuard(5)) + "," + fmtRes(testResGuard(-1));
    let b = fmtRes(testRefutableResGuard(None)) + "," + fmtRes(testRefutableResGuard(Some(20))) + "," + fmtRes(testRefutableResGuard(Some(5))) + "," + fmtRes(testRefutableResGuard(Some(-1)));
    let c = fmtOpt(testOptGuard(20)) + "," + fmtOpt(testOptGuard(5)) + "," + fmtOpt(testOptGuard(-1));
    let d = fmtRes(testStmtMatchGuard(20)) + "," + fmtRes(testStmtMatchGuard(5)) + "," + fmtRes(testStmtMatchGuard(-1));
    printLn(a + "|" + b + "|" + c + "|" + d)
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_match_guard_try$EXE_EXT" "$TMP_DIR/t_match_guard_try.sdr"
assert_eq "match_guard_try_native" "Ok(200),Ok(5),Err(neg)|Ok(0),Ok(200),Ok(6),Err(neg)|Some(200),Some(5),None|Ok(2000),Ok(5),Err(neg)" "$("$TMP_DIR/t_match_guard_try$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t_match_guard_try.mjs" "$TMP_DIR/t_match_guard_try.sdr"
    assert_eq "match_guard_try_js" "Ok(200),Ok(5),Err(neg)|Ok(0),Ok(200),Ok(6),Err(neg)|Some(200),Some(5),None|Ok(2000),Ok(5),Err(neg)" "$(node "$TMP_DIR/t_match_guard_try.mjs")"
fi

# Non-exhaustive match with `?` in guard must still be rejected
cat > "$TMP_DIR/t_match_guard_try_nonexh.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
def flagRes(x: Int): Result Bool String = Ok(x > 0)
def bad(v: Option Int): Result Int String =
    match v {
        None -> Ok(0),
        Some(x) if (flagRes(x)?) -> Ok(x),
    }
def main(): Void = ()
EOF
set +e
NGERR="$("$SIDRA_BIN" check "$TMP_DIR/t_match_guard_try_nonexh.sdr" 2>&1)"
NGRC=$?
set -e
if [ "$NGRC" -eq 0 ] || ! printf '%s' "$NGERR" | grep -q "Non-exhaustive"; then
    echo "FAIL [match_guard_try_nonexh]: expected Non-exhaustive error, got rc=$NGRC: $NGERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

# (5) Astra PR #92 P0 #2: Guard `?` fallback must preserve self-TCO on JS, Native, and WasmGC (both irrefutable & refutable)
cat > "$TMP_DIR/t_guard_try_tco.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr

def irrefLoop(n: Int, gate: Option Bool): Option Int = match n {
    0 -> Some(123),
    x if (gate?) -> Some(x),
    x -> irrefLoop(x - 1, gate),
}

def refutLoop(v: Option Int, gate: Option Bool): Option Int = match v {
    Some(0) -> Some(456),
    Some(x) if (gate?) -> Some(x),
    Some(x) -> refutLoop(Some(x - 1), gate),
    None -> Some(0),
}

def fmtOpt(o: Option Int): String = match o {
    Some(n) -> "Some(" + intToStr(n) + ")",
    None -> "None",
}

def main(): Void = {
    let a = fmtOpt(irrefLoop(20000, Some(false)));
    let b = fmtOpt(irrefLoop(20000, Some(true)));
    let c = fmtOpt(irrefLoop(20000, None));
    let d = fmtOpt(refutLoop(Some(20000), Some(false)));
    let e = fmtOpt(refutLoop(Some(20000), Some(true)));
    let f = fmtOpt(refutLoop(Some(20000), None));
    printLn(a + "," + b + "," + c + "|" + d + "," + e + "," + f)
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_guard_try_tco$EXE_EXT" "$TMP_DIR/t_guard_try_tco.sdr"
assert_eq "guard_try_tco_native" "Some(123),Some(20000),None|Some(456),Some(20000),None" "$("$TMP_DIR/t_guard_try_tco$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t_guard_try_tco.mjs" "$TMP_DIR/t_guard_try_tco.sdr"
    assert_eq "guard_try_tco_js" "Some(123),Some(20000),None|Some(456),Some(20000),None" "$(node "$TMP_DIR/t_guard_try_tco.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t_guard_try_tco_wgc.wasm" "$TMP_DIR/t_guard_try_tco.sdr"
    assert_eq "guard_try_tco_wasmgc" "Some(123),Some(20000),None|Some(456),Some(20000),None" "$(node "$TMP_DIR/t_guard_try_tco_wgc.mjs")"
fi

# (6) Astra PR #92 P1 #12: `while` `invariant` with `?` uses unshadowable `$gs$assert`/`$gs$assume`
cat > "$TMP_DIR/t_while_inv_try_shadow.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr

def assert(b: Bool): Void = {
    if (b) panic("user assert called!") else panic("user assert called!")
}

def assume(b: Bool): Void = {
    if (b) panic("user assume called!") else panic("user assume called!")
}

def g(i: Int): Option Int = Some(i)

def f(): Option Int = {
    let i = cell 0;
    while (@i < 3) invariant @i >= 0 {
        let v = g(@i)?;
        i <- v + 1
    };
    Some(@i)
}

def main(): Void = match f() {
    Some(n) -> printLn(intToStr(n)),
    None -> printLn("None"),
}
EOF
"$SIDRA_BIN" --contracts=erase --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_while_inv_erase$EXE_EXT" "$TMP_DIR/t_while_inv_try_shadow.sdr"
assert_eq "while_inv_try_shadow_erase_native" "3" "$("$TMP_DIR/t_while_inv_erase$EXE_EXT")"
"$SIDRA_BIN" --contracts=check --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_while_inv_check$EXE_EXT" "$TMP_DIR/t_while_inv_try_shadow.sdr"
assert_eq "while_inv_try_shadow_check_native" "3" "$("$TMP_DIR/t_while_inv_check$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --contracts=erase --target js -o "$TMP_DIR/t_while_inv_erase.mjs" "$TMP_DIR/t_while_inv_try_shadow.sdr"
    assert_eq "while_inv_try_shadow_erase_js" "3" "$(node "$TMP_DIR/t_while_inv_erase.mjs")"
    "$SIDRA_BIN" --contracts=check --target js -o "$TMP_DIR/t_while_inv_check.mjs" "$TMP_DIR/t_while_inv_try_shadow.sdr"
    assert_eq "while_inv_try_shadow_check_js" "3" "$(node "$TMP_DIR/t_while_inv_check.mjs")"
fi

# (7) Astra PR #92 P2: Nested lambda with `?` inside `requires`/`ensures`/`invariant`
cat > "$TMP_DIR/t_contract_lambda_try.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr

def holds(_: () -> Option Bool): Bool = true

def acceptOpt(x: Option Bool): Int
    requires holds(() -> Some(x?))
= 42

def main(): Void = printLn(intToStr(acceptOpt(Some(true))))
EOF
"$SIDRA_BIN" --contracts=check --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_contract_lambda_try$EXE_EXT" "$TMP_DIR/t_contract_lambda_try.sdr"
assert_eq "contract_lambda_try_check_native" "42" "$("$TMP_DIR/t_contract_lambda_try$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --contracts=check --target js -o "$TMP_DIR/t_contract_lambda_try.mjs" "$TMP_DIR/t_contract_lambda_try.sdr"
    assert_eq "contract_lambda_try_check_js" "42" "$(node "$TMP_DIR/t_contract_lambda_try.mjs")"
fi

# Wave 2B: Backend Capability Contracts & Node JS stdin (`sdr_pipe_read`, `foreignPtrNew`, `__conc*`)
cat > "$TMP_DIR/t_wave2b_stdin.sdr" << 'EOF'
use sys.io.{readLine, readStdinAll}

def main(): Void = {
    let l1 = match readLine() { Some(s) -> s, None -> "<eof>" };
    let l2 = match readLine() { Some(s) -> s, None -> "<eof>" };
    let rest = match readStdinAll() { Ok(s) -> s, Err(e) -> "err:" + e };
    printLn(l1 + "|" + l2 + "|" + rest)
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_wave2b_stdin$EXE_EXT" "$TMP_DIR/t_wave2b_stdin.sdr"
W2B_NATIVE_OUT="$(printf 'first line\r\nsecond line\nrest of stdin' | "$TMP_DIR/t_wave2b_stdin$EXE_EXT")"
assert_eq "wave2b_stdin_native" "first line|second line|rest of stdin" "$W2B_NATIVE_OUT"
W2B_NATIVE_EOF="$(printf '' | "$TMP_DIR/t_wave2b_stdin$EXE_EXT")"
assert_eq "wave2b_stdin_eof_native" "<eof>|<eof>|" "$W2B_NATIVE_EOF"

if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t_wave2b_stdin.mjs" "$TMP_DIR/t_wave2b_stdin.sdr"
    W2B_JS_OUT="$(printf 'first line\r\nsecond line\nrest of stdin' | node "$TMP_DIR/t_wave2b_stdin.mjs")"
    assert_eq "wave2b_stdin_js_parity" "$W2B_NATIVE_OUT" "$W2B_JS_OUT"
    W2B_JS_EOF="$(printf '' | node "$TMP_DIR/t_wave2b_stdin.mjs")"
    assert_eq "wave2b_stdin_eof_js_parity" "$W2B_NATIVE_EOF" "$W2B_JS_EOF"

    cat > "$TMP_DIR/t_wave2b_foreign_ptr.sdr" << 'EOF'
use std.str.intToStr

def fpSide: Cell Int = cellNew(0)

pub def getFpSide(): Int = cellGet(fpSide)

pub def testBorrowed(): Int = {
    let raw = ptrAllocBytes(8);
    ptrSetByte(raw, 0, 77);
    let fp = foreignPtrBorrowed(raw);
    withForeignPtr(fp, (sp) -> scopedPtrByteAt(sp, 0))
}

pub def testNonNullFin(): Int = {
    cellSet(fpSide, 0);
    let raw = ptrAllocBytes(8);
    let fin = ptrAllocBytes(8);
    let fp = foreignPtrNew(
        { cellSet(fpSide, cellGet(fpSide) + 1); raw },
        { cellSet(fpSide, cellGet(fpSide) + 10); fin },
        { cellSet(fpSide, cellGet(fpSide) + 100); intToI64(8) }
    );
    withForeignPtr(fp, (sp) -> scopedPtrByteAt(sp, 0))
}

def main(): Void = printLn(intToStr(testBorrowed()))
EOF
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t_wave2b_foreign_ptr.mjs" "$TMP_DIR/t_wave2b_foreign_ptr.sdr"
    W2B_FP_JS="$(node --input-type=module -e '
import { pathToFileURL } from "node:url";
const m = await import(pathToFileURL(process.argv[1]).href);
const ok = m.testBorrowed();
let errMsg = "";
try { m.testNonNullFin(); } catch (e) { errMsg = String(e.message || e); }
const side = m.getFpSide();
console.log(ok + "|" + side + "|" + (errMsg.includes("does not support non-null C finalizers in foreignPtrNew") ? "rejected" : errMsg));
' "$TMP_DIR/t_wave2b_foreign_ptr.mjs" | tail -n 1)"
    assert_eq "wave2b_foreign_ptr_js" "77|111|rejected" "$W2B_FP_JS"

    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t_wave2b_foreign_ptr_wgc.wasm" "$TMP_DIR/t_wave2b_foreign_ptr.sdr"
    W2B_FP_WGC="$(node --input-type=module -e '
import { pathToFileURL } from "node:url";
const m = await import(pathToFileURL(process.argv[1]).href);
const ok = m.testBorrowed();
let errMsg = "";
try { m.testNonNullFin(); } catch (e) { errMsg = String(e.message || e); }
const side = m.getFpSide();
console.log(ok + "|" + side + "|" + (errMsg.includes("does not support non-null C finalizers in foreignPtrNew") ? "rejected" : errMsg));
' "$TMP_DIR/t_wave2b_foreign_ptr_wgc.mjs" | tail -n 1)"
    assert_eq "wave2b_foreign_ptr_wasmgc" "77|111|rejected" "$W2B_FP_WGC"

    cat > "$TMP_DIR/t_wave2b_js_conc.sdr" << 'EOF'
use std.sync.{atomicNew, atomicAdd, atomicCas, atomicLoad, chanNew}
use std.task.{numCpu, spawn, sleepMs}

pub def testAtomics(): Int = {
    let a = atomicNew(5);
    let prev = atomicAdd(a, 7);
    let casOk = if (atomicCas(a, 12, 20)) 1 else 0;
    numCpu() * 1000 + prev * 100 + casOk * 10 + atomicLoad(a)
}

pub def testSpawn(): Int = {
    let _ = spawn(() -> 1);
    0
}

pub def testChan(): Int = {
    let _: Chan Int = chanNew(4);
    0
}

pub def testSleepDirect(f: () -> Int): Void = sleepMs(f())

pub def testSleepPublic(f: () -> Int): Void = sleepMs(f())

def main(): Void = ()
EOF
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t_wave2b_js_conc.mjs" "$TMP_DIR/t_wave2b_js_conc.sdr"
    W2B_CONC_JS="$(node --input-type=module -e '
import { pathToFileURL } from "node:url";
const m = await import(pathToFileURL(process.argv[1]).href);
const a = m.testAtomics();
let e1 = "", e2 = "", e3 = "", e4 = "", e5 = "", e6 = "";
let n = 0;
try { m.testSpawn(); } catch (e) { e1 = String(e.message || e); }
try { m.testChan(); } catch (e) { e2 = String(e.message || e); }
try { m.testSleepDirect(() => { n += 1; return 5; }); } catch (e) { e3 = String(e.message || e); }
try { m.testSleepPublic(() => { n += 10; return 5; }); } catch (e) { e4 = String(e.message || e); }
try { m.testSleepDirect(() => { throw new Error("cb_boom_direct"); }); } catch (e) { e5 = String(e.message || e); }
try { m.testSleepPublic(() => { throw new Error("cb_boom_public"); }); } catch (e) { e6 = String(e.message || e); }
console.log([
  a,
  e1.includes("__concTaskSpawn") ? "spawn_err" : e1,
  e2.includes("__concChanNew") ? "chan_err" : e2,
  n,
  e3.includes("__concSleepMs") ? "sleep_dir_err" : e3,
  e4.includes("__concSleepMs") ? "sleep_pub_err" : e4,
  e5.includes("cb_boom_direct") ? "cb_dir_first" : e5,
  e6.includes("cb_boom_public") ? "cb_pub_first" : e6,
].join("|"));
' "$TMP_DIR/t_wave2b_js_conc.mjs")"
    assert_eq "wave2b_js_conc_contract" "1530|spawn_err|chan_err|11|sleep_dir_err|sleep_pub_err|cb_dir_first|cb_pub_first" "$W2B_CONC_JS"
fi

# 56. Wave 2A: Stdlib Polymorphism (`std.show`, `Eq`/`Ord` containers, `std.len`, `std.control.(|>)`)
echo "[Test 56] Stdlib polymorphism: std.show, Option/Result/List/Vec Eq/Ord, std.len, std.control.(|>)..."

cat > "$TMP_DIR/t_wave2a_show.sdr" << 'EOF'
use std.show.{Show, show}
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.vec.{Vec, vecNew, vecPush}

data Tag { name: String }
instance Show Tag {
    def show(t) = "#" + t.name
}

def (Show a) => bracket(x: a): String = "<" + show(x) + ">"

def main(): Void = {
    let vEmpty: Vec Int = vecNew();
    let vNums: Vec Int = vecNew();
    vecPush(vNums, 10);
    vecPush(vNums, 20);
    vecPush(vNums, 30);

    let oNone: Option Int = None;
    let oSome: Option Int = Some(42);
    let rOk: Result Int String = Ok(7);
    let rErr: Result Int String = Err("oops");
    let lEmpty: List Int = [];
    let lNested: List (Option (Int, String)) = [Some((1, "a")), None, Some((2, "b"))];
    let f32v: Float32 = 1.5f32;
    let i64v: Int64 = 10_000_000_000i64;

    printLn(
        show(-42) + "|" + show(i64v) + "|" + show(3.5) + "|" + show(f32v) + "|"
        + show(true) + "," + show(false) + "|" + show('Z') + "|" + show("hi") + "|" + show(()) + "|"
        + show(oNone) + "," + show(oSome) + "|" + show(rOk) + "," + show(rErr) + "|"
        + show(lEmpty) + "," + show([1, 2, 3]) + "|"
        + show(vEmpty) + "," + show(vNums) + "|"
        + show((9, "ok")) + "|" + show(lNested) + "|" + bracket(Tag { name: "sidra" })
    )
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_wave2a_show$EXE_EXT" "$TMP_DIR/t_wave2a_show.sdr"
EXPECTED_SHOW="-42|10000000000|3.5|1.5|true,false|Z|hi|()|None,Some(42)|Ok(7),Err(oops)|[],[1, 2, 3]|[],[10, 20, 30]|(9, ok)|[Some((1, a)), None, Some((2, b))]|<#sidra>"
assert_eq "wave2a_show_native" "$EXPECTED_SHOW" "$("$TMP_DIR/t_wave2a_show$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t_wave2a_show.mjs" "$TMP_DIR/t_wave2a_show.sdr"
    assert_eq "wave2a_show_js" "$EXPECTED_SHOW" "$(node "$TMP_DIR/t_wave2a_show.mjs")"
fi

DOC_SHOW="$("$SIDRA_BIN" doc std.show)"
if ! printf '%s' "$DOC_SHOW" | grep -q 'pub concept Show a' || ! printf '%s' "$DOC_SHOW" | grep -q 'instance (Show a) => Show (Vec a)'; then
    echo "FAIL [wave2a_doc_show]: unexpected sidra doc std.show output: $DOC_SHOW" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/t_wave2a_eq_ord.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.list.*
use std.vec.{Vec, vecNew, vecPush}
use std.show.{show}

def b(x: Bool): String = if (x) "1" else "0"

def main(): Void = {
    let o0: Option Int = None;
    let o1: Option Int = Some(1);
    let o2: Option Int = Some(2);
    let optChecks = b(o0 == None) + b(o0 != o1) + b(o1 == Some(1)) + b(o0 < o1) + b(o1 < o2) + b(o2 > o1) + b(o1 <= Some(1));

    let r1: Result Int String = Ok(1);
    let r2: Result Int String = Ok(2);
    let e1: Result Int String = Err("a");
    let e2: Result Int String = Err("b");
    let resChecks = b(r1 == Ok(1)) + b(r1 != r2) + b(r1 != e1) + b(r1 < r2) + b(r2 < e1) + b(e1 < e2) + b(e2 > r1);

    let l0: List Int = [];
    let l1: List Int = [1, 2];
    let l2: List Int = [1, 2, 0];
    let l3: List Int = [1, 3];
    let listChecks = b(l0 == []) + b(l1 == [1, 2]) + b(l1 != l2) + b(l0 < l1) + b(l1 < l2) + b(l2 < l3) + b([Some(1), None] < [Some(1), Some(0)]);

    let v0: Vec Int = vecNew();
    let v1: Vec Int = vecNew();
    vecPush(v1, 1); vecPush(v1, 2);
    let v1b: Vec Int = vecNew();
    vecPush(v1b, 1); vecPush(v1b, 2);
    let v2: Vec Int = vecNew();
    vecPush(v2, 1); vecPush(v2, 2); vecPush(v2, 0);
    let v3: Vec Int = vecNew();
    vecPush(v3, 1); vecPush(v3, 3);
    let vecChecks = b(v0 == vecNew()) + b(v1 == v1b) + b(v1 != v2) + b(v0 < v1) + b(v1 < v2) + b(v2 < v3) + b(compare(v1, v1b) == 0);

    printLn(optChecks + "|" + resChecks + "|" + listChecks + "|" + vecChecks + "|" + show(compare(o0, o1)))
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_wave2a_eq_ord$EXE_EXT" "$TMP_DIR/t_wave2a_eq_ord.sdr"
assert_eq "wave2a_eq_ord_native" "1111111|1111111|1111111|1111111|-1" "$("$TMP_DIR/t_wave2a_eq_ord$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t_wave2a_eq_ord.mjs" "$TMP_DIR/t_wave2a_eq_ord.sdr"
    assert_eq "wave2a_eq_ord_js" "1111111|1111111|1111111|1111111|-1" "$(node "$TMP_DIR/t_wave2a_eq_ord.mjs")"
fi

cat > "$TMP_DIR/t_wave2a_len_pipe.sdr" << 'EOF'
use std.len.{Len, len, isEmpty}
use std.control.{(|>)}
use std.show.{show}
use std.vec.{Vec, vecNew, vecPush}
use std.map.{Map, mapNew, mapInsert}

def (Len c) => describeLen(x: c): String =
    show(len(x)) + ":" + show(isEmpty(x))

def main(): Void = {
    let s0 = "";
    let s1 = "hello";
    let ma0: MutArray Int = arrayNew(0, 0);
    let ma1: MutArray Int = arrayNew(3, 9);
    let ia0: ImmArray Int = arrayFreeze(arrayNew(0, 0));
    let ia1: ImmArray Int = arrayFreeze(arrayNew(2, 7));
    let l0: List Int = [];
    let l1: List Int = [10, 20, 30, 40];
    let v0: Vec Int = vecNew();
    let v1: Vec Int = vecNew();
    vecPush(v1, 1); vecPush(v1, 2);
    let m0: Map String Int = mapNew();
    let m1: Map String Int = mapNew();
    let _ = mapInsert(m1, "k", 1);

    let piped = 5 |> ((x) -> x * 3) |> ((x) -> x + 1) |> show;

    printLn(
        describeLen(s0) + "," + describeLen(s1) + "|"
        + describeLen(ma0) + "," + describeLen(ma1) + "|"
        + describeLen(ia0) + "," + describeLen(ia1) + "|"
        + describeLen(l0) + "," + describeLen(l1) + "|"
        + describeLen(v0) + "," + describeLen(v1) + "|"
        + describeLen(m0) + "," + describeLen(m1) + "|"
        + piped
    )
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_wave2a_len_pipe$EXE_EXT" "$TMP_DIR/t_wave2a_len_pipe.sdr"
EXPECTED_LEN="0:true,5:false|0:true,3:false|0:true,2:false|0:true,4:false|0:true,2:false|0:true,1:false|16"
assert_eq "wave2a_len_pipe_native" "$EXPECTED_LEN" "$("$TMP_DIR/t_wave2a_len_pipe$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t_wave2a_len_pipe.mjs" "$TMP_DIR/t_wave2a_len_pipe.sdr"
    assert_eq "wave2a_len_pipe_js" "$EXPECTED_LEN" "$(node "$TMP_DIR/t_wave2a_len_pipe.mjs")"
fi

DOC_LEN="$("$SIDRA_BIN" doc std.control)"
if ! printf '%s' "$DOC_LEN" | grep -q 'pub concept Len c' || ! printf '%s' "$DOC_LEN" | grep -q 'def isEmpty(.*(default)'; then
    echo "FAIL [wave2a_doc_len]: unexpected sidra doc std.control output: $DOC_LEN" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/t_wave2a_nan_nul.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.list.*
use std.vec.{Vec, vecNew, vecPush}
use std.show.{show}

def b(x: Bool): String = if (x) "1" else "0"

def main(): Void = {
    let nan64: Float = 0.0 / 0.0;
    let nan32: Float32 = 0.0f32 / 0.0f32;
    let one32: Float32 = 1.0f32;

    // Direct Float/Float32 total-order compare with NaN
    let f64Cmp = show(compare(nan64, 1.0)) + "," + show(compare(1.0, nan64)) + "," + show(compare(nan64, nan64));
    let f32Cmp = show(compare(nan32, one32)) + "," + show(compare(one32, nan32)) + "," + show(compare(nan32, nan32));

    // Container Ord with NaN (antisymmetric: a > b iff b < a, NaN == NaN -> 0)
    let oNan: Option Float = Some(nan64);
    let oOne: Option Float = Some(1.0);
    let optNan = show(compare(oNan, oOne)) + "," + show(compare(oOne, oNan)) + "," + show(compare(oNan, Some(nan64)))
        + "," + b(oNan > oOne) + b(oOne > oNan) + b(oOne < oNan);

    let rNan: Result Float String = Ok(nan64);
    let rOne: Result Float String = Ok(1.0);
    let resNan = show(compare(rNan, rOne)) + "," + show(compare(rOne, rNan)) + "," + show(compare(rNan, Ok(nan64)));

    // Equal-prefix List and Vec ending in NaN
    let lNan: List Float = [1.0, 2.0, nan64];
    let lFin: List Float = [1.0, 2.0, 3.0];
    let listNan = show(compare(lNan, lFin)) + "," + show(compare(lFin, lNan)) + "," + show(compare(lNan, [1.0, 2.0, nan64]));

    let vNan: Vec Float = vecNew();
    vecPush(vNan, 1.0); vecPush(vNan, nan64);
    let vFin: Vec Float = vecNew();
    vecPush(vFin, 1.0); vecPush(vFin, 3.0);
    let vNan2: Vec Float = vecNew();
    vecPush(vNan2, 1.0); vecPush(vNan2, nan64);
    let vecNan = show(compare(vNan, vFin)) + "," + show(compare(vFin, vNan)) + "," + show(compare(vNan, vNan2));

    // Show Char: NUL -> "\0" (len 2), newline -> len 1 byte 10, ASCII 'A' -> "A" (len 1)
    let sNul = show(intToChar(0));
    let sNl = show('\n');
    let sA = show('A');
    let charRes = sNul + ":" + show(strLen(sNul)) + ":" + b(sNul == "\\0")
        + "," + show(strLen(sNl)) + ":" + show(strByteAt(sNl, 0))
        + "," + sA + ":" + show(strLen(sA));

    printLn(f64Cmp + "|" + f32Cmp + "|" + optNan + "|" + resNan + "|" + listNan + "|" + vecNan + "|" + charRes)
}
EOF
EXPECTED_NAN_NUL='1,-1,0|1,-1,0|1,-1,0,101|1,-1,0|1,-1,0|1,-1,0|\0:2:1,1:10,A:1'
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_wave2a_nan_nul$EXE_EXT" "$TMP_DIR/t_wave2a_nan_nul.sdr"
assert_eq "wave2a_nan_nul_native" "$EXPECTED_NAN_NUL" "$("$TMP_DIR/t_wave2a_nan_nul$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t_wave2a_nan_nul.mjs" "$TMP_DIR/t_wave2a_nan_nul.sdr"
    assert_eq "wave2a_nan_nul_js" "$EXPECTED_NAN_NUL" "$(node "$TMP_DIR/t_wave2a_nan_nul.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t_wave2a_nan_nul_wgc.wasm" "$TMP_DIR/t_wave2a_nan_nul.sdr"
    assert_eq "wave2a_nan_nul_wasmgc" "$EXPECTED_NAN_NUL" "$(node "$TMP_DIR/t_wave2a_nan_nul_wgc.mjs")"
fi

# 58. Wave 1B Astra review regressions (#85/#86/#88)
# (1) Int64 hex/radix masks in expressions & patterns + bidirectional numeric literals (native / JS / WasmGC)
cat > "$TMP_DIR/w1b_int64_hex_bidir.sdr" << 'EOF'
use std.str.{intToStr, i64ToStr}

data Box a { value: a }

def ltI64(x: Int64): Bool = 1 < x
def addI64(x: Int64): Int64 = 1 + x
def mkBox(): Box Int64 = Box { value: 6 }
def mkOpt(): Option Int64 = Some(4000000000)

def matchI64(x: Int64): Int = match x {
    0x7fffffff -> 1,
    0x80000000 -> 2,
    0xffffffff -> 3,
    4000000000 -> 4,
    _ -> 0,
}

def matchI32(x: Int32): Int = match x {
    0x7fffffff -> 1,
    -2147483648 -> 2,
    -1 -> 3,
    _ -> 0,
}

def main(): Void = {
    let a: Int64 = 0xffffffff;
    let b: Int64 = 0xffffffffi64;
    let c: Int64 = 0x80000000;
    let d: Int64 = 0x7fffffff;
    let e: Int = 0xffffffff;
    let f: Int = 0x80000000;
    let bx = mkBox();
    let ov = match mkOpt() { Some(v) -> v, None -> 0i64 };
    printLn(
        i64ToStr(a) + "|" + i64ToStr(b) + "|" + i64ToStr(c) + "|" + i64ToStr(d)
        + "|" + intToStr(e) + "|" + intToStr(f)
        + "|" + intToStr(matchI64(0x7fffffffi64)) + intToStr(matchI64(0x80000000i64))
        + intToStr(matchI64(0xffffffffi64)) + intToStr(matchI64(4000000000i64))
        + "|" + intToStr(matchI32(2147483647i32)) + intToStr(matchI32(-2147483648i32)) + intToStr(matchI32(-1i32))
        + "|" + (if (ltI64(2i64)) "T" else "F")
        + "|" + i64ToStr(addI64(41i64))
        + "|" + i64ToStr(bx.value)
        + "|" + i64ToStr(ov)
    )
}
EOF
W1B_EXP="4294967295|4294967295|2147483648|2147483647|4294967295|2147483648|1234|123|T|42|6|4000000000"
"$SIDRA_BIN" "$TMP_DIR/w1b_int64_hex_bidir.sdr" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/w1b_int64_hex_bidir$EXE_EXT"
assert_eq "w1b_int64_hex_bidir_native" "$W1B_EXP" "$("$TMP_DIR/w1b_int64_hex_bidir$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js "$TMP_DIR/w1b_int64_hex_bidir.sdr" -o "$TMP_DIR/w1b_int64_hex_bidir.mjs"
    assert_eq "w1b_int64_hex_bidir_js" "$W1B_EXP" "$(node "$TMP_DIR/w1b_int64_hex_bidir.mjs")"
    "$SIDRA_BIN" --target wasm-gc "$TMP_DIR/w1b_int64_hex_bidir.sdr" -o "$TMP_DIR/w1b_int64_hex_bidir_wgc.wasm"
    assert_eq "w1b_int64_hex_bidir_wasmgc" "$W1B_EXP" "$(node "$TMP_DIR/w1b_int64_hex_bidir_wgc.mjs")"
fi

# Out-of-range integer pattern in 32-bit Int32 context must still be rejected
cat > "$TMP_DIR/w1b_bad_int_pat.sdr" << 'EOF'
def f(x: Int32): Int = match x { 4000000000 -> 1, _ -> 0 }
def main(): Void = ()
EOF
if "$SIDRA_BIN" check "$TMP_DIR/w1b_bad_int_pat.sdr" >/dev/null 2>&1; then
    echo "FAIL [w1b_bad_int_pat]: expected out-of-range Int pattern to be rejected" >&2
    exit 1
fi
PASS=$((PASS + 1))

# (2) Concept default method lexical visibility for pub opaque data (pass inherited, reject override)
ABS_SIDRA_W1B="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT_W1B="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
W1B_OPQ_DIR="$TMP_DIR/w1b_opaque_default"
mkdir -p "$W1B_OPQ_DIR/src"
cat > "$W1B_OPQ_DIR/sidra.toml" << 'EOF'
name = "w1b_opaque_default"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$W1B_OPQ_DIR/src/api.sdr" << 'EOF'
pub opaque data Secret { value: Int }
pub def create(v: Int): Secret = Secret { value: v }
pub concept Measure a {
    def weight(x: a, s: Secret): Int = match s { Secret { value: v } -> v }
}
EOF
cat > "$W1B_OPQ_DIR/src/main.sdr" << 'EOF'
use std.str.intToStr
use api.{Measure, weight, create}
data Packet(Int)
instance Measure Packet
def main(): Void = printLn(intToStr(weight(Packet(0), create(42))))
EOF
(cd "$W1B_OPQ_DIR" && "$ABS_SIDRA_W1B" build --runtime "$ABS_RT_W1B" -o "$W1B_OPQ_DIR/main$EXE_EXT")
assert_eq "w1b_opaque_concept_default" "42" "$("$W1B_OPQ_DIR/main$EXE_EXT")"
cat > "$W1B_OPQ_DIR/src/bad_override.sdr" << 'EOF'
use api.{Measure, weight, create, Secret}
data Packet(Int)
instance Measure Packet {
    def weight(x: Packet, s: Secret): Int = match s { Secret { value: v } -> v + 1 }
}
def main(): Void = ()
EOF
printf 'name = "w1b_opaque_default"\nversion = "0.1.0"\nentry = "src/bad_override.sdr"\n' > "$W1B_OPQ_DIR/sidra.toml"
if (cd "$W1B_OPQ_DIR" && "$ABS_SIDRA_W1B" check >/dev/null 2>&1); then
    echo "FAIL [w1b_opaque_override_reject]: expected explicit override matching opaque type to be rejected" >&2
    exit 1
fi
PASS=$((PASS + 1))

# (3) Type alias declaration order for `?` on Option
cat > "$TMP_DIR/w1b_alias_order_try.sdr" << 'EOF'
use std.str.intToStr
type B a = A a
type A a = Option a
def f(x: B Int): B Int = {
    let y = x?;
    Some(y + 1)
}
def main(): Void = match f(Some(41)) {
    Some(n) -> printLn(intToStr(n)),
    None -> printLn("none"),
}
EOF
"$SIDRA_BIN" "$TMP_DIR/w1b_alias_order_try.sdr" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/w1b_alias_order_try$EXE_EXT"
assert_eq "w1b_alias_order_try" "42" "$("$TMP_DIR/w1b_alias_order_try$EXE_EXT")"

# (4) FunDep coherence check rejects conflicting instances
cat > "$TMP_DIR/w1b_fundep_conflict.sdr" << 'EOF'
concept Pick a b | a -> b {
    pick: a -> b
}
instance Pick Int String {
    def pick(x: Int): String = "hi"
}
instance Pick Int Bool {
    def pick(x: Int): Bool = true
}
def main(): Void = ()
EOF
set +e
FD_ERR="$("$SIDRA_BIN" check "$TMP_DIR/w1b_fundep_conflict.sdr" 2>&1)"
FD_RC=$?
set -e
if [ "$FD_RC" -eq 0 ] || ! printf '%s' "$FD_ERR" | grep -q "Functional dependency conflict"; then
    echo "FAIL [w1b_fundep_conflict]: expected FunDep conflict error, got rc=$FD_RC: $FD_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

# (5) First-class use of compile-time sys.ffi.fnPtrTyped intrinsic rejected at compile time
cat > "$TMP_DIR/w1b_fnptr_first_class.sdr" << 'EOF'
use sys.ffi.{fnPtrTyped}
def foo(x: Int): Int = x
def app(f: (Int -> Int) -> CFnPtr (Int -> Int)): CFnPtr (Int -> Int) = f(foo)
def main(): Void = { let _ = app(fnPtrTyped); () }
EOF
set +e
FNPTR_ERR="$("$SIDRA_BIN" check "$TMP_DIR/w1b_fnptr_first_class.sdr" 2>&1)"
FNPTR_RC=$?
set -e
if [ "$FNPTR_RC" -eq 0 ] || ! printf '%s' "$FNPTR_ERR" | grep -q "cannot be used as a first-class value"; then
    echo "FAIL [w1b_fnptr_first_class]: expected first-class intrinsic error, got rc=$FNPTR_RC: $FNPTR_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

# (6) JS `.d.ts` emission brands pub opaque data without leaking private layout
cat > "$TMP_DIR/w1b_opaque_dts.sdr" << 'EOF'
data PrivateInner { secretNum: Int }
pub opaque data Secret { inner: PrivateInner }
pub opaque data Vault a { item: a }
pub def create(v: Int): Secret = Secret { inner: PrivateInner { secretNum: v } }
pub def wrap(v: Int): Vault Int = Vault { item: v }
EOF
"$SIDRA_BIN" --target js "$TMP_DIR/w1b_opaque_dts.sdr" -o "$TMP_DIR/w1b_opaque_dts.mjs"
if ! grep -q 'readonly __opaque: "Secret"' "$TMP_DIR/w1b_opaque_dts.d.ts" \
    || ! grep -q 'readonly __opaque: "Vault"; readonly __typeParams?: \[a\]' "$TMP_DIR/w1b_opaque_dts.d.ts"; then
    echo "FAIL [w1b_opaque_dts_brand]: expected opaque branded types in .d.ts" >&2
    cat "$TMP_DIR/w1b_opaque_dts.d.ts" >&2
    exit 1
fi
if grep -q 'PrivateInner\|secretNum\|readonly \$:' "$TMP_DIR/w1b_opaque_dts.d.ts"; then
    echo "FAIL [w1b_opaque_dts_no_leak]: .d.ts leaked private opaque layout" >&2
    cat "$TMP_DIR/w1b_opaque_dts.d.ts" >&2
    exit 1
fi
PASS=$((PASS + 1))

# ============================================================================
# Web Framework Prereqs: D1 (Irrefutable Param Patterns), D2 (Generic Decode A1), D3 (sys.net)
# ============================================================================

# 59. D1 Irrefutable parameter pattern destructuring & concept method pattern checks
cat > "$TMP_DIR/d1_param_patterns.sdr" << 'EOF'
use std.str.intToStr

pub data Path a (a)
pub data Json a (a)
pub data CreateUserReq { name: String, age: Int }
pub data Point { x: Int, y: Int }
pub data Inner (Int, Int)
pub data Outer (Inner, Point)
pub data Marker { Ready }

pub concept Score a {
    def score(x: a): Int,
    def scorePair(p: (a, Int)): Int = match p { (v, k) -> score(v) + k }
}

pub instance Score Point {
    def score(Point { x, y }) = x * 10 + y
}

pub def getUser(Path(uid): Path Int, Json(CreateUserReq { name, age }): Json CreateUserReq): String =
    name + "#" + intToStr(uid) + ":" + intToStr(age)

pub def normSq(Point { x, y }: Point): Int
    requires x >= 0 && y >= 0
    ensures res -> res >= 0
= x * x + y * y

pub def swap((a, b): (Int, String)): (String, Int) = (b, a)

pub def deep(Outer(Inner(x, _), Point { x: px, y }): Outer, _: Int): Int = x + px + y

pub def ignoreMarker(Ready(): Marker): Int = 0

pub def main(): Void = {
    let s1 = getUser(Path(7), Json(CreateUserReq { name: "ada", age: 36 }));
    let n = normSq(Point { x: 3, y: 4 });
    let (swS, swN) = swap((9, "hi"));
    let d = deep(Outer(Inner(10, 999), Point { x: 20, y: 30 }), 123);
    let sc = score(Point { x: 4, y: 5 });
    let mk = ignoreMarker(Ready);
    let lam1 = (Path(a): Path Int, Point { x, y }: Point) -> a + x + y;
    let lam2 = ((u, v)) -> u * v;
    let r = lam1(Path(1), Point { x: 2, y: 3 }) + lam2((4, 5)) + mk;
    printLn(s1 + "|" + intToStr(n) + "|" + swS + ":" + intToStr(swN) + "|" + intToStr(d) + "|" + intToStr(sc) + "|" + intToStr(r))
}
EOF
D1_EXPECTED="ada#7:36|25|hi:9|60|45|26"
"$SIDRA_BIN" check "$TMP_DIR/d1_param_patterns.sdr" >/dev/null
"$SIDRA_BIN" --contracts=check --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/d1_param_patterns$EXE_EXT" "$TMP_DIR/d1_param_patterns.sdr"
assert_eq "d1_param_patterns_native" "$D1_EXPECTED" "$("$TMP_DIR/d1_param_patterns$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --contracts=check --target js -o "$TMP_DIR/d1_param_patterns_js.mjs" "$TMP_DIR/d1_param_patterns.sdr"
    assert_eq "d1_param_patterns_js" "$D1_EXPECTED" "$(node "$TMP_DIR/d1_param_patterns_js.mjs")"
    "$SIDRA_BIN" --contracts=check --target wasm-gc -o "$TMP_DIR/d1_param_patterns_gc.wasm" "$TMP_DIR/d1_param_patterns.sdr"
    assert_eq "d1_param_patterns_wasmgc" "$D1_EXPECTED" "$(node "$TMP_DIR/d1_param_patterns_gc.mjs")"
fi
# sidra fmt formatting & idempotency
D1_FMT1="$("$SIDRA_BIN" fmt --stdout "$TMP_DIR/d1_param_patterns.sdr")"
printf '%s' "$D1_FMT1" > "$TMP_DIR/d1_param_patterns_fmt1.sdr"
D1_FMT2="$("$SIDRA_BIN" fmt --stdout "$TMP_DIR/d1_param_patterns_fmt1.sdr")"
if [ "$D1_FMT1" != "$D1_FMT2" ]; then
    echo "FAIL [d1_fmt_idempotent]: fmt output not idempotent" >&2
    exit 1
fi
if ! printf '%s' "$D1_FMT1" | grep -q 'def getUser(Path(uid): Path Int, Json(CreateUserReq { name, age }): Json CreateUserReq): String =' \
    || ! printf '%s' "$D1_FMT1" | grep -q 'def swap((a, b): (Int, String)): (String, Int) ='; then
    echo "FAIL [d1_fmt_spacing]: unexpected formatted parameter patterns:" >&2
    printf '%s\n' "$D1_FMT1" >&2
    exit 1
fi
PASS=$((PASS + 1))

# sidra doc renders pattern parameters cleanly without synthetic `$pat$`, preserving `Ready(): Marker`
D1_DOC="$("$SIDRA_BIN" doc "$TMP_DIR/d1_param_patterns.sdr")"
if ! printf '%s' "$D1_DOC" | grep -q 'pub def getUser(Path(uid): Path Int, Json(CreateUserReq { name, age }): Json CreateUserReq): String' \
    || ! printf '%s' "$D1_DOC" | grep -q 'pub def normSq(Point { x, y }: Point): Int' \
    || ! printf '%s' "$D1_DOC" | grep -q 'pub def swap((a, b): (Int, String)): (String, Int)' \
    || ! printf '%s' "$D1_DOC" | grep -q 'pub def ignoreMarker(Ready(): Marker): Int' \
    || printf '%s' "$D1_DOC" | grep -q '\$pat\$'; then
    echo "FAIL [d1_doc_params]: unexpected sidra doc output:" >&2
    printf '%s\n' "$D1_DOC" >&2
    exit 1
fi
PASS=$((PASS + 1))

# D1 (1b): `ensures x -> x == 7` with destructured `Box(x): Box` must trap across native, JS, and wasm-gc (P1 #1)
cat > "$TMP_DIR/d1_ensures_shadow_pat.sdr" << 'EOF'
data Box (Int)
def value(Box(x): Box): Int
    requires x == 7
    ensures x -> x == 7
= 0
def main(): Void = { let _ = value(Box(7)); () }
EOF
cat > "$TMP_DIR/d1_ensures_shadow_plain.sdr" << 'EOF'
def valuePlain(x: Int): Int
    requires x == 7
    ensures x -> x == 7
= 0
def main(): Void = { let _ = valuePlain(7); () }
EOF
cat > "$TMP_DIR/d1_ensures_shadow_ok.sdr" << 'EOF'
use std.str.intToStr
data Box (Int)
def valueOk(Box(x): Box): Int
    requires x == 7
    ensures x -> x == 0
= 0
def main(): Void = printLn(intToStr(valueOk(Box(7))))
EOF
"$SIDRA_BIN" --contracts=check --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/d1_ensures_shadow_pat$EXE_EXT" "$TMP_DIR/d1_ensures_shadow_pat.sdr"
"$SIDRA_BIN" --contracts=check --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/d1_ensures_shadow_plain$EXE_EXT" "$TMP_DIR/d1_ensures_shadow_plain.sdr"
"$SIDRA_BIN" --contracts=check --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/d1_ensures_shadow_ok$EXE_EXT" "$TMP_DIR/d1_ensures_shadow_ok.sdr"
assert_eq "d1_ensures_shadow_ok_native" "0" "$("$TMP_DIR/d1_ensures_shadow_ok$EXE_EXT")"
if "$TMP_DIR/d1_ensures_shadow_pat$EXE_EXT" >/dev/null 2>&1; then
    echo "FAIL [d1_ensures_shadow_pat_native]: expected ensures postcondition violation trap" >&2
    exit 1
fi
if "$TMP_DIR/d1_ensures_shadow_plain$EXE_EXT" >/dev/null 2>&1; then
    echo "FAIL [d1_ensures_shadow_plain_native]: expected plain-param control postcondition violation trap" >&2
    exit 1
fi
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --contracts=check --target js -o "$TMP_DIR/d1_ensures_shadow_pat_js.mjs" "$TMP_DIR/d1_ensures_shadow_pat.sdr"
    "$SIDRA_BIN" --contracts=check --target js -o "$TMP_DIR/d1_ensures_shadow_plain_js.mjs" "$TMP_DIR/d1_ensures_shadow_plain.sdr"
    "$SIDRA_BIN" --contracts=check --target js -o "$TMP_DIR/d1_ensures_shadow_ok_js.mjs" "$TMP_DIR/d1_ensures_shadow_ok.sdr"
    assert_eq "d1_ensures_shadow_ok_js" "0" "$(node "$TMP_DIR/d1_ensures_shadow_ok_js.mjs")"
    if node "$TMP_DIR/d1_ensures_shadow_pat_js.mjs" >/dev/null 2>&1; then
        echo "FAIL [d1_ensures_shadow_pat_js]: expected JS ensures violation trap" >&2
        exit 1
    fi
    if node "$TMP_DIR/d1_ensures_shadow_plain_js.mjs" >/dev/null 2>&1; then
        echo "FAIL [d1_ensures_shadow_plain_js]: expected JS plain-param control ensures violation trap" >&2
        exit 1
    fi
    "$SIDRA_BIN" --contracts=check --target wasm-gc -o "$TMP_DIR/d1_ensures_shadow_pat_gc.wasm" "$TMP_DIR/d1_ensures_shadow_pat.sdr"
    "$SIDRA_BIN" --contracts=check --target wasm-gc -o "$TMP_DIR/d1_ensures_shadow_plain_gc.wasm" "$TMP_DIR/d1_ensures_shadow_plain.sdr"
    "$SIDRA_BIN" --contracts=check --target wasm-gc -o "$TMP_DIR/d1_ensures_shadow_ok_gc.wasm" "$TMP_DIR/d1_ensures_shadow_ok.sdr"
    assert_eq "d1_ensures_shadow_ok_wasmgc" "0" "$(node "$TMP_DIR/d1_ensures_shadow_ok_gc.mjs")"
    if node "$TMP_DIR/d1_ensures_shadow_pat_gc.mjs" >/dev/null 2>&1; then
        echo "FAIL [d1_ensures_shadow_pat_wasmgc]: expected wasm-gc ensures violation trap" >&2
        exit 1
    fi
    if node "$TMP_DIR/d1_ensures_shadow_plain_gc.mjs" >/dev/null 2>&1; then
        echo "FAIL [d1_ensures_shadow_plain_wasmgc]: expected wasm-gc plain-param control ensures violation trap" >&2
        exit 1
    fi
fi
PASS=$((PASS + 1))

# D1 (1c): Concept method parameter pattern checks (unused default refutable + bodyless pattern rejected, P2 #7)
cat > "$TMP_DIR/d1_concept_default_refutable.sdr" << 'EOF'
concept BadDefault a {
    def fn(Some(x): Option a): a = x
}
def main(): Void = ()
EOF
set +e
D1_CERR1="$("$SIDRA_BIN" check "$TMP_DIR/d1_concept_default_refutable.sdr" 2>&1)"
D1_CRC1=$?
set -e
if [ "$D1_CRC1" -eq 0 ] || ! printf '%s' "$D1_CERR1" | grep -q "Refutable pattern in function parameter"; then
    echo "FAIL [d1_concept_default_refutable]: expected refutable error on unused concept default, got rc=$D1_CRC1: $D1_CERR1" >&2
    exit 1
fi

cat > "$TMP_DIR/d1_concept_bodyless_pat.sdr" << 'EOF'
concept BadDecl a {
    def get(Some(x): Option a): Int
}
def main(): Void = ()
EOF
set +e
D1_CERR2="$("$SIDRA_BIN" check "$TMP_DIR/d1_concept_bodyless_pat.sdr" 2>&1)"
D1_CRC2=$?
set -e
if [ "$D1_CRC2" -eq 0 ] || ! printf '%s' "$D1_CERR2" | grep -q "pattern parameter is not allowed in a concept method declaration without a default body"; then
    echo "FAIL [d1_concept_bodyless_pat]: expected error on bodyless concept method pattern, got rc=$D1_CRC2: $D1_CERR2" >&2
    exit 1
fi

# Round 2 P2 #4 & Round 3 P1/pretty: Skolemized concept default validation (rigid type errors without `$sk_` leak + `Send` superclass/method evidence)
cat > "$TMP_DIR/d1_concept_default_skolem_pat.sdr" << 'EOF'
data Box (Int)
concept View a {
    def look(Box(n): a): Int = n
}
def main(): Void = ()
EOF
set +e
D1_SKERR1="$("$SIDRA_BIN" check "$TMP_DIR/d1_concept_default_skolem_pat.sdr" 2>&1)"
D1_SKRC1=$?
set -e
if [ "$D1_SKRC1" -eq 0 ] || printf '%s' "$D1_SKERR1" | grep -q '\$sk_' || ! printf '%s' "$D1_SKERR1" | grep -q '`a`'; then
    echo "FAIL [d1_concept_default_skolem_pat]: expected clean type mismatch mentioning \`a\` without \$sk_ leak, got rc=$D1_SKRC1: $D1_SKERR1" >&2
    exit 1
fi

cat > "$TMP_DIR/d1_concept_default_skolem_ret.sdr" << 'EOF'
concept BadRet a {
    def mk(): a = 1
}
def main(): Void = ()
EOF
set +e
D1_SKERR2="$("$SIDRA_BIN" check "$TMP_DIR/d1_concept_default_skolem_ret.sdr" 2>&1)"
D1_SKRC2=$?
set -e
if [ "$D1_SKRC2" -eq 0 ] || printf '%s' "$D1_SKERR2" | grep -q '\$sk_' || ! printf '%s' "$D1_SKERR2" | grep -q '`a`'; then
    echo "FAIL [d1_concept_default_skolem_ret]: expected clean type mismatch mentioning \`a\` without \$sk_ leak, got rc=$D1_SKRC2: $D1_SKERR2" >&2
    exit 1
fi

cat > "$TMP_DIR/d1_concept_default_send_ok.sdr" << 'EOF'
use std.task.{spawn, await}
use std.str.intToStr
def (Send t) => demand(x: t): t = x
concept Ship a : Send a {
    def ship(x: a): a = await(spawn(() -> x))
}
concept ShipMethod a {
    def (Send a) => shipM(x: a): a = await(spawn(() -> x))
}
concept Demand a : Send a {
    def ask(x: a): a = demand(x)
}
concept ShipList a : Send (List a) {
    def shipL(xs: List a): List a = demand(xs)
}
concept ShipListM a {
    def (Send (List a)) => shipLM(xs: List a): List a = await(spawn(() -> xs))
}
instance Ship Int
instance ShipMethod Int
instance Demand Int
instance ShipList Int
instance ShipListM Int
def headOr0(xs: List Int): Int = match xs { Cons(h, _) -> h, Nil -> 0 }
def main(): Void = printLn(
    intToStr(ship(4)) + "|" + intToStr(shipM(7)) + "|" + intToStr(ask(9))
    + "|" + intToStr(headOr0(shipL([2]))) + "|" + intToStr(headOr0(shipLM([3])))
)
EOF
"$SIDRA_BIN" check "$TMP_DIR/d1_concept_default_send_ok.sdr" >/dev/null
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/d1_concept_default_send_ok$EXE_EXT" "$TMP_DIR/d1_concept_default_send_ok.sdr"
assert_eq "d1_concept_default_send_ok" "4|7|9|2|3" "$("$TMP_DIR/d1_concept_default_send_ok$EXE_EXT")"

cat > "$TMP_DIR/d1_concept_default_send_err.sdr" << 'EOF'
use std.task.{spawn, await}
concept BadShip a {
    def ship(x: a): a = await(spawn(() -> x))
}
def main(): Void = ()
EOF
set +e
D1_SERR="$("$SIDRA_BIN" check "$TMP_DIR/d1_concept_default_send_err.sdr" 2>&1)"
D1_SRC=$?
set -e
if [ "$D1_SRC" -eq 0 ] || ! printf '%s' "$D1_SERR" | grep -q "Unsatisfied constraint 'Send'" || printf '%s' "$D1_SERR" | grep -q '\$sk_'; then
    echo "FAIL [d1_concept_default_send_err]: expected Unsatisfied constraint 'Send' without \$sk_ leak, got rc=$D1_SRC: $D1_SERR" >&2
    exit 1
fi

cat > "$TMP_DIR/d1_concept_default_send_list_err.sdr" << 'EOF'
def (Send t) => demand(x: t): t = x
concept BadShipList a {
    def shipL(xs: List a): List a = demand(xs)
}
def main(): Void = ()
EOF
set +e
D1_SLERR="$("$SIDRA_BIN" check "$TMP_DIR/d1_concept_default_send_list_err.sdr" 2>&1)"
D1_SLRC=$?
set -e
if [ "$D1_SLRC" -eq 0 ] || ! printf '%s' "$D1_SLERR" | grep -q "Unsatisfied constraint 'Send'" || printf '%s' "$D1_SLERR" | grep -q '\$sk_'; then
    echo "FAIL [d1_concept_default_send_list_err]: expected Unsatisfied constraint 'Send' for missing Send (List a), got rc=$D1_SLRC: $D1_SLERR" >&2
    exit 1
fi

# Round 4 P2 #2: Missing instance diagnostic in concept default prints `(a)` without `$sk_` leak
cat > "$TMP_DIR/d1_concept_default_missing_inst_pretty.sdr" << 'EOF'
concept Display a {
    show: a -> String
}
concept BadDisp a {
    def render(x: a): String = show(x)
}
def main(): Void = ()
EOF
set +e
D1_DERR="$("$SIDRA_BIN" check "$TMP_DIR/d1_concept_default_missing_inst_pretty.sdr" 2>&1)"
D1_DRC=$?
set -e
if [ "$D1_DRC" -eq 0 ] || ! printf '%s' "$D1_DERR" | grep -q "No instance of 'Display' for (a)" || printf '%s' "$D1_DERR" | grep -q '\$sk_'; then
    echo "FAIL [d1_concept_default_missing_inst_pretty]: expected clean 'No instance of Display for (a)' without \$sk_ leak, got rc=$D1_DRC: $D1_DERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

# D1 (2): Refutable parameter patterns rejected with diag.formatSpanDiag
cat > "$TMP_DIR/d1_refutable_adt.sdr" << 'EOF'
def badOpt(Some(x): Option Int): Int = x
def main(): Void = ()
EOF
set +e
D1_ERR1="$("$SIDRA_BIN" check "$TMP_DIR/d1_refutable_adt.sdr" 2>&1)"
D1_RC1=$?
set -e
if [ "$D1_RC1" -eq 0 ] || ! printf '%s' "$D1_ERR1" | grep -q "Refutable pattern in function parameter" || ! printf '%s' "$D1_ERR1" | grep -q "line 1:"; then
    echo "FAIL [d1_refutable_adt]: expected span diag for refutable ADT param, got rc=$D1_RC1: $D1_ERR1" >&2
    exit 1
fi

cat > "$TMP_DIR/d1_refutable_lit.sdr" << 'EOF'
def badLit(0: Int): Int = 1
def main(): Void = ()
EOF
set +e
D1_ERR2="$("$SIDRA_BIN" check "$TMP_DIR/d1_refutable_lit.sdr" 2>&1)"
D1_RC2=$?
set -e
if [ "$D1_RC2" -eq 0 ] || ! printf '%s' "$D1_ERR2" | grep -q "Refutable pattern in function parameter" || ! printf '%s' "$D1_ERR2" | grep -q "line 1:"; then
    echo "FAIL [d1_refutable_lit]: expected span diag for refutable literal param, got rc=$D1_RC2: $D1_ERR2" >&2
    exit 1
fi

cat > "$TMP_DIR/d1_refutable_nested.sdr" << 'EOF'
data Path a (a)
def badNested(Path(Some(x)): Path (Option Int)): Int = x
def main(): Void = ()
EOF
set +e
D1_ERR3="$("$SIDRA_BIN" check "$TMP_DIR/d1_refutable_nested.sdr" 2>&1)"
D1_RC3=$?
set -e
if [ "$D1_RC3" -eq 0 ] || ! printf '%s' "$D1_ERR3" | grep -q "Refutable pattern in function parameter" || ! printf '%s' "$D1_ERR3" | grep -q "line 2:"; then
    echo "FAIL [d1_refutable_nested]: expected span diag for nested refutable param, got rc=$D1_RC3: $D1_ERR3" >&2
    exit 1
fi
PASS=$((PASS + 1))

# 60. D2 Generic decode deriving (KnownLabel + Field + Ctor) across native + js + wasm-gc
cat > "$TMP_DIR/d2_generic_decode.sdr" << 'EOF'
use std.generic.*
use std.codec.{Value, VNull, VInt, VFloat, VStr, VObj, DecodeErr, makeErr, formatErr}
use std.list.{listAppend}
use std.str.{intToStr}

def lookupObjField(fs: List (String, Value), key: String): Option Value = match fs {
    Nil -> None,
    Cons((k, v), rest) -> if (k == key) Some(v) else lookupObjField(rest, key),
}

concept FromJson a {
    fromJson: Value -> Result a DecodeErr
}

concept ToJson a {
    toJson: a -> Value
}

instance FromJson Unit {
    def fromJson(v) = match v {
        VNull -> Ok(Unit),
        _ -> Err(makeErr("$", "expected null")),
    }
}
instance FromJson Int {
    def fromJson(v) = match v {
        VInt(n) -> Ok(i64ToInt(n)),
        _ -> Err(makeErr("$", "expected int")),
    }
}
instance FromJson Float {
    def fromJson(v) = match v {
        VFloat(f) -> Ok(f),
        VInt(n) -> Ok(intToFloat(i64ToInt(n))),
        _ -> Err(makeErr("$", "expected float")),
    }
}
instance FromJson String {
    def fromJson(v) = match v {
        VStr(s) -> Ok(s),
        _ -> Err(makeErr("$", "expected string")),
    }
}
instance (KnownLabel l, FromJson a) => FromJson (Field l a) {
    def fromJson(v) = withField((key, wrap) -> match v {
        VObj(fs) -> match lookupObjField(fs, key) {
            Some(fv) -> match fromJson(fv) {
                Ok(x) -> Ok(wrap(x)),
                Err(e) -> Err(makeErr("$." + key, e.message)),
            },
            None -> Err(makeErr("$." + key, "missing field")),
        },
        _ -> Err(makeErr("$", "expected object for field " + key)),
    })
}
instance (KnownLabel l, FromJson a) => FromJson (Ctor l a) {
    def fromJson(v) = withCtor((tag, wrap) -> match v {
        VObj(fs) -> match lookupObjField(fs, tag) {
            Some(inner) -> match fromJson(inner) {
                Ok(x) -> Ok(wrap(x)),
                Err(e) -> Err(makeErr("$." + tag, e.message)),
            },
            None -> Err(makeErr("$", "missing variant " + tag)),
        },
        _ -> Err(makeErr("$", "expected tagged object")),
    })
}
instance (FromJson a, FromJson b) => FromJson (Prod a b) {
    def fromJson(v) = {
        let a = fromJson(v)?;
        let b = fromJson(v)?;
        Ok(Prod(a, b))
    }
}
instance (FromJson a, FromJson b) => FromJson (Sum a b) {
    def fromJson(v) = match fromJson(v) {
        Ok(a) -> Ok(InL(a)),
        Err(_) -> match fromJson(v) {
            Ok(b) -> Ok(InR(b)),
            Err(e) -> Err(e),
        },
    }
}

instance ToJson Unit { def toJson(_) = VNull }
instance ToJson Int { def toJson(n) = VInt(intToI64(n)) }
instance ToJson Float { def toJson(f) = VFloat(f) }
instance ToJson String { def toJson(s) = VStr(s) }
instance (KnownLabel l, ToJson a) => ToJson (Field l a) {
    def toJson(f) = match f {
        Field(v) -> VObj([(fieldName(f), toJson(v))]),
    }
}
instance (KnownLabel l, ToJson a) => ToJson (Ctor l a) {
    def toJson(c) = match c {
        Ctor(v) -> VObj([(ctorName(c), toJson(v))]),
    }
}
instance (ToJson a, ToJson b) => ToJson (Prod a b) {
    def toJson(Prod(a, b)) = match (toJson(a), toJson(b)) {
        (VObj(fa), VObj(fb)) -> VObj(listAppend(fa, fb)),
        _ -> VNull,
    }
}
instance (ToJson a, ToJson b) => ToJson (Sum a b) {
    def toJson(s) = match s {
        InL(a) -> toJson(a),
        InR(b) -> toJson(b),
    }
}

// Option-returning decode concept
concept FromOpt a {
    fromOpt: Value -> Option a
}
instance FromOpt Int {
    def fromOpt(v) = match v { VInt(n) -> Some(i64ToInt(n)), _ -> None }
}
instance FromOpt String {
    def fromOpt(v) = match v { VStr(s) -> Some(s), _ -> None }
}
instance (KnownLabel l, FromOpt a) => FromOpt (Field l a) {
    def fromOpt(v) = withField((key, wrap) -> match v {
        VObj(fs) -> match lookupObjField(fs, key) {
            Some(fv) -> match fromOpt(fv) { Some(x) -> Some(wrap(x)), None -> None },
            None -> None,
        },
        _ -> None,
    })
}
instance (FromOpt a, FromOpt b) => FromOpt (Prod a b) {
    def fromOpt(v) = {
        let a = fromOpt(v)?;
        let b = fromOpt(v)?;
        Some(Prod(a, b))
    }
}

// Bidirectional single concept (encode + decode sharing Field/Ctor Rep)
concept Codec a {
    enc: a -> Value,
    dec: Value -> Result a DecodeErr,
}
instance Codec Int {
    def enc(n) = VInt(intToI64(n))
    def dec(v) = match v { VInt(n) -> Ok(i64ToInt(n)), _ -> Err(makeErr("$", "int")) }
}
instance Codec String {
    def enc(s) = VStr(s)
    def dec(v) = match v { VStr(s) -> Ok(s), _ -> Err(makeErr("$", "str")) }
}
instance (KnownLabel l, Codec a) => Codec (Field l a) {
    def enc(f) = match f { Field(v) -> VObj([(fieldName(f), enc(v))]) }
    def dec(v) = withField((key, wrap) -> match v {
        VObj(fs) -> match lookupObjField(fs, key) {
            Some(fv) -> match dec(fv) { Ok(x) -> Ok(wrap(x)), Err(e) -> Err(e) },
            None -> Err(makeErr("$." + key, "missing")),
        },
        _ -> Err(makeErr("$", "obj")),
    })
}
instance (Codec a, Codec b) => Codec (Prod a b) {
    def enc(Prod(a, b)) = match (enc(a), enc(b)) {
        (VObj(fa), VObj(fb)) -> VObj(listAppend(fa, fb)),
        _ -> VNull,
    }
    def dec(v) = {
        let a = dec(v)?;
        let b = dec(v)?;
        Ok(Prod(a, b))
    }
}

data UserId(Int) : FromJson, ToJson, Eq
data User : FromJson, ToJson, FromOpt, Codec, Eq { name: String, age: Int }
data Pair(Int, String) : FromJson, ToJson, Eq
data MangleEdge : FromJson, ToJson, Eq { a_b: Int, a: Int, b: Int }
data Shape : FromJson, ToJson, Eq {
    Circle(Float),
    Rect { w: Float, h: Float },
    Empty,
}
data Envelope a { tag: String, payload: a }
instance (FromJson a) => FromJson (Envelope a)
instance (ToJson a) => ToJson (Envelope a)

def main(): Void = {
    let uidJson = toJson(UserId(42));
    let uidRaw = match uidJson { VInt(n) -> if (i64ToInt(n) == 42) "1" else "0", _ -> "0" };
    let uidOk = match fromJson(uidJson) {
        Ok(UserId(n)) -> if (n == 42 && uidRaw == "1") "1" else "0",
        Err(_) -> "0",
    };
    let u0 = User { name: "Ada", age: 36 };
    let userOk = match fromJson(toJson(u0)) {
        Ok(u1) -> if (u1 == u0) u1.name + ":" + intToStr(u1.age) else "bad",
        Err(e) -> formatErr(e),
    };
    let missingRes: Result User DecodeErr = fromJson(VObj([("name", VStr("Ada"))]));
    let missingErr = match missingRes {
        Ok(_) -> "unexpected-ok",
        Err(e) -> e.path,
    };
    let pairOk = match fromJson(toJson(Pair(7, "ok"))) {
        Ok(Pair(n, s)) -> intToStr(n) + s,
        Err(_) -> "bad",
    };
    let sCircle = match fromJson(toJson(Circle(5.0))) {
        Ok(Circle(r)) -> if (r == 5.0) "C5" else "C?",
        _ -> "bad",
    };
    let sRect = match fromJson(toJson(Rect { w: 3.0, h: 4.0 })) {
        Ok(Rect { w, h }) -> if (w == 3.0 && h == 4.0) "R34" else "R?",
        _ -> "bad",
    };
    let sEmpty = match fromJson(toJson(Empty)) {
        Ok(Empty) -> "E",
        _ -> "bad",
    };
    let envRes: Result (Envelope UserId) DecodeErr = fromJson(toJson(Envelope { tag: "t", payload: UserId(9) }));
    let envOk = match envRes {
        Ok(Envelope { tag, payload: UserId(v) }) -> tag + intToStr(v),
        Err(_) -> "bad",
    };
    let optHitRes: Option User = fromOpt(toJson(u0));
    let optHit = match optHitRes {
        Some(u) -> u.name,
        None -> "none",
    };
    let optMissRes: Option User = fromOpt(VObj([("name", VStr("Ada"))]));
    let optMiss = match optMissRes {
        Some(_) -> "bad",
        None -> "none",
    };
    let codecRes: Result User DecodeErr = dec(enc(u0));
    let codecOk = match codecRes {
        Ok(u2) -> if (u2 == u0) "1" else "0",
        Err(_) -> "0",
    };
    let m0 = MangleEdge { a_b: 1, a: 2, b: 3 };
    let mangleOk = match fromJson(toJson(m0)) {
        Ok(m1) -> if (m1 == m0) "1" else "0",
        Err(_) -> "0",
    };
    printLn(uidOk + "|" + userOk + "|" + missingErr + "|" + pairOk + "|" + sCircle + sRect + sEmpty + "|" + envOk + "|" + optHit + "/" + optMiss + "|" + codecOk + mangleOk)
}
EOF
D2_EXPECTED="1|Ada:36|$.age|7ok|C5R34E|t9|Ada/none|11"
"$SIDRA_BIN" check "$TMP_DIR/d2_generic_decode.sdr" >/dev/null
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/d2_generic_decode$EXE_EXT" "$TMP_DIR/d2_generic_decode.sdr"
assert_eq "d2_generic_decode_native" "$D2_EXPECTED" "$("$TMP_DIR/d2_generic_decode$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/d2_generic_decode_js.mjs" "$TMP_DIR/d2_generic_decode.sdr"
    assert_eq "d2_generic_decode_js" "$D2_EXPECTED" "$(node "$TMP_DIR/d2_generic_decode_js.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/d2_generic_decode_gc.wasm" "$TMP_DIR/d2_generic_decode.sdr"
    assert_eq "d2_generic_decode_wasmgc" "$D2_EXPECTED" "$(node "$TMP_DIR/d2_generic_decode_gc.mjs")"
fi
PASS=$((PASS + 1))

# D2 (2): Missing instance diagnostic pretty-prints label as `"email"` without leaking `$label:` (P2 #13)
cat > "$TMP_DIR/d2_pretty_label_err.sdr" << 'EOF'
use std.generic.{Prod, Ctor, withCtor}
concept Decode a {
    dec: String -> Option a
}
instance (KnownLabel l, Decode a) => Decode (Ctor l a) {
    def dec(s) = withCtor((k, wrap) -> match dec(s) { Some(x) -> Some(wrap(x)), None -> None })
}
instance (Decode a, Decode b) => Decode (Prod a b) {
    def dec(s) = {
        let a = dec(s)?;
        let b = dec(s)?;
        Some(Prod(a, b))
    }
}
instance Decode Int { def dec(_) = Some(1) }
instance Decode String { def dec(s) = Some(s) }
data BadUser : Decode { email: String, id: Int }
def main(): Void = ()
EOF
set +e
D2_ERR="$("$SIDRA_BIN" check "$TMP_DIR/d2_pretty_label_err.sdr" 2>&1)"
D2_RC=$?
set -e
if [ "$D2_RC" -eq 0 ] || ! printf '%s' "$D2_ERR" | grep -q '"email"' || printf '%s' "$D2_ERR" | grep -q '\$label:'; then
    echo "FAIL [d2_pretty_label_err]: expected error containing \"email\" without raw \$label: prefix, got rc=$D2_RC: $D2_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

# D2 (3): Declaration order independence for Generic Rep selection (P1 #2)
cat > "$TMP_DIR/d2_generic_decl_order.sdr" << 'EOF'
use std.str.intToStr
use std.generic.{Field, fieldName}
concept Label a {
    lbl: a -> String
}
instance Label Int { def lbl(n) = intToStr(n) }
// Derived BEFORE `instance Label (Field l a)` is declared
data RecordBefore : Label { value: Int }
instance (KnownLabel l, Label a) => Label (Field l a) {
    def lbl(f) = match f { Field(v) -> "field:" + fieldName(f) + "=" + lbl(v) }
}
// Derived AFTER `instance Label (Field l a)` is declared
data RecordAfter : Label { value: Int }
def main(): Void = {
    let a = lbl(RecordBefore { value: 7 });
    let b = lbl(RecordAfter { value: 7 });
    printLn(a + "|" + b)
}
EOF
"$SIDRA_BIN" check "$TMP_DIR/d2_generic_decl_order.sdr" >/dev/null
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/d2_generic_decl_order$EXE_EXT" "$TMP_DIR/d2_generic_decl_order.sdr"
assert_eq "d2_generic_decl_order" "field:value=7|field:value=7" "$("$TMP_DIR/d2_generic_decl_order$EXE_EXT")"
PASS=$((PASS + 1))

# D2 (4): Unsupported decode return shapes & manual KnownLabel rejected cleanly (P1 #3, P2 #9)
cat > "$TMP_DIR/d2_bad_ret_swapped_result.sdr" << 'EOF'
concept BadSwapped a {
    dec: Int -> Result String a
}
data User : BadSwapped { id: Int }
def main(): Void = ()
EOF
set +e
D2_UERR1="$("$SIDRA_BIN" check "$TMP_DIR/d2_bad_ret_swapped_result.sdr" 2>&1)"
D2_URC1=$?
set -e
if [ "$D2_URC1" -eq 0 ] || ! printf '%s' "$D2_UERR1" | grep -q "Cannot derive method 'dec'"; then
    echo "FAIL [d2_bad_ret_swapped_result]: expected rejection for Int -> Result String a, got rc=$D2_URC1: $D2_UERR1" >&2
    exit 1
fi

cat > "$TMP_DIR/d2_bad_ret_maybe.sdr" << 'EOF'
data Maybe a { Just(a), Nothing }
concept BadMaybe a {
    dec: Int -> Maybe a
}
data User : BadMaybe { id: Int }
def main(): Void = ()
EOF
set +e
D2_UERR2="$("$SIDRA_BIN" check "$TMP_DIR/d2_bad_ret_maybe.sdr" 2>&1)"
D2_URC2=$?
set -e
if [ "$D2_URC2" -eq 0 ] || ! printf '%s' "$D2_UERR2" | grep -q "Cannot derive method 'dec'"; then
    echo "FAIL [d2_bad_ret_maybe]: expected rejection for Int -> Maybe a, got rc=$D2_URC2: $D2_UERR2" >&2
    exit 1
fi

cat > "$TMP_DIR/d2_bad_ret_shadowed_result.sdr" << 'EOF'
data Result a e { Yes(a), Failed(e) }
concept BadShadow a {
    dec: Int -> Result a String
}
data User : BadShadow { id: Int }
def main(): Void = ()
EOF
set +e
D2_UERR3="$("$SIDRA_BIN" check "$TMP_DIR/d2_bad_ret_shadowed_result.sdr" 2>&1)"
D2_URC3=$?
set -e
if [ "$D2_URC3" -eq 0 ] || ! printf '%s' "$D2_UERR3" | grep -q "Cannot derive method 'dec'"; then
    echo "FAIL [d2_bad_ret_shadowed_result]: expected rejection for user-shadowed Result, got rc=$D2_URC3: $D2_UERR3" >&2
    exit 1
fi

cat > "$TMP_DIR/d2_manual_knownlabel.sdr" << 'EOF'
data MyTag {}
instance KnownLabel MyTag {}
def main(): Void = ()
EOF
set +e
D2_KL_ERR="$("$SIDRA_BIN" check "$TMP_DIR/d2_manual_knownlabel.sdr" 2>&1)"
D2_KL_RC=$?
set -e
if [ "$D2_KL_RC" -eq 0 ] || ! printf '%s' "$D2_KL_ERR" | grep -q "Cannot define manual instance of built-in concept 'KnownLabel'"; then
    echo "FAIL [d2_manual_knownlabel]: expected rejection for manual KnownLabel instance, got rc=$D2_KL_RC: $D2_KL_ERR" >&2
    exit 1
fi

# Round 2 P1 #2: Mixed concept (abstract enc + handwritten default dec) derives enc & inherits default dec
cat > "$TMP_DIR/d2_mixed_default_derive.sdr" << 'EOF'
use std.generic.{Field}
data Maybe a { Just(a), NoValue }
concept Codec a {
    enc: a -> String,
    def dec(n: Int): Maybe a = NoValue
}
instance Codec Int { def enc(_) = "int" }
instance (KnownLabel l, Codec a) => Codec (Field l a) {
    def enc(x) = match x { Field(v) -> enc(v) }
}
data Item : Codec { id: Int }
def main(): Void = {
    let e = enc(Item { id: 1 });
    let d: Maybe Item = dec(0);
    let ds = match d { NoValue -> "none", Just(_) -> "just" };
    printLn(e + "|" + ds)
}
EOF
"$SIDRA_BIN" check "$TMP_DIR/d2_mixed_default_derive.sdr" >/dev/null
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/d2_mixed_default_derive$EXE_EXT" "$TMP_DIR/d2_mixed_default_derive.sdr"
assert_eq "d2_mixed_default_derive" "int|none" "$("$TMP_DIR/d2_mixed_default_derive$EXE_EXT")"

# Round 2 P2 #3 & Round 3 P2 #2: User-defined `KnownLabel` works BOTH as imported library AND as standalone entry module
ABS_SIDRA_KL="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT_KL="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
D2_UKL_DIR="$TMP_DIR/d2_user_knownlabel"
mkdir -p "$D2_UKL_DIR/src"
cat > "$D2_UKL_DIR/sidra.toml" << 'EOF'
name = "d2_user_knownlabel"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$D2_UKL_DIR/src/userlib.sdr" << 'EOF'
pub concept KnownLabel a {
    display: a -> String
}
pub instance KnownLabel Int {
    def display(_) = "user-label"
}
def main(): Void = printLn(display(1))
EOF
cat > "$D2_UKL_DIR/src/main.sdr" << 'EOF'
use userlib.{KnownLabel, display}
def main(): Void = printLn(display(42))
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$D2_UKL_DIR/entry$EXE_EXT" "$D2_UKL_DIR/src/userlib.sdr"
assert_eq "d2_user_entry_knownlabel" "user-label" "$("$D2_UKL_DIR/entry$EXE_EXT")"
(cd "$D2_UKL_DIR" && "$ABS_SIDRA_KL" build --runtime "$ABS_RT_KL" -o "$D2_UKL_DIR/main$EXE_EXT")
assert_eq "d2_user_module_knownlabel" "user-label" "$("$D2_UKL_DIR/main$EXE_EXT")"

# Round 4 P1: Coexistence of user `concept KnownLabel` in entry with library using built-in `KnownLabel` + `Field`,
# AND user `instance KnownLabel Int` cannot spoof built-in `fieldName(Field Int Int)`
D2_COEX_DIR="$TMP_DIR/d2_knownlabel_coexist"
mkdir -p "$D2_COEX_DIR/src"
cat > "$D2_COEX_DIR/sidra.toml" << 'EOF'
name = "d2_knownlabel_coexist"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$D2_COEX_DIR/src/labels.sdr" << 'EOF'
use std.generic.{Field, fieldName}
pub concept KeyName a {
    keyName: a -> String
}
pub instance KeyName String { def keyName(_) = "" }
pub instance (KnownLabel l, KeyName a) => KeyName (Field l a) {
    def keyName(f) = fieldName(f)
}
pub data User : KeyName { email: String }
pub def readEmail(): String = keyName(User { email: "a@b.c" })
EOF
cat > "$D2_COEX_DIR/src/main.sdr" << 'EOF'
use labels.{readEmail}
concept KnownLabel a {
    display: a -> String
}
instance KnownLabel Int {
    def display(_) = "user"
}
def main(): Void = printLn(readEmail() + "|" + display(1))
EOF
(cd "$D2_COEX_DIR" && "$ABS_SIDRA_KL" build --runtime "$ABS_RT_KL" -o "$D2_COEX_DIR/main$EXE_EXT")
assert_eq "d2_knownlabel_coexist_ok" "email|user" "$("$D2_COEX_DIR/main$EXE_EXT")"

cat > "$TMP_DIR/d2_knownlabel_spoof_reject.sdr" << 'EOF'
use std.generic.{Field, fieldName}
concept KnownLabel a {
    display: a -> String
}
instance KnownLabel Int {
    def display(_) = "spoof"
}
def main(): Void = {
    let f: Field Int Int = Field(1);
    printLn(fieldName(f))
}
EOF
set +e
D2_SPOOF_ERR="$("$SIDRA_BIN" check "$TMP_DIR/d2_knownlabel_spoof_reject.sdr" 2>&1)"
D2_SPOOF_RC=$?
set -e
if [ "$D2_SPOOF_RC" -eq 0 ] || ! printf '%s' "$D2_SPOOF_ERR" | grep -q "not a compile-time generic label" || printf '%s' "$D2_SPOOF_ERR" | grep -q '\$builtin\.'; then
    echo "FAIL [d2_knownlabel_spoof_reject]: expected check to reject fieldName(Field Int Int) cleanly, got rc=$D2_SPOOF_RC: $D2_SPOOF_ERR" >&2
    exit 1
fi

# Round 5 P2 #1: Function, constructor, or data type named `KnownLabel` in entry/library must NOT suppress built-in `KnownLabel` concept
D2_NS_DIR="$TMP_DIR/d2_knownlabel_ns"
mkdir -p "$D2_NS_DIR/src"
cat > "$D2_NS_DIR/sidra.toml" << 'EOF'
name = "d2_knownlabel_ns"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$D2_NS_DIR/src/ns_fn.sdr" << 'EOF'
use std.str.intToStr
use std.generic.{Field, fieldName}
pub def KnownLabel(): Int = 42
pub concept KeyName a { keyName: a -> String }
pub instance KeyName String { def keyName(_) = "" }
pub instance (KnownLabel l, KeyName a) => KeyName (Field l a) { def keyName(f) = fieldName(f) }
pub data User : KeyName { email: String }
pub def readAll(): String = intToStr(KnownLabel()) + "|" + keyName(User { email: "a@b.c" })
def main(): Void = printLn(readAll())
EOF
cat > "$D2_NS_DIR/src/main.sdr" << 'EOF'
use ns_fn.{readAll}
def main(): Void = printLn(readAll())
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$D2_NS_DIR/entry_fn$EXE_EXT" "$D2_NS_DIR/src/ns_fn.sdr"
assert_eq "d2_knownlabel_fn_entry" "42|email" "$("$D2_NS_DIR/entry_fn$EXE_EXT")"
(cd "$D2_NS_DIR" && "$ABS_SIDRA_KL" build --runtime "$ABS_RT_KL" -o "$D2_NS_DIR/import_fn$EXE_EXT")
assert_eq "d2_knownlabel_fn_imported" "42|email" "$("$D2_NS_DIR/import_fn$EXE_EXT")"

cat > "$TMP_DIR/d2_knownlabel_ctor_ns.sdr" << 'EOF'
use std.generic.{Field, fieldName}
data Flag { KnownLabel }
concept KeyName a { keyName: a -> String }
instance KeyName String { def keyName(_) = "" }
instance (KnownLabel l, KeyName a) => KeyName (Field l a) { def keyName(f) = fieldName(f) }
data User : KeyName { email: String }
def main(): Void = match KnownLabel {
    KnownLabel -> printLn(keyName(User { email: "a@b.c" })),
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/d2_knownlabel_ctor_ns$EXE_EXT" "$TMP_DIR/d2_knownlabel_ctor_ns.sdr"
assert_eq "d2_knownlabel_ctor_ns" "email" "$("$TMP_DIR/d2_knownlabel_ctor_ns$EXE_EXT")"

cat > "$TMP_DIR/d2_knownlabel_type_ns.sdr" << 'EOF'
use std.str.intToStr
use std.generic.{Field, fieldName}
data KnownLabel { K(Int) }
concept KeyName a { keyName: a -> String }
instance KeyName String { def keyName(_) = "" }
instance (KnownLabel l, KeyName a) => KeyName (Field l a) { def keyName(f) = fieldName(f) }
data User : KeyName { email: String }
def main(): Void = {
    let v: KnownLabel = K(7);
    match v { K(n) -> printLn(intToStr(n) + "|" + keyName(User { email: "a@b.c" })) }
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/d2_knownlabel_type_ns$EXE_EXT" "$TMP_DIR/d2_knownlabel_type_ns.sdr"
assert_eq "d2_knownlabel_type_ns" "7|email" "$("$TMP_DIR/d2_knownlabel_type_ns$EXE_EXT")"

# Round 5 P2 #2: Constraint arity mismatch diagnostic for `KnownLabel` prints `'KnownLabel'` without `$builtin.` leak
cat > "$TMP_DIR/d2_knownlabel_arity_err.sdr" << 'EOF'
def (KnownLabel a b) => bad(x: a): a = x
def main(): Void = ()
EOF
set +e
D2_ARITY_ERR="$("$SIDRA_BIN" check "$TMP_DIR/d2_knownlabel_arity_err.sdr" 2>&1)"
D2_ARITY_RC=$?
set -e
if [ "$D2_ARITY_RC" -eq 0 ] || ! printf '%s' "$D2_ARITY_ERR" | grep -q "Concept 'KnownLabel' arity mismatch in constraint" || printf '%s' "$D2_ARITY_ERR" | grep -q '\$builtin\.'; then
    echo "FAIL [d2_knownlabel_arity_err]: expected clean 'KnownLabel' arity mismatch without \$builtin. leak, got rc=$D2_ARITY_RC: $D2_ARITY_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

# D2 (5): Sum constructor labels stay unqualified for new `Ctor` while legacy `Named` preserves `v.vname` (P1 #4 & Round 2 P1 #1)
ABS_SIDRA_D2="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT_D2="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
D2_MOD_DIR="$TMP_DIR/d2_mod_sum"
mkdir -p "$D2_MOD_DIR/src"
cat > "$D2_MOD_DIR/sidra.toml" << 'EOF'
name = "d2_mod_sum"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$D2_MOD_DIR/src/models.sdr" << 'EOF'
use std.str.intToStr
use std.generic.{Unit, Prod, Sum, InL, InR, Field, Ctor, withField, fieldName, withCtor, ctorName}

pub concept Tag a {
    tagOf: a -> String
}
pub instance Tag Unit { def tagOf(_) = "unit" }
pub instance Tag Int { def tagOf(n) = intToStr(n) }
pub instance (KnownLabel l, Tag a) => Tag (Field l a) {
    def tagOf(f) = match f { Field(v) -> fieldName(f) + ":" + tagOf(v) }
}
pub instance (KnownLabel l, Tag a) => Tag (Ctor l a) {
    def tagOf(c) = match c { Ctor(v) -> ctorName(c) + "(" + tagOf(v) + ")" }
}
pub instance (Tag a, Tag b) => Tag (Prod a b) {
    def tagOf(p) = match p { Prod(a, b) -> tagOf(a) + "," + tagOf(b) }
}
pub instance (Tag a, Tag b) => Tag (Sum a b) {
    def tagOf(s) = match s { InL(a) -> tagOf(a), InR(b) -> tagOf(b) }
}

pub concept Dec a {
    dec: String -> Option a
}
pub instance Dec Unit { def dec(_) = Some(Unit) }
pub instance Dec Int { def dec(_) = Some(9) }
pub instance (KnownLabel l, Dec a) => Dec (Field l a) {
    def dec(s) = withField((_, wrap) -> match dec(s) { Some(v) -> Some(wrap(v)), None -> None })
}
pub instance (KnownLabel l, Dec a) => Dec (Ctor l a) {
    def dec(s) = withCtor((name, wrap) ->
        if (s == name) match dec(s) { Some(v) -> Some(wrap(v)), None -> None }
        else None
    )
}
pub instance (Dec a, Dec b) => Dec (Prod a b) {
    def dec(s) = {
        let a = dec(s)?;
        let b = dec(s)?;
        Some(Prod(a, b))
    }
}
pub instance (Dec a, Dec b) => Dec (Sum a b) {
    def dec(s) = match dec(s) {
        Some(a) -> Some(InL(a)),
        None -> match dec(s) { Some(b) -> Some(InR(b)), None -> None },
    }
}

pub data Shape : Tag, Dec {
    Circle(Int),
    Rect { w: Int, h: Int },
    Empty
}

pub def runAll(): String = {
    let e1 = tagOf(Circle(5));
    let e2 = tagOf(Rect { w: 2, h: 3 });
    let e3 = tagOf(Empty);
    let r1: Option Shape = dec("Circle");
    let r2: Option Shape = dec("Rect");
    let r3: Option Shape = dec("Empty");
    let d1 = match r1 { Some(Circle(n)) -> "Circle=" + intToStr(n), _ -> "bad1" };
    let d2 = match r2 { Some(Rect { w, h }) -> "Rect=" + intToStr(w) + "x" + intToStr(h), _ -> "bad2" };
    let d3 = match r3 { Some(Empty) -> "Empty=ok", _ -> "bad3" };
    e1 + "|" + e2 + "|" + e3 + "|" + d1 + "|" + d2 + "|" + d3
}

def main(): Void = printLn(runAll())
EOF
cat > "$D2_MOD_DIR/src/main.sdr" << 'EOF'
use models.{Shape, Circle, Rect, Empty, tagOf, dec}
use std.str.intToStr

def main(): Void = {
    let e1 = tagOf(Circle(5));
    let e2 = tagOf(Rect { w: 2, h: 3 });
    let e3 = tagOf(Empty);
    let r1: Option Shape = dec("Circle");
    let r2: Option Shape = dec("Rect");
    let r3: Option Shape = dec("Empty");
    let d1 = match r1 { Some(Circle(n)) -> "Circle=" + intToStr(n), _ -> "bad1" };
    let d2 = match r2 { Some(Rect { w, h }) -> "Rect=" + intToStr(w) + "x" + intToStr(h), _ -> "bad2" };
    let d3 = match r3 { Some(Empty) -> "Empty=ok", _ -> "bad3" };
    printLn(e1 + "|" + e2 + "|" + e3 + "|" + d1 + "|" + d2 + "|" + d3)
}
EOF
D2_SUM_EXP_STANDALONE="Circle(5)|Rect(w:2,h:3)|Empty(unit)|Circle=9|Rect=9x9|Empty=ok"
D2_SUM_EXP_IMPORTED="Circle(5)|Rect(w:2,h:3)|Empty(unit)|Circle=9|Rect=9x9|Empty=ok"
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/d2_mod_sum_standalone$EXE_EXT" "$D2_MOD_DIR/src/models.sdr"
(cd "$D2_MOD_DIR" && "$ABS_SIDRA_D2" build --runtime "$ABS_RT_D2" -o "$D2_MOD_DIR/imported$EXE_EXT")
assert_eq "d2_sum_labels_standalone" "$D2_SUM_EXP_STANDALONE" "$("$TMP_DIR/d2_mod_sum_standalone$EXE_EXT")"
assert_eq "d2_sum_labels_imported" "$D2_SUM_EXP_IMPORTED" "$("$D2_MOD_DIR/imported$EXE_EXT")"
PASS=$((PASS + 1))

# D2 (6): `withField`/`withCtor` wrapper symbol generation has no collision between `BoxOfInt` and `Box Int` (P1 #5)
cat > "$TMP_DIR/d2_wrap_no_collision.sdr" << 'EOF'
use std.str.intToStr
use std.generic.{Field, withField}
data BoxOfInt { n: Int }
data Box a { v: a }

concept Dec a {
    dec: Int -> Option a
}
instance Dec Int { def dec(k) = Some(k) }
instance Dec BoxOfInt { def dec(k) = Some(BoxOfInt { n: k + 10 }) }
instance (Dec a) => Dec (Box a) {
    def dec(k) = match dec(k) { Some(v) -> Some(Box { v: v }), None -> None }
}
instance (KnownLabel l, Dec a) => Dec (Field l a) {
    def dec(k) = withField((name, wrap) -> match dec(k) {
        Some(v) -> if (name == "x") Some(wrap(v)) else None,
        None -> None,
    })
}
data WrapA : Dec { x: BoxOfInt }
data WrapB : Dec { x: Box Int }

def main(): Void = {
    let a: Option WrapA = dec(5);
    let b: Option WrapB = dec(7);
    let sa = match a { Some(WrapA { x: BoxOfInt { n } }) -> intToStr(n), None -> "none" };
    let sb = match b { Some(WrapB { x: Box { v } }) -> intToStr(v), None -> "none" };
    printLn(sa + "|" + sb)
}
EOF
"$SIDRA_BIN" check "$TMP_DIR/d2_wrap_no_collision.sdr" >/dev/null
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/d2_wrap_no_collision$EXE_EXT" "$TMP_DIR/d2_wrap_no_collision.sdr"
assert_eq "d2_wrap_no_collision_native" "15|7" "$("$TMP_DIR/d2_wrap_no_collision$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/d2_wrap_no_collision_js.mjs" "$TMP_DIR/d2_wrap_no_collision.sdr"
    assert_eq "d2_wrap_no_collision_js" "15|7" "$(node "$TMP_DIR/d2_wrap_no_collision_js.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/d2_wrap_no_collision_gc.wasm" "$TMP_DIR/d2_wrap_no_collision.sdr"
    assert_eq "d2_wrap_no_collision_wasmgc" "15|7" "$(node "$TMP_DIR/d2_wrap_no_collision_gc.mjs")"
fi
PASS=$((PASS + 1))

# 61. D3 sys.net socket primitives loopback integration test (isolated read-timeout conn + readUntilEof loop, P2 #10 & #11)
cat > "$TMP_DIR/d3_sys_net_loopback.sdr" << 'EOF'
use sys.net.{
    TcpStream, TcpShutdown, ShutdownRead, ShutdownWrite, ShutdownBoth,
    tcpListen, tcpLocalPort, tcpAccept, tcpConnect,
    tcpRead, tcpWrite, tcpSetReadTimeout, tcpSetWriteTimeout,
    tcpSetNoDelay, tcpShutdown, tcpClose, tcpCloseListener
}
use std.task.{spawn, await}

def readUntilEof(stream: TcpStream): Result String String = {
    let acc = cellNew("");
    let done = cellNew(false);
    let errMsg = cellNew("");
    while (!cellGet(done) && strLen(cellGet(errMsg)) == 0) {
        match tcpRead(stream, 64) {
            Ok(chunk) ->
                if (strLen(chunk) == 0) cellSet(done, true)
                else cellSet(acc, cellGet(acc) + chunk),
            Err(e) -> cellSet(errMsg, e),
        }
    };
    if (strLen(cellGet(errMsg)) > 0) Err(cellGet(errMsg))
    else Ok(cellGet(acc))
}

def main(): Void = match tcpListen("127.0.0.1", 0) {
    Err(e) -> printLn("listen-err:" + e),
    Ok(listener) -> {
        let port = tcpLocalPort(listener);
        let serverTask = spawn(() -> {
            // Connection 1 (dedicated read-timeout test): accept, wait for client to close after timeout, then close.
            let c1 = match tcpAccept(listener) {
                Err(e) -> "a1err:" + e,
                Ok(srv0) -> {
                    let _ = readUntilEof(srv0);
                    tcpClose(srv0);
                    "1"
                },
            };
            // Connection 2: nodelay, write timeout, readUntilEof ("ping" + EOF after client ShutdownWrite), reply "pong" + ShutdownWrite.
            let c2 = match tcpAccept(listener) {
                Err(e) -> "a2err:" + e,
                Ok(srv) -> {
                    let nd1 = match tcpSetNoDelay(srv, true) { Ok(()) -> "1", Err(_) -> "0" };
                    let wt1 = match tcpSetWriteTimeout(srv, 500) { Ok(()) -> "1", Err(_) -> "0" };
                    let wt0 = match tcpSetWriteTimeout(srv, 0) { Ok(()) -> "1", Err(_) -> "0" };
                    let got = match readUntilEof(srv) { Ok(s) -> s + ":EOF", Err(e) -> "rerr:" + e };
                    let wOk = match tcpWrite(srv, "pong") { Ok(()) -> "1", Err(_) -> "0" };
                    let shSrvWr = match tcpShutdown(srv, ShutdownWrite) { Ok(()) -> "1", Err(_) -> "0" };
                    tcpClose(srv);
                    nd1 + wt1 + wt0 + ":" + got + ":" + wOk + shSrvWr
                },
            };
            // Connection 3: server calls ShutdownRead, writes "ok", closes.
            let c3 = match tcpAccept(listener) {
                Err(e) -> "a3err:" + e,
                Ok(srv2) -> {
                    let r2 = match tcpShutdown(srv2, ShutdownRead) { Ok(()) -> "1", Err(_) -> "0" };
                    let _ = tcpWrite(srv2, "ok");
                    tcpClose(srv2);
                    r2
                },
            };
            // Connection 4: client calls ShutdownBoth, server reads EOF.
            let c4 = match tcpAccept(listener) {
                Err(e) -> "a4err:" + e,
                Ok(srv3) -> {
                    let e3 = match readUntilEof(srv3) { Ok(s) -> if (strLen(s) == 0) "1" else "0", Err(_) -> "0" };
                    tcpClose(srv3);
                    e3
                },
            };
            c1 + ":" + c2 + c3 + c4
        });
        // Client Connection 1: dedicated read-timeout test; close immediately after timeout (Winsock2 safe)
        let timeoutRes = match tcpConnect("127.0.0.1", port) {
            Err(e) -> "c1err:" + e,
            Ok(cli0) -> {
                let rtSet = match tcpSetReadTimeout(cli0, 80) { Ok(()) -> "1", Err(_) -> "0" };
                let timedOut = match tcpRead(cli0, 64) {
                    Err(_) -> "TIMEOUT",
                    Ok(s) -> "UNEXPECTED:" + s,
                };
                tcpClose(cli0);
                rtSet + ":" + timedOut
            },
        };
        // Client Connection 2: fresh connection for nodelay, set+clear timeout, write + ShutdownWrite, readUntilEof reply
        let mainRes = match tcpConnect("127.0.0.1", port) {
            Err(e) -> "c2err:" + e,
            Ok(cli) -> {
                let ndOff = match tcpSetNoDelay(cli, false) { Ok(()) -> "1", Err(_) -> "0" };
                let ndOn = match tcpSetNoDelay(cli, true) { Ok(()) -> "1", Err(_) -> "0" };
                let rtArm = match tcpSetReadTimeout(cli, 500) { Ok(()) -> "1", Err(_) -> "0" };
                let rtClr = match tcpSetReadTimeout(cli, 0) { Ok(()) -> "1", Err(_) -> "0" };
                let sent = match tcpWrite(cli, "ping") { Ok(()) -> "1", Err(_) -> "0" };
                let shWr = match tcpShutdown(cli, ShutdownWrite) { Ok(()) -> "1", Err(_) -> "0" };
                let reply = match readUntilEof(cli) { Ok(s) -> s + ":EOF", Err(e) -> "reply-err:" + e };
                tcpClose(cli);
                ndOff + ndOn + rtArm + rtClr + sent + shWr + ":" + reply
            },
        };
        // Client Connection 3: ShutdownRead test
        let msg2 = match tcpConnect("127.0.0.1", port) {
            Err(_) -> "err",
            Ok(cli2) -> {
                let s = match readUntilEof(cli2) { Ok(v) -> v, Err(_) -> "" };
                tcpClose(cli2);
                s
            },
        };
        // Client Connection 4: ShutdownBoth test
        let shBoth = match tcpConnect("127.0.0.1", port) {
            Err(_) -> "0",
            Ok(cli3) -> {
                let b = match tcpShutdown(cli3, ShutdownBoth) { Ok(()) -> "1", Err(_) -> "0" };
                tcpClose(cli3);
                b
            },
        };
        let srvRes = await(serverTask);
        tcpCloseListener(listener);
        printLn(timeoutRes + ":" + mainRes + ":" + msg2 + shBoth + "|" + srvRes)
    },
}
EOF
"$SIDRA_BIN" check "$TMP_DIR/d3_sys_net_loopback.sdr" >/dev/null
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/d3_sys_net_loopback$EXE_EXT" "$TMP_DIR/d3_sys_net_loopback.sdr"
assert_eq "d3_sys_net_loopback" "1:TIMEOUT:111111:pong:EOF:ok1|1:111:ping:EOF:1111" "$("$TMP_DIR/d3_sys_net_loopback$EXE_EXT")"
PASS=$((PASS + 1))

# ---- Test: first-class Int32 type (literals, bidirectional inference, ops, conversions, C ABI, verify, JS, WasmGC) ----
cat > "$TMP_DIR/t_int32.sdr" << 'EOF'
use std.str.{intToStr, i32ToStr, parseInt32}
use std.show.show
use std.hash.hash
use std.result.{Ok, Err}

extern data Point32 { x: Int32, y: Int32 }

verified def add32(a: Int32, b: Int32): Int32
    requires a >= 0 && a <= 1000 && b >= 0 && b <= 1000
    ensures r -> r == a + b && r >= 0
= a + b

def classify32(x: Int32): String = match x {
    -2147483648i32 -> "min",
    0 -> "zero",
    42i32 -> "answer",
    _ -> "other",
}

def main(): Void = {
    let a: Int32 = 40;
    let b = 2i32;
    let c = add32(a, b);
    let d = (0xFFi32 & 0x0Fi32) | (1i32 << 4);
    let e = (-10i32) / 3 + (10i32 % 3);
    let f = i64ToI32(i32ToI64(c) + 10i64);
    let g = floatToI32(i32ToFloat(c) + 0.5);
    let p = Point32 { x: a, y: b };
    let parsedOk = match parseInt32("-2147483648") { Ok(v) -> v == -2147483648i32, Err(_) -> false };
    let parsedOob = match parseInt32("2147483648") { Err(_) -> true, Ok(_) -> false };
    let hashOk = hash(c) == hash(42) && show(c) == i32ToStr(c);
    let s = show(c)
        + "|" + i32ToStr(d)
        + "|" + i32ToStr(e)
        + "|" + i32ToStr(f)
        + "|" + i32ToStr(g)
        + "|" + i32ToStr(p.x + p.y)
        + "|" + classify32(c)
        + "|" + classify32(-2147483648i32)
        + "|" + (if (parsedOk && parsedOob && hashOk) "ok" else "bad");
    printLn(s)
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_int32$EXE_EXT" "$TMP_DIR/t_int32.sdr"
assert_eq "int32_native" "42|31|-2|52|42|42|answer|min|ok" "$("$TMP_DIR/t_int32$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t_int32.mjs" "$TMP_DIR/t_int32.sdr"
    assert_eq "int32_js" "42|31|-2|52|42|42|answer|min|ok" "$(node "$TMP_DIR/t_int32.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t_int32_wgc.wasm" "$TMP_DIR/t_int32.sdr"
    assert_eq "int32_wasmgc" "42|31|-2|52|42|42|answer|min|ok" "$(node "$TMP_DIR/t_int32_wgc.mjs")"
fi
if command -v z3 >/dev/null 2>&1; then
    "$SIDRA_BIN" verify "$TMP_DIR/t_int32.sdr" >/dev/null
    PASS=$((PASS + 1))
fi

cat > "$TMP_DIR/t_int32_oob.sdr" << 'EOF'
def main(): Void = { let _ = 2147483648i32; () }
EOF
set +e
I32_ERR="$("$SIDRA_BIN" check "$TMP_DIR/t_int32_oob.sdr" 2>&1)"
I32_RC=$?
set -e
if [ "$I32_RC" -eq 0 ] || ! printf '%s' "$I32_ERR" | grep -q "out of 32-bit Int32 range"; then
    echo "FAIL [int32_oob]: expected 32-bit Int32 range error, got rc=$I32_RC: $I32_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

# 63. 64-bit `Int` Semantics Across All Backends (Native, JS, WasmGC, Core Interp, SMT Verify)
cat > "$TMP_DIR/t_int64_default.sdr" << 'EOF'
use std.str.{intToStr, parseInt}
use std.buf.{bufNew, bufPushInt, bufToString}
use std.bits.{popCount, trailingZeros, leadingZeros}
use std.result.{Result, Ok, Err}

verified def add64NoWrap32(x: Int): Int
    requires x == 2147483647
    ensures r -> r == 2147483648
= x + 1

verified def shift64Mask(x: Int): Int
    requires x == 64
    ensures r -> r == 1
= 1 << x

def main(): Void = {
    let big = 5_000_000_000;
    let maxI = 9223372036854775807;
    let minI = -9223372036854775808;
    let wrap = maxI + 1;
    let minDiv = minI / -1;
    let minRem = minI % -1;
    let sh = 1 << 40;
    let b = bufNew();
    bufPushInt(b, minI);
    let parsedOk = match parseInt("9223372036854775807") {
        Ok(v) -> v == maxI,
        Err(_) -> false,
    };
    let parsedMin = match parseInt("-9223372036854775808") {
        Ok(v) -> v == minI,
        Err(_) -> false,
    };
    let parsedOob = match parseInt("9223372036854775808") {
        Ok(_) -> false,
        Err(_) -> true,
    };
    let bitsStr = intToStr(popCount(sh)) + "," + intToStr(trailingZeros(sh)) + "," + intToStr(leadingZeros(sh));
    printLn(
        intToStr(big)
        + "|" + intToStr(add64NoWrap32(2147483647))
        + "|" + intToStr(wrap)
        + "|" + intToStr(minDiv)
        + "|" + intToStr(minRem)
        + "|" + intToStr(sh)
        + "|" + intToStr(shift64Mask(64))
        + "|" + bufToString(b)
        + "|" + bitsStr
        + "|" + (if (parsedOk && parsedMin && parsedOob) "ok" else "bad")
    )
}
EOF
EXP_I64_DEF="5000000000|2147483648|-9223372036854775808|-9223372036854775808|0|1099511627776|1|-9223372036854775808|1,40,23|ok"
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_int64_default$EXE_EXT" "$TMP_DIR/t_int64_default.sdr"
assert_eq "int64_default_native" "$EXP_I64_DEF" "$("$TMP_DIR/t_int64_default$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t_int64_default.mjs" "$TMP_DIR/t_int64_default.sdr"
    assert_eq "int64_default_js" "$EXP_I64_DEF" "$(node "$TMP_DIR/t_int64_default.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t_int64_default_wgc.wasm" "$TMP_DIR/t_int64_default.sdr"
    assert_eq "int64_default_wasmgc" "$EXP_I64_DEF" "$(node "$TMP_DIR/t_int64_default_wgc.mjs")"
fi
if command -v z3 >/dev/null 2>&1; then
    "$SIDRA_BIN" verify "$TMP_DIR/t_int64_default.sdr" >/dev/null
    PASS=$((PASS + 1))
fi

# 64. std.control.Foldable (List, Option, Vec, MutArray, ImmArray + short-circuiting)
cat > "$TMP_DIR/t_foldable.sdr" << 'EOF'
use std.control.{Functor, Foldable, Lookup, fmap, foldl, tryFoldl, forEach, any, all, findMap, contains, tryForEach, tryMap, lookup}
use std.vec.{vecNew, vecPush}
use std.map.{mapNew, mapInsert}
use std.str.intToStr
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}

def main(): Void = {
    let xs = [1, 2, 3, 4];
    let sumL = foldl(xs, 0, (a, x) -> a + x);
    let visited = cell 0;
    forEach(xs, _ -> visited <- @visited + 1);
    forEach(Some(10), x -> visited <- @visited + x);
    let noneInt: Option Int = None;
    forEach(noneInt, x -> visited <- @visited + x);

    let sc = cell 0;
    let fm = findMap(xs, x -> { sc <- @sc + 1; if (x == 2) Some(x * 100) else None });
    let fmVal = match fm { Some(v) -> v, None -> -1 };

    let scTry = cell 0;
    let tf = tryForEach(xs, x -> { scTry <- @scTry + 1; if (x == 3) Err("stop") else Ok(()) });
    let tfTag = match tf { Ok(_) -> "ok", Err(e) -> e };

    let tm: Result (List Int) String = tryMap([10, 20, 30], x -> Ok(x + 1));
    let tmSum = match tm { Ok(ys) -> foldl(ys, 0, (a, x) -> a + x), Err(_) -> -1 };

    let v = vecNew();
    vecPush(v, 5);
    vecPush(v, 15);
    vecPush(v, 25);
    let sumV = foldl(v, 0, (a, x) -> a + x);
    let has15 = contains(v, 15) && !contains(v, 99) && contains(xs, 4) && contains(Some(7), 7);

    let ma = arrayNew(3, 2);
    arraySet(ma, 1, 8);
    let ia = arrayFreeze(ma);
    let sumA = foldl(ma, 0, (a, x) -> a + x) + foldl(ia, 0, (a, x) -> a + x);
    let sumFmap = foldl(fmap(v, x -> x * 2), 0, (a, x) -> a + x)
        + foldl(fmap(ma, x -> x + 1), 0, (a, x) -> a + x)
        + foldl(fmap(ia, x -> x + 1), 0, (a, x) -> a + x);
    let m = mapNew();
    mapInsert(m, "k", 77);
    let lkOk = match (lookup(xs, 2), lookup(v, 1), lookup(ma, 1), lookup(ia, 0), lookup(m, "k"), lookup(xs, 9)) {
        (Some(3), Some(15), Some(8), Some(2), Some(77), None) -> true,
        _ -> false,
    };
    let allPos = all(xs, x -> x > 0) && all(v, x -> x > 0) && all(ia, x -> x > 0) && all(noneInt, x -> x > 999) && sumFmap == 120 && lkOk;

    printLn(
        intToStr(sumL)
        + "|" + intToStr(@visited)
        + "|" + intToStr(fmVal) + ":" + intToStr(@sc)
        + "|" + tfTag + ":" + intToStr(@scTry)
        + "|" + intToStr(tmSum)
        + "|" + intToStr(sumV)
        + "|" + intToStr(sumA)
        + "|" + (if (has15 && allPos) "ok" else "bad")
    )
}
EOF
EXP_FOLDABLE="10|14|200:2|stop:3|63|45|24|ok"
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_foldable$EXE_EXT" "$TMP_DIR/t_foldable.sdr"
assert_eq "foldable_native" "$EXP_FOLDABLE" "$("$TMP_DIR/t_foldable$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t_foldable.mjs" "$TMP_DIR/t_foldable.sdr"
    assert_eq "foldable_js" "$EXP_FOLDABLE" "$(node "$TMP_DIR/t_foldable.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t_foldable_wgc.wasm" "$TMP_DIR/t_foldable.sdr"
    assert_eq "foldable_wasmgc" "$EXP_FOLDABLE" "$(node "$TMP_DIR/t_foldable_wgc.mjs")"
fi

# Wide >40-word exact gc_type_desc_t bitmap (spanning [2 x i64] words 63/64) + old-gen WB + parallel Major
"$SIDRA_BIN" --no-cache -e -o "$TMP_DIR/t_wide_tdesc.ll" tests/gc_wide_typedesc.sdr
grep -q "@gc_alloc_typed" "$TMP_DIR/t_wide_tdesc.ll" || fail "gc_wide_typedesc_ir" "missing @gc_alloc_typed"
grep -q "\[2 x i64\]" "$TMP_DIR/t_wide_tdesc.ll" || fail "gc_wide_typedesc_ir" "missing [2 x i64] multi-word bitmap"
"$SIDRA_BIN" --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t_wide_tdesc$EXE_EXT" tests/gc_wide_typedesc.sdr
WIDE_OUT="$(SIDRA_GC_VERIFY_WB=1 SIDRA_GC_MARK_THREADS=4 "$TMP_DIR/t_wide_tdesc$EXE_EXT")"
assert_eq "gc_wide_typedesc_exec" "67751378" "$WIDE_OUT"

# Typed 8 KiB large object + card table Minor GC precision test (word 0 ptr survives, same-card word 1 scalar does NOT retain)
cat > "$TMP_DIR/t_typed_card_minor.c" << 'EOF'
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include "gc.h"

static volatile int g_cleanup_fired = 0;
static void on_cleanup(void *arg) { (void)arg; g_cleanup_fired++; }

static struct {
    uint32_t desc_id;
    uint32_t bitmap_words;
    uint64_t bitmap[16];
} g_desc = { 0, 16, { 1ULL } }; /* Only word 0 is a pointer; word 1 in card 0 is scalar */

static void **g_root_slot = NULL;

__attribute__((noinline))
static void setup_and_mutate(void *old_typed, int use_slot_wb) {
    uintptr_t *w = (uintptr_t *)old_typed;
    int64_t *real_child = (int64_t *)gc_alloc_atomic(sizeof(int64_t));
    *real_child = 42;
    void *ghost = gc_alloc_atomic(32);
    gc_cleanup_register(ghost, on_cleanup, NULL, 0);
    uintptr_t ghost_bits = (uintptr_t)ghost;
    w[0] = (uintptr_t)real_child;
    w[1] = ghost_bits;
    if (use_slot_wb) {
        gc_write_barrier_slot(old_typed, &w[0], sizeof(uintptr_t));
    } else {
        gc_write_barrier(old_typed);
    }
    ghost = NULL;
    ghost_bits = 0;
}

__attribute__((noinline))
static void scrub_stack_and_churn(void) {
    volatile uintptr_t scrub[256];
    for (int i = 0; i < 256; i++) scrub[i] = 0;
    size_t m0 = gc_minor_collection_count();
    for (int i = 0; i < 200000 && gc_minor_collection_count() == m0; i++) {
        (void)gc_alloc_atomic(64);
    }
}

static int run_case(int use_slot_wb) {
    g_cleanup_fired = 0;
    void *obj = gc_alloc_typed(8192, (gc_type_desc_t *)&g_desc);
    g_root_slot = (void **)obj;
    gc_collect_major();
    size_t minor0 = gc_minor_collection_count();
    size_t major0 = gc_major_collection_count();
    setup_and_mutate(obj, use_slot_wb);
    scrub_stack_and_churn();
    size_t minor1 = gc_minor_collection_count();
    size_t major1 = gc_major_collection_count();
    int64_t *child = (int64_t *)(((uintptr_t *)obj)[0]);
    if (minor1 <= minor0 || major1 != major0) {
        fprintf(stderr, "case %d: expected pure Minor GC (minor %zu->%zu, major %zu->%zu)\n",
                use_slot_wb, minor0, minor1, major0, major1);
        return 1;
    }
    if (*child != 42 || g_cleanup_fired != 1) {
        fprintf(stderr, "case %d: child=%lld cleanup=%d\n",
                use_slot_wb, (long long)*child, g_cleanup_fired);
        return 1;
    }
    return 0;
}

int main(void) {
    volatile int anchor = 0;
    gc_init_with_stack(262144, (void *)&anchor);
    gc_enable_generational();
    gc_register_root((void **)&g_root_slot);
    if (run_case(1) != 0) return 1;
    if (run_case(0) != 0) return 1;
    printf("TYPED_CARD_MINOR_OK\n");
    return 0;
}
EOF
"$CC" $HOST_CC_TARGET -O2 -Iruntime/include $HOST_CC_PTHREAD "$TMP_DIR/t_typed_card_minor.c" "$SIDRA_RUNTIME" $HOST_CC_LIBS -o "$TMP_DIR/t_typed_card_minor$EXE_EXT"
assert_eq "gc_typed_card_minor" "TYPED_CARD_MINOR_OK" "$(SIDRA_GC_VERIFY_WB=1 "$TMP_DIR/t_typed_card_minor$EXE_EXT")"

# 65. Stage 1B: Prelude Slimming, Stdlib-Only Intrinsics, and std.generic Unification
# (a) Stdlib-only internal intrinsics are rejected in user code, but local shadowing works
for intr_case in \
    "conc:__concAtomicNew(1)" \
    "simd:__simdSplat(1)" \
    "blackbox:__blackBox(1)" \
    "ptrsize:__ptrSize()" \
    "withfield:__withField((k, w) -> k)" \
    "withctor:__withCtor((k, w) -> k)" \
    "labelname:__labelName(1)"
do
    intr_tag="${intr_case%%:*}"
    intr_expr="${intr_case#*:}"
    cat > "$TMP_DIR/t65_intr_${intr_tag}.sdr" << EOF
def main(): Void = { let _ = ${intr_expr}; () }
EOF
    set +e
    INTR_ERR="$("$SIDRA_BIN" check "$TMP_DIR/t65_intr_${intr_tag}.sdr" 2>&1)"
    INTR_RC=$?
    set -e
    if [ "$INTR_RC" -eq 0 ] || ! printf '%s' "$INTR_ERR" | grep -q "restricted to the standard library"; then
        echo "FAIL [stage1b_internal_${intr_tag}]: expected stdlib-only rejection, got rc=$INTR_RC: $INTR_ERR" >&2
        exit 1
    fi
done
cat > "$TMP_DIR/t65_intr_shadow_ok.sdr" << 'EOF'
def __blackBox(x: Int): Int = x + 1
def main(): Void = { let _ = __blackBox(41); () }
EOF
"$SIDRA_BIN" check "$TMP_DIR/t65_intr_shadow_ok.sdr" >/dev/null
PASS=$((PASS + 1))

# (b) Deprecated bare prelude aliases warn with canonical hints, and local shadowing suppresses warnings
cat > "$TMP_DIR/t65_dep_warns.sdr" << 'EOF'
def targetFn(a: Ptr, b: Ptr): Int = 1
def main(): Void = {
    let p = ptrAllocBytes(8);
    let _ = ptrByteAt(p, 0);
    let h = gcPin(1);
    gcUnpin(h);
    let _ = mathSin(0.0);
    let _ = bitPopCount(7);
    let _ = cFnPtrTyped(targetFn);
    let _ = sysArgc();
    putNumber(1);
    putChar('a');
    ()
}
EOF
DEP_OUT="$("$SIDRA_BIN" check "$TMP_DIR/t65_dep_warns.sdr" 2>&1)"
for want_hint in "sys.ffi.allocBytes" "sys.ffi.byteAt" "sys.gc.pin" "std.math.sin" "std.bits.popCount" "sys.ffi.fnPtrTyped" "sys.env.argCount" "sys.io.writeChar"; do
    if ! printf '%s' "$DEP_OUT" | grep -q "$want_hint"; then
        echo "FAIL [stage1b_dep_warn_${want_hint}]: missing expected deprecation hint: $DEP_OUT" >&2
        exit 1
    fi
done
cat > "$TMP_DIR/t65_dep_shadow.sdr" << 'EOF'
def main(): Void = {
    let mathSin = (x: Int) -> x + 1;
    let _ = mathSin(41);
    ()
}
EOF
SHADOW_OUT="$("$SIDRA_BIN" check "$TMP_DIR/t65_dep_shadow.sdr" 2>&1)"
if printf '%s' "$SHADOW_OUT" | grep -q "warning\[deprecated\]"; then
    echo "FAIL [stage1b_dep_shadow]: locally shadowed mathSin should not emit deprecated warning: $SHADOW_OUT" >&2
    exit 1
fi
PASS=$((PASS + 1))

# (c) Canonical sys.ffi / sys.gc / sys.io.writeChar APIs run with 0 warnings and enforce NoScoped
cat > "$TMP_DIR/t65_canonical_apis.sdr" << 'EOF'
use std.str.intToStr
use std.bytes.{bytesNew, bytesPushByte, bytesToString}
use sys.ffi.{
    allocBytes, setByte, byteAt, readI8, writeU16Le, readU16Le, writeI32Le, readI32Le,
    writeI64Le, readI64Le, writeF32Le, readF32Le, copyBytes, copyFromStr, sliceToString,
    withStack, fnPtrTyped, fnPtrRaw
}
use sys.gc.{pin, deref, unpin}
use sys.io.writeChar

def addOne(x: Int): Int = x + 1

def main(): Void = {
    let a = allocBytes(32);
    setByte(a, 0, 251);
    let i8v = readI8(a, 0);
    writeU16Le(a, 2, 51321);
    let u16v = readU16Le(a, 2);
    writeI64Le(a, 8, 1234567890123);
    let i64v = readI64Le(a, 8);
    writeF32Le(a, 16, 3.5f32);
    let f32i = f32ToInt(readF32Le(a, 16) * 2.0f32);
    let b = allocBytes(8);
    copyFromStr(b, 0, "ok", 2);
    let c = allocBytes(8);
    copyBytes(c, 0, b, 0, 2);
    let s = sliceToString(c, 2);
    let sv = withStack(8, sp -> {
        writeI32Le(sp, 0, 99);
        readI32Le(sp, 0)
    });
    let h = pin(42);
    let hv = deref(h);
    unpin(h);
    let fp = fnPtrTyped(addOne);
    let _ = fnPtrRaw(fp);
    writeChar('>');
    printLn(intToStr(i8v) + "|" + intToStr(u16v) + "|" + intToStr(i64v) + "|" + intToStr(f32i) + "|" + s + "|" + intToStr(sv) + "|" + intToStr(hv))
}
EOF
CANON_WARN="$("$SIDRA_BIN" check "$TMP_DIR/t65_canonical_apis.sdr" 2>&1)"
if printf '%s' "$CANON_WARN" | grep -q "warning\[deprecated\]"; then
    echo "FAIL [stage1b_canonical_0warn]: unexpected deprecation warning: $CANON_WARN" >&2
    exit 1
fi
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t65_canonical_apis$EXE_EXT" "$TMP_DIR/t65_canonical_apis.sdr"
assert_eq "stage1b_canonical_apis" ">-5|51321|1234567890123|7|ok|99|42" "$("$TMP_DIR/t65_canonical_apis$EXE_EXT")"

cat > "$TMP_DIR/t65_noscoped_withstack.sdr" << 'EOF'
use sys.ffi.withStack
def main(): Void = { let _ = withStack(8, sp -> sp); () }
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t65_noscoped_withstack.sdr" >/dev/null 2>&1; then
    echo "FAIL [stage1b_noscoped_withstack]: expected sys.ffi.withStack to reject escaping ScopedPtr" >&2
    exit 1
fi
cat > "$TMP_DIR/t65_noscoped_gcpin.sdr" << 'EOF'
use sys.ffi.withStack
use sys.gc.pin
def main(): Void = { let _ = withStack(8, sp -> { let _ = pin(sp); 0 }); () }
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t65_noscoped_gcpin.sdr" >/dev/null 2>&1; then
    echo "FAIL [stage1b_noscoped_gcpin]: expected sys.gc.pin to reject ScopedPtr" >&2
    exit 1
fi
PASS=$((PASS + 1))

# (d) User types named Unit / Field / Named no longer collide with global prelude while `: Eq, Ord` deriving still works
cat > "$TMP_DIR/t65_user_generic_names.sdr" << 'EOF'
use std.str.intToStr
data Unit { MyUnit }
data Field { label: String }
data Named { tag: String }
data Point : Eq, Ord { x: Int, y: Int }
data Color : Eq, Ord { Red, Green, Blue(Int) }
def main(): Void = {
    let _ = MyUnit;
    let f = Field { label: "ok" };
    let n = Named { tag: "free" };
    let eqOk = if (Point { x: 1, y: 2 } == Point { x: 1, y: 2 } && Point { x: 1, y: 2 } < Point { x: 1, y: 3 } && Blue(3) > Green) 1 else 0;
    printLn(f.label + "|" + n.tag + "|" + intToStr(eqOk))
}
EOF
"$SIDRA_BIN" -g --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t65_user_generic_names$EXE_EXT" "$TMP_DIR/t65_user_generic_names.sdr"
assert_eq "stage1b_user_generic_names_no_collision" "ok|free|1" "$("$TMP_DIR/t65_user_generic_names$EXE_EXT")"
PASS=$((PASS + 1))

# (e) User-defined `fieldName` is not hijacked by label-primitive folding (Native / -g / JS / WasmGC)
cat > "$TMP_DIR/t65_user_fieldname.sdr" << 'EOF'
use std.generic.Field
def fieldName(f: Field l Int): String = "mine"
concept Label a { def label(x: a): String }
instance Label (Field l Int) { def label(f) = fieldName(f) }
data Item : Label { count: Int }
def main(): Void = printLn(label(Item { count: 2 }))
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t65_user_fieldname$EXE_EXT" "$TMP_DIR/t65_user_fieldname.sdr"
assert_eq "stage1b_user_fieldname_native" "mine" "$("$TMP_DIR/t65_user_fieldname$EXE_EXT")"
"$SIDRA_BIN" -g --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t65_user_fieldname_dbg$EXE_EXT" "$TMP_DIR/t65_user_fieldname.sdr"
assert_eq "stage1b_user_fieldname_dbg" "mine" "$("$TMP_DIR/t65_user_fieldname_dbg$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t65_user_fieldname.mjs" "$TMP_DIR/t65_user_fieldname.sdr"
    assert_eq "stage1b_user_fieldname_js" "mine" "$(node "$TMP_DIR/t65_user_fieldname.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t65_user_fieldname_wgc.wasm" "$TMP_DIR/t65_user_fieldname.sdr"
    assert_eq "stage1b_user_fieldname_wasmgc" "mine" "$(node "$TMP_DIR/t65_user_fieldname_wgc.mjs")"
fi
PASS=$((PASS + 1))

# (f) WasmGC reachability pruning: importing sys.ffi.{withStack,withForeign,foreignAlloc} and sys.io.writeChar succeeds
if command -v node >/dev/null 2>&1; then
    cat > "$TMP_DIR/t65_wasmgc_ffi_io.sdr" << 'EOF'
use std.str.intToStr
use std.bytes.{bytesNew, bytesPushByte, bytesToString}
use sys.ffi.{withStack, withForeign, foreignAlloc}
use sys.io.writeChar
def main(): Void = {
    let a = withStack(8, _ -> 10);
    let fp = foreignAlloc(8);
    let b = withForeign(fp, _ -> 32);
    writeChar('[');
    printLn(intToStr(a + b) + "]")
}
EOF
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t65_wasmgc_ffi_io.wasm" "$TMP_DIR/t65_wasmgc_ffi_io.sdr"
    assert_eq "stage1b_wasmgc_ffi_io" "[42]" "$(node "$TMP_DIR/t65_wasmgc_ffi_io.mjs")"

    # WasmGC reachability respects lexical bindings (param `poison` does not pull in unreachable `def poison`)
    cat > "$TMP_DIR/t65_wasmgc_lex_reach.sdr" << 'EOF'
use std.str.intToStr
use sys.ffi.toInt
def poison(p: Ptr): Int = toInt(p)
pub def keep(poison: Int): Int = poison
def main(): Void = printLn(intToStr(keep(42)))
EOF
    "$SIDRA_BIN" --target wasm-gc --export keep -o "$TMP_DIR/t65_wasmgc_lex_reach.wasm" "$TMP_DIR/t65_wasmgc_lex_reach.sdr"
    assert_eq "stage1b_wasmgc_lex_reach" "42" "$(node "$TMP_DIR/t65_wasmgc_lex_reach.mjs")"

    # WasmGC rejects unsupported `sys.ffi.fnPtrTyped` / `cFnPtrTyped` at compile time
    cat > "$TMP_DIR/t65_wasmgc_reject_cfnptr.sdr" << 'EOF'
use sys.ffi.fnPtrTyped
def addOne(x: Int): Int = x + 1
def main(): Void = { let _ = fnPtrTyped(addOne); () }
EOF
    set +e
    CFN_WGC_ERR="$("$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t65_wasmgc_reject_cfnptr.wasm" "$TMP_DIR/t65_wasmgc_reject_cfnptr.sdr" 2>&1)"
    CFN_WGC_RC=$?
    set -e
    if [ "$CFN_WGC_RC" -eq 0 ] || ! printf '%s' "$CFN_WGC_ERR" | grep -q "not supported on target 'wasm-gc'"; then
        echo "FAIL [stage1b_wasmgc_reject_cfnptr]: expected compile-time rejection of fnPtrTyped on wasm-gc, got rc=$CFN_WGC_RC: $CFN_WGC_ERR" >&2
        exit 1
    fi
fi
PASS=$((PASS + 1))

# (g) Stdlib-only visibility uses loader provenance (disk file under `<builtin>/` cannot bypass)
if [ -z "$EXE_EXT" ]; then
    mkdir -p "$TMP_DIR/<builtin>"
    cat > "$TMP_DIR/<builtin>/spoof.sdr" << 'EOF'
def main(): Void = { let _ = __blackBox(42); () }
EOF
    SIDRA_ABS_BIN="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
    set +e
    SPOOF_ERR="$(cd "$TMP_DIR" && "$SIDRA_ABS_BIN" check "<builtin>/spoof.sdr" 2>&1)"
    SPOOF_RC=$?
    set -e
    if [ "$SPOOF_RC" -eq 0 ] || ! printf '%s' "$SPOOF_ERR" | grep -q "is restricted to the standard library"; then
        echo "FAIL [stage1b_builtin_path_spoof]: expected stdlib-only rejection for disk <builtin>/spoof.sdr, got rc=$SPOOF_RC: $SPOOF_ERR" >&2
        exit 1
    fi
fi
PASS=$((PASS + 1))

# (h) Interpreter `putFloat`/`putF32` preserves `%g` formatting parity with Native, and shadowed `cFnPtrTyped` typechecks
cat > "$TMP_DIR/t65_interp_putfloat.sdr" << 'EOF'
def main(): Void = {
    putFloat(1.23456789);
    putChar('|');
    putF32(1.2f32);
    printLn("")
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t65_interp_putfloat$EXE_EXT" "$TMP_DIR/t65_interp_putfloat.sdr"
assert_eq "stage1b_putfloat_native" "1.23457|1.2" "$("$TMP_DIR/t65_interp_putfloat$EXE_EXT")"
assert_eq "stage1b_putfloat_interp" "1.23457|1.2" "$("$SIDRA_BIN" eval --no-project 'putFloat(1.23456789); putChar('\''|'\''); putF32(1.2f32)')"

cat > "$TMP_DIR/t65_shadow_cfnptr.sdr" << 'EOF'
def main(): Void = {
    let cFnPtrTyped = (x: Int) -> x + 1;
    let _ = cFnPtrTyped(41);
    ()
}
EOF
SH_CFN="$("$SIDRA_BIN" check "$TMP_DIR/t65_shadow_cfnptr.sdr" 2>&1)"
if printf '%s' "$SH_CFN" | grep -q "warning\[deprecated\]"; then
    echo "FAIL [stage1b_shadow_cfnptr]: shadowed cFnPtrTyped should not warn: $SH_CFN" >&2
    exit 1
fi
PASS=$((PASS + 1))

# 66. Stage 2: Canonical Constraint/Concept/Instance/Eq Syntax & Deprecations
# (a) Canonical syntax compiles & runs with 0 deprecation warnings, and bare `instance` appears in `sidra doc`
cat > "$TMP_DIR/t66_canonical.sdr" << 'EOF'
use std.str.intToStr

pub data Tag { Tag(Int) }

pub concept Named a {
    def label(x: a): String
}

pub concept (Named a) => FancyNamed a {
    def fancy(x: a): String = "[" + label(x) + "]"
}

instance Eq Tag {
    def (==)(a, b) = match (a, b) { (Tag(x), Tag(y)) -> x == y }
}

instance Named Tag {
    def label(t) = match t { Tag(n) -> "T" + intToStr(n) }
}

instance FancyNamed Tag {}

pub def (Eq a, FancyNamed a) => renderSame(x: a, y: a): String =
    if (x == y) fancy(x) else "diff"

def main(): Void = printLn(renderSame(Tag(7), Tag(7)) + "|" + renderSame(Tag(7), Tag(8)))
EOF
T66_CANON_WARN="$("$SIDRA_BIN" check "$TMP_DIR/t66_canonical.sdr" 2>&1)"
if printf '%s' "$T66_CANON_WARN" | grep -q "warning\[deprecated\]"; then
    echo "FAIL [stage2_canonical_0warn]: unexpected deprecation warning: $T66_CANON_WARN" >&2
    exit 1
fi
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t66_canonical$EXE_EXT" "$TMP_DIR/t66_canonical.sdr"
assert_eq "stage2_canonical_run" "[T7]|diff" "$("$TMP_DIR/t66_canonical$EXE_EXT")"
T66_DOC="$("$SIDRA_BIN" doc "$TMP_DIR/t66_canonical.sdr")"
if ! printf '%s' "$T66_DOC" | grep -q "instance Eq Tag"; then
    echo "FAIL [stage2_doc_bare_instance]: expected bare 'instance Eq Tag' in sidra doc output: $T66_DOC" >&2
    exit 1
fi
PASS=$((PASS + 1))

# (b) All 6 legacy syntaxes + bare `eq(...)` emit warning[deprecated] with canonical hints
cat > "$TMP_DIR/t66_dep_syntax.sdr" << 'EOF'
data Box { Box(Int) }

concept Base a {
    baseVal: a -> Int
}

concept Sub a : Base a {
    def subVal(x: a): Int
}

pub instance Base Box {
    def baseVal(b) = match b { Box(n) -> n }
}

instance Sub Box {
    def subVal(b) = baseVal(b) + 1
}

instance Eq Box {
    def eq(a, b) = match (a, b) { (Box(x), Box(y)) -> eq(x, y) }
}

def postfixFn(x): (Base a) => a -> Int = baseVal(x)

fwdFn : Int -> Int
def fwdFn(x) = x + 1

def main(): Void = {
    let b = Box(3);
    let _ = (subVal(b), postfixFn(b), fwdFn(1), b == b);
    ()
}
EOF
T66_DEP_OUT="$("$SIDRA_BIN" check "$TMP_DIR/t66_dep_syntax.sdr" 2>&1)"
for want_msg in \
    "'pub instance' is deprecated" \
    "suffix superclass clause on 'concept Sub' is deprecated" \
    "field-style concept method 'baseVal: ...' is deprecated" \
    "postfix ': C =>' constraint on 'def' is deprecated" \
    "separate forward type declaration for 'fwdFn' is deprecated" \
    "'def eq' in 'instance Eq' is deprecated" \
    "'eq' is deprecated"
do
    if ! printf '%s' "$T66_DEP_OUT" | grep -q "$want_msg"; then
        echo "FAIL [stage2_dep_syntax]: missing expected warning '$want_msg' in:\n$T66_DEP_OUT" >&2
        exit 1
    fi
done
PASS=$((PASS + 1))

# (c) Hidden arithmetic/bitwise method aliases (`def add` in `instance Add`) are rejected
cat > "$TMP_DIR/t66_no_hidden_add_alias.sdr" << 'EOF'
data Num { Num(Int) }
instance Add Num Num Num {
    def add(a, b) = match (a, b) { (Num(x), Num(y)) -> Num(x + y) }
}
def main(): Void = ()
EOF
set +e
T66_ADD_ERR="$("$SIDRA_BIN" check "$TMP_DIR/t66_no_hidden_add_alias.sdr" 2>&1)"
T66_ADD_RC=$?
set -e
if [ "$T66_ADD_RC" -eq 0 ] || ! printf '%s' "$T66_ADD_ERR" | grep -q "defines unknown method 'add'"; then
    echo "FAIL [stage2_no_hidden_add_alias]: expected rejection for hidden 'def add' alias, got rc=$T66_ADD_RC: $T66_ADD_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

# (d) P1 #1: Unrelated concept declaring `(==)` must NOT hijack infix `==` / `!=` (with or without instance)
cat > "$TMP_DIR/t66_eq_collide.sdr" << 'EOF'
data N { N(Int) }
instance Eq N { def (==)(a, b) = true }
concept Other a { def (==)(a: a, b: a): Bool }
instance Other N { def (==)(a, b) = false }
def main(): Void = printLn((if (N(1) == N(2)) "Eq" else "Other") + "|" + (if (N(1) != N(2)) "Ne" else "Eq"))
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t66_eq_collide$EXE_EXT" "$TMP_DIR/t66_eq_collide.sdr"
assert_eq "stage2_eq_collide_native" "Eq|Eq" "$("$TMP_DIR/t66_eq_collide$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t66_eq_collide.mjs" "$TMP_DIR/t66_eq_collide.sdr"
    assert_eq "stage2_eq_collide_js" "Eq|Eq" "$(node "$TMP_DIR/t66_eq_collide.mjs")"
fi

cat > "$TMP_DIR/t66_eq_collide_noinst.sdr" << 'EOF'
data N { N(Int) }
instance Eq N { def (==)(a, b) = true }
concept Other a { def (==)(a: a, b: a): Bool }
def main(): Void = printLn(if (N(1) == N(2)) "Eq" else "Other")
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t66_eq_collide_noinst$EXE_EXT" "$TMP_DIR/t66_eq_collide_noinst.sdr"
assert_eq "stage2_eq_collide_noinst_native" "Eq" "$("$TMP_DIR/t66_eq_collide_noinst$EXE_EXT")"

# (e) P1 #2: Lexical `let eq = fn` and param `eq` must NOT be hijacked into `Eq` dispatch
cat > "$TMP_DIR/t66_shadow_eq.sdr" << 'EOF'
data N { N(Int) }
instance Eq N { def (==)(a, b) = true }
def viaLet(fn: (N, N) -> Bool, x: N, y: N): Bool = {
    let eq = fn;
    eq(x, y)
}
def viaParam(eq: (N, N) -> Bool, x: N, y: N): Bool = eq(x, y)
def main(): Void = {
    let a = if (viaLet((x, y) -> false, N(1), N(2))) "builtin" else "shadow";
    let b = if (viaParam((x, y) -> false, N(1), N(2))) "builtin" else "shadow";
    printLn(a + "|" + b)
}
EOF
T66_SHADOW_CHK="$("$SIDRA_BIN" check "$TMP_DIR/t66_shadow_eq.sdr" 2>&1)"
if printf '%s' "$T66_SHADOW_CHK" | grep -q "warning"; then
    echo "FAIL [stage2_shadow_eq_zero_warn]: unexpected warning: $T66_SHADOW_CHK" >&2
    exit 1
fi
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t66_shadow_eq$EXE_EXT" "$TMP_DIR/t66_shadow_eq.sdr"
assert_eq "stage2_shadow_eq_native" "shadow|shadow" "$("$TMP_DIR/t66_shadow_eq$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t66_shadow_eq.mjs" "$TMP_DIR/t66_shadow_eq.sdr"
    assert_eq "stage2_shadow_eq_js" "shadow|shadow" "$(node "$TMP_DIR/t66_shadow_eq.mjs")"
fi

# (f) P2 #1: User top-level `def eq` and custom concept `def eq` emit zero deprecation warnings
cat > "$TMP_DIR/t66_user_eq.sdr" << 'EOF'
def eq(x: Int, y: Int): Bool = false
data K { K(Int) }
concept CustomEq a { def eq(a: a, b: a): Bool }
instance CustomEq K { def eq(a, b) = false }
def main(): Void = printLn(if (eq(1, 1)) "bad" else "ok")
EOF
T66_UEQ_CHK="$("$SIDRA_BIN" check "$TMP_DIR/t66_user_eq.sdr" 2>&1)"
if printf '%s' "$T66_UEQ_CHK" | grep -q "warning"; then
    echo "FAIL [stage2_user_eq_zero_warn]: unexpected warning: $T66_UEQ_CHK" >&2
    exit 1
fi
PASS=$((PASS + 1))

# (g) P2 #2: Script Option-retry must not duplicate deprecation warnings
cat > "$TMP_DIR/t66_retry_script.sdr" << 'EOF'
concept Foo a { bar: a -> Int }
let a = Some(1)?
printLn("ok")
EOF
T66_RETRY_JSON="$("$SIDRA_BIN" check --json "$TMP_DIR/t66_retry_script.sdr" 2>&1)"
T66_RETRY_CNT="$(python3 -c 'import json,sys; d=json.loads(sys.argv[1]); print(len(d.get("warnings",[])))' "$T66_RETRY_JSON")"
assert_eq "stage2_script_retry_single_warn" "1" "$T66_RETRY_CNT"

# (h) P2 #3 & #4: Eq/Neg alias scoping & duplicate Eq implementation rejection
cat > "$TMP_DIR/t66_alias_scope.sdr" << 'EOF'
data N { N(Int) }
concept Other a { def (==)(a: a, b: a): Bool }
instance Other N { def eq(a, b) = true }
def main(): Void = ()
EOF
set +e
T66_AS_ERR="$("$SIDRA_BIN" check "$TMP_DIR/t66_alias_scope.sdr" 2>&1)"
T66_AS_RC=$?
set -e
if [ "$T66_AS_RC" -eq 0 ] || ! printf '%s' "$T66_AS_ERR" | grep -q "defines unknown method 'eq'"; then
    echo "FAIL [stage2_alias_scope]: expected Other to reject 'def eq', got rc=$T66_AS_RC: $T66_AS_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/t66_dual_eq.sdr" << 'EOF'
data N { N(Int) }
instance Eq N {
    def (==)(a, b) = true
    def eq(a, b) = false
}
def main(): Void = ()
EOF
set +e
T66_DUAL_ERR="$("$SIDRA_BIN" check "$TMP_DIR/t66_dual_eq.sdr" 2>&1)"
T66_DUAL_RC=$?
set -e
if [ "$T66_DUAL_RC" -eq 0 ] || ! printf '%s' "$T66_DUAL_ERR" | grep -q "Duplicate implementation of method"; then
    echo "FAIL [stage2_dual_eq]: expected duplicate Eq method error, got rc=$T66_DUAL_RC: $T66_DUAL_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

# (i) P2 #5 & #6: `sidra doc` parenthesizes compound instance args and prints canonical concept methods
cat > "$TMP_DIR/t66_doc_generic.sdr" << 'EOF'
pub data Box a { Box(a) }
pub concept Named a { def label(x: a): String }
instance (Eq a) => Eq (Box a) {
    def (==)(x, y) = match (x, y) { (Box(a), Box(b)) -> a == b }
}
def main(): Void = ()
EOF
T66_DOC_GEN="$("$SIDRA_BIN" doc "$TMP_DIR/t66_doc_generic.sdr")"
if ! printf '%s' "$T66_DOC_GEN" | grep -q "instance (Eq a) => Eq (Box a)"; then
    echo "FAIL [stage2_doc_generic_parens]: expected 'instance (Eq a) => Eq (Box a)' in: $T66_DOC_GEN" >&2
    exit 1
fi
if ! printf '%s' "$T66_DOC_GEN" | grep -q "def label(x: a): String"; then
    echo "FAIL [stage2_doc_canonical_method]: expected 'def label(x: a): String' in: $T66_DOC_GEN" >&2
    exit 1
fi
PASS=$((PASS + 1))

# (j) P2 #8: Unconstrained `: forall` hint does not suggest moving non-existent constraints
cat > "$TMP_DIR/t66_forall_val.sdr" << 'EOF'
def id: forall a. a -> a = x -> x
def main(): Void = { let _ = id(1); () }
EOF
T66_FV_OUT="$("$SIDRA_BIN" check "$TMP_DIR/t66_forall_val.sdr" 2>&1)"
if ! printf '%s' "$T66_FV_OUT" | grep -q "without 'forall'"; then
    echo "FAIL [stage2_forall_val_hint]: expected 'without forall' hint, got: $T66_FV_OUT" >&2
    exit 1
fi
PASS=$((PASS + 1))

# (k) Round 2 P1 #1: Derived `: Eq` must NOT be hijacked by colliding `Other.(==)` or top-level `def (==)`
cat > "$TMP_DIR/t66_derive_eq_collide.sdr" << 'EOF'
data N(Int) : Eq
concept Other a { def (==)(x: a, y: a): Bool }
instance Other Int { def (==)(x, y) = false }
def main(): Void = printLn(if (N(1) == N(1)) "yes" else "no")
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t66_derive_eq_collide$EXE_EXT" "$TMP_DIR/t66_derive_eq_collide.sdr"
assert_eq "stage2_derive_eq_collide_native" "yes" "$("$TMP_DIR/t66_derive_eq_collide$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t66_derive_eq_collide.mjs" "$TMP_DIR/t66_derive_eq_collide.sdr"
    assert_eq "stage2_derive_eq_collide_js" "yes" "$(node "$TMP_DIR/t66_derive_eq_collide.mjs")"
fi

cat > "$TMP_DIR/t66_derive_eq_topop.sdr" << 'EOF'
data N(Int) : Eq
def (==)(x: Int, y: Int): Bool = false
def main(): Void = printLn(if (N(1) == N(1)) "yes" else "no")
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t66_derive_eq_topop$EXE_EXT" "$TMP_DIR/t66_derive_eq_topop.sdr"
assert_eq "stage2_derive_eq_topop_native" "yes" "$("$TMP_DIR/t66_derive_eq_topop$EXE_EXT")"

# (l) Round 2 P1 #2: User `extern def eq(...)` must NOT be lowered to built-in `eqInt`
cat > "$TMP_DIR/t66_extern_eq.c" << 'EOF'
#include <stdbool.h>
#include <stdint.h>
bool t66_review_false(int64_t x, int64_t y) { (void)x; (void)y; return false; }
EOF
cat > "$TMP_DIR/t66_extern_eq.sdr" << 'EOF'
extern "t66_review_false" def eq(x: Int, y: Int): Bool
def main(): Void = printLn(if (eq(1, 1)) "true" else "false")
EOF
"$SIDRA_BIN" -e -o "$TMP_DIR/t66_extern_eq.ll" "$TMP_DIR/t66_extern_eq.sdr"
"$CC" $HOST_CC_TARGET -O2 -Wno-override-module $HOST_CC_PTHREAD \
    -x ir "$TMP_DIR/t66_extern_eq.ll" -x c "$TMP_DIR/t66_extern_eq.c" -x none "$SIDRA_RUNTIME" $HOST_CC_LIBS \
    -o "$TMP_DIR/t66_extern_eq$EXE_EXT"
assert_eq "stage2_extern_eq_shadow_native" "false" "$("$TMP_DIR/t66_extern_eq$EXE_EXT")"

# (m) Round 2 P2 #1: Cross-module `instance Eq` alongside `concept Other { def (==) }` must not prefix Eq method
mkdir -p "$TMP_DIR/t66_xmod/src"
cat > "$TMP_DIR/t66_xmod/sidra.toml" << 'EOF'
[package]
name = "t66_xmod"
version = "0.1.0"
EOF
cat > "$TMP_DIR/t66_xmod/src/things.sdr" << 'EOF'
pub data N(Int)
instance Eq N { def (==)(a, b) = true }
pub concept Other a { def (==)(a: a, b: a): Bool }
instance Other N { def (==)(a, b) = false }
EOF
cat > "$TMP_DIR/t66_xmod/src/main.sdr" << 'EOF'
use things.N
def main(): Void = printLn(if (N(1) == N(2)) "Eq" else "Other")
EOF
ABS_SIDRA_66="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT_66="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
T66_XMOD_CHK="$(cd "$TMP_DIR/t66_xmod" && "$ABS_SIDRA_66" check 2>&1)"
if printf '%s' "$T66_XMOD_CHK" | grep -q "warning\|error"; then
    echo "FAIL [stage2_xmod_eq_zero_warn]: unexpected diag: $T66_XMOD_CHK" >&2
    exit 1
fi
(cd "$TMP_DIR/t66_xmod" && "$ABS_SIDRA_66" build --runtime "$ABS_RT_66" -o "$TMP_DIR/t66_xmod/app$EXE_EXT")
assert_eq "stage2_xmod_eq_collide" "Eq" "$("$TMP_DIR/t66_xmod/app$EXE_EXT")"

# (n) Round 2 P2 #2: `sidra doc` concept signatures (default method + value method) round-trip cleanly with 0 warnings
cat > "$TMP_DIR/t66_doc_rt_src.sdr" << 'EOF'
pub concept Limit a {
    def limit: a,
    def label(x: a): String = "x"
}
def main(): Void = ()
EOF
T66_DOC_RT="$("$SIDRA_BIN" doc "$TMP_DIR/t66_doc_rt_src.sdr")"
cat > "$TMP_DIR/t66_doc_rt_check.sdr" << EOF
$T66_DOC_RT
def main(): Void = ()
EOF
T66_DOC_RT_CHK="$("$SIDRA_BIN" check "$TMP_DIR/t66_doc_rt_check.sdr" 2>&1)"
if printf '%s' "$T66_DOC_RT_CHK" | grep -q "warning\|error"; then
    echo "FAIL [stage2_doc_concept_roundtrip]: expected clean roundtrip, got: $T66_DOC_RT_CHK (doc was: $T66_DOC_RT)" >&2
    exit 1
fi
PASS=$((PASS + 1))

# (o) Round 3 P1 #1 & P2 #2: Value concept methods (default, abstract, typed, polymorphic) across Native/-g/JS/WasmGC
cat > "$TMP_DIR/t66_value_method.sdr" << 'EOF'
use std.str.intToStr
data Box a (a)
concept Empty a { def empty: List a = Nil }
instance Empty Int {}
instance Empty (Box a) { def empty = Nil }
concept Limit a { def limit: a }
instance Limit Int { def limit = 42 }
instance Limit String { def limit: String = "ok" }
def main(): Void = {
    let xs: List Int = empty;
    let bs: List (Box Int) = empty;
    let n: Int = limit;
    let s: String = limit;
    let a = match xs { Nil -> "nil", Cons(_, _) -> "cons" };
    let b = match bs { Nil -> "nil", Cons(_, _) -> "cons" };
    printLn(a + "|" + b + "|" + intToStr(n) + "|" + s)
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t66_value_method$EXE_EXT" "$TMP_DIR/t66_value_method.sdr"
assert_eq "stage2_value_method_native" "nil|nil|42|ok" "$("$TMP_DIR/t66_value_method$EXE_EXT")"
"$SIDRA_BIN" -g --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t66_value_method_dbg$EXE_EXT" "$TMP_DIR/t66_value_method.sdr"
assert_eq "stage2_value_method_dbg" "nil|nil|42|ok" "$("$TMP_DIR/t66_value_method_dbg$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t66_value_method.mjs" "$TMP_DIR/t66_value_method.sdr"
    assert_eq "stage2_value_method_js" "nil|nil|42|ok" "$(node "$TMP_DIR/t66_value_method.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t66_value_method_wgc.wasm" "$TMP_DIR/t66_value_method.sdr"
    assert_eq "stage2_value_method_wasmgc" "nil|nil|42|ok" "$(node "$TMP_DIR/t66_value_method_wgc.mjs")"
fi

# (p) Round 3 P1 #2: Derived Rem, BitOr, Ushr must NOT be hijacked by colliding concept methods
cat > "$TMP_DIR/t66_derive_ops_collide.sdr" << 'EOF'
use std.str.intToStr
data N(Int) : Rem, BitOr, Ushr
concept BadRem a { def (%)(x: a, y: a): a }
instance BadRem Int { def (%)(x, y) = 99 }
concept BadOr a { def (|)(x: a, y: a): a }
instance BadOr Int { def (|)(x, y) = 99 }
concept BadUshr a { def (>>>)(x: a, y: Int): a }
instance BadUshr Int { def (>>>)(x, y) = 99 }
def unwrap(n: N): Int = match n { N(x) -> x }
def main(): Void = {
    let a = unwrap(N(7) % N(2));
    let b = unwrap(N(2) | N(1));
    let c = unwrap(N(8) >>> 1);
    printLn(intToStr(a) + "|" + intToStr(b) + "|" + intToStr(c))
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t66_derive_ops_collide$EXE_EXT" "$TMP_DIR/t66_derive_ops_collide.sdr"
assert_eq "stage2_derive_ops_collide_native" "1|3|4" "$("$TMP_DIR/t66_derive_ops_collide$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t66_derive_ops_collide.mjs" "$TMP_DIR/t66_derive_ops_collide.sdr"
    assert_eq "stage2_derive_ops_collide_js" "1|3|4" "$(node "$TMP_DIR/t66_derive_ops_collide.mjs")"
fi

# (q) Round 3 P2 #1: Entry-module concept shadowing prelude prim name (`arrayLen`)
cat > "$TMP_DIR/t66_root_shadow_concept.sdr" << 'EOF'
use std.str.intToStr
data Bag(Int)
concept Measure a { def arrayLen(x: a): Int }
instance Measure Bag { def arrayLen(b) = match b { Bag(n) -> n * 10 } }
def main(): Void = printLn(intToStr(arrayLen(Bag(7))))
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t66_root_shadow_concept$EXE_EXT" "$TMP_DIR/t66_root_shadow_concept.sdr"
assert_eq "stage2_root_shadow_concept_native" "70" "$("$TMP_DIR/t66_root_shadow_concept$EXE_EXT")"

# (r) Round 4 P1 #1: Top-level constant reading value concept method (no global init ordering hazard)
cat > "$TMP_DIR/t66_val_top_init.sdr" << 'EOF'
concept Selected a { def selected: a }
instance Selected Int { def selected = 7 }
def cached: Int = selected
def main(): Void = printLn(if (cached == 7) "seven" else "wrong")
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t66_val_top_init$EXE_EXT" "$TMP_DIR/t66_val_top_init.sdr"
assert_eq "stage2_val_top_init_native" "seven" "$("$TMP_DIR/t66_val_top_init$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t66_val_top_init.mjs" "$TMP_DIR/t66_val_top_init.sdr"
    assert_eq "stage2_val_top_init_js" "seven" "$(node "$TMP_DIR/t66_val_top_init.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t66_val_top_init_wgc.wasm" "$TMP_DIR/t66_val_top_init.sdr"
    assert_eq "stage2_val_top_init_wasmgc" "seven" "$(node "$TMP_DIR/t66_val_top_init_wgc.mjs")"
fi

# (s) Round 4 P1 #2: Function-valued concept methods (alias, closure factory, polymorphic, value-as-fn)
cat > "$TMP_DIR/t66_fn_val_method.sdr" << 'EOF'
use std.str.intToStr
data Box a (a)
def inc(x: Int): Int = x + 1
def picker(flag: Bool): (Box a) -> Box a = b -> if (flag) b else b
def apply1(f: Int -> Int, x: Int): Int = f(x)
concept Choice a { def step: a -> a }
instance Choice Int { def step = inc }
instance Choice (Box a) { def step = picker(true) }
concept Holder a { def fnVal: a }
instance Holder (Int -> Int) { def fnVal = inc }
def main(): Void = {
    let a = step(10);
    let b = apply1(step, 20);
    let c = match step(Box(33)) { Box(v) -> v };
    let d = fnVal(40);
    printLn(intToStr(a) + "|" + intToStr(b) + "|" + intToStr(c) + "|" + intToStr(d))
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t66_fn_val_method$EXE_EXT" "$TMP_DIR/t66_fn_val_method.sdr"
assert_eq "stage2_fn_val_method_native" "11|21|33|41" "$("$TMP_DIR/t66_fn_val_method$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t66_fn_val_method.mjs" "$TMP_DIR/t66_fn_val_method.sdr"
    assert_eq "stage2_fn_val_method_js" "11|21|33|41" "$(node "$TMP_DIR/t66_fn_val_method.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t66_fn_val_method_wgc.wasm" "$TMP_DIR/t66_fn_val_method.sdr"
    assert_eq "stage2_fn_val_method_wasmgc" "11|21|33|41" "$(node "$TMP_DIR/t66_fn_val_method_wgc.mjs")"
fi

# (t) Round 4 P1 #3: Recursive polymorphic value concept method (`Box Int` & `Box (Box Int)`) on Native/-g/JS/WasmGC
cat > "$TMP_DIR/t66_poly_rec_val.sdr" << 'EOF'
use std.str.intToStr
data Box a (a)
concept Seed a { def seed: a }
instance Seed Int { def seed = 7 }
instance (Seed a) => Seed (Box a) { def seed = Box(seed) }
def main(): Void = {
    let n1: Box Int = seed;
    let n2: Box (Box Int) = seed;
    let v1 = match n1 { Box(v) -> v };
    let v2 = match n2 { Box(Box(v)) -> v };
    printLn(intToStr(v1) + "|" + intToStr(v2))
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t66_poly_rec_val$EXE_EXT" "$TMP_DIR/t66_poly_rec_val.sdr"
assert_eq "stage2_poly_rec_val_native" "7|7" "$("$TMP_DIR/t66_poly_rec_val$EXE_EXT")"
"$SIDRA_BIN" -g --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t66_poly_rec_val_dbg$EXE_EXT" "$TMP_DIR/t66_poly_rec_val.sdr"
assert_eq "stage2_poly_rec_val_dbg" "7|7" "$("$TMP_DIR/t66_poly_rec_val_dbg$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t66_poly_rec_val.mjs" "$TMP_DIR/t66_poly_rec_val.sdr"
    assert_eq "stage2_poly_rec_val_js" "7|7" "$(node "$TMP_DIR/t66_poly_rec_val.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t66_poly_rec_val_wgc.wasm" "$TMP_DIR/t66_poly_rec_val.sdr"
    assert_eq "stage2_poly_rec_val_wasmgc" "7|7" "$(node "$TMP_DIR/t66_poly_rec_val_wgc.mjs")"
fi

# (u) Round 4 P2 #1: Explicit type annotation on instance value impl is checked
cat > "$TMP_DIR/t66_inst_val_bad_ann.sdr" << 'EOF'
concept C a { def k: a }
instance C Int { def k: String = 7 }
def main(): Void = ()
EOF
set +e
"$SIDRA_BIN" check "$TMP_DIR/t66_inst_val_bad_ann.sdr" >/dev/null 2>&1
T66_BANN_RC=$?
set -e
if [ "$T66_BANN_RC" -eq 0 ]; then
    echo "FAIL [stage2_inst_val_bad_ann]: expected type error for 'def k: String = 7'" >&2
    exit 1
fi
PASS=$((PASS + 1))

# (v) Round 4 P2 #2: User `concept KnownLabel` shadowing prelude prim name (`arrayLen`)
cat > "$TMP_DIR/t66_user_knownlabel_shadow.sdr" << 'EOF'
use std.str.intToStr
data Bag(Int)
concept KnownLabel a { def arrayLen(x: a): Int }
instance KnownLabel Bag { def arrayLen(x) = 13 }
def main(): Void = printLn(intToStr(arrayLen(Bag(1))))
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t66_user_knownlabel_shadow$EXE_EXT" "$TMP_DIR/t66_user_knownlabel_shadow.sdr"
assert_eq "stage2_user_knownlabel_shadow_native" "13" "$("$TMP_DIR/t66_user_knownlabel_shadow$EXE_EXT")"

# (w) Round 5 P1 #1: Impure concept value method rejected in contracts (both direct and via helper), pure allowed
cat > "$TMP_DIR/t66_impure_val_direct.sdr" << 'EOF'
def ticks: Cell Int = cell 0
def tick(): Bool = { ticks <- @ticks + 1; true }
concept Flag a { def flag: a }
instance Flag Bool { def flag = tick() }
def f(x: Int): Int
    requires flag
= x
def main(): Void = { let _ = f(7); () }
EOF
set +e
T66_IVD_ERR="$("$SIDRA_BIN" check "$TMP_DIR/t66_impure_val_direct.sdr" 2>&1)"
T66_IVD_RC=$?
set -e
if [ "$T66_IVD_RC" -eq 0 ] || ! printf '%s' "$T66_IVD_ERR" | grep -q "Purity error"; then
    echo "FAIL [stage2_impure_val_direct]: expected Purity error, got rc=$T66_IVD_RC: $T66_IVD_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/t66_impure_val_helper.sdr" << 'EOF'
def ticks: Cell Int = cell 0
def tick(): Bool = { ticks <- @ticks + 1; true }
concept Flag a { def flag: a }
instance Flag Bool { def flag = tick() }
def helper(): Bool = flag
def f(x: Int): Int
    requires helper()
= x
def main(): Void = { let _ = f(7); () }
EOF
set +e
T66_IVH_ERR="$("$SIDRA_BIN" check "$TMP_DIR/t66_impure_val_helper.sdr" 2>&1)"
T66_IVH_RC=$?
set -e
if [ "$T66_IVH_RC" -eq 0 ] || ! printf '%s' "$T66_IVH_ERR" | grep -q "Purity error"; then
    echo "FAIL [stage2_impure_val_helper]: expected Purity error via helper, got rc=$T66_IVH_RC: $T66_IVH_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

# (x) Round 5 P1 #2: Function-returning generic value method evaluates ONCE at binding point (no deferred eta-wrap)
cat > "$TMP_DIR/t66_fn_val_eval_once.sdr" << 'EOF'
use std.str.intToStr
def useInc: Cell Bool = cell true
def picks: Cell Int = cell 0
def inc(x: Int): Int = x + 1
def dec(x: Int): Int = x - 1
def pick(): Int -> Int = {
    picks <- @picks + 1;
    if (@useInc) inc else dec
}
concept Holder a { def next: a }
instance Holder (Int -> Int) { def next = pick() }
def main(): Void = {
    let saved: Int -> Int = next;
    let p1 = @picks;
    useInc <- false;
    let r1 = saved(10);
    let r2 = saved(20);
    let p2 = @picks;
    printLn(intToStr(p1) + "|" + intToStr(r1) + "|" + intToStr(r2) + "|" + intToStr(p2))
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t66_fn_val_eval_once$EXE_EXT" "$TMP_DIR/t66_fn_val_eval_once.sdr"
assert_eq "stage2_fn_val_eval_once_native" "1|11|21|1" "$("$TMP_DIR/t66_fn_val_eval_once$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t66_fn_val_eval_once.mjs" "$TMP_DIR/t66_fn_val_eval_once.sdr"
    assert_eq "stage2_fn_val_eval_once_js" "1|11|21|1" "$(node "$TMP_DIR/t66_fn_val_eval_once.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t66_fn_val_eval_once_wgc.wasm" "$TMP_DIR/t66_fn_val_eval_once.sdr"
    assert_eq "stage2_fn_val_eval_once_wasmgc" "1|11|21|1" "$(node "$TMP_DIR/t66_fn_val_eval_once_wgc.mjs")"
fi

# (y) Round 6 P1: Calling function value returned by concept value method rejected in contracts (direct & via helper),
#     while merely binding the closure (alias or lambda) without calling it is pure
cat > "$TMP_DIR/t66_fnval_call_alias.sdr" << 'EOF'
def hits = cell 0
def tick(x: Int): Bool = { hits <- @hits + 1; true }
concept Holder a { def fnVal: a }
instance Holder (Int -> Bool) { def fnVal = tick }
def seven(x: Int): Int
    requires fnVal(x)
= 7
def main(): Void = { let _ = seven(0); () }
EOF
set +e
T66_FVCA_ERR="$("$SIDRA_BIN" check "$TMP_DIR/t66_fnval_call_alias.sdr" 2>&1)"
T66_FVCA_RC=$?
set -e
if [ "$T66_FVCA_RC" -eq 0 ] || ! printf '%s' "$T66_FVCA_ERR" | grep -q "Purity error"; then
    echo "FAIL [stage2_fnval_call_alias]: expected Purity error, got rc=$T66_FVCA_RC: $T66_FVCA_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/t66_fnval_call_helper.sdr" << 'EOF'
def hits = cell 0
def tick(x: Int): Bool = { hits <- @hits + 1; true }
concept Holder a { def fnVal: a }
instance Holder (Int -> Bool) { def fnVal = tick }
def helper(x: Int): Bool = fnVal(x)
def seven(x: Int): Int
    requires helper(x)
= 7
def main(): Void = { let _ = seven(0); () }
EOF
set +e
T66_FVCH_ERR="$("$SIDRA_BIN" check "$TMP_DIR/t66_fnval_call_helper.sdr" 2>&1)"
T66_FVCH_RC=$?
set -e
if [ "$T66_FVCH_RC" -eq 0 ] || ! printf '%s' "$T66_FVCH_ERR" | grep -q "Purity error"; then
    echo "FAIL [stage2_fnval_call_helper]: expected Purity error via helper, got rc=$T66_FVCH_RC: $T66_FVCH_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/t66_fnval_save_lambda.sdr" << 'EOF'
def hits = cell 0
def tick(x: Int): Bool = { hits <- @hits + 1; true }
concept Holder a { def fnVal: a }
instance Holder (Int -> Bool) { def fnVal = (x: Int) -> tick(x) }
def seven(x: Int): Int
    requires { let _saved: Int -> Bool = fnVal; true }
= 7
def main(): Void = { let _ = seven(0); () }
EOF
T66_FVSL_CHK="$("$SIDRA_BIN" check "$TMP_DIR/t66_fnval_save_lambda.sdr" 2>&1)"
if printf '%s' "$T66_FVSL_CHK" | grep -q "error\|warning"; then
    echo "FAIL [stage2_fnval_save_lambda]: expected clean check for uninvoked lambda, got: $T66_FVSL_CHK" >&2
    exit 1
fi
PASS=$((PASS + 1))

# (z) Round 6 P2: Concrete pure value instance (`Flag Bool`) is NOT tainted by unused impure `Flag Int`
cat > "$TMP_DIR/t66_val_purity_precision.sdr" << 'EOF'
def hits = cell 0
concept Flag a { def flag: a }
instance Flag Bool { def flag = true }
instance Flag Int { def flag = { hits <- @hits + 1; 3 } }
def seven(x: Int): Int
    requires flag
= 7
def main(): Void = { let _ = seven(0); () }
EOF
T66_VPP_CHK="$("$SIDRA_BIN" check "$TMP_DIR/t66_val_purity_precision.sdr" 2>&1)"
if printf '%s' "$T66_VPP_CHK" | grep -q "error\|warning"; then
    echo "FAIL [stage2_val_purity_precision]: expected concrete pure Flag Bool to pass, got: $T66_VPP_CHK" >&2
    exit 1
fi
PASS=$((PASS + 1))

# (aa) Round 7 P1: Calling top-level non-ExAbs closure value (`def selected = factory()`) rejected in contracts (direct & helper)
cat > "$TMP_DIR/t66_topval_fn_call.sdr" << 'EOF'
def hits = cell 0
def tick(x: Int): Bool = { hits <- @hits + 1; true }
def factory(): Int -> Bool = (v: Int) -> tick(v)
def selected: Int -> Bool = factory()
def seven(x: Int): Int
    requires selected(x)
= 7
def main(): Void = { let _ = seven(0); () }
EOF
set +e
T66_TVFC_ERR="$("$SIDRA_BIN" check "$TMP_DIR/t66_topval_fn_call.sdr" 2>&1)"
T66_TVFC_RC=$?
set -e
if [ "$T66_TVFC_RC" -eq 0 ] || ! printf '%s' "$T66_TVFC_ERR" | grep -q "Purity error"; then
    echo "FAIL [stage2_topval_fn_call]: expected Purity error, got rc=$T66_TVFC_RC: $T66_TVFC_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/t66_topval_fn_helper.sdr" << 'EOF'
def hits = cell 0
def tick(x: Int): Bool = { hits <- @hits + 1; true }
def factory(): Int -> Bool = (v: Int) -> tick(v)
def selected: Int -> Bool = factory()
def helper(x: Int): Bool = selected(x)
def seven(x: Int): Int
    requires helper(x)
= 7
def main(): Void = { let _ = seven(0); () }
EOF
set +e
T66_TVFH_ERR="$("$SIDRA_BIN" check "$TMP_DIR/t66_topval_fn_helper.sdr" 2>&1)"
T66_TVFH_RC=$?
set -e
if [ "$T66_TVFH_RC" -eq 0 ] || ! printf '%s' "$T66_TVFH_ERR" | grep -q "Purity error"; then
    echo "FAIL [stage2_topval_fn_helper]: expected Purity error via helper, got rc=$T66_TVFH_RC: $T66_TVFH_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

# (ab) Round 7 P2: Multi-param FunDep concept (`Pick a b | a -> b`) resolves concrete pure `Pick Bool String` without taint from `Pick Int String`
cat > "$TMP_DIR/t66_fundep_val_purity.sdr" << 'EOF'
def hits = cell 0
concept Pick a b | a -> b {
    def pick: a,
    def other(x: a): b
}
instance Pick Bool String {
    def pick = true
    def other(x) = "b"
}
instance Pick Int String {
    def pick = { hits <- @hits + 1; 7 }
    def other(x) = "i"
}
def seven(x: Int): Int
    requires pick
= 7
def main(): Void = { let _ = seven(0); () }
EOF
T66_FDVP_CHK="$("$SIDRA_BIN" check "$TMP_DIR/t66_fundep_val_purity.sdr" 2>&1)"
if printf '%s' "$T66_FDVP_CHK" | grep -q "error\|warning"; then
    echo "FAIL [stage2_fundep_val_purity]: expected pure Pick Bool String to pass, got: $T66_FDVP_CHK" >&2
    exit 1
fi
PASS=$((PASS + 1))

# (ac) Round 8 P1: Impure Eq (both legacy `eq(x,x)` and canonical `x == x` / `x != x`, direct and via helper)
#      rejected in contracts, while pure Eq instances and primitive `==` remain pure
cat > "$TMP_DIR/t66_impure_eq_legacy.sdr" << 'EOF'
def hits = cell 0
data Box(Int)
instance Eq Box { def eq(a, b) = { hits <- @hits + 1; true } }
def seven(x: Box): Int
    requires eq(x, x)
= 7
def main(): Void = { let _ = seven(Box(1)); () }
EOF
set +e
T66_IEQL_ERR="$("$SIDRA_BIN" check "$TMP_DIR/t66_impure_eq_legacy.sdr" 2>&1)"
T66_IEQL_RC=$?
set -e
if [ "$T66_IEQL_RC" -eq 0 ] || ! printf '%s' "$T66_IEQL_ERR" | grep -q "Purity error"; then
    echo "FAIL [stage2_impure_eq_legacy]: expected Purity error for impure legacy eq, got rc=$T66_IEQL_RC: $T66_IEQL_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/t66_impure_eq_infix.sdr" << 'EOF'
def hits = cell 0
data Box(Int)
instance Eq Box { def (==)(a, b) = { hits <- @hits + 1; true } }
def helper(x: Box): Bool = x == x
def seven(x: Box): Int
    requires helper(x)
= 7
def main(): Void = { let _ = seven(Box(1)); () }
EOF
set +e
T66_IEQI_ERR="$("$SIDRA_BIN" check "$TMP_DIR/t66_impure_eq_infix.sdr" 2>&1)"
T66_IEQI_RC=$?
set -e
if [ "$T66_IEQI_RC" -eq 0 ] || ! printf '%s' "$T66_IEQI_ERR" | grep -q "Purity error"; then
    echo "FAIL [stage2_impure_eq_infix]: expected Purity error for impure infix == via helper, got rc=$T66_IEQI_RC: $T66_IEQI_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/t66_pure_eq_alongside_impure.sdr" << 'EOF'
def hits = cell 0
data ImpureBox(Int)
data PureBox(Int)
instance Eq ImpureBox { def (==)(a, b) = { hits <- @hits + 1; true } }
instance Eq PureBox { def (==)(a, b) = true }
def eq(a: ImpureBox, b: ImpureBox): Bool = true
def seven(p: PureBox, q: ImpureBox): Int
    requires p == p && 1 == 1 && eq(q, q)
= 7
def main(): Void = { let _ = seven(PureBox(1), ImpureBox(2)); () }
EOF
T66_PEQ_CHK="$("$SIDRA_BIN" check "$TMP_DIR/t66_pure_eq_alongside_impure.sdr" 2>&1)"
if printf '%s' "$T66_PEQ_CHK" | grep -q "error\|warning"; then
    echo "FAIL [stage2_pure_eq_alongside_impure]: expected pure Eq PureBox, primitive ==, and pure user eq to pass, got: $T66_PEQ_CHK" >&2
    exit 1
fi
PASS=$((PASS + 1))

# (ad) Round 9 P1: Impure `Eq Void` and hetero `Add Int Bool Bool` must be rejected in contracts (no over-broad prim fast-path)
cat > "$TMP_DIR/t66_impure_eq_void.sdr" << 'EOF'
def hits = cell 0
instance Eq Void { def (==)(a, b) = { hits <- @hits + 1; true } }
def seven(x: Void): Int
    requires x == x
= 7
def main(): Void = { let _ = seven(()); () }
EOF
set +e
T66_IEQV_ERR="$("$SIDRA_BIN" check "$TMP_DIR/t66_impure_eq_void.sdr" 2>&1)"
T66_IEQV_RC=$?
set -e
if [ "$T66_IEQV_RC" -eq 0 ] || ! printf '%s' "$T66_IEQV_ERR" | grep -q "Purity error"; then
    echo "FAIL [stage2_impure_eq_void]: expected Purity error for impure Eq Void, got rc=$T66_IEQV_RC: $T66_IEQV_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/t66_impure_hetero_add.sdr" << 'EOF'
def hits = cell 0
instance Add Int Bool Bool { def (+)(a, b) = { hits <- @hits + 1; true } }
def seven(x: Bool): Int
    requires 1 + x
= 7
def main(): Void = { let _ = seven(true); () }
EOF
set +e
T66_IHA_ERR="$("$SIDRA_BIN" check "$TMP_DIR/t66_impure_hetero_add.sdr" 2>&1)"
T66_IHA_RC=$?
set -e
if [ "$T66_IHA_RC" -eq 0 ] || ! printf '%s' "$T66_IHA_ERR" | grep -q "Purity error"; then
    echo "FAIL [stage2_impure_hetero_add]: expected Purity error for impure Add Int Bool Bool, got rc=$T66_IHA_RC: $T66_IHA_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

# 67. Stage 4: `TkCell` prefix keyword, `let...in`/`in` removal, contextual `forall`, single-position tuple deriving & removed builtins
cat > "$TMP_DIR/t67_stage4_pos.sdr" << 'EOF'
use std.str.intToStr
use std.simd.{U8x16, strSpan, simdLoadStrTail, simdLoadSpanTail, reduceAdd}

data Tok(Int) : Eq

def keepHkt(x: forall a): forall a = x
def keepHktList(x: forall (List a)): forall (List a) = x
def keepFirstOrder(x: forall): forall
    requires true
= x

def okForallArrow(x: Int): Int
    requires forall (i: Int) -> i == i
= x

def okExistsArrow(x: Int): Int
    requires exists (i: Int) -> i == x
= x

def main(): Void = {
    let in = 12;
    let forall = 30;
    let c1 = cell(in);
    let c2 = cell (forall);
    let c3 = cell 100;
    c1 <- @c1 + 1;
    let eqOk = if (Tok(1) == Tok(1) && !(Tok(1) == Tok(2))) 1 else 0;
    let s17 = "0123456789ABCDEFG";
    let v0: U8x16 = simdLoadStrTail(s17, 17, 0);
    let v2: U8x16 = simdLoadStrTail(s17, 15, 2);
    let v16: U8x16 = simdLoadStrTail(s17, 1, 16);
    let sp = strSpan(s17);
    let sp2: U8x16 = simdLoadSpanTail(sp, 15);
    let hktOk = match keepHkt(Some(1)) { Some(n) -> n, None -> 0 }
        + match keepHktList(Some([2])) { Some(_) -> 1, None -> 0 }
        + keepFirstOrder(3)
        + okForallArrow(0) + okExistsArrow(0);
    printLn(
        intToStr(@c1) + "|" + intToStr(@c2) + "|" + intToStr(@c3) + "|" + intToStr(eqOk) + "|"
        + intToStr(reduceAdd(v0)) + "|" + intToStr(reduceAdd(v2)) + "|" + intToStr(reduceAdd(v16)) + "|"
        + intToStr(reduceAdd(sp2)) + "|" + intToStr(hktOk)
    )
}
EOF
"$SIDRA_BIN" check "$TMP_DIR/t67_stage4_pos.sdr" >/dev/null
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t67_stage4_pos$EXE_EXT" "$TMP_DIR/t67_stage4_pos.sdr"
assert_eq "stage4_pos_native" "13|30|100|1|0|141|185|141|5" "$("$TMP_DIR/t67_stage4_pos$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t67_stage4_pos.mjs" "$TMP_DIR/t67_stage4_pos.sdr"
    assert_eq "stage4_pos_js" "13|30|100|1|0|141|185|141|5" "$(node "$TMP_DIR/t67_stage4_pos.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t67_stage4_pos_wgc.wasm" "$TMP_DIR/t67_stage4_pos.sdr"
    assert_eq "stage4_pos_wasmgc" "13|30|100|1|0|141|185|141|5" "$(node "$TMP_DIR/t67_stage4_pos_wgc.mjs")"
fi

# User-defined ADT named `Arena` must use traced pointer-array layout (never stale built-in noscan/Record)
cat > "$TMP_DIR/t67_user_arena_adt.sdr" << 'EOF'
pub data Arena {
    Label(String),
    Empty,
}

pub def makeArenas(n: Int): MutArray Arena = arrayNew(n, Label("ok"))

def main(): Void = {
    let localArr = arrayNew(2, Label("local"));
    let escArr = makeArenas(2);
    let s1 = match arrayGet(localArr, 0) { Label(s) -> s, Empty -> "" };
    let s2 = match arrayGet(escArr, 1) { Label(s) -> s, Empty -> "" };
    printLn(s1 + "|" + s2)
}
EOF
"$SIDRA_BIN" -e --dump-core "$TMP_DIR/t67_user_arena_adt.sdrcore" -o "$TMP_DIR/t67_user_arena_adt.ll" "$TMP_DIR/t67_user_arena_adt.sdr"
if grep -q "noscan-array" "$TMP_DIR/t67_user_arena_adt.sdrcore"; then
    echo "FAIL [stage4_user_arena_core]: user ADT Arena emitted noscan-array instead of pointer-array" >&2
    exit 1
fi
if ! awk '/define .*@makeArenas\(/,/^}/' "$TMP_DIR/t67_user_arena_adt.ll" | grep -qE "@gc_alloc(_typed_array|_typed)?\("; then
    echo "FAIL [stage4_user_arena_llvm]: makeArenas should allocate via @gc_alloc/@gc_alloc_typed_array, not atomic/noscan" >&2
    exit 1
fi
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t67_user_arena_adt$EXE_EXT" "$TMP_DIR/t67_user_arena_adt.sdr"
assert_eq "stage4_user_arena_native" "local|ok" "$("$TMP_DIR/t67_user_arena_adt$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t67_user_arena_adt.mjs" "$TMP_DIR/t67_user_arena_adt.sdr"
    if [ ! -f "$TMP_DIR/t67_user_arena_adt.d.ts" ] || grep -q "Record<string, unknown>" "$TMP_DIR/t67_user_arena_adt.d.ts"; then
        echo "FAIL [stage4_user_arena_dts]: user ADT Arena missing .d.ts or leaked stale Record<string, unknown>" >&2
        exit 1
    fi
    assert_eq "stage4_user_arena_js" "local|ok" "$(node "$TMP_DIR/t67_user_arena_adt.mjs")"
fi
PASS=$((PASS + 1))

# `forall` return type followed by dotted contract clauses (`requires flag.enabled` / `ensures` / HKT `forall a`)
cat > "$TMP_DIR/t67_forall_dotted_contract.sdr" << 'EOF'
use std.str.intToStr

data Flag { enabled: Bool }

pub def keepFlag(x: forall, flag: Flag): forall
    requires flag.enabled
= x

pub def keepFlagHkt(x: forall a, flag: Flag): forall a
    requires flag.enabled
= x

def main(): Void = {
    let a = keepFlag(7, Flag { enabled: true });
    let b = match keepFlagHkt(Some(5), Flag { enabled: true }) { Some(n) -> n, None -> 0 };
    printLn(intToStr(a + b))
}
EOF
"$SIDRA_BIN" check "$TMP_DIR/t67_forall_dotted_contract.sdr" >/dev/null
T67_FDOC="$("$SIDRA_BIN" doc --all "$TMP_DIR/t67_forall_dotted_contract.sdr")"
if ! printf '%s' "$T67_FDOC" | grep -q "def keepFlag(x: forall, flag: Flag): forall"; then
    echo "FAIL [stage4_forall_dotted_contract_doc]: keepFlag return type corrupted in sidra doc: $T67_FDOC" >&2
    exit 1
fi
"$SIDRA_BIN" --contracts=check --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t67_forall_dotted_contract$EXE_EXT" "$TMP_DIR/t67_forall_dotted_contract.sdr"
assert_eq "stage4_forall_dotted_contract_ok" "12" "$("$TMP_DIR/t67_forall_dotted_contract$EXE_EXT")"

cat > "$TMP_DIR/t67_forall_dotted_contract_fail.sdr" << 'EOF'
data Flag { enabled: Bool }

def keepFlag(x: forall, flag: Flag): forall
    requires flag.enabled
= x

def main(): Void = {
    let _ = keepFlag(7, Flag { enabled: false });
    ()
}
EOF
"$SIDRA_BIN" --contracts=check --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t67_forall_dotted_contract_fail$EXE_EXT" "$TMP_DIR/t67_forall_dotted_contract_fail.sdr"
set +e
T67_FFAIL_OUT="$("$TMP_DIR/t67_forall_dotted_contract_fail$EXE_EXT" 2>&1)"
T67_FFAIL_RC=$?
set -e
if [ "$T67_FFAIL_RC" -eq 0 ] || ! printf '%s' "$T67_FFAIL_OUT" | grep -q "requires violated"; then
    echo "FAIL [stage4_forall_dotted_contract_violated]: expected requires violated, got rc=$T67_FFAIL_RC: $T67_FFAIL_OUT" >&2
    exit 1
fi
echo "PASS [stage4_forall_dotted_contract]: forall return type + dotted requires clause verified"
PASS=$((PASS + 1))

# `simdLoadStrTail` upper-bounds check must trap cleanly on out-of-bounds short and full tails across all backends
for oob_case in "short|2|2" "full|0|16"; do
    oob_tag="${oob_case%%|*}"
    oob_rest="${oob_case#*|}"
    oob_off="${oob_rest%%|*}"
    oob_rem="${oob_rest#*|}"
    cat > "$TMP_DIR/t67_simd_oob_${oob_tag}.sdr" << EOF
use std.simd.{U8x16, simdLoadStrTail, reduceAdd}
use std.str.intToStr
def main(): Void = {
    let v: U8x16 = simdLoadStrTail("abc", ${oob_off}, ${oob_rem});
    printLn(intToStr(reduceAdd(v)))
}
EOF
    "$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t67_simd_oob_${oob_tag}$EXE_EXT" "$TMP_DIR/t67_simd_oob_${oob_tag}.sdr"
    if "$TMP_DIR/t67_simd_oob_${oob_tag}$EXE_EXT" >/dev/null 2>&1; then
        echo "FAIL [stage4_simd_oob_${oob_tag}_native]: expected OOB trap" >&2
        exit 1
    fi
    if command -v node >/dev/null 2>&1; then
        "$SIDRA_BIN" --target js -o "$TMP_DIR/t67_simd_oob_${oob_tag}.mjs" "$TMP_DIR/t67_simd_oob_${oob_tag}.sdr"
        if node "$TMP_DIR/t67_simd_oob_${oob_tag}.mjs" >/dev/null 2>&1; then
            echo "FAIL [stage4_simd_oob_${oob_tag}_js]: expected OOB trap" >&2
            exit 1
        fi
        "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t67_simd_oob_${oob_tag}_wgc.wasm" "$TMP_DIR/t67_simd_oob_${oob_tag}.sdr"
        if node "$TMP_DIR/t67_simd_oob_${oob_tag}_wgc.mjs" >/dev/null 2>&1; then
            echo "FAIL [stage4_simd_oob_${oob_tag}_wgc]: expected OOB trap" >&2
            exit 1
        fi
    fi
done
echo "PASS [stage4_simd_tail_oob]: simdLoadStrTail upper-bounds traps verified across native/js/wasmgc"
PASS=$((PASS + 1))

# Negative checks: `cell` as ident, `let ... in`, `data X : Eq (Int)`, multi-line quantifier dot, removed builtins, internal `__arrayClearSlot`
for case_spec in \
    "cell_as_fn|def cell(x: Int): Int = x" \
    "cell_as_var|def main(): Void = { let cell = 1; () }" \
    "let_in_expr|def f(x: Int): Int = let y = x + 1 in y" \
    "let_in_block|def f(x: Int): Int = { let y = x + 1 in y }" \
    "tuple_derive_before|data Bad : Eq (Int)" \
    "removed_withArena|def main(): Void = { let _ = withArena(a -> 1); () }" \
    "removed_withStrPtr|def main(): Void = { let _ = withStrPtr(\"a\", p -> 1); () }" \
    "removed_floatToBits32|def main(): Void = { let _ = floatToBits32(1.0); () }" \
    "removed_bits32ToFloat|def main(): Void = { let _ = bits32ToFloat(0); () }" \
    "removed_arrayClearSlot|def main(): Void = { let a = arrayNew(1, 0); arrayClearSlot(a, 0) }" \
    "internal_arrayClearSlot|def main(): Void = { let a = arrayNew(1, 0); __arrayClearSlot(a, 0) }"; do
    c_name="${case_spec%%|*}"
    c_src="${case_spec#*|}"
    printf '%s\n' "$c_src" > "$TMP_DIR/t67_neg_${c_name}.sdr"
    if "$SIDRA_BIN" check "$TMP_DIR/t67_neg_${c_name}.sdr" >/dev/null 2>&1; then
        echo "FAIL [stage4_neg_${c_name}]: expected compile failure for: $c_src" >&2
        exit 1
    fi
done
# Paired multi-line quantifier dot rejections (matching okForallArrow / okExistsArrow above)
cat > "$TMP_DIR/t67_neg_forall_dot.sdr" << 'EOF'
def badForallDot(x: Int): Int
    requires forall (i: Int). i == i
= x
EOF
cat > "$TMP_DIR/t67_neg_exists_dot.sdr" << 'EOF'
def badExistsDot(x: Int): Int
    requires exists (i: Int). i == x
= x
EOF
for qf in t67_neg_forall_dot.sdr t67_neg_exists_dot.sdr; do
    set +e
    T67_Q_ERR="$("$SIDRA_BIN" check "$TMP_DIR/$qf" 2>&1)"
    T67_Q_RC=$?
    set -e
    if [ "$T67_Q_RC" -eq 0 ] || ! printf '%s' "$T67_Q_ERR" | grep -q ":2:.*error\[syntax\]"; then
        echo "FAIL [stage4_neg_${qf}]: expected dot quantifier syntax to fail on line 2 with syntax error, got rc=$T67_Q_RC: $T67_Q_ERR" >&2
        exit 1
    fi
done
echo "PASS [stage4_neg_checks]: all 13 Stage 4 syntax/builtin rejections verified"
PASS=$((PASS + 1))

# Deprecation warnings for cellNew / cellGet / cellSet
cat > "$TMP_DIR/t67_cell_dep.sdr" << 'EOF'
def main(): Void = {
    let c = cellNew(1);
    cellSet(c, cellGet(c) + 1)
}
EOF
T67_DEP_OUT="$("$SIDRA_BIN" check "$TMP_DIR/t67_cell_dep.sdr" 2>&1)"
for needle in "'cellNew' is deprecated" "'cellGet' is deprecated" "'cellSet' is deprecated"; do
    if ! printf '%s' "$T67_DEP_OUT" | grep -q "$needle"; then
        echo "FAIL [stage4_cell_dep]: missing $needle in: $T67_DEP_OUT" >&2
        exit 1
    fi
done
PASS=$((PASS + 1))

# 68. Generalized Non-Null GC Pointer Null-Niche & Pure Nullary Enum Unboxing
cat > "$TMP_DIR/t67_null_niche_and_unboxed_enums.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr
use std.task.{spawn, await}
use sys.gc.{pin, deref, unpin}

extern "gc_collect_major" def gcCollectMajor(): Void

data Color6 {
    C0,
    C1,
    C2,
    C3,
    C4,
    C5,
}

data MaybeRev a {
    Just(a),
    Empty,
}

data RecNode {
    RLeaf(Int),
    RBranch(Int, Option RecNode),
}

def gOptStr: Option String = Some("glob-" + intToStr(77))
def gOptNone: Option String = None

def optStrId(x: Option String): Option String = x
def optListId(x: Option (List Int)): Option (List Int) = x
def optFnId(x: Option (Int -> Int)): Option (Int -> Int) = x
def optArrId(x: Option (MutArray Int)): Option (MutArray Int) = x
def optNodeId(x: Option RecNode): Option RecNode = x
def optOptStrId(x: Option (Option String)): Option (Option String) = x
def colorId(c: Color6): Color6 = c
def optColorId(x: Option Color6): Option Color6 = x
def makeColorArr(n: Int): MutArray Color6 = arrayNew(n, C3)

def colorToInt(c: Color6): Int = match c {
    C0 -> 0,
    C1 -> 1,
    C2 -> 2,
    C3 -> 3,
    C4 -> 4,
    C5 -> 5,
}

def main(): Void = {
    // 1. Option (List Int): Some(Nil) must NEVER collide with None; nested pattern match works
    let ol0: Option (List Int) = optListId(None);
    let ol1: Option (List Int) = optListId(Some(Nil));
    let ol2: Option (List Int) = optListId(Some(Cons(10, Cons(20, Nil))));
    let classifyList = (o: Option (List Int)) -> match o {
        None -> 0,
        Some(Nil) -> 1,
        Some(Cons(a, Cons(b, _))) -> a + b,
        Some(Cons(a, Nil)) -> a,
    };
    let lRes = intToStr(classifyList(ol0)) + "," + intToStr(classifyList(ol1)) + "," + intToStr(classifyList(ol2));

    // 2. Option (Option String): Some(None) must NEVER collide with None
    let oo0: Option (Option String) = optOptStrId(None);
    let oo1: Option (Option String) = optOptStrId(Some(None));
    let oo2: Option (Option String) = optOptStrId(Some(Some("ok-" + intToStr(9))));
    let classifyOO = (o: Option (Option String)) -> match o {
        None -> "N",
        Some(None) -> "SN",
        Some(Some("ok-9")) -> "SS9",
        Some(Some(s)) -> s,
    };
    let ooRes = classifyOO(oo0) + "," + classifyOO(oo1) + "," + classifyOO(oo2);

    // 3. Reversed-tag custom 2-variant null-niche (Empty=tag 1 -> null, Just=tag 0 -> ptr)
    let revArr: MutArray (MaybeRev String) = arrayNew(8, Empty);
    arraySet(revArr, 3, Just("rev-" + intToStr(42)));
    let r0 = match arrayGet(revArr, 0) { Empty -> "E", Just(s) -> s };
    let r3 = match arrayGet(revArr, 3) { Empty -> "E", Just(s) -> s };

    // 4. Option Fn, Option MutArray, Option RecNode
    let fnOpt = optFnId(Some((k: Int) -> k * 3 + 1));
    let fnRes = match fnOpt { Some(f) -> f(7), None -> -1 };
    let arrOpt = optArrId(Some(arrayNew(4, 15)));
    let arrRes = match arrOpt { Some(a) -> arrayGet(a, 2), None -> -1 };
    let nodeOpt = optNodeId(Some(RBranch(5, Some(RLeaf(9)))));
    let nodeRes = match nodeOpt {
        Some(RBranch(x, Some(RLeaf(y)))) -> x + y,
        _ -> -1,
    };

    // 5. Pure 6-variant nullary enum + Option Color6 + MutArray Color6
    let cArr = makeColorArr(16);
    arraySet(cArr, 5, colorId(C5));
    let oc0 = match optColorId(None) { None -> -1, Some(c) -> colorToInt(c) };
    let oc1 = match optColorId(Some(C4)) { None -> -1, Some(c) -> colorToInt(c) };
    let cRes = intToStr(colorToInt(arrayGet(cArr, 0))) + "," + intToStr(colorToInt(arrayGet(cArr, 5))) + "," + intToStr(oc0) + "," + intToStr(oc1);

    // 6. GC survival across old Cell/MutArray write barriers + global Option String + Task + pin
    let oldCell: Cell (Option String) = cellNew(None);
    let oldArr: MutArray (Option String) = arrayNew(32, None);
    gcCollectMajor();
    let i = cellNew(0);
    while (cellGet(i) < 64) {
        let k = cellGet(i);
        let s = "live-" + intToStr(k);
        cellSet(oldCell, optStrId(Some(s)));
        arraySet(oldArr, k % 32, optStrId(Some(s)));
        cellSet(i, k + 1)
    };
    gcCollectMajor();
    let cellS = match cellGet(oldCell) { Some(s) -> s, None -> "bad" };
    let arrS = match arrayGet(oldArr, 31) { Some(s) -> s, None -> "bad" };
    let globS = match gOptStr { Some(s) -> s, None -> "bad" };
    let globN = match gOptNone { Some(s) -> s, None -> "none" };

    let h1 = pin(optStrId(Some("pin-" + intToStr(8))));
    let h2 = pin(optStrId(None));
    let h3 = pin(C2);
    gcCollectMajor();
    let p1 = match deref(h1) { Some(s) -> s, None -> "bad" };
    let p2 = match deref(h2) { Some(s) -> s, None -> "none" };
    let p3 = colorToInt(deref(h3));
    unpin(h1);
    unpin(h2);
    unpin(h3);

    let t = spawn(() -> (optStrId(Some("tsk")), C4));
    let (tsOpt, tc) = await(t);
    let ts = match tsOpt { Some(s) -> s, None -> "bad" };

    printLn(
        lRes + "|" + ooRes + "|" + r0 + "," + r3 + "|" +
        intToStr(fnRes) + "," + intToStr(arrRes) + "," + intToStr(nodeRes) + "|" +
        cRes + "|" + cellS + "," + arrS + "," + globS + "," + globN + "|" +
        p1 + "," + p2 + "," + intToStr(p3) + "|" + ts + "," + intToStr(colorToInt(tc))
    )
}
EOF

EXPECTED_T67="0,1,30|N,SN,SS9|E,rev-42|22,15,14|3,5,-1,4|live-63,live-63,glob-77,none|pin-8,none,2|tsk,4"
"$SIDRA_BIN" -e -o "$TMP_DIR/t67_niche.ll" "$TMP_DIR/t67_null_niche_and_unboxed_enums.sdr"
for fn in optStrId optListId optFnId optArrId optNodeId; do
    if ! grep -qE "^define .*@${fn}\(ptr %arg0, ptr %fvs\)" "$TMP_DIR/t67_niche.ll"; then
        echo "FAIL [t67_niche_ir_${fn}]: expected ${fn} to lower Option<non-null ptr> to ptr" >&2
        grep -E "^define .*@${fn}\(" "$TMP_DIR/t67_niche.ll" >&2 || true
        exit 1
    fi
done
if ! grep -qE "^define .*\{ i32, ptr \} @optOptStrId\(\{ i32, ptr \} %arg0, ptr %fvs\)" "$TMP_DIR/t67_niche.ll"; then
    echo "FAIL [t67_niche_ir_nested]: expected Option (Option String) to stay tagged { i32, ptr }" >&2
    grep -E "^define .*@optOptStrId\(" "$TMP_DIR/t67_niche.ll" >&2 || true
    exit 1
fi
if ! grep -qE "^define .*\{ i32 \} @colorId\(\{ i32 \} %arg0, ptr %fvs\)" "$TMP_DIR/t67_niche.ll"; then
    echo "FAIL [t67_enum_ir_color]: expected 6-variant pure nullary enum Color6 to unbox to { i32 }" >&2
    grep -E "^define .*@colorId\(" "$TMP_DIR/t67_niche.ll" >&2 || true
    exit 1
fi
if ! grep -qE "^define .*\{ i32, \{ i32 \} \} @optColorId\(\{ i32, \{ i32 \} \} %arg0, ptr %fvs\)" "$TMP_DIR/t67_niche.ll"; then
    echo "FAIL [t67_enum_ir_opt_color]: expected Option Color6 to stay tagged { i32, { i32 } }" >&2
    grep -E "^define .*@optColorId\(" "$TMP_DIR/t67_niche.ll" >&2 || true
    exit 1
fi
if ! awk '/^define .*@makeColorArr\(/,/^}/' "$TMP_DIR/t67_niche.ll" | grep -q "gc_alloc_atomic"; then
    echo "FAIL [t67_enum_ir_noscan_arr]: expected MutArray Color6 to allocate via gc_alloc_atomic" >&2
    awk '/^define .*@makeColorArr\(/,/^}/' "$TMP_DIR/t67_niche.ll" >&2 || true
    exit 1
fi
PASS=$((PASS + 1))

"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t67_niche$EXE_EXT" "$TMP_DIR/t67_null_niche_and_unboxed_enums.sdr"
assert_eq "t67_niche_native" "$EXPECTED_T67" "$("$TMP_DIR/t67_niche$EXE_EXT")"
assert_eq "t67_niche_gc_stress" "$EXPECTED_T67" "$(SIDRA_GC_STRESS=1 SIDRA_GC_POISON=1 SIDRA_GC_VERIFY_WB=1 "$TMP_DIR/t67_niche$EXE_EXT")"

"$SIDRA_BIN" -g --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t67_niche_dbg$EXE_EXT" "$TMP_DIR/t67_null_niche_and_unboxed_enums.sdr"
assert_eq "t67_niche_debug" "$EXPECTED_T67" "$("$TMP_DIR/t67_niche_dbg$EXE_EXT")"

cat > "$TMP_DIR/t67_niche_portable.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr

data Color6 { C0, C1, C2, C3, C4, C5 }
data MaybeRev a { Just(a), Empty }
data RecNode { RLeaf(Int), RBranch(Int, Option RecNode) }

def colorToInt(c: Color6): Int = match c {
    C0 -> 0, C1 -> 1, C2 -> 2, C3 -> 3, C4 -> 4, C5 -> 5,
}

def main(): Void = {
    let ol1: Option (List Int) = Some(Nil);
    let ol2: Option (List Int) = Some(Cons(10, Cons(20, Nil)));
    let a = match ol1 { None -> 0, Some(Nil) -> 1, Some(Cons(x, _)) -> x };
    let b = match ol2 { Some(Cons(x, Cons(y, _))) -> x + y, _ -> 0 };
    let oo: Option (Option String) = Some(None);
    let c = match oo { None -> "N", Some(None) -> "SN", Some(Some(s)) -> s };
    let r: MaybeRev String = Just("rev");
    let d = match r { Empty -> "E", Just(s) -> s };
    let n: Option RecNode = Some(RBranch(5, Some(RLeaf(9))));
    let e = match n { Some(RBranch(x, Some(RLeaf(y)))) -> x + y, _ -> 0 };
    let arr: MutArray Color6 = arrayNew(4, C3);
    arraySet(arr, 1, C5);
    printLn(intToStr(a) + "," + intToStr(b) + "|" + c + "|" + d + "|" + intToStr(e) + "|" + intToStr(colorToInt(arrayGet(arr, 0))) + "," + intToStr(colorToInt(arrayGet(arr, 1))))
}
EOF
EXPECTED_T67_PORT="1,30|SN|rev|14|3,5"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t67_niche.mjs" "$TMP_DIR/t67_niche_portable.sdr"
    assert_eq "t67_niche_js" "$EXPECTED_T67_PORT" "$(node "$TMP_DIR/t67_niche.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t67_niche_wgc.wasm" "$TMP_DIR/t67_niche_portable.sdr"
    assert_eq "t67_niche_wasmgc" "$EXPECTED_T67_PORT" "$(node "$TMP_DIR/t67_niche_wgc.mjs")"
fi

# 68b: Sentinel-1 null-niche soundness (arrayNewZeroed / std.vec __arrayClearSlot / C NULL / MaybeRev /
#      Option ScopedPtr / data Fn cache collision / C extern & pub extern ABI parity)
cat > "$TMP_DIR/t67_sentinel_and_edge.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr
use std.vec.{Vec, vecNew, vecPush, vecPop}

extern "sdr_sys_getenv" def nullString(s: String): String

data MaybeRev a { Just(a), Empty }
data Fn { A, B }
data WrapOpt { WOpt(Option String), WInt(Int) }

def isSomeStr(x: Option String): String = match x { Some(_) -> "S", None -> "N" }
def isSomeAt(x: Option AtomicInt): String = match x { Some(_) -> "S", None -> "N" }
def isSomeFp(x: Option ForeignPtr): String = match x { Some(_) -> "S", None -> "N" }
def isSomeFn(x: Option (Int -> Int)): String = match x { Some(_) -> "S", None -> "N" }
def isSomeCell(x: Option (Cell Int)): String = match x { Some(_) -> "S", None -> "N" }
def isSomeMut(x: Option (MutArray Int)): String = match x { Some(_) -> "S", None -> "N" }
def isSomeImm(x: Option (ImmArray Int)): String = match x { Some(_) -> "S", None -> "N" }
def isSomeMv(x: Option (MVar Int)): String = match x { Some(_) -> "S", None -> "N" }
def isSomeCh(x: Option (Chan Int)): String = match x { Some(_) -> "S", None -> "N" }
def isSomeTk(x: Option (Task Int)): String = match x { Some(_) -> "S", None -> "N" }
def isSomeAc(x: Option (Actor Int)): String = match x { Some(_) -> "S", None -> "N" }
def isSomeLst(x: Option (List Int)): String = match x { Some(_) -> "S", None -> "N" }

def ofFnEnum(o: Option Fn): String = match o { Some(A) -> "A", Some(B) -> "B", None -> "none" }
def ofClosure(o: Option (Int -> Int)): Int = match o { Some(f) -> f(1), None -> 0 }
def ofRev(r: MaybeRev String): String = match r { Just(_) -> "J", Empty -> "E" }
def ofWrap(w: WrapOpt): String = match w { WOpt(None) -> "WN", WOpt(Some(_)) -> "WS", WInt(_) -> "WI" }
def ofScoped(o: Option ScopedPtr): String = match o { Some(_) -> "SP", None -> "SN" }

def main(): Void = {
    let a0: MutArray String = arrayNewZeroed(1);
    let a1: MutArray AtomicInt = arrayNewZeroed(1);
    let a2: MutArray ForeignPtr = arrayNewZeroed(1);
    let a3: MutArray (Int -> Int) = arrayNewZeroed(1);
    let a4: MutArray (Cell Int) = arrayNewZeroed(1);
    let a5: MutArray (MutArray Int) = arrayNewZeroed(1);
    let a6: MutArray (ImmArray Int) = arrayNewZeroed(1);
    let a7: MutArray (MVar Int) = arrayNewZeroed(1);
    let a8: MutArray (Chan Int) = arrayNewZeroed(1);
    let a9: MutArray (Task Int) = arrayNewZeroed(1);
    let a10: MutArray (Actor Int) = arrayNewZeroed(1);
    let a11: MutArray (List Int) = arrayNewZeroed(1);

    let o0: MutArray (Option String) = arrayNew(1, None); arraySet(o0, 0, Some(arrayGet(a0, 0)));
    let o1: MutArray (Option AtomicInt) = arrayNew(1, None); arraySet(o1, 0, Some(arrayGet(a1, 0)));
    let o2: MutArray (Option ForeignPtr) = arrayNew(1, None); arraySet(o2, 0, Some(arrayGet(a2, 0)));
    let o3: MutArray (Option (Int -> Int)) = arrayNew(1, None); arraySet(o3, 0, Some(arrayGet(a3, 0)));
    let o4: MutArray (Option (Cell Int)) = arrayNew(1, None); arraySet(o4, 0, Some(arrayGet(a4, 0)));
    let o5: MutArray (Option (MutArray Int)) = arrayNew(1, None); arraySet(o5, 0, Some(arrayGet(a5, 0)));
    let o6: MutArray (Option (ImmArray Int)) = arrayNew(1, None); arraySet(o6, 0, Some(arrayGet(a6, 0)));
    let o7: MutArray (Option (MVar Int)) = arrayNew(1, None); arraySet(o7, 0, Some(arrayGet(a7, 0)));
    let o8: MutArray (Option (Chan Int)) = arrayNew(1, None); arraySet(o8, 0, Some(arrayGet(a8, 0)));
    let o9: MutArray (Option (Task Int)) = arrayNew(1, None); arraySet(o9, 0, Some(arrayGet(a9, 0)));
    let o10: MutArray (Option (Actor Int)) = arrayNew(1, None); arraySet(o10, 0, Some(arrayGet(a10, 0)));
    let o11: MutArray (Option (List Int)) = arrayNew(1, None); arraySet(o11, 0, Some(arrayGet(a11, 0)));

    let all12 =
        isSomeStr(arrayGet(o0, 0)) + isSomeAt(arrayGet(o1, 0)) + isSomeFp(arrayGet(o2, 0)) +
        isSomeFn(arrayGet(o3, 0)) + isSomeCell(arrayGet(o4, 0)) + isSomeMut(arrayGet(o5, 0)) +
        isSomeImm(arrayGet(o6, 0)) + isSomeMv(arrayGet(o7, 0)) + isSomeCh(arrayGet(o8, 0)) +
        isSomeTk(arrayGet(o9, 0)) + isSomeAc(arrayGet(o10, 0)) + isSomeLst(arrayGet(o11, 0));

    // std.vec.vecPop exercises internal __arrayClearSlot on String & Option String
    let vs: Vec String = vecNew();
    vecPush(vs, "ok");
    let clrS = match vecPop(vs) { Some(s) if (s == "ok") -> "S", _ -> "X" };

    // C extern returning NULL String wrapped in Some still stays Some
    arraySet(o0, 0, Some(nullString("")));
    let extS = isSomeStr(arrayGet(o0, 0));

    // arrayNewZeroed & vecPop on Option String, (Int, Option String), WrapOpt, and MaybeRev String
    let zOpt: MutArray (Option String) = arrayNewZeroed(2);
    let zOptS = isSomeStr(arrayGet(zOpt, 0)) + isSomeStr(arrayGet(zOpt, 1));
    let vo: Vec (Option String) = vecNew();
    vecPush(vo, Some("x"));
    let zOptClr = match vecPop(vo) { Some(Some(_)) -> "N", _ -> "X" };

    let zPair: MutArray (Int, Option String) = arrayNewZeroed(1);
    let (zp0, zp1) = arrayGet(zPair, 0);
    let zPairS = intToStr(zp0) + isSomeStr(zp1);

    let zWrap: MutArray WrapOpt = arrayNewZeroed(1);
    let zWrapS = ofWrap(arrayGet(zWrap, 0));

    let zRev: MutArray (MaybeRev String) = arrayNewZeroed(1);
    let zRevS = ofRev(arrayGet(zRev, 0));

    // data Fn enum must not collide with function type key in unbox memo
    let fArr: MutArray (Option Fn) = arrayNew(1, Some(B));
    let cArr: MutArray (Option (Int -> Int)) = arrayNew(1, Some((x: Int) -> x + 1));
    let fnRes = ofFnEnum(arrayGet(fArr, 0)) + intToStr(ofClosure(arrayGet(cArr, 0)));

    // Option ScopedPtr must remain tagged { i32, ptr }
    let spRes = withAlloca(8, p -> ofScoped(Some(p)) + ofScoped(None));

    printLn(all12 + "|" + clrS + extS + "|" + zOptS + zOptClr + "|" + zPairS + "|" + zWrapS + "|" + zRevS + "|" + fnRes + "|" + spRes)
}
EOF
EXPECTED_T67_EDGE="SSSSSSSSSSSS|SS|NNN|0N|WN|J|B2|SPSN"
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t67_edge$EXE_EXT" "$TMP_DIR/t67_sentinel_and_edge.sdr"
assert_eq "t67_sentinel_edge_native" "$EXPECTED_T67_EDGE" "$("$TMP_DIR/t67_edge$EXE_EXT")"
assert_eq "t67_sentinel_edge_gc_stress" "$EXPECTED_T67_EDGE" "$(SIDRA_GC_STRESS=1 SIDRA_GC_POISON=1 SIDRA_GC_VERIFY_WB=1 "$TMP_DIR/t67_edge$EXE_EXT")"

cat > "$TMP_DIR/t67_boxed_zero_init.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.vec.{Vec, vecNew, vecPush, vecPop}
use sys.gc.{pin, isValid, unpin}

data Six(Option String, Option String, Option String, Option String, Option String, Option String)
data Eight(Option String, Option String, Option String, Option String, Option String, Option String, Option String, Option String)
data RevSix { JustSix(Six), EmptySix }
data Rev a { Yes(a), Empty }
data Reset a { ResetStep(Reset (List Int)), ResetEnd(a) }
data Ten a { Ten(a, a, a, a, a, a, a, a, a, a) }
data Hold a { Hold(a) }
data TreeOrderA a { TreeA(Hold (List a), Hold (TreeOrderA (List a))), LeafA(a) }
data TreeOrderB a { TreeB(Hold (TreeOrderB (List a)), Hold (List a)), LeafB(a) }
data Carrier a { Carrier(a) }
data HkLayer f a { HkStep(f (HkLayer f (List a))), HkEnd(a) }
data EnvReset { EnvResetPresent(Six, Reset Int), EnvResetEmpty }
data EnvDag { EnvDagPresent(Six, Ten (Ten (Ten Int))), EnvDagEmpty }
data EnvGrow { EnvGrowPresent(Six, LayerGrow Int), EnvGrowEmpty }
data LayerGrow a { WrapGrow(LayerGrow (List a)), LeafGrow(a) }
data LayerNull a { EmptyNull, NextNull(LayerNull (List a)) }
data Wide65(Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int)

def checkOptSix(x: Option Six): String = {
    let h = pin(x);
    let ok = if (isValid(h)) { unpin(h); "V" } else "I";
    let t = match x { None -> "N", Some(_) -> "S" };
    ok + t
}

def checkOptEight(x: Option Eight): String = {
    let h = pin(x);
    let ok = if (isValid(h)) { unpin(h); "V" } else "I";
    let t = match x { None -> "N", Some(_) -> "S" };
    ok + t
}

def checkRevSix(x: RevSix): String = {
    let h = pin(x);
    let ok = if (isValid(h)) { unpin(h); "V" } else "I";
    let t = match x {
        EmptySix -> "E",
        JustSix(Six(a, _, _, _, _, f)) -> match (a, f) { (None, None) -> "JNN", _ -> "JBAD" },
    };
    ok + t
}

def checkRevOptSix(v: Rev (Option Six)): String = match v {
    Empty -> "E",
    Yes(x) -> checkOptSix(x),
}

def checkWide65(x: Wide65): String = {
    let h = pin(x);
    if (isValid(h)) { unpin(h); "V" } else "I"
}

def clearLayerGrow(v: Vec (LayerGrow Int)): Option (LayerGrow Int) = vecPop(v)
def clearLayerNull(v: Vec (LayerNull Int)): Option (LayerNull Int) = vecPop(v)
def clearEnvGrow(v: Vec EnvGrow): Option EnvGrow = vecPop(v)
def clearTreeA(v: Vec (TreeOrderA Int)): Option (TreeOrderA Int) = vecPop(v)
def clearTreeB(v: Vec (TreeOrderB Int)): Option (TreeOrderB Int) = vecPop(v)
def clearHkCarrier(v: Vec (HkLayer Carrier Int)): Option (HkLayer Carrier Int) = vecPop(v)
def clearHkOption(v: Vec (HkLayer Option Int)): Option (HkLayer Option Int) = vecPop(v)

def checkEnvReset(x: EnvReset): String = {
    let h = pin(x);
    if (isValid(h)) {
        unpin(h);
        match x { EnvResetPresent(_, _) -> "P", EnvResetEmpty -> "E" }
    } else "I"
}

def checkEnvDag(x: EnvDag): String = {
    let h = pin(x);
    if (isValid(h)) {
        unpin(h);
        match x { EnvDagPresent(_, _) -> "P", EnvDagEmpty -> "E" }
    } else "I"
}

def main(): Void = {
    let z6: MutArray (Option Six) = arrayNewZeroed(1);
    let v6: Vec (Option Six) = vecNew();
    vecPush(v6, None);
    let p6 = match vecPop(v6) { Some(x) -> checkOptSix(x), None -> "X" };
    let r6 = checkOptSix(arrayGet(z6, 0)) + "/" + p6 + "/" + checkOptSix(None);

    let z8: MutArray (Option Eight) = arrayNewZeroed(1);
    let v8: Vec (Option Eight) = vecNew();
    vecPush(v8, None);
    let p8 = match vecPop(v8) { Some(x) -> checkOptEight(x), None -> "X" };
    let r8 = checkOptEight(arrayGet(z8, 0)) + "/" + p8 + "/" + checkOptEight(None);

    let zr: MutArray RevSix = arrayNewZeroed(1);
    let vr: Vec RevSix = vecNew();
    vecPush(vr, arrayGet(zr, 0));
    let pr = match vecPop(vr) { Some(x) -> checkRevSix(x), None -> "X" };
    let rr = checkRevSix(arrayGet(zr, 0)) + "/" + pr;

    let zro: MutArray (Rev (Option Six)) = arrayNewZeroed(1);
    let vro: Vec (Rev (Option Six)) = vecNew();
    vecPush(vro, Yes(None));
    let pro = match vecPop(vro) { Some(x) -> checkRevOptSix(x), None -> "X" };
    let rro = checkRevOptSix(arrayGet(zro, 0)) + "/" + pro + "/" + checkRevOptSix(Yes(None));

    let zer: MutArray EnvReset = arrayNewZeroed(1);
    let ver: Vec EnvReset = vecNew();
    vecPush(ver, arrayGet(zer, 0));
    let per = match vecPop(ver) { Some(x) -> checkEnvReset(x), None -> "X" };
    let rer = checkEnvReset(arrayGet(zer, 0)) + per + checkEnvReset(EnvResetEmpty);

    let zed: MutArray EnvDag = arrayNewZeroed(1);
    let ved: Vec EnvDag = vecNew();
    vecPush(ved, arrayGet(zed, 0));
    let ped = match vecPop(ved) { Some(x) -> checkEnvDag(x), None -> "X" };
    let red = checkEnvDag(arrayGet(zed, 0)) + ped + checkEnvDag(EnvDagEmpty);

    let z65: MutArray Wide65 = arrayNewZeroed(1);
    let v65: Vec Wide65 = vecNew();
    vecPush(v65, arrayGet(z65, 0));
    let p65 = match vecPop(v65) { Some(x) -> checkWide65(x), None -> "X" };
    let r65 = checkWide65(arrayGet(z65, 0)) + "/" + p65;

    printLn(r6 + "|" + r8 + "|" + rr + "|" + rro + "|" + rer + "/" + red + "|" + r65)
}
EOF
EXPECTED_T67_BZERO="VN/VN/VN|VN/VN/VN|VJNN/VJNN|VN/VN/VN|PPE/PPE|V/V"
"$SIDRA_BIN" -e -o "$TMP_DIR/t67_bzero.ll" "$TMP_DIR/t67_boxed_zero_init.sdr"
for fn in clearLayerGrow clearTreeA clearTreeB clearHkCarrier clearHkOption; do
    if ! grep -qE "^define internal ptr @${fn}\(" "$TMP_DIR/t67_bzero.ll"; then
        echo "FAIL [t67_boxed_zero_init_ir_${fn}]: expected ${fn} emitted without diverging" >&2
        exit 1
    fi
done
if ! awk '/^define internal .*@.*vecPop.*LayerNull/,/^}/' "$TMP_DIR/t67_bzero.ll" | grep -q 'store atomic ptr null'; then
    echo "FAIL [t67_boxed_zero_init_ir_layer_null]: expected vecPop(Vec (LayerNull Int)) to clear slot with null (nullable boxed EmptyNull)" >&2
    exit 1
fi
if ! awk '/^define internal .*@.*vecPop.*EnvGrow/,/^}/' "$TMP_DIR/t67_bzero.ll" | grep -q '@.adt.zero.'; then
    echo "FAIL [t67_boxed_zero_init_ir_env_grow]: expected vecPop(Vec EnvGrow) to keep valid outer @.adt.zero.* constant" >&2
    exit 1
fi
# Verify __arrayClearSlot inside monomorphized vecPop uses exact defaults (null for nullable boxed Option Six, @.adt.zero.* for RevSix)
if ! awk '/^define internal .*@.*vecPop_.*\$B\$Six\$E"/,/^}/' "$TMP_DIR/t67_bzero.ll" | grep -q 'store atomic ptr null'; then
    echo "FAIL [t67_boxed_zero_init_ir_vecpop_optsix]: expected vecPop(Vec (Option Six)) to clear slot with null (nullable boxed None)" >&2
    exit 1
fi
if ! awk '/^define internal .*@.*vecPop.*RevSix/,/^}/' "$TMP_DIR/t67_bzero.ll" | grep -q '@.adt.zero.'; then
    echo "FAIL [t67_boxed_zero_init_ir_vecpop_revsix]: expected vecPop(Vec RevSix) to clear slot with @.adt.zero.*" >&2
    exit 1
fi
PASS=$((PASS + 1))
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t67_bzero$EXE_EXT" "$TMP_DIR/t67_boxed_zero_init.sdr"
assert_eq "t67_boxed_zero_init_native" "$EXPECTED_T67_BZERO" "$("$TMP_DIR/t67_bzero$EXE_EXT")"
assert_eq "t67_boxed_zero_init_gc_stress" "$EXPECTED_T67_BZERO" "$(SIDRA_GC_STRESS=1 SIDRA_GC_POISON=1 SIDRA_GC_VERIFY_WB=1 "$TMP_DIR/t67_bzero$EXE_EXT")"

cat > "$TMP_DIR/t67_cabi.sdr" << 'EOF'
use std.option.{Option, Some, None}

pub extern data T67Pair { a: Int, b: Option Ptr }

extern "t67_host_opt_ptr" def hostOptPtr(p: Option Ptr): Bool
extern "t67_host_pair" def hostPair(x: T67Pair): Bool

pub extern "t67_opt_ptr_id" def optPtrId(p: Option Ptr): Option Ptr = p
pub extern "t67_pair_id" def pairId(x: T67Pair): T67Pair = x

def main(): Void = {
    let raw = ptrAllocBytes(8);
    let r1 = if (hostOptPtr(Some(raw)) && hostOptPtr(None)) "P" else "x";
    let r2 = if (hostPair(T67Pair { a: 42, b: Some(raw) }) && hostPair(T67Pair { a: 0, b: None })) "S" else "x";
    printLn(r1 + r2)
}
EOF
cat > "$TMP_DIR/t67_cabi.c" << 'EOF'
#include <stdint.h>
#include <stdbool.h>
struct T67Pair { int64_t a; void *b; };
extern void *t67_opt_ptr_id(void *p);
extern struct T67Pair t67_pair_id(struct T67Pair x);

bool t67_host_opt_ptr(void *p) {
    return t67_opt_ptr_id(p) == p;
}
bool t67_host_pair(struct T67Pair x) {
    struct T67Pair rt = t67_pair_id(x);
    return rt.a == x.a && rt.b == x.b;
}
EOF
"$SIDRA_BIN" -e -o "$TMP_DIR/t67_cabi.ll" "$TMP_DIR/t67_cabi.sdr"
if ! grep -qE '^define ptr @t67_opt_ptr_id\(ptr %carg0\)' "$TMP_DIR/t67_cabi.ll"; then
    echo "FAIL [t67_cabi_ir_opt_ptr]: expected ptr ABI for pub extern Option Ptr" >&2
    grep -E '^define .*@t67_' "$TMP_DIR/t67_cabi.ll" >&2 || true
    exit 1
fi
PASS=$((PASS + 1))
if [ -z "$EXE_EXT" ]; then
    "$CC" $HOST_CC_TARGET -O1 -Wno-override-module $HOST_CC_PTHREAD \
        -x ir "$TMP_DIR/t67_cabi.ll" -x c "$TMP_DIR/t67_cabi.c" -x none "$SIDRA_RUNTIME" $HOST_CC_LIBS \
        -o "$TMP_DIR/t67_cabi$EXE_EXT"
    assert_eq "t67_cabi_roundtrip" "PS" "$("$TMP_DIR/t67_cabi$EXE_EXT")"
fi

cat > "$TMP_DIR/t67_dbg_niche.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr

def inspectOpts(a: Option String, b: Option String, c: Option Ptr): Int = {
    let n1 = match a { None -> 0, Some(_) -> 1 };
    let n2 = match b { None -> 0, Some(_) -> 2 };
    let n3 = match c { None -> 0, Some(_) -> 4 };
    n1 + n2 + n3
}

def main(): Void = {
    let x: Option String = None;
    let y: Option String = Some("hello");
    let z: Option Ptr = None;
    printLn(intToStr(inspectOpts(x, y, z)))
}
EOF
"$SIDRA_BIN" -g -e -o "$TMP_DIR/t67_dbg_niche.ll" "$TMP_DIR/t67_dbg_niche.sdr"
if ! grep -qE 'name: "sdr_niche_adt<(std\.option\.)?Option \(String\)\|1\|0\|1>"' "$TMP_DIR/t67_dbg_niche.ll"; then
    echo "FAIL [t67_dbg_niche_str]: expected sdr_niche_adt DWARF struct for Option String" >&2
    grep 'sdr_niche_adt' "$TMP_DIR/t67_dbg_niche.ll" >&2 || true
    exit 1
fi
if ! grep -qE 'name: "sdr_niche_adt<(std\.option\.)?Option \(Ptr\)\|0\|0\|1>"' "$TMP_DIR/t67_dbg_niche.ll"; then
    echo "FAIL [t67_dbg_niche_ptr]: expected sdr_niche_adt DWARF struct for Option Ptr" >&2
    grep 'sdr_niche_adt' "$TMP_DIR/t67_dbg_niche.ll" >&2 || true
    exit 1
fi
PASS=$((PASS + 1))

# 69. Exact Element-Stride Array GC Bitmaps (`GC_TDESC_ARRAY_FLAG`) & Compact `Int32` `std.map` Control Table
cat > "$TMP_DIR/t69_exact_array_bitmaps.sdr" << 'EOF'
use std.result.{Result, Ok, Err}
use std.option.{Option, Some, None}
use std.str.intToStr
use std.map.{Map, mapNew, mapWithCapacity, mapInsert, mapGet, mapContains, mapRemove, mapLen, mapKeys, mapEntries, mapClear, Interner, internerNew, intern, internerResolve, internerCount}
use std.vec.{vecLen}

extern "gc_collect_major" def gcCollectMajor(): Void

data TripleSlot {
    tsId: Int,
    tsTag: String,
    tsMeta: Int,
}

// 66-word tuple (> 64 words -> 2-word element bitmap in gc_type_desc_t) with pointers at word 0 and word 65
type Wide66Ptr = (
    String, Int, Int, Int, Int, Int, Int, Int, Int, Int,
    Int, Int, Int, Int, Int, Int, Int, Int, Int, Int,
    Int, Int, Int, Int, Int, Int, Int, Int, Int, Int,
    Int, Int, Int, Int, Int, Int, Int, Int, Int, Int,
    Int, Int, Int, Int, Int, Int, Int, Int, Int, Int,
    Int, Int, Int, Int, Int, Int, Int, Int, Int, Int,
    Int, Int, Int, Int, Int, String
)

def makeWide66(a: String, b: String, n: Int): Wide66Ptr = (
    a, n, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, n + 1, b
)

def wide66Check(w: Wide66Ptr): String = match w {
    (a, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, b) -> a + ":" + b,
}

pub def escArrStr(n: Int): MutArray String = arrayNew(n, "init")
pub def escArrTriple(n: Int): MutArray TripleSlot = arrayNewZeroed(n)
pub def escArrRes(n: Int): MutArray (Result String Int) = arrayNew(n, Err(0))
pub def escArrWide(n: Int): MutArray Wide66Ptr = arrayNew(n, makeWide66("a", "b", 0))
pub def escFreezeTriple(a: MutArray TripleSlot): ImmArray TripleSlot = arrayFreeze(a)
pub def escParTabStr(n: Int): ImmArray (Int, String) = parTabulate(n, i -> (i, "p" + intToStr(i)))

def main(): Void = {
    // Large card-table straddling MutArray TripleSlot (1024 * 24B = 24 KiB, stride=3)
    let a3 = escArrTriple(1024);
    let aStr = escArrStr(256);
    let aRes = escArrRes(512);
    let aWide = escArrWide(24);
    gcCollectMajor();

    // Mutate straddling slots with fresh young strings after promotion to Old
    let i = cell 0;
    while (@i < 1024) {
        let k = @i;
        arraySet(a3, k, TripleSlot { tsId: k * 7, tsTag: "t-" + intToStr(k), tsMeta: k ^ 255 });
        i <- k + 1
    };
    let j = cell 0;
    while (@j < 256) {
        let k = @j;
        arraySet(aStr, k, "s-" + intToStr(k));
        j <- k + 1
    };
    let r = cell 0;
    while (@r < 512) {
        let k = @r;
        arraySet(aRes, k, if ((k & 1) == 0) Ok("ok-" + intToStr(k)) else Err(k * 3));
        r <- k + 1
    };
    let w = cell 0;
    while (@w < 24) {
        let k = @w;
        arraySet(aWide, k, makeWide66("head-" + intToStr(k), "tail-" + intToStr(k), k));
        w <- k + 1
    };

    let frozen = escFreezeTriple(a3);
    let ptab = escParTabStr(64);
    gcCollectMajor();

    let s3 = immArrayGet(frozen, 42).tsTag + "|" + immArrayGet(frozen, 1023).tsTag;
    let sStr = arrayGet(aStr, 0) + "|" + arrayGet(aStr, 255);
    let sRes = match (arrayGet(aRes, 100), arrayGet(aRes, 101)) {
        (Ok(s), Err(n)) -> s + ":" + intToStr(n),
        _ -> "bad",
    };
    let sWide = wide66Check(arrayGet(aWide, 0)) + "|" + wide66Check(arrayGet(aWide, 23));
    let (ptI, ptS) = immArrayGet(ptab, 63);

    // Compact Int32 std.map control table stress: insert, overwrite, delete, tombstone reuse, rehash, compact, clear, Interner
    let m: Map String Int = mapWithCapacity(16);
    let mi = cell 0;
    while (@mi < 2000) {
        let k = @mi;
        mapInsert(m, "k-" + intToStr(k), k * 3);
        mi <- k + 1
    };
    let mr = cell 0;
    while (@mr < 1500) {
        let k = @mr;
        if (!mapRemove(m, "k-" + intToStr(k))) panic("missing key on remove");
        mr <- k + 1
    };
    // Re-insert to trigger tombstone compaction & growth
    let mj = cell 0;
    while (@mj < 600) {
        let k = @mj;
        mapInsert(m, "r-" + intToStr(k), k + 10000);
        mj <- k + 1
    };
    let mOk = intToStr(mapLen(m)) + "/" + intToStr(vecLen(mapKeys(m))) + "/" + intToStr(vecLen(mapEntries(m)))
        + "/" + (if (mapContains(m, "k-0")) "BAD" else "OK")
        + "/" + match mapGet(m, "k-1999") { Some(v) -> intToStr(v), None -> "X" }
        + "/" + match mapGet(m, "r-599") { Some(v) -> intToStr(v), None -> "X" };
    mapClear(m);
    let mClr = intToStr(mapLen(m));

    let pool: Interner = internerNew();
    let id0 = intern(pool, "alpha");
    let id1 = intern(pool, "beta");
    let id0b = intern(pool, "alpha");
    let poolStr = intToStr(id0) + "," + intToStr(id1) + "," + intToStr(id0b) + "," + intToStr(internerCount(pool)) + "," + internerResolve(pool, id1);

    printLn(s3 + "|" + sStr + "|" + sRes + "|" + sWide + "|" + intToStr(ptI) + ":" + ptS + "|" + mOk + "|" + mClr + "|" + poolStr)
}
EOF
EXPECTED_T69="t-42|t-1023|s-0|s-255|ok-100:303|head-0:tail-0|head-23:tail-23|63:p63|1100/1100/1100/OK/5997/10599|0|0,1,0,2,beta"
"$SIDRA_BIN" -e -o "$TMP_DIR/t69_exact_array_bitmaps.ll" "$TMP_DIR/t69_exact_array_bitmaps.sdr"
if grep -q 'call ptr @gc_alloc(' "$TMP_DIR/t69_exact_array_bitmaps.ll"; then
    echo "FAIL [t69_zero_conservative_gc_alloc]: expected 0 conservative @gc_alloc calls in IR" >&2
    grep -n 'call ptr @gc_alloc(' "$TMP_DIR/t69_exact_array_bitmaps.ll" >&2
    exit 1
fi
for fn in escArrStr escArrTriple escArrRes escArrWide escFreezeTriple escParTabStr; do
    if ! awk "/^define .*@${fn}\\(/,/^}/" "$TMP_DIR/t69_exact_array_bitmaps.ll" | grep -q 'call ptr @gc_alloc_typed_array('; then
        echo "FAIL [t69_typed_alloc_${fn}]: expected ${fn} to allocate via @gc_alloc_typed_array" >&2
        exit 1
    fi
done
# Verify array typedesc flag+stride encodings: stride 1 (-2147483647), stride 3 (-2147483645), stride 66 (-2147483582)
for flag_stride in -2147483647 -2147483645 -2147483582; do
    if ! grep -q "i32 0, i32 ${flag_stride}," "$TMP_DIR/t69_exact_array_bitmaps.ll"; then
        echo "FAIL [t69_tdesc_flag_${flag_stride}]: missing array typedesc with flag+stride ${flag_stride}" >&2
        exit 1
    fi
done
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t69_exact_array_bitmaps$EXE_EXT" "$TMP_DIR/t69_exact_array_bitmaps.sdr"
assert_eq "t69_exact_array_native" "$EXPECTED_T69" "$("$TMP_DIR/t69_exact_array_bitmaps$EXE_EXT")"
assert_eq "t69_exact_array_gc_stress" "$EXPECTED_T69" "$(SIDRA_GC_STRESS=1 SIDRA_GC_POISON=1 SIDRA_GC_VERIFY_WB=1 "$TMP_DIR/t69_exact_array_bitmaps$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    cat > "$TMP_DIR/t69_map_portable.sdr" << 'EOF'
use std.option.{Some, None}
use std.str.intToStr
use std.map.{Map, mapNew, mapInsert, mapGet, mapRemove, mapLen, mapContains, mapKeys, internerNew, intern, internerResolve}
use std.vec.{vecLen}

def main(): Void = {
    let m: Map String Int = mapNew();
    let i = cell 0;
    while (@i < 300) {
        let k = @i;
        mapInsert(m, "k" + intToStr(k), k * 2);
        i <- k + 1
    };
    let j = cell 0;
    while (@j < 200) {
        let k = @j;
        let _ = mapRemove(m, "k" + intToStr(k));
        j <- k + 1
    };
    mapInsert(m, "k50", 999);
    let p = internerNew();
    let a = intern(p, "x");
    let b = intern(p, "y");
    let c = intern(p, "x");
    let v50 = match mapGet(m, "k50") { Some(v) -> v, None -> -1 };
    let v299 = match mapGet(m, "k299") { Some(v) -> v, None -> -1 };
    printLn(intToStr(mapLen(m)) + "|" + intToStr(vecLen(mapKeys(m))) + "|" + (if (mapContains(m, "k0")) "B" else "G") + "|" + intToStr(v50) + "|" + intToStr(v299) + "|" + intToStr(a) + intToStr(b) + intToStr(c) + internerResolve(p, b))
}
EOF
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t69_map_portable.mjs" "$TMP_DIR/t69_map_portable.sdr"
    assert_eq "t69_map_i32_js" "101|101|G|999|598|010y" "$(node "$TMP_DIR/t69_map_portable.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t69_map_portable_wgc.wasm" "$TMP_DIR/t69_map_portable.sdr"
    assert_eq "t69_map_i32_wasmgc" "101|101|G|999|598|010y" "$(node "$TMP_DIR/t69_map_portable_wgc.mjs")"
fi
PASS=$((PASS + 1))

# 70. Stage 3: Length-Prefixed Native String, Safe Bytes, $Scoped Mmap, & O(1) SIMD String Scanning
# (a) Embedded NUL-byte parity across Native, Native -g, JS, and WasmGC + O(1) strLen & upper-bounds-checked strByteAt
cat > "$TMP_DIR/t67_nul_string.sdr" << 'EOF'
use std.str.intToStr
use std.bytes.{bytesNew, bytesPushByte, bytesToString}
use std.simd.{strFindByte, simdLoadStr}

def main(): Void = {
    let b1 = bytesNew();
    bytesPushByte(b1, 65);
    bytesPushByte(b1, 0);
    bytesPushByte(b1, 66);
    bytesPushByte(b1, 0);
    bytesPushByte(b1, 67);
    let s1 = bytesToString(b1);
    let b2 = bytesNew();
    bytesPushByte(b2, 65);
    bytesPushByte(b2, 0);
    bytesPushByte(b2, 66);
    bytesPushByte(b2, 0);
    bytesPushByte(b2, 68);
    let s2 = bytesToString(b2);
    let lit = "A\0B\0C";
    let cat = s1 + s2;
    let sl = strSlice(s1, 1, 4);
    let cmpEq = if (s1 == lit) 1 else 0;
    let cmpNe = if (s1 != s2) 1 else 0;
    let cmpLt = if (s1 < s2) 1 else 0;
    let foundC = strFindByte(s1, 0, 67);
    let foundNul = strFindByte(s1, 0, 0);
    printLn(
        intToStr(strLen(s1)) + "|" + intToStr(strLen(lit)) + "|" + intToStr(strLen(cat)) + "|"
        + intToStr(strLen(sl)) + "|" + intToStr(strByteAt(s1, 1)) + "|" + intToStr(strByteAt(s1, 4)) + "|"
        + intToStr(strByteAt(sl, 1)) + "|" + intToStr(cmpEq) + "|" + intToStr(cmpNe) + "|" + intToStr(cmpLt) + "|"
        + intToStr(foundC) + "|" + intToStr(foundNul)
    )
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t67_nul_string$EXE_EXT" "$TMP_DIR/t67_nul_string.sdr"
assert_eq "stage3_nul_string_native" "5|5|10|3|0|67|66|1|1|1|4|1" "$("$TMP_DIR/t67_nul_string$EXE_EXT")"
"$SIDRA_BIN" -g --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t67_nul_string_dbg$EXE_EXT" "$TMP_DIR/t67_nul_string.sdr"
assert_eq "stage3_nul_string_dbg" "5|5|10|3|0|67|66|1|1|1|4|1" "$("$TMP_DIR/t67_nul_string_dbg$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t67_nul_string.mjs" "$TMP_DIR/t67_nul_string.sdr"
    assert_eq "stage3_nul_string_js" "5|5|10|3|0|67|66|1|1|1|4|1" "$(node "$TMP_DIR/t67_nul_string.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t67_nul_string_wgc.wasm" "$TMP_DIR/t67_nul_string.sdr"
    assert_eq "stage3_nul_string_wasmgc" "5|5|10|3|0|67|66|1|1|1|4|1" "$(node "$TMP_DIR/t67_nul_string_wgc.mjs")"
fi
PASS=$((PASS + 1))

# (b) strByteAt upper-bounds trap on Native (idx == strLen(s) must trap, never read trailing NUL or beyond)
cat > "$TMP_DIR/t67_str_oob_upper.sdr" << 'EOF'
def main(): Void = {
    let s = "abc";
    let _ = strByteAt(s, 3);
    ()
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t67_str_oob_upper$EXE_EXT" "$TMP_DIR/t67_str_oob_upper.sdr"
set +e
"$TMP_DIR/t67_str_oob_upper$EXE_EXT" >/dev/null 2>&1
OOB_RC=$?
set -e
if [ "$OOB_RC" -eq 0 ]; then
    echo "FAIL [stage3_str_oob_upper]: expected strByteAt(\"abc\", 3) to trap on Native" >&2
    exit 1
fi
PASS=$((PASS + 1))

# (c) Safe std.bytes.Bytes, std.buf.{bufPushBytes,bufToBytes,bufWithScopedPtr}, sys.fs.{readFileBytes,writeFileBytes,withMmap,mmapReadBytes}
cat > "$TMP_DIR/t67_bytes_mmap.sdr" << 'EOF'
use std.str.intToStr
use std.result.{Ok, Err}
use std.bytes.{bytesZeroed, bytesLen, bytesGet, bytesSet, bytesSlice, bytesFromString, bytesToString, bytesWithPtr}
use std.buf.{bufNew, bufPushBytes, bufToBytes, bufWithScopedPtr}
use sys.fs.{writeFileBytes, readFileBytes, withMmap, mmapLen, mmapByteAt, mmapReadBytes, mmapSliceToString}
use sys.ffi.byteAt

def main(): Void = {
    let b = bytesZeroed(4);
    bytesSet(b, 0, 71);
    bytesSet(b, 1, 0);
    bytesSet(b, 2, 83);
    bytesSet(b, 3, 33);
    let sb = bufNew();
    bufPushBytes(sb, b);
    let b2 = bufToBytes(sb);
    let scopedSum = bufWithScopedPtr(sb, (p, n) -> byteAt(p, 0) + byteAt(p, 2) + n);
    let bpSum = bytesWithPtr(b2, (p, n) -> byteAt(p, 3) + n);
    let path = "stage3_bytes_test.bin";
    let _ = writeFileBytes(path, b2);
    let readOk = match readFileBytes(path) {
        Ok(rb) -> bytesLen(rb) * 1000 + bytesGet(rb, 1) * 100 + bytesGet(rb, 2),
        Err(_) -> -1,
    };
    let mmOk = match withMmap(path, m -> {
        let copy = mmapReadBytes(m, 0, mmapLen(m));
        let slice = mmapSliceToString(m, 0, mmapLen(m));
        let p0 = strByteAt(slice, 0);
        p0 * 1000 + mmapByteAt(m, 2) * 10 + bytesLen(copy) + (if (strLen(slice) == 4 && strByteAt(slice, 1) == 0) 0 else 1)
    }) {
        Ok(v) -> v,
        Err(_) -> -1,
    };
    let s = bytesToString(bytesSlice(b2, 0, 4));
    let round = bytesFromString(s);
    printLn(intToStr(scopedSum) + "|" + intToStr(bpSum) + "|" + intToStr(readOk) + "|" + intToStr(mmOk) + "|" + intToStr(strLen(s)) + "|" + intToStr(bytesGet(round, 3)))
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t67_bytes_mmap$EXE_EXT" "$TMP_DIR/t67_bytes_mmap.sdr"
assert_eq "stage3_bytes_mmap" "158|37|4083|71834|4|33" "$(cd "$TMP_DIR" && "./t67_bytes_mmap$EXE_EXT")"
PASS=$((PASS + 1))

# (d) $Scoped Mmap & bytesWithPtr & bufWithScopedPtr statically reject escaping handles/pointers/closures
cat > "$TMP_DIR/t67_mmap_escape_handle.sdr" << 'EOF'
use sys.fs.withMmap
def main(): Void = { let _ = withMmap("x", m -> m); () }
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t67_mmap_escape_handle.sdr" >/dev/null 2>&1; then
    echo "FAIL [stage3_mmap_escape_handle]: expected withMmap to reject escaping Mmap handle" >&2
    exit 1
fi
cat > "$TMP_DIR/t67_mmap_no_raw_ptr.sdr" << 'EOF'
use sys.fs.{withMmap, mmapPtr}
def main(): Void = { let _ = withMmap("x", m -> { let _ = mmapPtr(m); () }); () }
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t67_mmap_no_raw_ptr.sdr" >/dev/null 2>&1; then
    echo "FAIL [stage3_mmap_no_raw_ptr]: expected sys.fs.mmapPtr to be removed (read-only Mmap)" >&2
    exit 1
fi
cat > "$TMP_DIR/t67_mmap_escape_closure.sdr" << 'EOF'
use sys.fs.{withMmap, mmapByteAt}
def main(): Void = { let _ = withMmap("x", m -> () -> mmapByteAt(m, 0)); () }
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t67_mmap_escape_closure.sdr" >/dev/null 2>&1; then
    echo "FAIL [stage3_mmap_escape_closure]: expected withMmap to reject escaping closure capturing Mmap" >&2
    exit 1
fi
cat > "$TMP_DIR/t67_bytes_escape_ptr.sdr" << 'EOF'
use std.bytes.{bytesZeroed, bytesWithPtr}
def main(): Void = { let _ = bytesWithPtr(bytesZeroed(4), (p, _) -> p); () }
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t67_bytes_escape_ptr.sdr" >/dev/null 2>&1; then
    echo "FAIL [stage3_bytes_escape_ptr]: expected bytesWithPtr to reject escaping ScopedPtr" >&2
    exit 1
fi
PASS=$((PASS + 1))

# (e) Regression: local function parameter `f` must not be hijacked by top-level `def f`, and WasmGC strByteAt rejects >= 2^32 index
cat > "$TMP_DIR/t67_local_param_shadow.sdr" << 'EOF'
use std.str.intToStr
use std.bytes.{bytesZeroed, bytesWithPtr}
def f(x: Int): Int = x + 100
def applyF(g: (Int -> Int), x: Int): Int = {
    let f = g;
    f(x)
}
def main(): Void = {
    let b = bytesZeroed(4);
    let n = bytesWithPtr(b, (_, len) -> len);
    printLn(intToStr(applyF(v -> v * 2, 5)) + "|" + intToStr(f(1)) + "|" + intToStr(n))
}
EOF
"$SIDRA_BIN" "$TMP_DIR/t67_local_param_shadow.sdr" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t67_local_param_shadow$EXE_EXT"
assert_eq "stage3_local_param_shadow_native" "10|101|4" "$("$TMP_DIR/t67_local_param_shadow$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js "$TMP_DIR/t67_local_param_shadow.sdr" -o "$TMP_DIR/t67_local_param_shadow.mjs"
    assert_eq "stage3_local_param_shadow_js" "10|101|4" "$(node "$TMP_DIR/t67_local_param_shadow.mjs")"
    "$SIDRA_BIN" --target wasm-gc "$TMP_DIR/t67_local_param_shadow.sdr" -o "$TMP_DIR/t67_local_param_shadow_wgc.wasm"
    assert_eq "stage3_local_param_shadow_wasmgc" "10|101|4" "$(node "$TMP_DIR/t67_local_param_shadow_wgc.mjs")"
    cat > "$TMP_DIR/t67_wgc_str_oob32.sdr" << 'EOF'
use std.str.intToStr
def main(): Void = printLn(intToStr(strByteAt("abc", 4294967296)))
EOF
    "$SIDRA_BIN" --target wasm-gc "$TMP_DIR/t67_wgc_str_oob32.sdr" -o "$TMP_DIR/t67_wgc_str_oob32_wgc.wasm"
    if node "$TMP_DIR/t67_wgc_str_oob32_wgc.mjs" >/dev/null 2>&1; then
        echo "FAIL [stage3_wgc_str_oob32]: expected WasmGC strByteAt(..., 2^32) to trap" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
    cat > "$TMP_DIR/t67_wgc_slice_oob32.sdr" << 'EOF'
def main(): Void = printLn(strSlice("abc", 4294967296, 4294967297))
EOF
    "$SIDRA_BIN" --target wasm-gc "$TMP_DIR/t67_wgc_slice_oob32.sdr" -o "$TMP_DIR/t67_wgc_slice_oob32_wgc.wasm"
    if node "$TMP_DIR/t67_wgc_slice_oob32_wgc.mjs" >/dev/null 2>&1; then
        echo "FAIL [stage3_wgc_slice_oob32]: expected WasmGC strSlice(..., 2^32, ...) to trap" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
fi

# (f) Astra PR #129 Round 1 regressions: non-rec `let foo = foo(3)`, poly local shadowing, `--export` transparent String newtype, `readFileBytes(".")`, `withMmap` close ownership, `StrSpan` type deprecation, NUL-safe panic/main Err, & Core interp `ptrSliceFromStr`
cat > "$TMP_DIR/t67_let_self_and_poly_shadow.sdr" << 'EOF'
use std.str.intToStr
def foo(x: Int): Int = x + 10
def main(): Void = {
    let foo = foo(3);
    let f = x -> x;
    let inner = (f: Int -> Int) -> f(3);
    printLn(intToStr(foo) + "|" + intToStr(inner(v -> v + 10)))
}
EOF
"$SIDRA_BIN" "$TMP_DIR/t67_let_self_and_poly_shadow.sdr" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t67_let_self_and_poly_shadow$EXE_EXT"
assert_eq "stage3_let_self_poly_native" "13|13" "$("$TMP_DIR/t67_let_self_and_poly_shadow$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js "$TMP_DIR/t67_let_self_and_poly_shadow.sdr" -o "$TMP_DIR/t67_let_self_and_poly_shadow.mjs"
    assert_eq "stage3_let_self_poly_js" "13|13" "$(node "$TMP_DIR/t67_let_self_and_poly_shadow.mjs")"
    "$SIDRA_BIN" --target wasm-gc "$TMP_DIR/t67_let_self_and_poly_shadow.sdr" -o "$TMP_DIR/t67_let_self_and_poly_shadow_wgc.wasm"
    assert_eq "stage3_let_self_poly_wasmgc" "13|13" "$(node "$TMP_DIR/t67_let_self_and_poly_shadow_wgc.mjs")"
fi

cat > "$TMP_DIR/t67_wrapped_export.sdr" << 'EOF'
pub data Wrapped(String)
pub def echo(s: Wrapped): Wrapped = s
EOF
"$SIDRA_BIN" --no-main --export echo -o "$TMP_DIR/libt67_wrapped.a" "$TMP_DIR/t67_wrapped_export.sdr"
PASS=$((PASS + 1))

cat > "$TMP_DIR/t67_read_dir_err.sdr" << 'EOF'
use sys.fs.readFileBytes
use std.result.{Ok, Err}
def main(): Void = match readFileBytes(".") {
    Ok(_) -> printLn("BAD_OK"),
    Err(_) -> printLn("ERR_OK"),
}
EOF
"$SIDRA_BIN" "$TMP_DIR/t67_read_dir_err.sdr" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t67_read_dir_err$EXE_EXT"
assert_eq "stage3_read_dir_err" "ERR_OK" "$("$TMP_DIR/t67_read_dir_err$EXE_EXT")"

cat > "$TMP_DIR/t67_mmap_no_manual_close.sdr" << 'EOF'
use sys.fs.{withMmap, mmapClose}
def main(): Void = { let _ = withMmap("x", m -> mmapClose(m)); () }
EOF
set +e
T67_MM_CLOSE_ERR="$("$SIDRA_BIN" check "$TMP_DIR/t67_mmap_no_manual_close.sdr" 2>&1)"
T67_MM_CLOSE_RC=$?
set -e
if [ "$T67_MM_CLOSE_RC" -eq 0 ] || ! printf '%s' "$T67_MM_CLOSE_ERR" | grep -q "MmapOwner"; then
    echo "FAIL [stage3_mmap_no_manual_close]: expected MmapOwner type mismatch, got rc=$T67_MM_CLOSE_RC: $T67_MM_CLOSE_ERR" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/t67_strspan_type_dep.sdr" << 'EOF'
use std.simd.StrSpan
def idSpan(x: StrSpan): StrSpan = x
def main(): Void = ()
EOF
T67_SP_OUT="$("$SIDRA_BIN" check "$TMP_DIR/t67_strspan_type_dep.sdr" 2>&1)"
if ! printf '%s' "$T67_SP_OUT" | grep -q "warning\[deprecated\]: 'std.simd.StrSpan' is deprecated"; then
    echo "FAIL [stage3_strspan_type_dep]: expected deprecation warning on StrSpan type position, got: $T67_SP_OUT" >&2
    exit 1
fi
PASS=$((PASS + 1))

cat > "$TMP_DIR/t67_nul_panic.sdr" << 'EOF'
def main(): Void = panic("A\0B")
EOF
"$SIDRA_BIN" "$TMP_DIR/t67_nul_panic.sdr" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t67_nul_panic$EXE_EXT"
"$PYTHON" -c '
import subprocess, sys
p = subprocess.run([sys.argv[1]], capture_output=True)
assert p.returncode != 0 and p.stderr in (b"Panic: A\x00B\n", b"Panic: A\x00B\r\n"), f"unexpected panic stderr: rc={p.returncode} err={p.stderr!r}"
' "$TMP_DIR/t67_nul_panic$EXE_EXT"
PASS=$((PASS + 1))

cat > "$TMP_DIR/t67_nul_main_err.sdr" << 'EOF'
use std.result.{Result, Err}
def main(): Result Void String = Err("A\0B")
EOF
"$SIDRA_BIN" "$TMP_DIR/t67_nul_main_err.sdr" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t67_nul_main_err$EXE_EXT"
"$PYTHON" -c '
import subprocess, sys
p = subprocess.run([sys.argv[1]], capture_output=True)
assert p.returncode != 0 and p.stderr in (b"error: A\x00B\n", b"error: A\x00B\r\n"), f"unexpected main Err stderr: rc={p.returncode} err={p.stderr!r}"
' "$TMP_DIR/t67_nul_main_err$EXE_EXT"
PASS=$((PASS + 1))

T67_INTERP_OUT="$(CC=false "$SIDRA_BIN" eval --no-project --no-cache 'strLen(ptrSliceFromStr("A\0B", 1, 2))' 2>&1 | tail -n1)"
assert_eq "stage3_interp_ptr_slice_from_str" "2" "$T67_INTERP_OUT"

# (g) Astra PR #129 Round 2 regressions: capturing recursive inner lambda shadowed by outer same-named fn, WasmGC strSlice arg eval order before 64-bit trap, & mmapView invalidation after mmapClose
cat > "$TMP_DIR/t67_cap_rec_shadow.sdr" << 'EOF'
use std.str.intToStr
def main(): Void = {
    let f = (x: Int) -> x + 100;
    let run = (k: Int) -> {
        let f = (n: Int) -> if (n == 0) k else f(n - 1) + 1;
        f(2)
    };
    printLn(intToStr(run(5)))
}
EOF
"$SIDRA_BIN" "$TMP_DIR/t67_cap_rec_shadow.sdr" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t67_cap_rec_shadow$EXE_EXT"
assert_eq "stage3_cap_rec_shadow_native" "7" "$("$TMP_DIR/t67_cap_rec_shadow$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js "$TMP_DIR/t67_cap_rec_shadow.sdr" -o "$TMP_DIR/t67_cap_rec_shadow.mjs"
    assert_eq "stage3_cap_rec_shadow_js" "7" "$(node "$TMP_DIR/t67_cap_rec_shadow.mjs")"
    "$SIDRA_BIN" --target wasm-gc "$TMP_DIR/t67_cap_rec_shadow.sdr" -o "$TMP_DIR/t67_cap_rec_shadow_wgc.wasm"
    assert_eq "stage3_cap_rec_shadow_wasmgc" "7" "$(node "$TMP_DIR/t67_cap_rec_shadow_wgc.mjs")"
    cat > "$TMP_DIR/t67_wgc_slice_eval_order.sdr" << 'EOF'
def sideHi(): Int = { printLn("HI_EVAL"); 4294967297 }
def main(): Void = printLn(strSlice("abc", 4294967296, sideHi()))
EOF
    "$SIDRA_BIN" --target wasm-gc "$TMP_DIR/t67_wgc_slice_eval_order.sdr" -o "$TMP_DIR/t67_wgc_slice_eval_order_wgc.wasm"
    T67_WGC_ORD="$(node "$TMP_DIR/t67_wgc_slice_eval_order_wgc.mjs" 2>&1 || true)"
    if ! printf '%s' "$T67_WGC_ORD" | grep -q "HI_EVAL"; then
        echo "FAIL [stage3_wgc_slice_eval_order]: expected hi argument side effect before 64-bit trap, got: $T67_WGC_ORD" >&2
        exit 1
    fi
    PASS=$((PASS + 1))
fi

cat > "$TMP_DIR/t67_mmap_owner_after_close.sdr" << 'EOF'
use sys.fs.{writeFile, mmapOpen, mmapOwnerLen, mmapClose}
use std.result.{Ok, Err}
def main(): Void = {
    let p = "__T67_MMAP_FILE__";
    let _ = writeFile(p, "hello");
    match mmapOpen(p) {
        Err(_) -> printLn("open_err"),
        Ok(h) -> {
            mmapClose(h);
            let _ = mmapOwnerLen(h);
            printLn("BAD_READ")
        },
    }
}
EOF
"$PYTHON" -c 'import pathlib, sys; p = pathlib.Path(sys.argv[1]); p.write_text(p.read_text().replace("__T67_MMAP_FILE__", sys.argv[2]))' "$TMP_DIR/t67_mmap_owner_after_close.sdr" "$TMP_DIR/t67_mmap_closed.bin"
"$SIDRA_BIN" "$TMP_DIR/t67_mmap_owner_after_close.sdr" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t67_mmap_owner_after_close$EXE_EXT"
"$PYTHON" -c '
import subprocess, sys
p = subprocess.run([sys.argv[1]], capture_output=True)
assert p.returncode != 0 and b"MmapOwner already closed" in p.stderr, f"expected MmapOwner already closed panic, got rc={p.returncode} err={p.stderr!r}"
' "$TMP_DIR/t67_mmap_owner_after_close$EXE_EXT"
PASS=$((PASS + 1))

cat > "$TMP_DIR/t67_proc_reject_nul.sdr" << 'EOF'
use std.str.intToStr
use std.result.{Result, Ok, Err}
use sys.proc.{command, cmdCwd, cmdEnv, spawn, shell}
def isErr(r: Result a String): Int = match r { Err(_) -> 1, Ok(_) -> 0 }
def main(): Void = {
    let e1 = isErr(spawn(command("echo\0x", ["hi"])));
    let e2 = isErr(spawn(command("echo", ["a\0b", "c"])));
    let e3 = isErr(spawn(cmdCwd(command("echo", ["hi"]), "/tmp\0x")));
    let e4 = isErr(spawn(cmdEnv(command("echo", ["hi"]), [("K", "v\0w")])));
    let e5 = if (shell("echo a\0b") == -1) 1 else 0;
    printLn(intToStr(e1) + intToStr(e2) + intToStr(e3) + intToStr(e4) + intToStr(e5))
}
EOF
"$SIDRA_BIN" "$TMP_DIR/t67_proc_reject_nul.sdr" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t67_proc_reject_nul$EXE_EXT"
assert_eq "stage3_proc_reject_nul" "11111" "$("$TMP_DIR/t67_proc_reject_nul$EXE_EXT")"

if [ -z "$EXE_EXT" ]; then
    T67_FIFO="$TMP_DIR/t67_mmap.fifo"
    rm -f "$T67_FIFO"
    mkfifo "$T67_FIFO"
    cat > "$TMP_DIR/t67_mmap_fifo.sdr" << 'EOF'
use std.result.{Ok, Err}
use sys.fs.{withMmap, mmapLen}
def main(): Void = match withMmap("__T67_FIFO__", m -> mmapLen(m)) {
    Err(_) -> printLn("fifo_err"),
    Ok(_) -> printLn("fifo_ok"),
}
EOF
    "$PYTHON" -c 'import pathlib, sys; p = pathlib.Path(sys.argv[1]); p.write_text(p.read_text().replace("__T67_FIFO__", sys.argv[2]))' "$TMP_DIR/t67_mmap_fifo.sdr" "$T67_FIFO"
    "$SIDRA_BIN" "$TMP_DIR/t67_mmap_fifo.sdr" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t67_mmap_fifo"
    "$PYTHON" -c '
import subprocess, sys
p = subprocess.run([sys.argv[1]], capture_output=True, text=True, timeout=5)
assert p.returncode == 0 and p.stdout.strip() == "fifo_err", f"unexpected fifo mmap result: rc={p.returncode} out={p.stdout!r} err={p.stderr!r}"
' "$TMP_DIR/t67_mmap_fifo"
    rm -f "$T67_FIFO"
    PASS=$((PASS + 1))
fi

# (h) Astra PR #129 Round 6 regression: outbound Sidra String -> C const char* preserves NULL for zero-initialized Option String slots across extern arg, pub extern return, and --no-main --export return (normal & -g)
cat > "$TMP_DIR/t69_null_str_cabi.sdr" << 'EOF'
use std.option.{Option, Some, None}
extern "t69_c_is_null" def cIsNull(s: String): Int
def getNullStr(): String = {
    let arr: MutArray String = arrayNewZeroed(1);
    match Some(arrayGet(arr, 0)) {
        Some(s) -> s,
        None -> "unexpected_none",
    }
}
pub extern "t69_gs_ext_null" def extNull(): String = getNullStr()
pub extern "t69_gs_ext_ok" def extOk(): String = "ok"
pub def exp_null(): String = getNullStr()
pub def exp_ok(): String = "ok"
pub def exp_pass_null(): Int = cIsNull(getNullStr())
pub def exp_pass_ok(): Int = cIsNull("ok")
EOF
cat > "$TMP_DIR/t69_null_str_host.c" << 'EOF'
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern void __sidra_init(void);
extern const char *t69_gs_ext_null(void);
extern const char *t69_gs_ext_ok(void);
extern const char *exp_null(void *fvs);
extern const char *exp_ok(void *fvs);
extern int64_t exp_pass_null(void *fvs);
extern int64_t exp_pass_ok(void *fvs);

int64_t t69_c_is_null(const char *s) {
    return s == NULL ? 1 : 0;
}

int main(void) {
    __sidra_init();
    int p1 = (int)exp_pass_null(NULL);
    int p2 = (t69_gs_ext_null() == NULL) ? 1 : 0;
    int p3 = (exp_null(NULL) == NULL) ? 1 : 0;
    int q1 = (int)exp_pass_ok(NULL);
    const char *s2 = t69_gs_ext_ok();
    const char *s3 = exp_ok(NULL);
    int q2 = (s2 != NULL && strcmp(s2, "ok") == 0) ? 1 : 0;
    int q3 = (s3 != NULL && strcmp(s3, "ok") == 0) ? 1 : 0;
    printf("%d%d%d|%d%d%d\n", p1, p2, p3, q1, q2, q3);
    return 0;
}
EOF
"$SIDRA_BIN" --no-main --runtime "$SIDRA_RUNTIME" \
    --export exp_null --export exp_ok --export exp_pass_null --export exp_pass_ok \
    -o "$TMP_DIR/libt69_null_cabi.a" "$TMP_DIR/t69_null_str_cabi.sdr"
"$CC" $HOST_CC_TARGET -O2 $HOST_CC_PTHREAD \
    "$TMP_DIR/t69_null_str_host.c" "$TMP_DIR/libt69_null_cabi.a" $HOST_CC_LIBS -o "$TMP_DIR/t69_null_cabi$EXE_EXT"
assert_eq "stage3_null_str_cabi_outbound" "111|011" "$("$TMP_DIR/t69_null_cabi$EXE_EXT")"
"$SIDRA_BIN" -g --no-main --runtime "$SIDRA_RUNTIME" \
    --export exp_null --export exp_ok --export exp_pass_null --export exp_pass_ok \
    -o "$TMP_DIR/libt69_null_cabi_g.a" "$TMP_DIR/t69_null_str_cabi.sdr"
"$CC" $HOST_CC_TARGET -O2 $HOST_CC_PTHREAD \
    "$TMP_DIR/t69_null_str_host.c" "$TMP_DIR/libt69_null_cabi_g.a" $HOST_CC_LIBS -o "$TMP_DIR/t69_null_cabi_g$EXE_EXT"
assert_eq "stage3_null_str_cabi_outbound_dbg" "111|011" "$("$TMP_DIR/t69_null_cabi_g$EXE_EXT")"

# (i) Astra PR #129 Round 7 regression: @__sidra_main must be `noinline` so stack-promoted locals stay strictly below @main's GC %anchor across multi-CGU -O2 builds
cat > "$TMP_DIR/t70_main_anchor_gc.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr
use std.map.{Map, mapNew, mapInsert, mapGet, mapRemove, mapLen}
extern "gc_collect_major" def gcCollectMajor(): Void
data Rec { a: Int, b: String, c: Int }
def main(): Void = {
    let m: Map String Int = mapNew();
    let arr: MutArray Rec = arrayNewZeroed(384);
    let i = cell 0;
    while (@i < 384) {
        let k = @i;
        let key = "key-" + intToStr(k);
        mapInsert(m, key, k * 10 + 1);
        arraySet(arr, k, Rec { a: k, b: "val-" + intToStr(k), c: k * 2 });
        i <- k + 1
    };
    gcCollectMajor();
    gcCollectMajor();
    let bad = cell 0;
    let recBad = cell 0;
    let j = cell 0;
    while (@j < 384) {
        let k = @j;
        let key = "key-" + intToStr(k);
        match mapGet(m, key) {
            Some(v) -> if (v != k * 10 + 1) bad <- @bad + 1 else (),
            None -> bad <- @bad + 1,
        };
        let r = arrayGet(arr, k);
        if (r.a != k || r.b != "val-" + intToStr(k) || r.c != k * 2) recBad <- @recBad + 1 else ();
        if ((k & 1) == 0) {
            let _ = mapRemove(m, key);
            ()
        } else ();
        j <- k + 1
    };
    printLn(intToStr(@bad) + "|" + intToStr(@recBad) + "|" + intToStr(mapLen(m)))
}
EOF
"$SIDRA_BIN" --no-cache -O2 --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t70_main_anchor_gc$EXE_EXT" "$TMP_DIR/t70_main_anchor_gc.sdr"
assert_eq "stage3_main_stack_anchor_noinline_gc" "0|0|192" "$("$TMP_DIR/t70_main_anchor_gc$EXE_EXT")"
"$SIDRA_BIN" -e -o "$TMP_DIR/t70_main_anchor_gc.ll" "$TMP_DIR/t70_main_anchor_gc.sdr"
if ! grep -q "define internal void @__sidra_main() noinline nounwind" "$TMP_DIR/t70_main_anchor_gc.ll"; then
    echo "FAIL [stage3_main_noinline_ir]: expected @__sidra_main to carry noinline attribute" >&2
    exit 1
fi
PASS=$((PASS + 1))

# 71. Stage 5: `sys.ffi.RawPtr` unification (`Ptr`/`ScopedPtr`, `Float32` F32 ops) & slim `std.simd` (no SIMD scalar broadcast) + 3-param `Add`/`Sub`/`Mul`/`Div`
cat > "$TMP_DIR/t71_stage5_rawptr_pos.sdr" << 'EOF'
use std.str.intToStr
use std.bytes.{bytesNew, bytesPushByte, bytesToString}
use sys.ffi.{
    RawPtr, allocBytes, withStack, withForeign, foreignAlloc,
    offset, byteAt, setByte, readI8, readU16Le, readI32Le, readU32Le,
    readI64Le, readF32Le, readF64Le,
    writeU16Le, writeI32Le, writeU32Le, writeI64Le, writeF32Le, writeF64Le,
    copyBytes, copyFromStr
}

def (RawPtr p) => exerciseRawPtr(buf: p): String = {
    setByte(buf, 0, 250);
    let i8v = readI8(buf, 0);
    writeU16Le(buf, 2, 51321);
    let u16v = readU16Le(buf, 2);
    writeI32Le(buf, 4, -5);
    let i32v = readI32Le(buf, 4);
    let u32v = readU32Le(buf, 4);
    writeU32Le(buf, 8, 305419896);
    let u32b = readU32Le(buf, 8);
    writeI64Le(buf, 16, 1099511627775);
    let i64v = readI64Le(buf, 16);
    writeF32Le(buf, 24, 3.5f32);
    let f32i = f32ToInt(readF32Le(buf, 24) * 2.0f32);
    writeF64Le(buf, 32, 12.25);
    let f64i = floatToInt(readF64Le(buf, 32) * 4.0);
    let sub = offset(buf, 40);
    copyFromStr(sub, 0, "Sidra!", 6);
    copyBytes(buf, 48, buf, 40, 6);
    let bSum = byteAt(buf, 48) + byteAt(buf, 53);
    // Regression: NUL-containing binary string copy & >2^53 BigInt truncation in setByte/writeU16Le
    let nulBuf = bytesNew();
    bytesPushByte(nulBuf, 65);
    bytesPushByte(nulBuf, 0);
    bytesPushByte(nulBuf, 66);
    let nulStr = bytesToString(nulBuf);
    copyFromStr(buf, 54, nulStr, 3);
    // Regression: non-positive lengths are no-ops across all backends without corrupting target bytes
    copyFromStr(buf, 54, "ZZZ", 0);
    copyFromStr(buf, 54, "ZZZ", -1);
    copyBytes(buf, 54, buf, 40, 0);
    copyBytes(buf, 54, buf, 40, -1);
    let nulEnd = byteAt(buf, 56);
    let bigNeg = -9007199254740993;
    setByte(buf, 57, bigNeg);
    let loByte = byteAt(buf, 57);
    writeU16Le(buf, 58, bigNeg);
    let loU16 = readU16Le(buf, 58);
    intToStr(i8v) + "," + intToStr(u16v) + "," + intToStr(i32v) + "," + intToStr(u32v) + ","
        + intToStr(u32b) + "," + intToStr(i64v) + "," + intToStr(f32i) + "," + intToStr(f64i) + "," + intToStr(bSum)
        + "," + intToStr(nulEnd) + "," + intToStr(loByte) + "," + intToStr(loU16)
}

def main(): Void = {
    let raw = allocBytes(64);
    let rPtr = exerciseRawPtr(raw);
    let rStack = withStack(64, sp -> exerciseRawPtr(sp));
    let fp = foreignAlloc(64);
    let rForeign = withForeign(fp, sp -> exerciseRawPtr(sp));
    printLn(if (rPtr == rStack && rPtr == rForeign) rPtr else "MISMATCH:" + rPtr + "|" + rStack + "|" + rForeign)
}
EOF
T71_CHK="$("$SIDRA_BIN" check "$TMP_DIR/t71_stage5_rawptr_pos.sdr" 2>&1)"
if printf '%s' "$T71_CHK" | grep -q "error\|warning"; then
    echo "FAIL [stage5_rawptr_check]: unexpected diagnostic: $T71_CHK" >&2
    exit 1
fi
T71_EXP="-6,51321,-5,4294967291,305419896,1099511627775,7,49,116,66,255,65535"
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t71_stage5_rawptr_pos$EXE_EXT" "$TMP_DIR/t71_stage5_rawptr_pos.sdr"
assert_eq "stage5_rawptr_native" "$T71_EXP" "$("$TMP_DIR/t71_stage5_rawptr_pos$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t71_stage5_rawptr_pos.mjs" "$TMP_DIR/t71_stage5_rawptr_pos.sdr"
    assert_eq "stage5_rawptr_js" "$T71_EXP" "$(node "$TMP_DIR/t71_stage5_rawptr_pos.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t71_stage5_rawptr_pos_wgc.wasm" "$TMP_DIR/t71_stage5_rawptr_pos.sdr"
    assert_eq "stage5_rawptr_wasmgc" "$T71_EXP" "$(node "$TMP_DIR/t71_stage5_rawptr_pos_wgc.mjs")"
fi
# Over-length copyFromStr must reject on Native, JS, and WasmGC for both Ptr and ScopedPtr (even with embedded NULs)
for ov_kind in ptr scoped; do
    if [ "$ov_kind" = "ptr" ]; then
        cat > "$TMP_DIR/t71_copy_overlen_${ov_kind}.sdr" << 'EOF'
use std.bytes.{bytesNew, bytesPushByte, bytesToString}
use sys.ffi.{allocBytes, copyFromStr}
def main(): Void = { let b = bytesNew(); bytesPushByte(b, 65); bytesPushByte(b, 0); bytesPushByte(b, 66); let p = allocBytes(16); copyFromStr(p, 0, bytesToString(b), 4) }
EOF
    else
        cat > "$TMP_DIR/t71_copy_overlen_${ov_kind}.sdr" << 'EOF'
use std.bytes.{bytesNew, bytesPushByte, bytesToString}
use sys.ffi.{withStack, copyFromStr}
def main(): Void = { let b = bytesNew(); bytesPushByte(b, 65); bytesPushByte(b, 0); bytesPushByte(b, 66); withStack(16, sp -> copyFromStr(sp, 0, bytesToString(b), 4)) }
EOF
    fi
    "$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t71_copy_overlen_${ov_kind}$EXE_EXT" "$TMP_DIR/t71_copy_overlen_${ov_kind}.sdr"
    if "$TMP_DIR/t71_copy_overlen_${ov_kind}$EXE_EXT" >/dev/null 2>&1; then
        echo "FAIL [stage5_copyFromStr_overlen_${ov_kind}_native]: expected panic on over-length copyFromStr" >&2
        exit 1
    fi
    if command -v node >/dev/null 2>&1; then
        "$SIDRA_BIN" --target js -o "$TMP_DIR/t71_copy_overlen_${ov_kind}.mjs" "$TMP_DIR/t71_copy_overlen_${ov_kind}.sdr"
        if node "$TMP_DIR/t71_copy_overlen_${ov_kind}.mjs" >/dev/null 2>&1; then
            echo "FAIL [stage5_copyFromStr_overlen_${ov_kind}_js]: expected panic on over-length copyFromStr" >&2
            exit 1
        fi
        "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t71_copy_overlen_${ov_kind}_wgc.wasm" "$TMP_DIR/t71_copy_overlen_${ov_kind}.sdr"
        if node "$TMP_DIR/t71_copy_overlen_${ov_kind}_wgc.mjs" >/dev/null 2>&1; then
            echo "FAIL [stage5_copyFromStr_overlen_${ov_kind}_wasmgc]: expected panic on over-length copyFromStr" >&2
            exit 1
        fi
    fi
done
echo "PASS [stage5_copyFromStr_overlen_all_backends]: over-length copyFromStr rejected on Native, JS, and WasmGC for Ptr and ScopedPtr"
PASS=$((PASS + 1))

# Negative checks: ScopedPtr escape via RawPtr.offset rejected; removed sys.ffi duplicates rejected;
# SIMD scalar broadcast & 1-param Add/Sub/Mul/Div rejected.
for s5_spec in \
    "rawptr_escape_offset|use sys.ffi.{withStack, offset}
def main(): Void = { let _ = withStack(8, sp -> offset(sp, 4)); () }" \
    "removed_scopedReadI32Le|use sys.ffi.scopedReadI32Le
def main(): Void = ()" \
    "removed_readF32LeF32|use sys.ffi.readF32LeF32
def main(): Void = ()" \
    "simd_no_scalar_int|use std.simd.{U8x16, iota}
def main(): Void = { let v: U8x16 = iota(); let _ = v + 1; () }" \
    "simd_no_scalar_f32_f64|use std.simd.{F32x8, iota}
def main(): Void = { let v: F32x8 = iota(); let _ = v + 1.0; () }" \
    "add_arity_1_rejected|data Box(Int)
instance Add Box { def (+)(a, b) = a }
def main(): Void = ()" \
    "internal_scopedPtrCopyFromStr|use sys.ffi.withStack
def main(): Void = withStack(8, sp -> __scopedPtrCopyFromStr(sp, 0, \"ok\", 2))"; do
    s5_name="${s5_spec%%|*}"
    s5_src="${s5_spec#*|}"
    printf '%s\n' "$s5_src" > "$TMP_DIR/t71_neg_${s5_name}.sdr"
    if "$SIDRA_BIN" check "$TMP_DIR/t71_neg_${s5_name}.sdr" >/dev/null 2>&1; then
        echo "FAIL [stage5_neg_${s5_name}]: expected compile failure" >&2
        exit 1
    fi
done
echo "PASS [stage5_neg_checks]: all 7 Stage 5 RawPtr/SIMD/3-param-Add/internal-intrinsic rejections verified"
PASS=$((PASS + 1))

# `sidra doc sys.ffi` preserves RawPtr method parameter names and `///` doc comments,
# and `scopedPtr*` deprecation hints mention `sys.ffi.withForeign` for `ForeignPtr` callers.
T71_DOC="$("$SIDRA_BIN" doc sys.ffi)"
if ! printf '%s' "$T71_DOC" | grep -q "def copyBytes(dst: p, dstOff: Int, src: p, srcOff: Int, len: Int): Void"; then
    echo "FAIL [stage5_doc_rawptr_params]: sidra doc sys.ffi lost named RawPtr params:\n$T71_DOC" >&2
    exit 1
fi
if ! printf '%s' "$T71_DOC" | grep -q "/// Copy \`len\` bytes from \`src + srcOff\` to \`dst + dstOff\` (no-op when \`len <= 0\`)."; then
    echo "FAIL [stage5_doc_rawptr_comments]: sidra doc sys.ffi lost RawPtr method doc comments:\n$T71_DOC" >&2
    exit 1
fi
# Same-line concept methods and single-line concepts must not inherit preceding doc comments
cat > "$TMP_DIR/t71_doc_sameline.sdr" << 'EOF'
pub concept Pair a {
    /// First method only.
    def first(x: a): a, def second(y: a): a
}

/// Concept doc only.
pub concept Named a { def label(x: a): String }

/// Destructuring default method parameter preservation.
pub concept Pick a {
    def pick((first, second): (a, a)): a = first
}
EOF
T71_SL_DOC="$("$SIDRA_BIN" doc "$TMP_DIR/t71_doc_sameline.sdr")"
T71_SL_CNT="$(printf '%s\n' "$T71_SL_DOC" | grep -c "First method only." || true)"
if [ "$T71_SL_CNT" -ne 1 ]; then
    echo "FAIL [stage5_doc_sameline_pair]: expected 'First method only.' exactly once, got $T71_SL_CNT:\n$T71_SL_DOC" >&2
    exit 1
fi
T71_NM_CNT="$(printf '%s\n' "$T71_SL_DOC" | grep -c "Concept doc only." || true)"
if [ "$T71_NM_CNT" -ne 1 ]; then
    echo "FAIL [stage5_doc_sameline_named]: expected 'Concept doc only.' exactly once, got $T71_NM_CNT:\n$T71_SL_DOC" >&2
    exit 1
fi
if ! printf '%s' "$T71_SL_DOC" | grep -q "def pick((first, second): (a, a)): a // (default)"; then
    echo "FAIL [stage5_doc_pat_default_cli]: expected destructured param in CLI doc:\n$T71_SL_DOC" >&2
    exit 1
fi
T71_SL_JSON="$("$SIDRA_BIN" doc --json "$TMP_DIR/t71_doc_sameline.sdr")"
if ! printf '%s' "$T71_SL_JSON" | grep -q "def pick((first, second): (a, a)): a // (default)"; then
    echo "FAIL [stage5_doc_pat_default_json]: expected destructured param in JSON doc:\n$T71_SL_JSON" >&2
    exit 1
fi
"$SIDRA_BIN" doc --html --no-stdlib --out "$TMP_DIR/t71_doc_html" "$TMP_DIR/t71_doc_sameline.sdr" >/dev/null
if ! find "$TMP_DIR/t71_doc_html/modules" -name "*.html" -exec grep -q '<span class="fn">pick</span>((first, second): (a, a)): a' {} +; then
    echo "FAIL [stage5_doc_pat_default_html]: expected destructured param in rendered HTML module page" >&2
    exit 1
fi
cat > "$TMP_DIR/t71_scoped_dep_hint.sdr" << 'EOF'
def main(): Void = {
    let fp = foreignPtrAlloc(16);
    let _ = scopedPtrReadI32Le(fp, 0);
    ()
}
EOF
T71_DEP="$("$SIDRA_BIN" check "$TMP_DIR/t71_scoped_dep_hint.sdr" 2>&1)"
if ! printf '%s' "$T71_DEP" | grep -q "sys.ffi.withForeign"; then
    echo "FAIL [stage5_scoped_dep_hint]: expected withForeign guidance in scopedPtrReadI32Le hint:\n$T71_DEP" >&2
    exit 1
fi
echo "PASS [stage5_doc_and_dep_hints]: sidra doc sys.ffi named params/docs & withForeign deprecation hints verified"
PASS=$((PASS + 1))

# 72. Stage 6: Unified growable `std.bytes.Bytes`, deprecated `std.buf` alias, & retired `strFromBytes`
cat > "$TMP_DIR/t72_stage6_bytes_pos.sdr" << 'EOF'
use std.str.intToStr
use std.control.{len, isEmpty}
use std.bytes.{
    Bytes, bytesNew, bytesWithCap, bytesZeroed, bytesLen, bytesClear,
    bytesGet, bytesSet, bytesPushByte, bytesPushChar, bytesPushStr,
    bytesPushLine, bytesPushInt, bytesPushBytes, bytesPushSlice,
    bytesCopy, bytesSlice, bytesFromString, bytesToString,
    bytesSliceToString, bytesWithPtr
}
use sys.ffi.byteAt

def main(): Void = {
    let b = bytesNew();
    let e0 = if (isEmpty(b)) 1 else 0;
    bytesPushStr(b, "Si");
    bytesPushByte(b, 0);
    bytesPushChar(b, 'd');
    bytesPushInt(b, -42);
    // Self-aliasing push must safely double buffer without corruption
    bytesPushBytes(b, b);
    let doubledLen = len(b);
    let midNul = bytesGet(b, 2);
    let midNul2 = bytesGet(b, 9);
    // Slice & Eq check
    let left = bytesSlice(b, 0, 7);
    let right = bytesSlice(b, 7, 14);
    let eqSame = if (left == right) 1 else 0;
    let z = bytesZeroed(4);
    bytesCopy(z, 1, left, 0, 2);
    bytesSet(z, 3, 99);
    let eqDiff = if (left == z) 1 else 0;
    let scVal = bytesWithPtr(z, (p, n) -> byteAt(p, 1) + byteAt(p, 3) + n);
    // Round-trip NUL-containing Bytes <-> String & bytesPushLine / bytesClear
    let s = bytesToString(left);
    let rt = bytesFromString(s);
    let rtEq = if (rt == left && bytesSliceToString(rt, 3, 4) == "d-42") 1 else 0;
    let c = bytesWithCap(8);
    bytesPushLine(c, "ok");
    let lineLen = bytesLen(c);
    bytesClear(c);
    let afterClear = if (isEmpty(c) && bytesLen(c) == 0) 1 else 0;
    // Grow beyond initial capacity
    let big = bytesWithCap(32);
    let k = cell 0;
    while (@k < 100) {
        bytesPushByte(big, @k & 255);
        k <- @k + 1
    };
    printLn(
        intToStr(e0) + "|" + intToStr(doubledLen) + "|" + intToStr(midNul) + "|" + intToStr(midNul2)
        + "|" + intToStr(eqSame) + "|" + intToStr(eqDiff) + "|" + intToStr(scVal)
        + "|" + intToStr(rtEq) + "|" + intToStr(lineLen) + "|" + intToStr(afterClear)
        + "|" + intToStr(bytesLen(big)) + "|" + intToStr(bytesGet(big, 99))
    )
}
EOF
T72_CHK="$("$SIDRA_BIN" check "$TMP_DIR/t72_stage6_bytes_pos.sdr" 2>&1)"
if printf '%s' "$T72_CHK" | grep -q "error\|warning"; then
    echo "FAIL [stage6_bytes_check]: unexpected diagnostic: $T72_CHK" >&2
    exit 1
fi
T72_EXP="1|14|0|0|1|0|186|1|3|1|100|99"
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t72_stage6_bytes_pos$EXE_EXT" "$TMP_DIR/t72_stage6_bytes_pos.sdr"
assert_eq "stage6_bytes_native" "$T72_EXP" "$("$TMP_DIR/t72_stage6_bytes_pos$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t72_stage6_bytes_pos.mjs" "$TMP_DIR/t72_stage6_bytes_pos.sdr"
    assert_eq "stage6_bytes_js" "$T72_EXP" "$(node "$TMP_DIR/t72_stage6_bytes_pos.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t72_stage6_bytes_pos_wgc.wasm" "$TMP_DIR/t72_stage6_bytes_pos.sdr"
    assert_eq "stage6_bytes_wasmgc" "$T72_EXP" "$(node "$TMP_DIR/t72_stage6_bytes_pos_wgc.mjs")"
fi

# Compatibility: `std.buf.StringBuf` is a type alias for `std.bytes.Bytes`, preserves live `bufWithPtr` in-place mutation,
# and `bufPushPtr` / `bytesPushPtr` copy directly without intermediate allocations.
cat > "$TMP_DIR/t72_buf_compat.sdr" << 'EOF'
use std.bytes.{Bytes, bytesPushStr, bytesToString}
use std.buf.{StringBuf, bufNew, bufWithCap, bufPushByte, bufWithPtr, bufPushPtr, bufClear, bufByteAt}
use sys.ffi.{allocBytes, setByte}
use std.str.intToStr

def main(): Void = {
    let b: StringBuf = bufNew();
    let asBytes: Bytes = b;
    bytesPushStr(asBytes, "Ai");
    bufPushByte(b, 33);
    bufWithPtr(b, (p, _) -> setByte(p, 0, 66));
    let p = allocBytes(16);
    setByte(p, 0, 79);
    setByte(p, 1, 75);
    let r = bufWithCap(16);
    bufPushPtr(r, p, 2);
    let first = bufByteAt(r, 0);
    bufClear(r);
    bufPushPtr(r, p, 2);
    printLn(bytesToString(asBytes) + "|" + bytesToString(r) + "|" + intToStr(first))
}
EOF
T72_DEP="$("$SIDRA_BIN" check "$TMP_DIR/t72_buf_compat.sdr" 2>&1)"
if ! printf '%s' "$T72_DEP" | grep -q "warning\[deprecated\]: 'std.buf.StringBuf'" || ! printf '%s' "$T72_DEP" | grep -q "std.bytes.bytesNew"; then
    echo "FAIL [stage6_buf_dep_warn]: expected std.buf deprecation warnings pointing to std.bytes:\n$T72_DEP" >&2
    exit 1
fi
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t72_buf_compat$EXE_EXT" "$TMP_DIR/t72_buf_compat.sdr"
assert_eq "stage6_buf_compat_native" "Bi!|OK|79" "$("$TMP_DIR/t72_buf_compat$EXE_EXT")"
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t72_buf_compat.mjs" "$TMP_DIR/t72_buf_compat.sdr"
    assert_eq "stage6_buf_compat_js" "Bi!|OK|79" "$(node "$TMP_DIR/t72_buf_compat.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t72_buf_compat_wgc.wasm" "$TMP_DIR/t72_buf_compat.sdr"
    assert_eq "stage6_buf_compat_wasmgc" "Bi!|OK|79" "$(node "$TMP_DIR/t72_buf_compat_wgc.mjs")"
fi

# Native GC regression: reusing a pre-allocated Bytes/StringBuf with bytesPushPtr/bufPushPtr must incur 0 extra GC collections
cat > "$TMP_DIR/t72_push_ptr_nogc.sdr" << 'EOF'
use std.bytes.{bytesWithCap, bytesPushPtr, bytesClear, bytesGet}
use std.buf.{bufWithCap, bufPushPtr, bufClear, bufByteAt}
use sys.ffi.{allocBytes, setByte}
use std.str.intToStr
extern "gc_collection_count" def collections(): Int

def main(): Void = {
    let b1 = bytesWithCap(16384);
    let b2 = bufWithCap(16384);
    let p = allocBytes(16384);
    let before = collections();
    let total = cell 0;
    let i = cell 0;
    while (@i < 4096) {
        bytesClear(b1);
        bufClear(b2);
        setByte(p, 0, @i);
        bytesPushPtr(b1, p, 16384);
        bufPushPtr(b2, p, 16384);
        total <- @total + bytesGet(b1, 0) + bufByteAt(b2, 0);
        i <- @i + 1
    };
    let after = collections();
    printLn(intToStr(@total) + " " + intToStr(after - before))
}
EOF
"$SIDRA_BIN" --release --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t72_push_ptr_nogc$EXE_EXT" "$TMP_DIR/t72_push_ptr_nogc.sdr"
assert_eq "stage6_push_ptr_nogc" "1044480 0" "$("$TMP_DIR/t72_push_ptr_nogc$EXE_EXT")"

# Negative: removed `strFromBytes` rejected with migration hint pointing to `std.bytes`
cat > "$TMP_DIR/t72_neg_strFromBytes.sdr" << 'EOF'
def main(): Void = { let a = arrayNew(1, 65); let _ = strFromBytes(a, 1); () }
EOF
set +e
T72_SFB="$("$SIDRA_BIN" check "$TMP_DIR/t72_neg_strFromBytes.sdr" 2>&1)"
T72_SFB_RC=$?
set -e
if [ "$T72_SFB_RC" -eq 0 ] || ! printf '%s' "$T72_SFB" | grep -q "std.bytes"; then
    echo "FAIL [stage6_neg_strFromBytes]: expected compile error with std.bytes hint, got rc=$T72_SFB_RC:\n$T72_SFB" >&2
    exit 1
fi
echo "PASS [stage6_bytes_compat_and_neg]: unified std.bytes.Bytes, std.buf alias warnings, and retired strFromBytes verified"
PASS=$((PASS + 1))

# 73. Pointer-Broken Recursive Small Struct & Null-Niche Unboxing (<= 16B cap, inline-cycle safety)
cat > "$TMP_DIR/t71_ptr_broken_rec_unbox.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.result.{Result, Ok, Err}
use std.vec.{Vec, vecNew, vecPush, vecLen, vecGetOr}
use std.str.intToStr

// Positive: pointer-broken recursive ADTs <= 16B (unbox transparently)
data Rose a { Rose(a, List (Rose a)) }
data Link { Link(Int, Cell (Option Link)) }
data Tree { TLeaf(Int), TBranch(Wrap, Wrap) }
data Wrap { Wrap(Tree) }
data Lazy { Lazy(() -> Lazy) }
data MaybeNode { MNNone, MNSome(Cell MaybeNode) }
data NonReg a { NR(a, List (NonReg (a, a))) }
data Ribbon a { Ribbon(a, Cell (Ribbon (List a))) }
data RibA a { RibA(a, Cell (RibB (List a))) }
data RibB a { RibB(a, Cell (RibA a)) }
data NonRegNiche a { NRNone, NRSome(Cell (NonRegNiche (List a))) }

// Negative: inline value cycles MUST stay boxed (while generic wrappers Box/Option stay unboxed!)
data Direct { Direct(Direct) }
data MutA { MutA(MutB) }
data MutB { MutB(MutA) }
data Box a { Box(a) }
data Bad { Bad(Box Bad) }
data WrapOpt { WrapOpt(Option WrapOpt) }
data Apply f a { Apply(f a) }
data Fix f { In(f (Fix f)) }
data Mu { Mu(Apply Box Mu) }

// Cap boundary: pointer-broken recursive ADTs > 16B stay boxed so Result/Option/Vec stay compact
data BigRec { BigRec(Int, Int, List BigRec) }
data BigRecSum { BRSLeaf(Int), BRSNode(Vec BigRecSum) }

def makeRose(x: Int, cs: List (Rose Int)): Rose Int = Rose(x, cs)
def roseOptId(o: Option (Rose Int)): Option (Rose Int) = o
def roseResId(r: Result (Rose Int) String): Result (Rose Int) String = r
def makeLink(id: Int, c: Cell (Option Link)): Link = Link(id, c)
def makeWrap(t: Tree): Wrap = Wrap(t)
def treeId(t: Tree): Tree = t
def makeLazy(f: () -> Lazy): Lazy = Lazy(f)
def maybeNodeId(m: MaybeNode): MaybeNode = m
def makeMaybeNone(): MaybeNode = MNNone
def makeMaybeSome(c: Cell MaybeNode): MaybeNode = MNSome(c)
def nonRegId(n: NonReg Int): NonReg Int = n
def ribbonId(r: Ribbon Int): Ribbon Int = r
def ribAId(r: RibA Int): RibA Int = r
def nonRegNicheId(n: NonRegNiche Int): NonRegNiche Int = n
def boxIntId(b: Box Int): Box Int = b
def directId(d: Direct): Direct = d
def mutAId(a: MutA): MutA = a
def badId(b: Bad): Bad = b
def wrapOptId(w: WrapOpt): WrapOpt = w
def optWrapOptId(o: Option WrapOpt): Option WrapOpt = o
def fixId(f: Fix Box): Fix Box = f
def muId(m: Mu): Mu = m
def bigRecId(b: BigRec): BigRec = b
def bigRecSumId(b: BigRecSum): BigRecSum = b

def sumRose(r: Rose Int): Int = match r {
    Rose(v, cs) -> v + sumRoseList(cs),
}
def sumRoseList(xs: List (Rose Int)): Int = match xs {
    Nil -> 0,
    Cons(h, t) -> sumRose(h) + sumRoseList(t),
}
def sumTree(t: Tree): Int = match t {
    TLeaf(n) -> n,
    TBranch(Wrap(l), Wrap(r)) -> sumTree(l) + sumTree(r),
}
def buildRose(d: Int, v: Int): Rose Int =
    if (d <= 0) makeRose(v, Nil)
    else makeRose(v, Cons(buildRose(d - 1, v + 1), Cons(buildRose(d - 1, v + 2), Nil)))

def stepLazy(n: Int): Lazy = makeLazy(() -> stepLazy(n + 1))

def main(): Void = {
    let r = buildRose(4, 1);
    let rSum = sumRose(r);
    let rOpt = match roseOptId(Some(r)) { Some(Rose(v, _)) -> v, None -> -1 };
    let rRes = match roseResId(Ok(r)) { Ok(Rose(v, _)) -> v, Err(_) -> -1 };

    let c1: Cell (Option Link) = cell None;
    let c2: Cell (Option Link) = cell None;
    let l1 = makeLink(10, c1);
    let l2 = makeLink(20, c2);
    c1 <- Some(l2);
    c2 <- Some(l1);
    let linkSum = match l1 {
        Link(a, nxt) -> match @nxt {
            Some(Link(b, nxt2)) -> match @nxt2 {
                Some(Link(c, _)) -> a + b + c,
                None -> -1,
            },
            None -> -2,
        },
    };

    let t = treeId(TBranch(makeWrap(TLeaf(7)), makeWrap(TBranch(makeWrap(TLeaf(8)), makeWrap(TLeaf(9))))));
    let tSum = sumTree(t);

    let lz = stepLazy(0);
    let lzOk = match lz { Lazy(f) -> match f() { Lazy(_) -> 1 } };

    let mnCell: Cell MaybeNode = cell makeMaybeNone();
    let mn = maybeNodeId(makeMaybeSome(mnCell));
    mnCell <- mn;
    let mnOk = match mn {
        MNNone -> 0,
        MNSome(c) -> match @c { MNSome(_) -> 1, MNNone -> 0 },
    };

    let nr = nonRegId(NR(42, Cons(NR((1, 2), Nil), Nil)));
    let nrVal = match nr { NR(v, Cons(NR((a, b), _), _)) -> v + a + b, NR(v, _) -> v };
    let _fRib = ribbonId;
    let _fRibA = ribAId;
    let _fNrn = nonRegNicheId;

    let bx = match boxIntId(Box(5)) { Box(v) -> v };
    let wo = match optWrapOptId(Some(wrapOptId(WrapOpt(None)))) {
        Some(WrapOpt(None)) -> 1,
        _ -> 0,
    };
    let br = match bigRecId(BigRec(3, 4, Cons(BigRec(5, 6, Nil), Nil))) {
        BigRec(a, b, Cons(BigRec(c, d, _), _)) -> a + b + c + d,
        _ -> 0,
    };
    let vs: Vec BigRecSum = vecNew();
    vecPush(vs, BRSLeaf(11));
    let brs = match bigRecSumId(BRSNode(vs)) {
        BRSNode(v) -> match vecGetOr(v, 0, BRSLeaf(0)) { BRSLeaf(x) -> x, _ -> 0 },
        _ -> 0,
    };
    // Keep unused cycle helper functions referenced so LLVM IR retains their signatures
    let _f1 = directId;
    let _f2 = mutAId;
    let _f3 = badId;
    let _f4 = fixId;
    let _f5 = muId;
    printLn(
        intToStr(rSum) + "|" + intToStr(rOpt) + "|" + intToStr(rRes) + "|"
        + intToStr(linkSum) + "|" + intToStr(tSum) + "|" + intToStr(lzOk) + "|"
        + intToStr(mnOk) + "|" + intToStr(nrVal) + "|" + intToStr(bx) + "|"
        + intToStr(wo) + "|" + intToStr(br) + "|" + intToStr(brs)
    )
}
EOF
EXPECTED_T71="178|1|1|40|24|1|1|45|5|1|18|11"
"$SIDRA_BIN" -e -o "$TMP_DIR/t71_ptr_broken_rec_unbox.ll" "$TMP_DIR/t71_ptr_broken_rec_unbox.sdr"
# Positive IR layout checks: unboxed 16B / 8B structs and 8B null-niche
if ! grep -qE '^define .*\{ i64, ptr \} @makeRose\(i64 %arg0, ptr %arg1, ptr %fvs\)' "$TMP_DIR/t71_ptr_broken_rec_unbox.ll"; then
    echo "FAIL [t71_ir_rose]: expected Rose Int to unbox to { i64, ptr }" >&2
    grep -E '^define .*@makeRose\(' "$TMP_DIR/t71_ptr_broken_rec_unbox.ll" >&2 || true
    exit 1
fi
if ! grep -qE '^define .*\{ i32, \{ i64, ptr \} \} @roseOptId\(' "$TMP_DIR/t71_ptr_broken_rec_unbox.ll"; then
    echo "FAIL [t71_ir_rose_opt]: expected Option (Rose Int) to stay unboxed { i32, { i64, ptr } }" >&2
    grep -E '^define .*@roseOptId\(' "$TMP_DIR/t71_ptr_broken_rec_unbox.ll" >&2 || true
    exit 1
fi
if ! grep -qE '^define .*\{ i32, \{ i64, ptr \}, ptr \} @roseResId\(' "$TMP_DIR/t71_ptr_broken_rec_unbox.ll"; then
    echo "FAIL [t71_ir_rose_res]: expected Result (Rose Int) String to stay unboxed { i32, { i64, ptr }, ptr }" >&2
    grep -E '^define .*@roseResId\(' "$TMP_DIR/t71_ptr_broken_rec_unbox.ll" >&2 || true
    exit 1
fi
if ! grep -qE '^define .*\{ i64, ptr \} @makeLink\(i64 %arg0, ptr %arg1, ptr %fvs\)' "$TMP_DIR/t71_ptr_broken_rec_unbox.ll"; then
    echo "FAIL [t71_ir_link]: expected Link to unbox to { i64, ptr }" >&2
    grep -E '^define .*@makeLink\(' "$TMP_DIR/t71_ptr_broken_rec_unbox.ll" >&2 || true
    exit 1
fi
if ! grep -qE '^define .*\{ ptr \} @makeWrap\(ptr %arg0, ptr %fvs\)' "$TMP_DIR/t71_ptr_broken_rec_unbox.ll"; then
    echo "FAIL [t71_ir_wrap]: expected Wrap to unbox to { ptr } while Tree stays boxed ptr" >&2
    grep -E '^define .*@makeWrap\(' "$TMP_DIR/t71_ptr_broken_rec_unbox.ll" >&2 || true
    exit 1
fi
if ! grep -qE '^define .*\{ ptr \} @makeLazy\(ptr %arg0, ptr %fvs\)' "$TMP_DIR/t71_ptr_broken_rec_unbox.ll"; then
    echo "FAIL [t71_ir_lazy]: expected Lazy to unbox to { ptr }" >&2
    grep -E '^define .*@makeLazy\(' "$TMP_DIR/t71_ptr_broken_rec_unbox.ll" >&2 || true
    exit 1
fi
if ! grep -qE '^define .*ptr @maybeNodeId\(ptr %arg0, ptr %fvs\)' "$TMP_DIR/t71_ptr_broken_rec_unbox.ll"; then
    echo "FAIL [t71_ir_maybe_node]: expected MaybeNode to unbox via null-niche to ptr" >&2
    grep -E '^define .*@maybeNodeId\(' "$TMP_DIR/t71_ptr_broken_rec_unbox.ll" >&2 || true
    exit 1
fi
if ! awk '/^define .*@makeMaybeNone\(/,/^}/' "$TMP_DIR/t71_ptr_broken_rec_unbox.ll" | grep -q 'inttoptr (i64 1 to ptr)'; then
    echo "FAIL [t71_ir_maybe_none]: expected makeMaybeNone to return sentinel inttoptr (i64 1 to ptr), not @.adt.tag.0" >&2
    awk '/^define .*@makeMaybeNone\(/,/^}/' "$TMP_DIR/t71_ptr_broken_rec_unbox.ll" >&2 || true
    exit 1
fi
if awk '/^define .*@makeMaybeSome\(/,/^}/' "$TMP_DIR/t71_ptr_broken_rec_unbox.ll" | grep -qE 'tlab_alloc|gc_alloc|getelementptr'; then
    echo "FAIL [t71_ir_maybe_some]: expected makeMaybeSome to pass through Cell ptr directly without boxing" >&2
    awk '/^define .*@makeMaybeSome\(/,/^}/' "$TMP_DIR/t71_ptr_broken_rec_unbox.ll" >&2 || true
    exit 1
fi
if ! grep -qE '^define .*\{ i64, ptr \} @ribbonId\(\{ i64, ptr \} %arg0, ptr %fvs\)' "$TMP_DIR/t71_ptr_broken_rec_unbox.ll"; then
    echo "FAIL [t71_ir_ribbon]: expected non-regular Ribbon Int to unbox to { i64, ptr }" >&2
    grep -E '^define .*@ribbonId\(' "$TMP_DIR/t71_ptr_broken_rec_unbox.ll" >&2 || true
    exit 1
fi
if ! grep -qE '^define .*\{ i64, ptr \} @nonRegId\(\{ i64, ptr \} %arg0, ptr %fvs\)' "$TMP_DIR/t71_ptr_broken_rec_unbox.ll"; then
    echo "FAIL [t71_ir_nonreg]: expected pointer-broken NonReg Int to unbox to { i64, ptr }" >&2
    grep -E '^define .*@nonRegId\(' "$TMP_DIR/t71_ptr_broken_rec_unbox.ll" >&2 || true
    exit 1
fi
if ! grep -qE '^define .*\{ i64 \} @boxIntId\(\{ i64 \} %arg0, ptr %fvs\)' "$TMP_DIR/t71_ptr_broken_rec_unbox.ll"; then
    echo "FAIL [t71_ir_box]: expected generic Box Int to stay unboxed { i64 } even though Bad uses Box Bad" >&2
    grep -E '^define .*@boxIntId\(' "$TMP_DIR/t71_ptr_broken_rec_unbox.ll" >&2 || true
    exit 1
fi
# Zero heap allocation inside unboxed constructors
for fn in makeRose makeLink makeWrap makeLazy makeMaybeNone makeMaybeSome; do
    if awk "/^define .*@${fn}\\(/,/^}/" "$TMP_DIR/t71_ptr_broken_rec_unbox.ll" | grep -qE 'tlab_alloc|gc_alloc'; then
        echo "FAIL [t71_no_alloc_${fn}]: expected ${fn} to avoid heap allocation" >&2
        awk "/^define .*@${fn}\\(/,/^}/" "$TMP_DIR/t71_ptr_broken_rec_unbox.ll" >&2 || true
        exit 1
    fi
done
# Negative / over-cap IR checks: inline cycles and >16B recursive structs must remain boxed ptr
for fn in treeId directId mutAId badId wrapOptId optWrapOptId fixId muId bigRecId bigRecSumId; do
    if ! grep -qE "^define .*ptr @${fn}\\(ptr %arg0, ptr %fvs\\)" "$TMP_DIR/t71_ptr_broken_rec_unbox.ll"; then
        echo "FAIL [t71_ir_boxed_${fn}]: expected ${fn} to lower to boxed ptr" >&2
        grep -E "^define .*@${fn}\\(" "$TMP_DIR/t71_ptr_broken_rec_unbox.ll" >&2 || true
        exit 1
    fi
done
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t71_ptr_broken_rec_unbox$EXE_EXT" "$TMP_DIR/t71_ptr_broken_rec_unbox.sdr"
assert_eq "t71_ptr_broken_rec_native" "$EXPECTED_T71" "$("$TMP_DIR/t71_ptr_broken_rec_unbox$EXE_EXT")"
assert_eq "t71_ptr_broken_rec_gc_stress" "$EXPECTED_T71" "$(SIDRA_GC_STRESS=1 SIDRA_GC_POISON=1 SIDRA_GC_VERIFY_WB=1 "$TMP_DIR/t71_ptr_broken_rec_unbox$EXE_EXT")"
"$SIDRA_BIN" -g --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t71_ptr_broken_rec_dbg$EXE_EXT" "$TMP_DIR/t71_ptr_broken_rec_unbox.sdr"
assert_eq "t71_ptr_broken_rec_debug" "$EXPECTED_T71" "$("$TMP_DIR/t71_ptr_broken_rec_dbg$EXE_EXT")"
# Verify alternating polymorphic recursive DWARF emits one complete definition per concrete
# instantiation (with `value` member, no empty duplicate) regardless of local declaration order.
for order in ab ba; do
    if [ "$order" = "ab" ]; then
        DECLS='let a: R Int Bool = Stop; let b: R Bool Int = Stop;'
    else
        DECLS='let b: R Bool Int = Stop; let a: R Int Bool = Stop;'
    fi
    cat > "$TMP_DIR/t72_dbg_order_${order}.sdr" << EOF
data R a b { Stop, Next(Cell (R b a)) }
def inspect(inside: R Bool Int, slot: Cell (R Bool Int)): Int =
    match inside { Stop -> match @slot { Stop -> 1, Next(_) -> 2 }, Next(_) -> 3 }
def main(): Void = {
    ${DECLS}
    let slot: Cell (R Bool Int) = cell b;
    let _ = (a, inspect(b, slot));
    ()
}
EOF
    "$SIDRA_BIN" -g -e -o "$TMP_DIR/t72_dbg_order_${order}.ll" "$TMP_DIR/t72_dbg_order_${order}.sdr"
    python3 - "$TMP_DIR/t72_dbg_order_${order}.ll" "$order" <<'PY'
import re, sys
ir = open(sys.argv[1]).read()
order = sys.argv[2]
nodes = dict(re.findall(r'^!(\d+) = (.+)$', ir, re.M))
for ty in ["R (Int) (Bool)", "R (Bool) (Int)"]:
    matches = [(nid, body) for nid, body in nodes.items()
               if f'name: "sdr_niche_adt<{ty}|1|0|1>"' in body and 'DICompositeType' in body]
    assert len(matches) == 1, f"[{order}] expected exactly 1 DICompositeType for {ty}, got {matches}"
    nid, body = matches[0]
    m_el = re.search(r'elements: !(\d+)', body)
    assert m_el is not None, f"[{order}] missing elements for {ty}: {body}"
    el_body = nodes[m_el.group(1)]
    assert el_body != "!{}", f"[{order}] expected non-empty DWARF elements for {ty}, got empty"
    m_mem = re.search(r'!(\d+)', el_body)
    assert m_mem and 'name: "value"' in nodes[m_mem.group(1)], f"[{order}] expected value member for {ty}"
PY
    "$SIDRA_BIN" -g --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t72_dbg_order_${order}$EXE_EXT" "$TMP_DIR/t72_dbg_order_${order}.sdr"
    "$TMP_DIR/t72_dbg_order_${order}$EXE_EXT"
done
# Also verify record (`Box`) and tuple wrappers around alternating recursive types keep full DWARF
# fields in both declaration orders (no empty deferred struct left behind on cached aggregate hit).
for order in rb br; do
    if [ "$order" = "rb" ]; then
        DECLS='let r: R Int Bool = Stop; let b: Box (R Bool Int) = Box { item: Stop }; let t: (R Bool Int, Int) = (Stop, 7);'
    else
        DECLS='let b: Box (R Bool Int) = Box { item: Stop }; let t: (R Bool Int, Int) = (Stop, 7); let r: R Int Bool = Stop;'
    fi
    cat > "$TMP_DIR/t72_dbg_wrap_${order}.sdr" << EOF
data Box a { item: a }
data R a b { Stop, Next(Cell (Box (R b a))) }
def probe(boxed: Box (R Bool Int), tup: (R Bool Int, Int)): Int = {
    let (_, n) = tup;
    match boxed.item { Stop -> n, Next(_) -> 0 }
}
def main(): Void = {
    ${DECLS}
    let _ = (r, probe(b, t));
    ()
}
EOF
    "$SIDRA_BIN" -g -e -o "$TMP_DIR/t72_dbg_wrap_${order}.ll" "$TMP_DIR/t72_dbg_wrap_${order}.sdr"
    python3 - "$TMP_DIR/t72_dbg_wrap_${order}.ll" "$order" <<'PY'
import re, sys
ir = open(sys.argv[1]).read()
order = sys.argv[2]
nodes = dict(re.findall(r'^!(\d+) = (.+)$', ir, re.M))
for ty in ["R (Int) (Bool)", "R (Bool) (Int)"]:
    matches = [(nid, body) for nid, body in nodes.items()
               if f'name: "sdr_niche_adt<{ty}|1|0|1>"' in body and 'DICompositeType' in body]
    assert len(matches) == 1, f"[{order}] expected 1 DICompositeType for {ty}, got {matches}"
    nid, body = matches[0]
    m_el = re.search(r'elements: !(\d+)', body)
    assert m_el is not None and nodes[m_el.group(1)] != "!{}", f"[{order}] empty elements for {ty}: {body}"
    m_mem = re.search(r'!(\d+)', nodes[m_el.group(1)])
    assert m_mem and 'name: "value"' in nodes[m_mem.group(1)], f"[{order}] missing value member for {ty}"
PY
    "$SIDRA_BIN" -g --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t72_dbg_wrap_${order}$EXE_EXT" "$TMP_DIR/t72_dbg_wrap_${order}.sdr"
    "$TMP_DIR/t72_dbg_wrap_${order}$EXE_EXT"
done
# Verify two-field aggregate (`Pair (R Int Bool) (R Bool Int)`) where left field visits R Bool Int
# under active `R` before right field visits it outside `R` resolves full DWARF in both orders.
for order in rp pr; do
    if [ "$order" = "rp" ]; then
        DECLS='let r: R Int Bool = Stop; let p: Pair (R Int Bool) (R Bool Int) = Pair { left: Stop, right: Stop };'
    else
        DECLS='let p: Pair (R Int Bool) (R Bool Int) = Pair { left: Stop, right: Stop }; let r: R Int Bool = Stop;'
    fi
    cat > "$TMP_DIR/t72_dbg_pair_${order}.sdr" << EOF
data Pair a b { left: a, right: b }
data R a b { Stop, Next(Cell (R b a, Pair (R a b) (R b a))) }
def probe(pair: Pair (R Int Bool) (R Bool Int)): Int =
    match pair.right { Stop -> 10, Next(_) -> 0 }
def main(): Void = {
    ${DECLS}
    let _r = r;
    if (probe(p) != 10) panic("unexpected")
}
EOF
    "$SIDRA_BIN" -g -e -o "$TMP_DIR/t72_dbg_pair_${order}.ll" "$TMP_DIR/t72_dbg_pair_${order}.sdr"
    python3 - "$TMP_DIR/t72_dbg_pair_${order}.ll" "$order" <<'PY'
import re, sys
ir = open(sys.argv[1]).read()
order = sys.argv[2]
nodes = dict(re.findall(r'^!(\d+) = (.+)$', ir, re.M))
for ty in ["R (Int) (Bool)", "R (Bool) (Int)"]:
    matches = [(nid, body) for nid, body in nodes.items()
               if f'name: "sdr_niche_adt<{ty}|1|0|1>"' in body and 'DICompositeType' in body]
    assert len(matches) == 1, f"[{order}] expected 1 DICompositeType for {ty}, got {matches}"
    nid, body = matches[0]
    m_el = re.search(r'elements: !(\d+)', body)
    assert m_el is not None and nodes[m_el.group(1)] != "!{}", f"[{order}] empty elements for {ty}: {body}"
    m_mem = re.search(r'!(\d+)', nodes[m_el.group(1)])
    assert m_mem and 'name: "value"' in nodes[m_mem.group(1)], f"[{order}] missing value member for {ty}"
PY
    "$SIDRA_BIN" -g --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t72_dbg_pair_${order}$EXE_EXT" "$TMP_DIR/t72_dbg_pair_${order}.sdr"
    "$TMP_DIR/t72_dbg_pair_${order}$EXE_EXT"
done
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t71_ptr_broken_rec.mjs" "$TMP_DIR/t71_ptr_broken_rec_unbox.sdr"
    assert_eq "t71_ptr_broken_rec_js" "$EXPECTED_T71" "$(node "$TMP_DIR/t71_ptr_broken_rec.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t71_ptr_broken_rec_wgc.wasm" "$TMP_DIR/t71_ptr_broken_rec_unbox.sdr"
    assert_eq "t71_ptr_broken_rec_wasmgc" "$EXPECTED_T71" "$(node "$TMP_DIR/t71_ptr_broken_rec_wgc.mjs")"
fi
PASS=$((PASS + 1))

# 74. Stage 7: Stdlib consolidation (`std.conc`, `std.str` char predicates, `std.control` `Len`, opaque `Decoder`, `sys.fs` `Result`) & zero `extern` in `std.*`
cat > "$TMP_DIR/t74_stage7_portable.sdr" << 'EOF'
use std.str.{intToStr, floatToStr, parseFloat, isDigitByte, isAlpha, isSpace, isIdentStartByte}
use std.control.{len, isEmpty}
use std.bytes.{bytesFromString}
use std.rand.{fromEntropy, nextInt}
use std.path.{pathJoin, pathDirname, isWinHost}
use std.codec.{Value, VObj, VStr, VInt, (:=), run, succeed, (|>), req, str, int}
use sys.env.hostOs

def main(): Void = {
    let charOk = if (isDigitByte(53) && isAlpha('Z') && isSpace('\n') && isIdentStartByte(95)) 1 else 0;
    let fParsed = match parseFloat("3.25") { Ok(v) -> floatToStr(v + 0.5), Err(e) -> e };
    let r = fromEntropy();
    let (rv, _) = nextInt(r, 100);
    let randOk = if (rv >= 0 && rv < 100) 1 else 0;
    let pJoined = pathJoin("a/b", "c.sdr");
    let pDir = pathDirname(pJoined);
    let host = hostOs();
    let winMatch = if (isWinHost() == (host == "windows")) 1 else 0;
    let b = bytesFromString("hello");
    let lenOk = if (len(b) == 5 && !isEmpty(b) && len("abc") == 3 && isEmpty("")) 1 else 0;
    let obj = VObj(["name" := "sidra", "ver" := 7]);
    let dec = succeed(n -> v -> n + ":" + intToStr(v)) |> req("name", str) |> req("ver", int);
    let decStr = match run(dec, obj) { Ok(s) -> s, Err(_) -> "err" };
    printLn(intToStr(charOk) + "|" + fParsed + "|" + intToStr(randOk) + "|" + pDir + "|" + intToStr(winMatch) + "|" + host + "|" + intToStr(lenOk) + "|" + decStr)
}
EOF
T74_CHK="$("$SIDRA_BIN" check "$TMP_DIR/t74_stage7_portable.sdr" 2>&1)"
if printf '%s' "$T74_CHK" | grep -q "error\|warning"; then
    echo "FAIL [stage7_portable_check]: unexpected diagnostic: $T74_CHK" >&2
    exit 1
fi
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t74_stage7_portable$EXE_EXT" "$TMP_DIR/t74_stage7_portable.sdr"
T74_NAT_OUT="$("$TMP_DIR/t74_stage7_portable$EXE_EXT")"
case "$T74_NAT_OUT" in
    "1|3.75|1|a/b|1|"*"|1|sidra:7") ;;
    *) echo "FAIL [stage7_portable_native]: unexpected output: $T74_NAT_OUT" >&2; exit 1 ;;
esac
if command -v node >/dev/null 2>&1; then
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t74_stage7_portable.mjs" "$TMP_DIR/t74_stage7_portable.sdr"
    assert_eq "stage7_portable_js" "$T74_NAT_OUT" "$(node "$TMP_DIR/t74_stage7_portable.mjs")"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t74_stage7_portable_wgc.wasm" "$TMP_DIR/t74_stage7_portable.sdr"
    assert_eq "stage7_portable_wasmgc" "$T74_NAT_OUT" "$(node "$TMP_DIR/t74_stage7_portable_wgc.mjs")"
    # Verify JS and WasmGC both honor simulated win32 platform in std.path.pathDirname("a\\b")
    cat > "$TMP_DIR/t74_win_path_sim.sdr" << 'EOF'
use std.path.pathDirname
use sys.env.hostOs
def main(): Void = printLn(hostOs() + "|" + pathDirname("a\\b"))
EOF
    "$SIDRA_BIN" --target js -o "$TMP_DIR/t74_win_path_sim.mjs" "$TMP_DIR/t74_win_path_sim.sdr"
    "$SIDRA_BIN" --target wasm-gc -o "$TMP_DIR/t74_win_path_sim_wgc.wasm" "$TMP_DIR/t74_win_path_sim.sdr"
    assert_eq "stage7_win32_sim_js" "windows|a" "$(node -e 'import("node:url").then(u => { Object.defineProperty(process,"platform",{value:"win32"}); return import(u.pathToFileURL(process.argv[1]).href); });' "$TMP_DIR/t74_win_path_sim.mjs")"
    assert_eq "stage7_win32_sim_wasmgc" "windows|a" "$(node -e 'import("node:url").then(u => { Object.defineProperty(process,"platform",{value:"win32"}); return import(u.pathToFileURL(process.argv[1]).href); });' "$TMP_DIR/t74_win_path_sim_wgc.mjs")"
fi
# Core IR interpreter (`sidra eval`) must natively execute zero-extern std.str / std.rand / std.path / sys.env.hostOs without native fallback
assert_eq "stage7_zero_extern_interp" "$T74_NAT_OUT" \
    "$("$SIDRA_BIN" eval 'use std.str.{intToStr, floatToStr, parseFloat, isDigitByte, isAlpha, isSpace, isIdentStartByte}; use std.control.{len, isEmpty}; use std.bytes.{bytesFromString}; use std.rand.{fromEntropy, nextInt}; use std.path.{pathJoin, pathDirname, isWinHost}; use std.codec.{Value, VObj, (:=), run, succeed, (|>), req, str, int}; use sys.env.hostOs; let charOk = if (isDigitByte(53) && isAlpha('\''Z'\'') && isSpace('\''\n'\'') && isIdentStartByte(95)) 1 else 0; let fParsed = match parseFloat("3.25") { Ok(v) -> floatToStr(v + 0.5), Err(e) -> e }; let (rv, _) = nextInt(fromEntropy(), 100); let randOk = if (rv >= 0 && rv < 100) 1 else 0; let pDir = pathDirname(pathJoin("a/b", "c.sdr")); let host = hostOs(); let winMatch = if (isWinHost() == (host == "windows")) 1 else 0; let b = bytesFromString("hello"); let lenOk = if (len(b) == 5 && !isEmpty(b) && len("abc") == 3 && isEmpty("")) 1 else 0; let dec = succeed(n -> v -> n + ":" + intToStr(v)) |> req("name", str) |> req("ver", int); let decStr = match run(dec, VObj(["name" := "sidra", "ver" := 7])) { Ok(s) -> s, Err(_) -> "err" }; printLn(intToStr(charOk) + "|" + fParsed + "|" + intToStr(randOk) + "|" + pDir + "|" + intToStr(winMatch) + "|" + host + "|" + intToStr(lenOk) + "|" + decStr)')"

# Unified `std.conc` positive test including all 5 built-in concurrency types (zero warnings)
cat > "$TMP_DIR/t74_std_conc.sdr" << 'EOF'
use std.conc.{
    Task, AtomicInt, MVar, Chan, Actor,
    spawn, await, par,
    atomicNew, atomicAdd, atomicLoad,
    mvarNew, mvarTake,
    chanNew, chanSend, chanRecv,
    actorSpawn, actorAsk, actorStop
}
use std.str.intToStr

def main(): Void = {
    let t: Task Int = spawn(() -> 20);
    let (a, b) = par(() -> 2, () -> 3);
    let atom: AtomicInt = atomicNew(10);
    let _ = atomicAdd(atom, 5);
    let mv: MVar Int = mvarNew(7);
    let ch: Chan Int = chanNew(2);
    let _ = chanSend(ch, 9);
    let cv = match chanRecv(ch) { Some(x) -> x, None -> 0 };
    let act: Actor (Cell Int) = actorSpawn(() -> cell 4);
    let av = actorAsk(act, s -> { s <- @s + 6; @s });
    actorStop(act);
    printLn(intToStr(await(t) + a + b + atomicLoad(atom) + mvarTake(mv) + cv + av))
}
EOF
T74_CONC_CHK="$("$SIDRA_BIN" check "$TMP_DIR/t74_std_conc.sdr" 2>&1)"
if printf '%s' "$T74_CONC_CHK" | grep -q "error\|warning"; then
    echo "FAIL [stage7_conc_check]: unexpected diagnostic: $T74_CONC_CHK" >&2
    exit 1
fi
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t74_std_conc$EXE_EXT" "$TMP_DIR/t74_std_conc.sdr"
assert_eq "stage7_conc_native" "66" "$("$TMP_DIR/t74_std_conc$EXE_EXT")"

# Deprecated shim module & std.codec wrapper warnings
cat > "$TMP_DIR/t74_dep_shims.sdr" << 'EOF'
use std.task.{spawn, await}
use std.sync.{atomicNew, atomicLoad}
use std.actor.{actorSpawn, actorStop}
use std.char.isDigitByte
use std.len.len
use std.codec.{object, strVal}
def main(): Void = {
    let t = spawn(() -> if (isDigitByte(48)) len("x") else 0);
    let a = atomicNew(await(t));
    let act = actorSpawn(() -> 1);
    actorStop(act);
    let _ = object([("k", strVal("v"))]);
    let _ = atomicLoad(a);
    ()
}
EOF
T74_DEP="$("$SIDRA_BIN" check "$TMP_DIR/t74_dep_shims.sdr" 2>&1)"
for pat in "module 'std.task' is deprecated" "module 'std.sync' is deprecated" "module 'std.actor' is deprecated" "module 'std.char' is deprecated" "module 'std.len' is deprecated" "'std.codec.object' is deprecated" "'std.codec.strVal' is deprecated"; do
    if ! printf '%s' "$T74_DEP" | grep -q "$pat"; then
        echo "FAIL [stage7_dep_warn]: missing expected warning '$pat' in:\n$T74_DEP" >&2
        exit 1
    fi
done

# Regression: local `myapp.std.task` must NOT trigger stdlib deprecation warning, while local `src/std/helper.sdr`
# importing genuine `std.task` MUST warn, and `use std.task.*` MUST include file:line:col span.
T74_SIDRA_ABS="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
mkdir -p "$TMP_DIR/t74_myapp1/src/std" "$TMP_DIR/t74_myapp2/src/std"
cat > "$TMP_DIR/t74_myapp1/sidra.toml" << 'EOF'
[package]
name = "myapp"
version = "0.1.0"
EOF
cat > "$TMP_DIR/t74_myapp1/src/std/task.sdr" << 'EOF'
pub def localTaskName(): Int = 17
EOF
cat > "$TMP_DIR/t74_myapp1/src/main.sdr" << 'EOF'
use myapp.std.task.localTaskName
def main(): Void = { let _ = localTaskName(); () }
EOF
T74_MYAPP1_CHK="$(cd "$TMP_DIR/t74_myapp1" && "$T74_SIDRA_ABS" check 2>&1)"
if printf '%s' "$T74_MYAPP1_CHK" | grep -q "warning\|error"; then
    echo "FAIL [stage7_local_std_task_fp]: false positive diagnostic on myapp.std.task:\n$T74_MYAPP1_CHK" >&2
    exit 1
fi
cat > "$TMP_DIR/t74_myapp2/sidra.toml" << 'EOF'
[package]
name = "myapp2"
version = "0.1.0"
EOF
cat > "$TMP_DIR/t74_myapp2/src/std/helper.sdr" << 'EOF'
use std.task.numCpu
pub def helperCpu(): Int = numCpu()
EOF
cat > "$TMP_DIR/t74_myapp2/src/main.sdr" << 'EOF'
use myapp2.std.helper.helperCpu
def main(): Void = { let _ = helperCpu(); () }
EOF
T74_MYAPP2_CHK="$(cd "$TMP_DIR/t74_myapp2" && "$T74_SIDRA_ABS" check 2>&1)"
if ! printf '%s' "$T74_MYAPP2_CHK" | grep -q "helper\.sdr:1:.*warning\[deprecated\]: module 'std.task' is deprecated"; then
    echo "FAIL [stage7_local_std_helper_fn]: expected deprecation warning in src/std/helper.sdr:\n$T74_MYAPP2_CHK" >&2
    exit 1
fi
cat > "$TMP_DIR/t74_glob_warn.sdr" << 'EOF'
use std.task.*
def main(): Void = { let _ = numCpu(); () }
EOF
T74_GLOB_CHK="$("$SIDRA_BIN" check "$TMP_DIR/t74_glob_warn.sdr" 2>&1)"
if ! printf '%s' "$T74_GLOB_CHK" | grep -q "t74_glob_warn\.sdr:1:.*warning\[deprecated\]: module 'std.task' is deprecated"; then
    echo "FAIL [stage7_glob_warn_span]: expected file:line:col span on use std.task.* warning:\n$T74_GLOB_CHK" >&2
    exit 1
fi

# Regression: local `myapp/src/std/conc.sdr` defining `pub data Task { MyTask(Int) }` must NOT be overwritten
# by built-in concurrency type registration.
mkdir -p "$TMP_DIR/t74_myapp3/src/std"
cat > "$TMP_DIR/t74_myapp3/sidra.toml" << 'EOF'
[package]
name = "myapp3"
version = "0.1.0"
EOF
cat > "$TMP_DIR/t74_myapp3/src/std/conc.sdr" << 'EOF'
pub data Task { MyTask(Int) }
pub def make(): Task = MyTask(17)
EOF
cat > "$TMP_DIR/t74_myapp3/src/main.sdr" << 'EOF'
use myapp3.std.conc.{Task, MyTask, make}
def unwrap(t: Task): Int = match t { MyTask(n) -> n }
def main(): Void = { let _ = unwrap(make()); () }
EOF
T74_MYAPP3_CHK="$(cd "$TMP_DIR/t74_myapp3" && "$T74_SIDRA_ABS" check 2>&1)"
if printf '%s' "$T74_MYAPP3_CHK" | grep -q "warning\|error"; then
    echo "FAIL [stage7_local_std_conc_task]: local myapp3.std.conc.Task collided with builtin:\n$T74_MYAPP3_CHK" >&2
    exit 1
fi

# Regression: check_no_extern_in_std lexical scanner must catch block-commented & same-line externs while ignoring comments/strings
python3 - <<'PY'
import sys, tempfile
from pathlib import Path
sys.path.insert(0, "scripts")
import check_agent_docs, gen_stdlib
orig = gen_stdlib.STDLIB_DIR
with tempfile.TemporaryDirectory() as td:
    sdir = Path(td) / "std"
    sdir.mkdir()
    (sdir / "cases.sdr").write_text(
        '/* doc example:\nextern "ignored" def nope(): Void\n*/\n'
        'pub def s(): String = "extern inside string"\n'
        "pub def q(): Char = '''\n"
        "pub def esc(): Char = '\\''\n"
        'pub /* public binding */ extern "abs" def magnitude(x: Int32): Int32\n'
        'pub def ok(): Int = 1; extern "labs" def labs64(x: Int): Int\n',
        encoding="utf-8",
    )
    gen_stdlib.STDLIB_DIR = Path(td)
    errs = []
    try:
        check_agent_docs.check_no_extern_in_std(errs)
    finally:
        gen_stdlib.STDLIB_DIR = orig
    assert len(errs) == 2 and ":7:" in errs[0] and ":8:" in errs[1], f"unexpected errors: {errs}"
PY

# Regression: removeFile must reject empty directories on all platforms (returning Err and preserving directory)
mkdir -p "$TMP_DIR/t74_empty_dir_keep"
cat > "$TMP_DIR/t74_rmfile_dir.sdr" << 'EOF'
use sys.fs.{removeFile, isDir}
use sys.env.argAt
def main(): Void = {
    let d = argAt(1);
    let r = match removeFile(d) { Ok(()) -> "ok", Err(_) -> "err" };
    let still = if (isDir(d)) "1" else "0";
    printLn(r + "|" + still)
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t74_rmfile_dir$EXE_EXT" "$TMP_DIR/t74_rmfile_dir.sdr"
assert_eq "stage7_removeFile_rejects_dir" "err|1" "$("$TMP_DIR/t74_rmfile_dir$EXE_EXT" "$TMP_DIR/t74_empty_dir_keep")"

# Negative checks: opaque `std.codec.Decoder`, removed `std.map` `Hash` re-export, removed `*Win` helpers, & user call to `__floatToStr`
cat > "$TMP_DIR/t74_neg_opaque_dec.sdr" << 'EOF'
use std.codec.{Decoder, int}
def main(): Void = match int { Decoder(_) -> () }
EOF
cat > "$TMP_DIR/t74_neg_map_hash.sdr" << 'EOF'
use std.map.hash
def main(): Void = { let _ = hash("a"); () }
EOF
cat > "$TMP_DIR/t74_neg_path_win.sdr" << 'EOF'
use std.path.pathJoinWin
def main(): Void = { let _ = pathJoinWin("C:\\", "a"); () }
EOF
cat > "$TMP_DIR/t74_neg_intrinsic.sdr" << 'EOF'
def main(): Void = { let _ = __floatToStr(1.0); () }
EOF
for neg in t74_neg_opaque_dec t74_neg_map_hash t74_neg_path_win t74_neg_intrinsic; do
    set +e
    NEG_OUT="$("$SIDRA_BIN" check "$TMP_DIR/$neg.sdr" 2>&1)"
    NEG_RC=$?
    set -e
    if [ "$NEG_RC" -eq 0 ]; then
        echo "FAIL [stage7_$neg]: expected compile error, got success" >&2
        exit 1
    fi
done
echo "PASS [stage7_stdlib_consolidation_and_zero_extern]: std.conc, std.str char predicates, std.control Len, zero-extern std.*, opaque Decoder, sys.fs Result, & deprecation warnings verified"
PASS=$((PASS + 1))

# 75. Nullable Boxed 2-Variant ADTs (`List a` 32B->24B tagless payload, `null` nullary, Option/gcPin/Region/DWARF)
cat > "$TMP_DIR/t72_nullable_boxed.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.str.intToStr
use sys.gc.{pin, deref, unpin, isValid}
extern "gc_collect_major" def collectMajor(): Void

data Tree { Leaf, Node(Int, Tree, Tree) }
data RevList a { RCons(a, RevList a), RNil }
data TinyFlag { TFEmpty, TFFlag(Bool) }

def makeNil(): List Int = Nil
def makeConsInt(h: Int, t: List Int): List Int = Cons(h, t)
def makeConsStr(h: String, t: List String): List String = Cons(h, t)
def isNilInt(xs: List Int): Bool = match xs { Nil -> true, Cons(_, _) -> false }
def optListId(o: Option (List Int)): Option (List Int) = o
def makeTree(d: Int, v: Int): Tree =
    if (d <= 0) Leaf else Node(v, makeTree(d - 1, v + 1), makeTree(d - 1, v + 2))
def sumTree(t: Tree): Int = match t {
    Leaf -> 0,
    Node(v, l, r) -> v + sumTree(l) + sumTree(r),
}
def sumRev(xs: RevList Int, acc: Int): Int = match xs {
    RNil -> acc,
    RCons(h, t) -> sumRev(t, acc + h),
}
def buildStrList(k: Int, acc: List String): List String =
    if (k <= 0) acc else buildStrList(k - 1, Cons("s" + intToStr(k), acc))
def countStrList(xs: List String, acc: Int): Int = match xs {
    Nil -> acc,
    Cons(s, t) -> countStrList(t, acc + strLen(s)),
}
def buildRegionStrList(n: Int): Int = {
    let xs = buildStrList(n, Nil);
    collectMajor();
    countStrList(xs, 0)
}

def main(): Void = {
    let xs = makeConsInt(10, makeConsInt(20, makeNil()));
    let ss = makeConsStr("hi", makeConsStr("sidra", Nil));
    let sLen = match ss { Cons(a, Cons(b, Nil)) -> strLen(a) + strLen(b), _ -> -1 };

    // Option (List Int): None = 0x1, Some(Nil) = 0x0, Some(Cons) = heap ptr (all distinct!)
    let o0 = match optListId(None) { None -> 1, Some(Nil) -> 2, Some(Cons(_, _)) -> 3 };
    let o1 = match optListId(Some(Nil)) { None -> 1, Some(Nil) -> 2, Some(Cons(_, _)) -> 3 };
    let o2 = match optListId(Some(xs)) { None -> 1, Some(Nil) -> 2, Some(Cons(h, _)) -> h };

    // gcPin(Nil) and gcPin(Cons) must both produce valid handles and round-trip cleanly
    let hNil = pin(makeNil());
    let hCons = pin(xs);
    let rn: RevList Int = RNil;
    let hRevNil = pin(rn);
    collectMajor();
    let pinOk =
        (if (isValid(hNil) && isNilInt(deref(hNil))) 1 else 0)
        + (if (isValid(hCons)) match deref(hCons) { Cons(h, _) -> h, Nil -> -1 } else -10)
        + (if (isValid(hRevNil)) match deref(hRevNil) { RNil -> 1, RCons(_, _) -> -1 } else -10);
    unpin(hNil);
    unpin(hCons);
    unpin(hRevNil);

    // arrayNewZeroed for MutArray (List Int) & MutArray (Option (List Int))
    let zList: MutArray (List Int) = arrayNewZeroed(2);
    let zOptList: MutArray (Option (List Int)) = arrayNewZeroed(2);
    let zOk = (if (isNilInt(arrayGet(zList, 0))) 1 else 0)
        + match arrayGet(zOptList, 0) { None -> 10, Some(_) -> 0 };

    let tSum = sumTree(makeTree(4, 1));
    let rSum = sumRev(RCons(3, RCons(4, RCons(5, RNil))), 0);
    let tfOk = match TFFlag(true) { TFEmpty -> 0, TFFlag(b) -> if (b) 1 else 0 };
    let regSum = buildRegionStrList(40);
    printLn(
        intToStr(sLen) + "|" + intToStr(o0) + intToStr(o1) + intToStr(o2) + "|"
        + intToStr(pinOk) + "|" + intToStr(zOk) + "|" + intToStr(tSum) + "|"
        + intToStr(rSum) + "|" + intToStr(tfOk) + "|" + intToStr(regSum)
    )
}
EOF
EXPECTED_T72="7|1210|12|11|66|12|1|111"
"$SIDRA_BIN" -e -o "$TMP_DIR/t72_nullable_boxed.ll" "$TMP_DIR/t72_nullable_boxed.sdr"
# Verify Nil lowers to `null`, Cons(Int, List Int) allocates 16B with mask 2 (word 1 = tail),
# Cons(String, List String) allocates 16B with mask 3 (word 0 = String, word 1 = tail),
# and isNilInt checks `icmp eq ptr ..., null` without any load.
if ! awk '/^define .*@makeNil\(/,/^}/' "$TMP_DIR/t72_nullable_boxed.ll" | grep -q 'ret ptr null'; then
    echo "FAIL [t72_ir_nil]: expected makeNil to return null" >&2
    awk '/^define .*@makeNil\(/,/^}/' "$TMP_DIR/t72_nullable_boxed.ll" >&2 || true
    exit 1
fi
if ! awk '/^define .*@makeConsInt\(/,/^}/' "$TMP_DIR/t72_nullable_boxed.ll" | grep -qE '@__sdr_tlab_alloc_masked\(i64 24, i64 [0-9]+, i64 16, i64 2\)'; then
    echo "FAIL [t72_ir_cons_int]: expected Cons(Int, List Int) to allocate 24B (16B payload) with mask 2" >&2
    awk '/^define .*@makeConsInt\(/,/^}/' "$TMP_DIR/t72_nullable_boxed.ll" >&2 || true
    exit 1
fi
if ! awk '/^define .*@makeConsStr\(/,/^}/' "$TMP_DIR/t72_nullable_boxed.ll" | grep -qE '@__sdr_tlab_alloc_masked\(i64 24, i64 [0-9]+, i64 16, i64 3\)'; then
    echo "FAIL [t72_ir_cons_str]: expected Cons(String, List String) to allocate 24B (16B payload) with mask 3 (word 0 + word 1)" >&2
    awk '/^define .*@makeConsStr\(/,/^}/' "$TMP_DIR/t72_nullable_boxed.ll" >&2 || true
    exit 1
fi
if ! awk '/^define .*@isNilInt\(/,/^}/' "$TMP_DIR/t72_nullable_boxed.ll" | grep -q 'icmp eq ptr .*, null'; then
    echo "FAIL [t72_ir_isnil]: expected isNilInt to check icmp eq ptr ..., null" >&2
    awk '/^define .*@isNilInt\(/,/^}/' "$TMP_DIR/t72_nullable_boxed.ll" >&2 || true
    exit 1
fi
if ! grep -qE '^define .*ptr @optListId\(ptr %arg0, ptr %fvs\)' "$TMP_DIR/t72_nullable_boxed.ll"; then
    echo "FAIL [t72_ir_opt_list]: expected Option (List Int) to stay 8B null-niched ptr" >&2
    grep -E '^define .*@optListId\(' "$TMP_DIR/t72_nullable_boxed.ll" >&2 || true
    exit 1
fi
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t72_nullable_boxed$EXE_EXT" "$TMP_DIR/t72_nullable_boxed.sdr"
assert_eq "t72_nullable_boxed_native" "$EXPECTED_T72" "$("$TMP_DIR/t72_nullable_boxed$EXE_EXT")"
assert_eq "t72_nullable_boxed_gc_stress" "$EXPECTED_T72" "$(SIDRA_GC_STRESS=1 SIDRA_GC_POISON=1 SIDRA_GC_VERIFY_WB=1 "$TMP_DIR/t72_nullable_boxed$EXE_EXT")"
"$SIDRA_BIN" -g -e -o "$TMP_DIR/t72_nullable_boxed_dbg.ll" "$TMP_DIR/t72_nullable_boxed.sdr"
if ! grep -q 'sdr_nullable_adt<List (Int)|0|1>' "$TMP_DIR/t72_nullable_boxed_dbg.ll"; then
    echo "FAIL [t72_dbg_nullable]: expected sdr_nullable_adt<List (Int)|0|1> in DWARF" >&2
    exit 1
fi
"$SIDRA_BIN" -g --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t72_nullable_boxed_dbg$EXE_EXT" "$TMP_DIR/t72_nullable_boxed.sdr"
assert_eq "t72_nullable_boxed_debug" "$EXPECTED_T72" "$("$TMP_DIR/t72_nullable_boxed_dbg$EXE_EXT")"
# Verify real DWARF payload fields for `List (Rose Int)` (16B unboxed head at offset 0, tail at offset 16B = 128 bits)
# and order-independent DWARF resolution for alternating polymorphic recursive nullable boxed ADTs.
for order in ab ba; do
    if [ "$order" = "ab" ]; then
        DECLS='let a: Alt Int Bool = AStop; let b: Alt Bool Int = AStop;'
    else
        DECLS='let b: Alt Bool Int = AStop; let a: Alt Int Bool = AStop;'
    fi
    cat > "$TMP_DIR/t73_dbg_rose_alt_${order}.sdr" << EOF
data Rose a { Rose(a, List (Rose a)) }
data Alt a b { AStop, ANext(a, Alt b a) }
def sumRoseList(xs: List (Rose Int)): Int = match xs {
    Nil -> 0,
    Cons(Rose(v, _), t) -> v + sumRoseList(t),
}
def inspect(rs: List (Rose Int), a: Alt Int Bool, b: Alt Bool Int): Int = {
    let _a = a;
    let _b = b;
    sumRoseList(rs)
}
def main(): Void = {
    ${DECLS}
    let rs = Cons(Rose(11, Nil), Cons(Rose(22, Nil), Nil));
    if (inspect(rs, a, b) != 33) panic("rose alt mismatch")
}
EOF
    "$SIDRA_BIN" -g -e -o "$TMP_DIR/t73_dbg_rose_alt_${order}.ll" "$TMP_DIR/t73_dbg_rose_alt_${order}.sdr"
    python3 - "$TMP_DIR/t73_dbg_rose_alt_${order}.ll" "$order" <<'PY'
import re, sys
ir = open(sys.argv[1]).read()
order = sys.argv[2]
nodes = dict(re.findall(r'^!(\d+) = (.+)$', ir, re.M))

# Check List (Rose Int) has head (128 bits @ offset 0) and tail (64 bits @ offset 128)
lmatches = [(nid, body) for nid, body in nodes.items()
            if 'name: "sdr_nullable_adt<List (Rose (Int))|0|1>"' in body and 'DICompositeType' in body]
assert len(lmatches) == 1, f"[{order}] expected 1 List (Rose Int) composite, got {lmatches}"
_, lbody = lmatches[0]
assert 'size: 192' in lbody, f"[{order}] expected 24B (192-bit) List (Rose Int) node: {lbody}"
el_id = re.search(r'elements: !(\d+)', lbody).group(1)
mem_ids = re.findall(r'!(\d+)', nodes[el_id])
assert len(mem_ids) == 2, f"[{order}] expected 2 members (head, tail), got {mem_ids}"
assert 'name: "head"' in nodes[mem_ids[0]] and 'size: 128' in nodes[mem_ids[0]], f"[{order}] bad head: {nodes[mem_ids[0]]}"
assert 'name: "tail"' in nodes[mem_ids[1]] and 'offset: 128' in nodes[mem_ids[1]], f"[{order}] bad tail: {nodes[mem_ids[1]]}"

# Check both alternating polymorphic nullable ADTs have complete 2-field definitions
for ty in ["Alt (Int) (Bool)", "Alt (Bool) (Int)"]:
    amatches = [(nid, body) for nid, body in nodes.items()
                if f'name: "sdr_nullable_adt<{ty}|0|1>"' in body and 'DICompositeType' in body]
    assert len(amatches) == 1, f"[{order}] expected 1 composite for {ty}, got {amatches}"
    _, abody = amatches[0]
    ael = re.search(r'elements: !(\d+)', abody).group(1)
    amems = re.findall(r'!(\d+)', nodes[ael])
    assert len(amems) == 2, f"[{order}] expected 2 members for {ty}, got {nodes[ael]}"
PY
    "$SIDRA_BIN" -g --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t73_dbg_rose_alt_${order}$EXE_EXT" "$TMP_DIR/t73_dbg_rose_alt_${order}.sdr"
    "$TMP_DIR/t73_dbg_rose_alt_${order}$EXE_EXT"
done
PASS=$((PASS + 1))

# 76. Nested polymorphic local `let` / `?` join-point free-variable forwarding & deep self-tail recursion under `--dev` (`--opt=0`)
cat > "$TMP_DIR/t76_dev_poly_fv_and_tco.sdr" << 'EOF'
use std.control.{forEach, tryMap}
use std.str.{intToStr}

data PairBox { PairBoxVal(Int, String) }

def checkPairWithNestedTry(items: List Int, tag: String): Result Int String = {
    let acc = cell 0;
    forEach(items, x -> {
        acc <- @acc + x
    });
    let total = @acc;
    let out =
        if (total > 0) {
            let box = PairBoxVal(total, tag);
            let res: Result (List String) String = tryMap(items, n -> {
                let itemLabel = match box {
                    PairBoxVal(t, s) -> s + ":" + intToStr(t + n),
                };
                if (n < 0) {
                    if (n == -99) {
                        Err("neg99")?
                    } else {
                        Err("neg")?
                    }
                } else {
                    ()
                };
                if (n == 0) {
                    let _ = if (false) Err("zero")? else ();
                    ()
                };
                Ok(itemLabel)
            });
            match res? {
                Cons(h, _) -> h,
                Nil -> tag,
            }
        } else {
            tag
        };
    Ok(strLen(out) + total)
}

def nestedPolyLocalCapture(xs: List Int, label: String): Result (List String) String = {
    let fmt = (n: Int) -> Ok(label + ":" + intToStr(n));
    let wrap = (n: Int) -> {
        let s = fmt(n)?;
        Ok(s + "!")
    };
    let useFirstClass = (n: Int) -> {
        let b = wrap(n + 1)?;
        Ok(b)
    };
    let _ignore = xs;
    let a = match tryMap([41], fmt)? {
        Cons(h, _) -> h,
        Nil -> "",
    };
    let b = useFirstClass(41)?;
    let xs2 = [a, b];
    // Also exercise non-recursive `let` RHS shadowing calling outer poly-lifted `fmt`
    let shadowFmt = {
        let fmt = fmt(9)?;
        fmt
    };
    Ok(Cons(shadowFmt, xs2))
}

def applyIntFn(g: Int -> Int, n: Int): Int = g(n)

def checkPolyShadowParam(x: Int): Int = {
    let f = unused -> x;
    let g = (x: Int, unused) -> f(true);
    g(23, false)
}

def checkPolyShadowLocal(x: Int): Int = {
    let f = unused -> x;
    let g = unused -> { let x = 23; f(false) };
    g(true)
}

def checkPolyShadowPass(x: Int): Int = {
    let f = unused -> x;
    let g = (x: Int, unused) -> applyIntFn(f, 0);
    g(23, true)
}

def checkPolyShadowReturn(x: Int): Int -> Int = {
    let f = unused -> x;
    let g = (x: Int, unused) -> f;
    g(23, false)
}

def checkPolyShadowGuard(x: Int): Int = {
    let f = unused -> x;
    let g = (n: Int, unused) -> match Some(n) {
        Some(x) if (f(false) == 11) -> x,
        _ -> 0,
    };
    g(23, true)
}

def checkPolyRhsSelfRef(x: Int): Int = {
    let f = unused -> { let x = x + 1; x };
    f(false)
}

def checkPolyNestedCompose(x: Int): Int = {
    let outer = unused -> {
        let inner = unused2 -> x;
        let x = 99;
        inner(false) + x
    };
    let x = 200;
    outer(false) + x
}

def deepTailSum(n: Int, acc: Int): Int =
    if (n <= 0) acc else deepTailSum(n - 1, acc + 1)

def main(): Void = {
    match checkPairWithNestedTry([1, 2, 3], "ok") {
        Ok(v) -> if (v != 10) panic("bad nested try sum: " + intToStr(v)),
        Err(e) -> panic("unexpected err: " + e),
    };
    match checkPairWithNestedTry([100, 0, -99], "ok") {
        Ok(_) -> panic("expected Err"),
        Err(e) -> if (e != "neg99") panic("wrong err: " + e),
    };
    match nestedPolyLocalCapture([1], "k") {
        Ok(Cons(a, Cons(b, Cons(c, Nil)))) ->
            if (a != "k:9" || b != "k:41" || c != "k:42!") panic("bad poly capture"),
        Ok(_) -> panic("unexpected list shape"),
        Err(e) -> panic("unexpected poly err: " + e),
    };
    let s1 = checkPolyShadowParam(11);
    let s2 = checkPolyShadowLocal(11);
    let s3 = checkPolyShadowPass(11);
    let retFn = checkPolyShadowReturn(11);
    let s4 = retFn(0);
    let s5 = checkPolyShadowGuard(11);
    let s6 = checkPolyRhsSelfRef(11);
    let s7 = checkPolyNestedCompose(11);
    if (s1 != 11 || s2 != 11 || s3 != 11 || s4 != 11 || s5 != 23 || s6 != 12 || s7 != 310) {
        panic("bad poly lexical shadow: " + intToStr(s1) + "," + intToStr(s2) + "," + intToStr(s3) + "," + intToStr(s4) + "," + intToStr(s5) + "," + intToStr(s6) + "," + intToStr(s7))
    };
    let s = deepTailSum(500000, 0);
    if (s != 500000) panic("bad deepTailSum: " + intToStr(s));
    printLn("dev_poly_fv_and_tco_ok")
}
EOF
if ! T76_CHECK="$("$SIDRA_BIN" check "$TMP_DIR/t76_dev_poly_fv_and_tco.sdr" 2>&1)"; then
    echo "FAIL [dev_poly_fv_and_tco_check]: sidra check failed: $T76_CHECK" >&2
    exit 1
fi
if echo "$T76_CHECK" | grep -q "warning\["; then
    echo "FAIL [dev_poly_fv_and_tco_check]: unexpected warning: $T76_CHECK" >&2
    exit 1
fi
T76_DEV_OUT="$("$SIDRA_BIN" run --dev --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t76_dev_poly_fv_and_tco.sdr")"
if [ "$T76_DEV_OUT" != "dev_poly_fv_and_tco_ok" ]; then
    echo "FAIL [dev_poly_fv_and_tco_dev]: expected dev_poly_fv_and_tco_ok, got: $T76_DEV_OUT" >&2
    exit 1
fi
T76_O2_OUT="$("$SIDRA_BIN" run -O2 --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t76_dev_poly_fv_and_tco.sdr")"
if [ "$T76_O2_OUT" != "dev_poly_fv_and_tco_ok" ]; then
    echo "FAIL [dev_poly_fv_and_tco_o2]: expected dev_poly_fv_and_tco_ok, got: $T76_O2_OUT" >&2
    exit 1
fi
T76_DBG_OUT="$("$SIDRA_BIN" run -g --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t76_dev_poly_fv_and_tco.sdr")"
if [ "$T76_DBG_OUT" != "dev_poly_fv_and_tco_ok" ]; then
    echo "FAIL [dev_poly_fv_and_tco_dbg]: expected dev_poly_fv_and_tco_ok, got: $T76_DBG_OUT" >&2
    exit 1
fi
echo "PASS [dev_poly_fv_and_tco]: nested polymorphic '?' join/local capture forwarding, lexical shadowing, and deep self-tail-recursion verified under --dev, -O2, and -g"
PASS=$((PASS + 1))

# 77. POSIX TCP sockets must set FD_CLOEXEC so spawned child processes cannot pin listening ports across restarts
if [ "$(uname -s)" = "Darwin" ] || [ "$(uname -s)" = "Linux" ]; then
cat > "$TMP_DIR/t77_tcp_cloexec.sdr" << 'EOF'
use sys.net.{tcpListen, tcpLocalPort, tcpCloseListener}
use sys.proc.{Null, SigKill, childSignal, childWait, cmdOwnGroup, cmdStdio, command, spawn as procSpawn}

def main(): Void = {
    let listener = match tcpListen("127.0.0.1", 0) {
        Ok(l) -> l,
        Err(e) -> panic("first tcpListen failed: " + e),
    };
    let port = tcpLocalPort(listener);
    let cmd = cmdStdio(cmdOwnGroup(command("/bin/sh", ["-c", "sleep 3"]), true), Null, Null, Null);
    let child = match procSpawn(cmd) {
        Ok(c) -> c,
        Err(e) -> {
            tcpCloseListener(listener);
            panic("spawn failed: " + e)
        },
    };
    tcpCloseListener(listener);
    let rebound = match tcpListen("127.0.0.1", port) {
        Ok(l2) -> {
            tcpCloseListener(l2);
            true
        },
        Err(_) -> false,
    };
    let _ = childSignal(child, SigKill);
    let _ = childWait(child);
    if (!rebound) {
        panic("re-bind failed: child inherited listening socket FD (missing FD_CLOEXEC)")
    };
    printLn("tcp_cloexec_ok")
}
EOF
T77_OUT="$("$SIDRA_BIN" run --dev --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t77_tcp_cloexec.sdr")"
assert_eq "tcp_socket_cloexec" "tcp_cloexec_ok" "$T77_OUT"
fi

# 78. Blocking-aware elastic pool, Policy I safe await/waitAny, fragmented short-wait rescue, and actor-only await
cat > "$TMP_DIR/t78_conc_elastic_and_safe_await.sdr" << 'EOF'
use std.conc.{
    Task, spawn, await, par, waitAny,
    atomicNew, atomicAdd, atomicLoad,
    mvarEmpty, mvarPut, mvarTake,
    actorSpawn, actorCall, actorAsk, actorStop
}
use std.list.listLen
use std.str.intToStr
use sys.time.sleepMs

extern "sdr_conc_pool_worker_count" def poolWorkerCount(): Int32
extern "sdr_conc_pool_retire_completed" def poolRetireCompleted(): Int
extern "gc_collect_major" def gcCollectMajor(): Void

def parFib(n: Int): Int =
    if (n <= 1) n
    else {
        let (a, b) = par(() -> parFib(n - 1), () -> parFib(n - 2));
        a + b
    }

def deepSpawnChain(depth: Int): Int =
    if (depth <= 0) 1
    else await(spawn(() -> deepSpawnChain(depth - 1) + 1))

def main(): Void = {
    // 1. Starvation recovery: block 4 workers (> P=2) on MVar gate, then spawn unblocker
    let gate = mvarEmpty();
    let entered = atomicNew(0);
    let b1 = spawn(() -> { let _ = atomicAdd(entered, 1); mvarTake(gate) });
    let b2 = spawn(() -> { let _ = atomicAdd(entered, 1); mvarTake(gate) });
    let b3 = spawn(() -> { let _ = atomicAdd(entered, 1); mvarTake(gate) });
    let b4 = spawn(() -> { let _ = atomicAdd(entered, 1); mvarTake(gate) });
    while (atomicLoad(entered) < 2) {
        sleepMs(1)
    };
    let unblocker = spawn(() -> {
        mvarPut(gate, 10);
        mvarPut(gate, 20);
        mvarPut(gate, 30);
        mvarPut(gate, 40);
        100
    });
    let sum1 = await(unblocker) + await(b1) + await(b2) + await(b3) + await(b4);
    if (sum1 != 200) panic("bad starvation sum: " + intToStr(sum1));

    // 2. Nested par & deep spawn chain (> soft self-help depth cap 32, handing off to elastic pool)
    let fibRes = parFib(10);
    if (fibRes != 55) panic("bad parFib: " + intToStr(fibRes));
    let deepRes = deepSpawnChain(40);
    if (deepRes != 41) panic("bad deepSpawnChain: " + intToStr(deepRes));

    // 3. Last-reference await + concurrent Major GC & sleepMs single-publisher test
    let gcRunner = spawn(() -> {
        let i = cell 0;
        while (@i < 8) {
            gcCollectMajor();
            sleepMs(2);
            i <- @i + 1
        };
        1
    });
    let acc = cell 0;
    let j = cell 0;
    while (@j < 20) {
        let k = @j;
        // Intentionally drop Task handle immediately inside await(...)
        let s = await(spawn(() -> {
            sleepMs(1);
            "ok-" + intToStr(k)
        }));
        acc <- @acc + strLen(s);
        j <- k + 1
    };
    let _ = await(gcRunner);
    if (@acc <= 0) panic("bad last-ref acc");

    // 4. Idle worker retirement (SIDRA_POOL_IDLE_MS=60 -> shrinks back to core P=2 and completes detach)
    let waited = cell 0;
    while (@waited < 60 && (i32ToInt(poolWorkerCount()) > 2 || poolRetireCompleted() < 1)) {
        sleepMs(25);
        waited <- @waited + 1
    };
    if (i32ToInt(poolWorkerCount()) != 2 || poolRetireCompleted() < 1) {
        panic("excess workers did not retire/detach: count=" + intToStr(i32ToInt(poolWorkerCount())) + " retired=" + intToStr(poolRetireCompleted()))
    };

    printLn("conc_elastic_safe_await_ok")
}
EOF
T78_OUT="$(SIDRA_THREADS=2 SIDRA_MAX_THREADS=16 SIDRA_POOL_IDLE_MS=60 "$SIDRA_BIN" run --dev --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t78_conc_elastic_and_safe_await.sdr")"
assert_eq "conc_elastic_and_safe_await" "conc_elastic_safe_await_ok" "$T78_OUT"

# 78f. Strict P=W_max=2 Router Actor non-hijack proof (poisonTask guaranteed queued; deterministic waiter handshake)
cat > "$TMP_DIR/t78f_router_no_hijack.sdr" << 'EOF'
use std.conc.{
    spawn, await, waitAny,
    atomicNew, atomicAdd, atomicLoad,
    mvarEmpty, mvarPut, mvarTake,
    actorSpawn, actorCall, actorStop
}
use std.list.listLen
use std.str.intToStr
use sys.time.sleepMs

extern "sdr_conc_pool_active_waiters" def poolActiveWaiters(): Int32

def main(): Void = {
    // Strictly P=W_max=2 (zero elastic workers possible). Saturate BOTH workers first!
    let satGate = mvarEmpty();
    let satEntered = atomicNew(0);
    let s1 = spawn(() -> { let _ = atomicAdd(satEntered, 1); mvarTake(satGate) });
    let s2 = spawn(() -> { let _ = atomicAdd(satEntered, 1); mvarTake(satGate) });
    while (atomicLoad(satEntered) < 2) {
        sleepMs(1)
    };

    // Enqueue poisonTask while BOTH workers are occupied: poisonTask is GUARANTEED in _pool_q!
    let poisonGate = mvarEmpty();
    let poisonTask = spawn(() -> {
        let v = mvarTake(poisonGate);
        v + 1
    });

    let helper = actorSpawn(() -> 0);
    let router = actorSpawn(() -> 0);
    let fastGate1 = mvarEmpty();
    let fastGate2 = mvarEmpty();
    let fastReply1 = actorCall(helper, (_) -> mvarTake(fastGate1));
    let fastReply2 = actorCall(helper, (_) -> mvarTake(fastGate2));

    let routerStage = atomicNew(0);
    let routerDone = actorCall(router, (_) -> {
        let r1 = await(fastReply1);
        let _ = atomicAdd(routerStage, 1);
        let (ready, _) = waitAny([fastReply2], 1, -1);
        r1 + listLen(ready) + await(fastReply2)
    });

    // Wait until router is ACTUALLY registered inside await(fastReply1) slow path!
    while (i32ToInt(poolActiveWaiters()) < 1) {
        sleepMs(1)
    };
    mvarPut(fastGate1, 44);

    // Wait until router passed await(fastReply1) AND registered inside untimed waitAny([fastReply2], 1, -1)!
    while (atomicLoad(routerStage) < 1 || i32ToInt(poolActiveWaiters()) < 1) {
        sleepMs(1)
    };
    mvarPut(fastGate2, 55);

    // main ONLY releases poisonGate/satGate AFTER router finishes!
    let routerRes = await(routerDone);
    if (routerRes != 100) panic("bad router non-hijack res: " + intToStr(routerRes));
    mvarPut(poisonGate, 9);
    mvarPut(satGate, 1);
    mvarPut(satGate, 2);
    if (await(poisonTask) != 10) panic("bad poisonTask res");
    let _ = await(s1) + await(s2);
    actorStop(router);
    actorStop(helper);
    printLn("router_no_hijack_ok")
}
EOF
T78F_OUT="$(SIDRA_THREADS=2 SIDRA_MAX_THREADS=2 "$SIDRA_BIN" run --dev --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t78f_router_no_hijack.sdr")"
assert_eq "conc_router_no_hijack_strict_wmax2" "router_no_hijack_ok" "$T78F_OUT"

# 78b. Fragmented 1ms waitAny rescue in a fresh cold process (P=1, W_max=4)
# Note: real-clock 1ms waitAny may expand via either the 2ms grace path (e.g. OS timer slack on Windows)
# or the 25ms stall-rescue path; the 25ms stall-rescue branch & counter are deterministically unit-tested
# in tests/conc_monitor_eval.c under controlled timestamps.
cat > "$TMP_DIR/t78b_conc_fragmented_and_p1.sdr" << 'EOF'
use std.conc.{spawn, await, waitAny}
use std.list.listLen
use std.str.intToStr

extern "sdr_conc_pool_worker_count" def poolWorkerCount(): Int32

def main(): Void = {
    let outer = spawn(() -> {
        let inner = spawn(() -> 777);
        let done = cell false;
        while (!@done) {
            let (ready, _) = waitAny([inner], 1, 1);
            if (listLen(ready) >= 1) done <- true else ()
        };
        await(inner)
    });
    if (await(outer) != 777) panic("bad fragmented waitAny rescue");
    if (i32ToInt(poolWorkerCount()) < 2) {
        panic("expected compensation worker, count=" + intToStr(i32ToInt(poolWorkerCount())))
    };
    printLn("conc_p1_fragmented_ok")
}
EOF
T78B_OUT="$(SIDRA_THREADS=1 SIDRA_MAX_THREADS=4 "$SIDRA_BIN" run --dev --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t78b_conc_fragmented_and_p1.sdr")"
assert_eq "conc_fragmented_short_wait_rescue" "conc_p1_fragmented_ok" "$T78B_OUT"

cat > "$TMP_DIR/t78c_p1_wmax1_par.sdr" << 'EOF'
use std.conc.{spawn, await, par}
use std.str.intToStr

def parFib(n: Int): Int =
    if (n <= 1) n
    else {
        let (a, b) = par(() -> parFib(n - 1), () -> parFib(n - 2));
        a + b
    }

def deepSpawnChain(depth: Int): Int =
    if (depth <= 0) 1
    else await(spawn(() -> deepSpawnChain(depth - 1) + 1))

def main(): Void = {
    if (parFib(12) != 144) panic("bad wmax1 parFib");
    if (deepSpawnChain(40) != 41) panic("bad wmax1 deepSpawnChain");
    let (c1, c2) = par(() -> deepSpawnChain(40), () -> deepSpawnChain(40));
    if (c1 != 41 || c2 != 41) panic("bad dual deepSpawnChain");
    printLn("conc_p1_wmax1_par_ok")
}
EOF
T78C_OUT="$(SIDRA_THREADS=1 SIDRA_MAX_THREADS=1 "$SIDRA_BIN" run --dev --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t78c_p1_wmax1_par.sdr")"
assert_eq "conc_p1_wmax1_self_help" "conc_p1_wmax1_par_ok" "$T78C_OUT"
T78C2_OUT="$(SIDRA_THREADS=2 SIDRA_MAX_THREADS=2 "$SIDRA_BIN" run --dev --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t78c_p1_wmax1_par.sdr")"
assert_eq "conc_p2_wmax2_deep_self_help" "conc_p1_wmax1_par_ok" "$T78C2_OUT"

# 78g. Soft-depth cap transition (P=1 -> W_max=2) with mixed queue [B, T] where B waits on MVar filled by T
cat > "$TMP_DIR/t78g_soft_depth_cap_transition.sdr" << 'EOF'
use std.conc.{spawn, await, mvarEmpty, mvarPut, mvarTake}
use std.str.intToStr

def mixedCapAtDepth(depth: Int): Int =
    if (depth <= 0) {
        let mv = mvarEmpty();
        let b = spawn(() -> mvarTake(mv) + 1);
        let t = spawn(() -> {
            mvarPut(mv, 41);
            41
        });
        let rt = await(t);
        let rb = await(b);
        rt + rb
    } else {
        await(spawn(() -> mixedCapAtDepth(depth - 1)))
    }

def main(): Void = {
    let r = await(spawn(() -> mixedCapAtDepth(32)));
    if (r != 83) panic("bad soft-cap transition res: " + intToStr(r));
    printLn("soft_depth_cap_transition_ok")
}
EOF
T78G_OUT="$(SIDRA_THREADS=1 SIDRA_MAX_THREADS=2 "$SIDRA_BIN" run --dev --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t78g_soft_depth_cap_transition.sdr")"
assert_eq "conc_soft_depth_cap_transition" "soft_depth_cap_transition_ok" "$T78G_OUT"

# 78h. Hard-depth (256) handoff at P=W_max=2: worker A reaches depth 256 while worker B is busy,
# parks without aborting, and worker B takes over frame 257 on a fresh stack once released.
cat > "$TMP_DIR/t78h_hard_depth_handoff.sdr" << 'EOF'
use std.conc.{spawn, await, mvarEmpty, mvarPut, mvarTake, atomicNew, atomicAdd, atomicLoad, atomicStore}
use std.str.intToStr
use sys.time.sleepMs

extern "sdr_conc_pool_active_waiters" def poolActiveWaiters(): Int32

def deepChainNotify(rem: Int, reached256: AtomicInt): Int =
    if (rem <= 0) 1
    else {
        if (rem == 14) atomicStore(reached256, 1) else ();
        await(spawn(() -> deepChainNotify(rem - 1, reached256) + 1))
    }

def main(): Void = {
    let blockerEntered = atomicNew(0);
    let gate = mvarEmpty();
    let blocker = spawn(() -> {
        let _ = atomicAdd(blockerEntered, 1);
        mvarTake(gate)
    });
    while (atomicLoad(blockerEntered) < 1) {
        sleepMs(1)
    };

    let reached256 = atomicNew(0);
    let chain = spawn(() -> deepChainNotify(270, reached256));
    while (atomicLoad(reached256) < 1 || i32ToInt(poolActiveWaiters()) < 1) {
        sleepMs(1)
    };
    mvarPut(gate, 99);
    let r = await(chain);
    let b = await(blocker);
    if (r != 271 || b != 99) panic("bad hard-depth handoff: " + intToStr(r) + "/" + intToStr(b));
    printLn("hard_depth_handoff_ok")
}
EOF
T78H_OUT="$(SIDRA_THREADS=2 SIDRA_MAX_THREADS=2 "$SIDRA_BIN" run --dev --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t78h_hard_depth_handoff.sdr")"
assert_eq "conc_hard_depth_handoff_wmax2" "hard_depth_handoff_ok" "$T78H_OUT"

# 78i. True hard-depth exhaustion (single W_max=1, barrier-synchronized dual W_max=2, and mixed
# external+pool untimed waitAny on W_max=2) aborts cleanly within a single timed run per mode.
cat > "$TMP_DIR/t78i_hard_depth_exhausted.sdr" << 'EOF'
use std.conc.{spawn, await, waitAny, actorSpawn, actorCall, actorStop, atomicNew, atomicAdd, atomicLoad, mvarEmpty, mvarPut, mvarTake}
use sys.env.args
use sys.time.sleepMs

def deepSpawnChain(depth: Int): Int =
    if (depth <= 0) 1
    else await(spawn(() -> deepSpawnChain(depth - 1) + 1))

def main(): Void = {
    let argv = args();
    let mode = match argv {
        Cons(_, Cons(m, _)) -> m,
        _ -> "single",
    };
    if (mode == "dual") {
        let entered = atomicNew(0);
        let t1 = spawn(() -> {
            let _ = atomicAdd(entered, 1);
            while (atomicLoad(entered) < 2) { sleepMs(1) };
            deepSpawnChain(270)
        });
        let t2 = spawn(() -> {
            let _ = atomicAdd(entered, 1);
            while (atomicLoad(entered) < 2) { sleepMs(1) };
            deepSpawnChain(270)
        });
        let _ = await(t1) + await(t2);
        ()
    } else if (mode == "mixed") {
        let act = actorSpawn(() -> 0);
        let doneActorReply = actorCall(act, (_) -> 1);
        let _ = await(doneActorReply);
        let entered = atomicNew(0);
        let taskAMv = mvarEmpty();
        let tA = spawn(() -> {
            let _ = atomicAdd(entered, 1);
            while (atomicLoad(entered) < 2) { sleepMs(1) };
            deepSpawnChain(270)
        });
        mvarPut(taskAMv, tA);
        let tB = spawn(() -> {
            let _ = atomicAdd(entered, 1);
            while (atomicLoad(entered) < 2) { sleepMs(1) };
            let targetA = mvarTake(taskAMv);
            let _ = waitAny([doneActorReply, targetA], 2, -1);
            1
        });
        let _ = await(tA) + await(tB);
        actorStop(act)
    } else {
        let _ = await(spawn(() -> deepSpawnChain(270)));
        ()
    }
}
EOF
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t78i_hard_depth_exhausted$EXE_EXT" "$TMP_DIR/t78i_hard_depth_exhausted.sdr"
"$SIDRA_TEST_PYTHON" - "$TMP_DIR/t78i_hard_depth_exhausted$EXE_EXT" << 'PY'
import os, subprocess, sys

exe = sys.argv[1]
cases = [
    ("conc_hard_depth_exhausted_wmax1", "1", "1", "single"),
    ("conc_hard_depth_exhausted_wmax2_dual", "2", "2", "dual"),
    ("conc_hard_depth_exhausted_wmax2_mixed_waitany", "2", "2", "mixed"),
]
for label, threads, max_threads, mode in cases:
    env = os.environ.copy()
    env["SIDRA_THREADS"] = threads
    env["SIDRA_MAX_THREADS"] = max_threads
    try:
        proc = subprocess.run([exe, mode], env=env, capture_output=True, text=True, timeout=15)
    except subprocess.TimeoutExpired:
        sys.stderr.write(f"FAIL [{label}]: timed out after 15s (expected deterministic depth-limit abort)\n")
        sys.exit(1)
    combined = (proc.stderr or "") + (proc.stdout or "")
    if proc.returncode == 0 or "nested task self-help depth limit" not in combined:
        sys.stderr.write(
            f"FAIL [{label}]: expected non-zero exit with depth-limit diagnostic, rc={proc.returncode}, out={combined!r}\n"
        )
        sys.exit(1)
    print(f"PASS [{label}]: deterministic depth-limit abort verified (rc={proc.returncode})")
PY
PASS=$((PASS + 3))

# 78d. Pure Actor-only process (never calls spawn / pool_init_once)
cat > "$TMP_DIR/t78d_actor_only_await.sdr" << 'EOF'
use std.conc.{actorSpawn, actorCall, await, actorStop}
use std.str.intToStr

def main(): Void = {
    let a = actorSpawn(() -> cell 40);
    let t = actorCall(a, (st) -> {
        st <- @st + 2;
        @st
    });
    let v = await(t);
    actorStop(a);
    if (v != 42) panic("bad actor-only await: " + intToStr(v));
    printLn("actor_only_await_ok")
}
EOF
T78D_OUT="$("$SIDRA_BIN" run --dev --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t78d_actor_only_await.sdr")"
assert_eq "actor_only_await_no_pool_init" "actor_only_await_ok" "$T78D_OUT"

# 78e. POSIX real subprocess pipe starvation scenario (blocked pipeRead + stdin writer task under P=2)
if [ "$(uname -s)" = "Darwin" ] || [ "$(uname -s)" = "Linux" ]; then
cat > "$TMP_DIR/t78e_proc_pipe_starvation.sdr" << 'EOF'
use std.conc.{spawn, await, atomicNew, atomicAdd, atomicLoad}
use std.option.{Some, None}
use sys.proc.{Piped, Null, command, cmdStdio, spawn as procSpawn, childStdin, childStdout, childStderr, childWait, pipeWrite, pipeReadAll, pipeClose}
use sys.time.sleepMs

def main(): Void = {
    let cmd = cmdStdio(command("/bin/cat", []), Piped, Piped, Piped);
    let child = match procSpawn(cmd) {
        Ok(c) -> c,
        Err(e) -> panic("procSpawn cat failed: " + e),
    };
    let inPipe = match childStdin(child) { Some(p) -> p, None -> panic("missing stdin") };
    let outPipe = match childStdout(child) { Some(p) -> p, None -> panic("missing stdout") };
    let errPipe = match childStderr(child) { Some(p) -> p, None -> panic("missing stderr") };

    // Occupy BOTH P=2 core workers with blocking stdout/stderr pipeReadAll BEFORE spawning stdin writer!
    let readersStarted = atomicNew(0);
    let outTask = spawn(() -> {
        let _ = atomicAdd(readersStarted, 1);
        pipeReadAll(outPipe)
    });
    let errTask = spawn(() -> {
        let _ = atomicAdd(readersStarted, 1);
        pipeReadAll(errPipe)
    });
    while (atomicLoad(readersStarted) < 2) {
        sleepMs(1)
    };
    sleepMs(10);

    // With fixed P=2, this inTask would starve permanently and deadlock with cat!
    let inTask = spawn(() -> {
        let _ = pipeWrite(inPipe, "hello-from-inTask");
        pipeClose(inPipe);
        1
    });
    let _ = await(inTask);
    let outStr = match await(outTask) { Ok(s) -> s, Err(e) -> panic("out err: " + e) };
    let _ = await(errTask);
    let _ = childWait(child);
    if (outStr != "hello-from-inTask") panic("unexpected cat output: " + outStr);
    printLn("proc_pipe_starvation_ok")
}
EOF
T78E_OUT="$(SIDRA_THREADS=2 SIDRA_MAX_THREADS=16 "$SIDRA_BIN" run --dev --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t78e_proc_pipe_starvation.sdr")"
assert_eq "proc_pipe_starvation_p2" "proc_pipe_starvation_ok" "$T78E_OUT"
fi

# 79. P0/P1 compiler performance invariants: HOF DCE & alias-only non-clone, fast `sidra check` soundness, & parallel multi-target `sidra test`
cat > "$TMP_DIR/t79_hof_dce.sdr" << 'EOF'
use std.str.intToStr

data SmallBox {
    SmallBox(Int),
}

def aliasOnlyCapture(n: Int): Int = {
    let a = n + 1;
    let b = a;
    let f = (x: Int) -> b + x;
    f(10) + f(20)
}

def cpropPrunesOriginal(n: Int): Int = {
    let bx = SmallBox(n);
    let run = (k: Int) -> match bx {
        SmallBox(v) -> v * 3 + k,
    };
    run(4)
}

def main(): Void = {
    printLn(intToStr(aliasOnlyCapture(5)) + "|" + intToStr(cpropPrunesOriginal(7)))
}
EOF
"$SIDRA_BIN" -e -o "$TMP_DIR/t79_hof_dce.ll" "$TMP_DIR/t79_hof_dce.sdr"
"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$TMP_DIR/t79_hof_dce$EXE_EXT" "$TMP_DIR/t79_hof_dce.sdr"
assert_eq "p0_hof_dce_output" "42|25" "$("$TMP_DIR/t79_hof_dce$EXE_EXT")"
if grep -qE '^define .*@"?aliasOnlyCapture\.inner\.closure\..*\$cprop\$' "$TMP_DIR/t79_hof_dce.ll"; then
    echo "FAIL [p0_hof_alias_no_cprop]: plain alias capture should not synthesize \$cprop\$ clone" >&2
    exit 1
fi
if grep -qE '^define .*@"?cpropPrunesOriginal\.inner\.closure\..*\(' "$TMP_DIR/t79_hof_dce.ll"; then
    echo "FAIL [p0_hof_dead_closure_pruned]: dead pre-inlined closure should be pruned from IR" >&2
    exit 1
fi

# 79a2. User-defined module named `foo.inner.closure` must NEVER be misclassified as a lifted closure by DCE
ABS_SIDRA_79="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT_79="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
T79_EXP_PROJ="$TMP_DIR/t79_inner_closure_mod"
mkdir -p "$T79_EXP_PROJ/src/foo/inner"
cat > "$T79_EXP_PROJ/sidra.toml" << 'EOF'
name = "t79_inner_closure_mod"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$T79_EXP_PROJ/src/foo/inner/closure.sdr" << 'EOF'
pub def add(x: Int): Int = x + 1
pub def f1(x: Int): Int = x + 99
EOF
cat > "$T79_EXP_PROJ/src/main.sdr" << 'EOF'
use foo.inner.closure
def foo(n: Int): Int = {
    let f = (x: Int) -> n + x;
    n
}
def main(): Void = ()
EOF
(cd "$T79_EXP_PROJ" && "$ABS_SIDRA_79" build -O2 --export foo.inner.closure.add --export foo.inner.closure.f1 -e -o "$TMP_DIR/t79_inner_closure_mod.ll")
if ! grep -qE '^define .*@"?foo\.inner\.closure\.add"?' "$TMP_DIR/t79_inner_closure_mod.ll"; then
    echo "FAIL [p0_dce_user_inner_closure_export]: user function foo.inner.closure.add was pruned despite --export" >&2
    exit 1
fi
if ! grep -qE '^define .*@"?foo\.inner\.closure\.f1"?' "$TMP_DIR/t79_inner_closure_mod.ll"; then
    echo "FAIL [p0_dce_user_inner_closure_f1_collision]: user function foo.inner.closure.f1 was collided/pruned by lifted closure" >&2
    exit 1
fi
(cd "$T79_EXP_PROJ" && "$ABS_SIDRA_79" build -O2 --verified-opt --export foo.inner.closure.add --export foo.inner.closure.f1 -e -o "$TMP_DIR/t79_inner_closure_mod_vopt.ll")
if ! grep -qE '^define .*@"?foo\.inner\.closure\.add"?' "$TMP_DIR/t79_inner_closure_mod_vopt.ll"; then
    echo "FAIL [p0_dce_user_inner_closure_vopt_export]: user function foo.inner.closure.add was pruned under --verified-opt despite --export" >&2
    exit 1
fi
if ! grep -qE '^define .*@"?foo\.inner\.closure\.f1"?' "$TMP_DIR/t79_inner_closure_mod_vopt.ll"; then
    echo "FAIL [p0_dce_user_inner_closure_f1_vopt_collision]: user function foo.inner.closure.f1 was collided/pruned under --verified-opt" >&2
    exit 1
fi

# 79b. Fast `sidra check` must still reject local/extern-ptr/recursive-shadow fnPtrTyped, accept shadowed cFnPtrTyped, and reach Core concurrency check
cat > "$TMP_DIR/t79_bad_local_fp.sdr" << 'EOF'
use sys.ffi.fnPtrTyped
def main(): Void = {
    let f = (x: Int) -> x + 1;
    let _ = fnPtrTyped(f);
    ()
}
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t79_bad_local_fp.sdr" >/dev/null 2>&1; then
    echo "FAIL [p0_check_local_fnptr]: sidra check must reject fnPtrTyped on local closure" >&2
    exit 1
fi

cat > "$TMP_DIR/t79_bad_rec_shadow_fp.sdr" << 'EOF'
use sys.ffi.fnPtrTyped
def f(x: Int): Int = x
def main(): Void = {
    let f = (x: Int) -> {
        let r: Int = if (x > 0) f(x - 1) else 0;
        let _ = fnPtrTyped(f);
        r
    };
    let _ = f(0);
    ()
}
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t79_bad_rec_shadow_fp.sdr" >/dev/null 2>&1; then
    echo "FAIL [p0_check_rec_shadow_fnptr]: sidra check must reject fnPtrTyped on recursive local function shadowing top-level f" >&2
    exit 1
fi

cat > "$TMP_DIR/t79_ok_rec_local_cfnptr_name.sdr" << 'EOF'
def main(): Void = {
    let cFnPtrTyped = (v: Int) -> if (v <= 0) 0 else { let x = v - 1; cFnPtrTyped(x) };
    let _ = cFnPtrTyped(2);
    ()
}
EOF
if ! "$SIDRA_BIN" check "$TMP_DIR/t79_ok_rec_local_cfnptr_name.sdr" >/dev/null 2>&1; then
    echo "FAIL [p0_check_rec_local_cfnptr_name]: sidra check must accept recursive local function named cFnPtrTyped" >&2
    exit 1
fi

cat > "$TMP_DIR/t79_bad_ext_fp.sdr" << 'EOF'
use sys.ffi.fnPtrTyped
extern ptr def dynCb(fp: Ptr, x: Int): Int
def main(): Void = {
    let _ = fnPtrTyped(dynCb);
    ()
}
EOF
if "$SIDRA_BIN" check "$TMP_DIR/t79_bad_ext_fp.sdr" >/dev/null 2>&1; then
    echo "FAIL [p0_check_extern_ptr_fnptr]: sidra check must reject fnPtrTyped on extern ptr" >&2
    exit 1
fi

cat > "$TMP_DIR/t79_bad_partab_core.sdr" << 'EOF'
def state = cell 1
concept ReadG a {
    def readG(x: a): Int
}
instance ReadG Int {
    def readG(x: Int): Int = @state + x
}
def main(): Void = {
    let _ = parTabulate(2, (x: Int) -> readG(x));
    ()
}
EOF
T79_CORE_CONC_ERR="$("$SIDRA_BIN" check "$TMP_DIR/t79_bad_partab_core.sdr" 2>&1 || true)"
if "$SIDRA_BIN" check "$TMP_DIR/t79_bad_partab_core.sdr" >/dev/null 2>&1; then
    echo "FAIL [p0_check_partab_core_nonsend]: sidra check must reject parTabulate accessing non-Send global via concept method" >&2
    exit 1
fi
if ! printf '%s\n' "$T79_CORE_CONC_ERR" | grep -q "Concurrent closure accesses non-Send global"; then
    echo "FAIL [p0_check_partab_core_diag]: expected Core concurrency diagnostic, got: $T79_CORE_CONC_ERR" >&2
    exit 1
fi

# 79c. Loader wave dedup must NOT spuriously initialize a shadowed root module
T79_MOD_PROJ="$TMP_DIR/t79_shadow_mod"
mkdir -p "$T79_MOD_PROJ/src/mid"
cat > "$T79_MOD_PROJ/sidra.toml" << 'EOF'
name = "t79_shadow_mod"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$T79_MOD_PROJ/src/inner.sdr" << 'EOF'
def _rootInit = { printLn("ROOT_SHADOW_INIT"); 1 }
pub def pick(): String = "root"
EOF
cat > "$T79_MOD_PROJ/src/mid/inner.sdr" << 'EOF'
pub def pick(): String = "child"
EOF
cat > "$T79_MOD_PROJ/src/mid.sdr" << 'EOF'
use inner.pick
pub def runMid(): String = pick()
EOF
cat > "$T79_MOD_PROJ/src/main.sdr" << 'EOF'
use mid.runMid
def main(): Void = printLn(runMid())
EOF
T79_MOD_OUT="$(cd "$T79_MOD_PROJ" && "$ABS_SIDRA_79" run --dev --no-cache --runtime "$ABS_RT_79")"
assert_eq "p1_loader_no_spurious_shadow_init" "child" "$T79_MOD_OUT"

# 79d. Parallel multi-target `sidra test`: deterministic order, duplicate basenames in nested dirs, SIDRA_JOBS=1 sequential mode, and detached descendant non-hang
T79_PROJ="$TMP_DIR/t79_par_tests"
mkdir -p "$T79_PROJ/src" "$T79_PROJ/tests/a" "$T79_PROJ/tests/b"
cat > "$T79_PROJ/sidra.toml" << 'EOF'
name = "t79_par_tests"
version = "0.1.0"
tests = ["tests/t1.sdr", "tests/t2.sdr", "tests/t3.sdr", "tests/t4.sdr"]
EOF
cat > "$T79_PROJ/src/lib.sdr" << 'EOF'
pub def addOne(x: Int): Int = x + 1
EOF
for ti in 1 2 3 4; do
cat > "$T79_PROJ/tests/t${ti}.sdr" << EOF
use std.str.intToStr
use t79_par_tests.lib.addOne
def main(): Void = printLn("T${ti}:" + intToStr(addOne(${ti})))
EOF
done
T79_PAR_OUT="$(cd "$T79_PROJ" && "$ABS_SIDRA_79" test --dev --runtime "$ABS_RT_79")"
T79_PAR_LINES="$(printf '%s\n' "$T79_PAR_OUT" | grep '^T[1-4]:' | tr '\n' '|')"
assert_eq "p1_parallel_cmd_test_order" "T1:2|T2:3|T3:4|T4:5|" "$T79_PAR_LINES"

# Duplicate basenames in nested dirs: first fails, second passes -> must fail!
cat > "$T79_PROJ/sidra.toml" << 'EOF'
name = "t79_par_tests"
version = "0.1.0"
tests = ["tests/a/spec.sdr", "tests/b/spec.sdr"]
EOF
cat > "$T79_PROJ/tests/a/spec.sdr" << 'EOF'
def main(): Void = panic("a_spec_fail")
EOF
cat > "$T79_PROJ/tests/b/spec.sdr" << 'EOF'
def main(): Void = printLn("B_SPEC_OK")
EOF
if (cd "$T79_PROJ" && "$ABS_SIDRA_79" test --dev --runtime "$ABS_RT_79" >/dev/null 2>&1); then
    echo "FAIL [p1_parallel_cmd_test_dup_basename]: failing tests/a/spec.sdr must not be overwritten by tests/b/spec.sdr" >&2
    exit 1
fi

# SIDRA_JOBS=1 restores sequential manifest-order execution for shared-cwd tests
cat > "$T79_PROJ/tests/a/spec.sdr" << 'EOF'
use sys.fs.writeFile
def main(): Void = {
    let _ = writeFile("seq_marker.txt", "ready");
    printLn("SEQ_A")
}
EOF
cat > "$T79_PROJ/tests/b/spec.sdr" << 'EOF'
use sys.fs.readFile
def main(): Void = match readFile("seq_marker.txt") {
    Ok(s) if (s == "ready") -> printLn("SEQ_B_OK"),
    _ -> panic("missing seq_marker.txt"),
}
EOF
T79_SEQ_OUT="$(cd "$T79_PROJ" && SIDRA_JOBS=1 "$ABS_SIDRA_79" test --dev --runtime "$ABS_RT_79")"
T79_SEQ_LINES="$(printf '%s\n' "$T79_SEQ_OUT" | grep '^SEQ_' | tr '\n' '|')"
assert_eq "p1_cmd_test_sidra_jobs_1" "SEQ_A|SEQ_B_OK|" "$T79_SEQ_LINES"

# On POSIX, a test that spawns a detached descendant inheriting stdout must not block parallel test completion
case "$(uname -s)" in
    MINGW*|MSYS*|CYGWIN*) ;;
    *)
        if [ -x /bin/sleep ]; then
            cat > "$T79_PROJ/tests/a/spec.sdr" << 'EOF'
use sys.proc.{command, spawn}
def main(): Void = {
    let _ = spawn(command("/bin/sleep", ["4"]));
    printLn("DETACH_A")
}
EOF
            cat > "$T79_PROJ/tests/b/spec.sdr" << 'EOF'
def main(): Void = printLn("DETACH_B")
EOF
            T79_DET_START="$(python3 -c 'import time; print(int(time.time()*1000))' 2>/dev/null || echo 0)"
            T79_DET_OUT="$(cd "$T79_PROJ" && SIDRA_JOBS=2 "$ABS_SIDRA_79" test --dev --runtime "$ABS_RT_79")"
            T79_DET_END="$(python3 -c 'import time; print(int(time.time()*1000))' 2>/dev/null || echo 0)"
            T79_DET_LINES="$(printf '%s\n' "$T79_DET_OUT" | grep '^DETACH_' | tr '\n' '|')"
            assert_eq "p1_cmd_test_detached_descendant_out" "DETACH_A|DETACH_B|" "$T79_DET_LINES"
            if [ "$T79_DET_START" -gt 0 ] && [ "$((T79_DET_END - T79_DET_START))" -ge 3500 ]; then
                echo "FAIL [p1_cmd_test_detached_descendant_fast]: parallel sidra test waited on detached sleep descendant ($((T79_DET_END - T79_DET_START))ms)" >&2
                exit 1
            fi
        fi
        ;;
esac

echo "PASS [compiler_p0_p1_invariants]: HOF DCE/alias-no-clone, user .inner.closure export, fast sidra check soundness, loader wave dedup, and parallel multi-target sidra test verified"
PASS=$((PASS + 1))

# 80. P2.1 hot-path invariants: 4-byte unrolled `std.hash.hashString` exact FNV-1a parity, `Map` cap-8 growth, & `TySubst` rollback/UIP
cat > "$TMP_DIR/t80_hash_and_subst.sdr" << 'EOF'
use std.hash.hash
use std.map.{Map, mapNew, mapInsert, mapGet, mapLen, mapRemove}
use std.str.intToStr

def refHashString(s: String): Int = {
    let len = strLen(s);
    let h = cell (-2128831035);
    let i = cell 0;
    while (@i < len) {
        let idx = @i;
        h <- (@h ^ strByteAt(s, idx)) * 16777619;
        i <- idx + 1
    };
    let x = @h;
    let h1 = (x ^ (x >>> 16)) * 73244475;
    let h2 = (h1 ^ (h1 >>> 16)) * 73244475;
    (h2 ^ (h2 >>> 16)) & 2147483647
}

concept Pack a b | a -> b {
    def packVal(x: a): b
}
instance Pack Int String {
    def packVal(x: Int): String = intToStr(x)
}
instance Pack Bool Int {
    def packVal(x: Bool): Int = if (x) 1 else 0
}

def main(): Void = {
    let samples = [
        "", "a", "ab", "abc", "abcd", "abcde", "abcdef", "abcdefg", "abcdefgh",
        "abcdefghi", "0123456789abcdef", "0123456789abcdefg",
        "codegen.wasmgc.glue.emitProgramWasmGcDts",
        "abc💡X", "💡", "a💡bc💡d", "中文测试12345"
    ];
    let cur = cell samples;
    while (match @cur { Nil -> false, _ -> true }) {
        match @cur {
            Cons(s, rest) -> {
                if (hash(s) != refHashString(s)) panic("hash mismatch for: " + s);
                cur <- rest
            },
            Nil -> (),
        }
    };
    let m: Map String Int = mapNew();
    let k = cell 0;
    while (@k < 40) {
        mapInsert(m, "k" + intToStr(@k), @k * 3);
        k <- @k + 1
    };
    let _ = mapRemove(m, "k7");
    let v12 = match mapGet(m, "k12") { Some(v) -> v, None -> -1 };
    let v7 = match mapGet(m, "k7") { Some(v) -> v, None -> -1 };
    printLn(intToStr(mapLen(m)) + "|" + intToStr(v12) + "|" + intToStr(v7) + "|" + packVal(42) + "|" + intToStr(packVal(true)))
}
EOF
T80_OUT="$("$SIDRA_BIN" run --dev --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t80_hash_and_subst.sdr")"
assert_eq "p21_hash_map_tysubst_dev" "39|36|-1|42|1" "$T80_OUT"
T80_OPT_OUT="$("$SIDRA_BIN" run --release --no-cache --runtime "$SIDRA_RUNTIME" "$TMP_DIR/t80_hash_and_subst.sdr")"
assert_eq "p21_hash_map_tysubst_rel" "39|36|-1|42|1" "$T80_OPT_OUT"

T80_UNIT="$TMP_DIR/t80_tysubst_unit"
rm -rf "$T80_UNIT"
mkdir -p "$T80_UNIT/src/infer"
cp src/ast.sdr "$T80_UNIT/src/ast.sdr"
cp src/diag.sdr "$T80_UNIT/src/diag.sdr"
cp src/sym.sdr "$T80_UNIT/src/sym.sdr"
cp src/infer/unify.sdr "$T80_UNIT/src/infer/unify.sdr"
cat > "$T80_UNIT/src/parser.sdr" << 'EOF'
use ast.{Scheme, ScmMono, TyVoid}
pub def parseTypeSchemeFromStr(_: String): Scheme = ScmMono(TyVoid)
EOF
cat > "$T80_UNIT/sidra.toml" << 'EOF'
name = "t80_unit"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$T80_UNIT/src/main.sdr" << 'EOF'
use std.option.{Option, Some, None}
use std.list.{listMap}
use std.control.forEach
use std.str.intToStr
use ast.{Type, TyVoid, TyCon}
use infer.unify.{TySubst, tySubstNew, tySubstWithCap, substGet, substInsert, substRemove, substLen}

def tyTag(opt: Option Type): String = match opt {
    None -> "None",
    Some(TyVoid) -> "Void",
    Some(TyCon(n)) -> n,
    Some(_) -> "Other",
}

def checkMode(sub: TySubst): String = {
    // Non-collision between canonical `.1` and leading-zero `.01`, plus `.0`, `.$m0`, `.$m1`, and boundary `2000000`/`2000001`.
    substInsert(sub, ".1", TyCon("Int"));
    substInsert(sub, ".01", TyCon("String"));
    substInsert(sub, ".0", TyCon("Bool"));
    substInsert(sub, ".$m0", TyCon("Local"));
    substInsert(sub, ".$m1", TyCon("Shared"));
    substInsert(sub, ".2000000", TyCon("MaxFlat"));
    substInsert(sub, ".2000001", TyCon("Fallback"));
    if (substLen(sub) != 7) panic("len after 7 inserts");

    // Overwrite does not double-count
    substInsert(sub, ".1", TyCon("Float"));
    if (substLen(sub) != 7) panic("len after overwrite");

    // Duplicate remove only decrements once
    substRemove(sub, ".2000000");
    substRemove(sub, ".2000000");
    substRemove(sub, ".2000001");
    substRemove(sub, ".2000001");
    if (substLen(sub) != 5) panic("len after dup remove");

    // Snapshot & double-restore
    let tracked = [".1", ".01", ".$m1", ".99"];
    let snap = listMap(tracked, v -> (v, substGet(sub, v)));
    substInsert(sub, ".1", TyVoid);
    substInsert(sub, ".99", TyCon("Temp"));
    substRemove(sub, ".01");
    if (substLen(sub) != 5) panic("len after mutate");

    let restore = () -> forEach(snap, ((v, oldOpt)) -> match oldOpt {
        Some(t) -> substInsert(sub, v, t),
        None -> substRemove(sub, v),
    });
    restore();
    restore();
    if (substLen(sub) != 5) panic("len after double restore");
    if (tyTag(substGet(sub, ".1")) != "Float") panic("restore .1");
    if (tyTag(substGet(sub, ".01")) != "String") panic("restore .01");
    if (tyTag(substGet(sub, ".$m1")) != "Shared") panic("restore .$m1");
    if (tyTag(substGet(sub, ".99")) != "None") panic("restore .99");
    if (tyTag(substGet(sub, ".0")) != "Bool") panic("keep .0");
    if (tyTag(substGet(sub, ".$m0")) != "Local") panic("keep .$m0");
    intToStr(substLen(sub))
}

def main(): Void = {
    let d = checkMode(tySubstWithCap(8));
    let s = checkMode(tySubstNew());
    printLn(d + "|" + s)
}
EOF
ABS_SIDRA_80="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT_80="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
T80_SUB_OUT="$(cd "$T80_UNIT" && "$ABS_SIDRA_80" run --dev --no-cache --runtime "$ABS_RT_80")"
assert_eq "p21_tysubst_unit_dense_sparse" "5|5" "$T80_SUB_OUT"
echo "PASS [p21_hot_paths]: 4-byte unrolled UTF-8 hashString parity, Map cap-8, & dense/sparse TySubst rollback/boundary invariants verified"
PASS=$((PASS + 1))

# 81. P2.4 WasmGC compact release optimization & unused escape-analysis skip (with --dump-core invariance)
cat > "$TMP_DIR/t81_wasmgc_compact.sdr" << 'EOF'
use std.str.intToStr
use std.list.{listMap}

data Node {
    Leaf(Int, String),
    Group(String, List Node),
}

def wrapNode(tag: String, f: Int -> Node): Int -> Node =
    (k: Int) -> Group(tag, [f(k), f(k + 1), Leaf(k * 2, tag)])

def foldNode(n: Node, f: (Int, Int) -> Int, acc: Int): Int = match n {
    Leaf(v, s) -> f(acc, v + strLen(s)),
    Group(tag, xs) -> {
        let cur = cell f(acc, strLen(tag));
        let it = cell xs;
        while (match @it { Nil -> false, _ -> true }) {
            match @it {
                Cons(h, t) -> {
                    cur <- foldNode(h, f, @cur);
                    it <- t
                },
                Nil -> (),
            }
        };
        @cur
    },
}

pub def evalUi(seed: Int): Int = {
    let base = (x: Int) -> Leaf(x + seed, "leaf");
    let b1 = wrapNode("row", base);
    let b2 = wrapNode("col", b1);
    let b3 = wrapNode("card", b2);
    let b4 = wrapNode("panel", b3);
    let tree = b4(seed);
    let xs = listMap([1, 2, 3, 4], (k: Int) -> foldNode(b3(k + seed), (a, b) -> a + b, 0));
    let sum = cell foldNode(tree, (a, b) -> a + b, 0);
    let it = cell xs;
    while (match @it { Nil -> false, _ -> true }) {
        match @it {
            Cons(h, t) -> { sum <- @sum + h; it <- t },
            Nil -> (),
        }
    };
    @sum
}

def main(): Void = printLn(intToStr(evalUi(5)))
EOF
"$SIDRA_BIN" --target wasm-gc --dev -o "$TMP_DIR/t81_dev.wasm" "$TMP_DIR/t81_wasmgc_compact.sdr"
"$SIDRA_BIN" --target wasm-gc --release -o "$TMP_DIR/t81_rel.wasm" "$TMP_DIR/t81_wasmgc_compact.sdr"
"$SIDRA_BIN" --target wasm-gc --opt=z --dump-core "$TMP_DIR/t81_core.sdrcore" -o "$TMP_DIR/t81_oz.wasm" "$TMP_DIR/t81_wasmgc_compact.sdr"
T81_CHECK="$(node --input-type=module -e '
import fs from "node:fs";
import { pathToFileURL } from "node:url";
const [mDev, wDev, mRel, wRel, mOz, wOz] = process.argv.slice(1);
const d = await import(pathToFileURL(mDev).href);
const r = await import(pathToFileURL(mRel).href);
const z = await import(pathToFileURL(mOz).href);
const sDev = fs.statSync(wDev).size;
const sRel = fs.statSync(wRel).size;
if (sRel * 10 > sDev * 16) {
    throw new Error(`WasmGC --release bloated unexpectedly: rel=${sRel} vs dev=${sDev}`);
}
console.log(`${d.evalUi(5n)}|${r.evalUi(5n)}|${z.evalUi(5n)}|compact_ok`);
' "$TMP_DIR/t81_dev.mjs" "$TMP_DIR/t81_dev.wasm" "$TMP_DIR/t81_rel.mjs" "$TMP_DIR/t81_rel.wasm" "$TMP_DIR/t81_oz.mjs" "$TMP_DIR/t81_oz.wasm")"
T81_LINE="$(printf '%s\n' "$T81_CHECK" | tail -n 1)"
assert_eq "p24_wasmgc_compact_parity" "1750|1750|1750|compact_ok" "$T81_LINE"
if [ ! -s "$TMP_DIR/t81_core.sdrcore" ]; then
    echo "FAIL [p24_wasmgc_dump_core]: expected non-empty --dump-core output" >&2
    exit 1
fi

# Verify --dump-core never alters WasmGC or JS output (even with local Cell in self-tail-recursive fn)
cat > "$TMP_DIR/t81_dump_invariance.sdr" << 'EOF'
use std.str.intToStr
pub def sumTail(n: Int, acc: Int): Int = {
    let step = cell 1;
    if (n <= 0) acc else sumTail(n - @step, acc + n)
}
def main(): Void = printLn(intToStr(sumTail(100, 0)))
EOF
"$SIDRA_BIN" --target wasm-gc --release -o "$TMP_DIR/t81_inv_nodump.wasm" "$TMP_DIR/t81_dump_invariance.sdr"
"$SIDRA_BIN" --target wasm-gc --release --dump-core "$TMP_DIR/t81_inv.sdrcore" -o "$TMP_DIR/t81_inv_dump.wasm" "$TMP_DIR/t81_dump_invariance.sdr"
"$SIDRA_BIN" --target js --release -o "$TMP_DIR/t81_inv_nodump.mjs" "$TMP_DIR/t81_dump_invariance.sdr"
"$SIDRA_BIN" --target js --release --dump-core "$TMP_DIR/t81_inv_js.sdrcore" -o "$TMP_DIR/t81_inv_dump.mjs" "$TMP_DIR/t81_dump_invariance.sdr"
if ! cmp -s "$TMP_DIR/t81_inv_nodump.wasm" "$TMP_DIR/t81_inv_dump.wasm"; then
    echo "FAIL [p24_dump_core_wasmgc_invariance]: --dump-core altered WasmGC binary" >&2
    exit 1
fi
if ! cmp -s "$TMP_DIR/t81_inv_nodump.mjs" "$TMP_DIR/t81_inv_dump.mjs"; then
    echo "FAIL [p24_dump_core_js_invariance]: --dump-core altered JS output" >&2
    exit 1
fi
echo "PASS [p24_wasmgc_compact]: WasmGC compact release budget, escape-skip, and --dump-core invariance verified"
PASS=$((PASS + 1))

# 82. P2.2 streaming pipelined CGU emit/clang & deterministic small-module coalescing
T82_PROJ="$TMP_DIR/t82_cgu_stream"
rm -rf "$T82_PROJ"
mkdir -p "$T82_PROJ/src"
cat > "$T82_PROJ/sidra.toml" << 'EOF'
name = "t82_cgu_stream"
version = "0.1.0"
entry = "src/main.sdr"
EOF
T82_USES=""
T82_SUM="0"
for T82_I in 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16; do
    cat > "$T82_PROJ/src/m${T82_I}.sdr" << EOF
pub def f${T82_I}(x: Int): Int = x + ${T82_I}
pub def g${T82_I}(x: Int): Int = f${T82_I}(x) * 2
EOF
    T82_USES="${T82_USES}use m${T82_I}.g${T82_I}
"
    T82_SUM="${T82_SUM} + g${T82_I}(1)"
done
cat > "$T82_PROJ/src/main.sdr" << EOF
use std.str.intToStr
${T82_USES}
def main(): Void = printLn(intToStr(${T82_SUM}))
EOF
ABS_SIDRA_82="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT_82="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"

# 82a. Cold build coalesces 16 tiny modules into <= 10 CGUs instead of 18+
T82_COLD="$(cd "$T82_PROJ" && SIDRA_CACHE_DIR="$T82_PROJ/build/cache" SIDRA_CACHE_STATS=1 SIDRA_JOBS=4 "$ABS_SIDRA_82" build --dev --runtime "$ABS_RT_82" 2>&1)"
assert_eq "p22_cold_dev_output" "304" "$("$T82_PROJ/build/t82_cgu_stream")"
T82_TOTAL="$(printf '%s\n' "$T82_COLD" | sed -n 's/.*cgu_total=\([0-9]*\).*/\1/p' | tail -n 1)"
if [ -z "$T82_TOTAL" ] || [ "$T82_TOTAL" -ge 14 ]; then
    echo "FAIL [p22_small_mod_coalesce]: expected cgu_total < 14 for 16 tiny modules, got '$T82_TOTAL' ($T82_COLD)" >&2
    exit 1
fi

# 82b. Editing 1 small module still yields cgu_miss=1 incremental hit
cat > "$T82_PROJ/src/m3.sdr" << 'EOF'
pub def f3(x: Int): Int = x + 13
pub def g3(x: Int): Int = f3(x) * 2
EOF
T82_WARM="$(cd "$T82_PROJ" && SIDRA_CACHE_DIR="$T82_PROJ/build/cache" SIDRA_CACHE_STATS=1 SIDRA_JOBS=4 "$ABS_SIDRA_82" build --dev --runtime "$ABS_RT_82" 2>&1)"
assert_eq "p22_warm_edit_output" "324" "$("$T82_PROJ/build/t82_cgu_stream")"
if ! printf '%s\n' "$T82_WARM" | grep -q "cgu_miss=1 "; then
    echo "FAIL [p22_warm_cgu_miss1]: expected cgu_miss=1 after single small-module edit, got: $T82_WARM" >&2
    exit 1
fi

# 82c. Serial (SIDRA_JOBS=1) vs parallel (SIDRA_JOBS=4) streaming parity under --release --no-cache
(cd "$T82_PROJ" && SIDRA_JOBS=1 "$ABS_SIDRA_82" build --release --no-cache --runtime "$ABS_RT_82" -o "$T82_PROJ/build/bin_j1")
(cd "$T82_PROJ" && SIDRA_JOBS=4 "$ABS_SIDRA_82" build --release --no-cache --runtime "$ABS_RT_82" -o "$T82_PROJ/build/bin_j4")
assert_eq "p22_serial_parallel_parity" "324|324" "$("$T82_PROJ/build/bin_j1")|$("$T82_PROJ/build/bin_j4")"

# 82d. Failing clang worker cleans up all .tmp.*.ll and .tmp.*.o files
if [ "$IS_WIN" -eq 0 ]; then
    T82_BADCC="$TMP_DIR/t82_bad_cc"
    cat > "$T82_BADCC" << 'EOF'
#!/bin/sh
exit 1
EOF
    chmod +x "$T82_BADCC"
    if (cd "$T82_PROJ" && CC="$T82_BADCC" SIDRA_CACHE_DIR="$T82_PROJ/build/cache" SIDRA_JOBS=4 "$ABS_SIDRA_82" build --dev --no-cache --runtime "$ABS_RT_82" -o "$T82_PROJ/build/bin_fail" >/dev/null 2>&1); then
        echo "FAIL [p22_bad_cc_should_fail]: expected build with failing CC to fail" >&2
        exit 1
    fi
    for T82_TMP in "$T82_PROJ/build/cache/cgu"/*.tmp.*.ll "$T82_PROJ/build/cache/cgu"/*.tmp.*.o; do
        if [ -e "$T82_TMP" ]; then
            echo "FAIL [p22_fail_cleanup]: leftover CGU temp file found: $T82_TMP" >&2
            exit 1
        fi
    done
fi
# 82e. Disjoint keys: large user modules named `__small_0`, `__root`, and `__inst_a` each get dedicated CGUs
T82_COL="$TMP_DIR/t82_small0_col"
rm -rf "$T82_COL"
mkdir -p "$T82_COL/src"
cat > "$T82_COL/sidra.toml" << 'EOF'
name = "t82_small0_col"
version = "0.1.0"
entry = "src/main.sdr"
EOF
T82_COL_USES="use __small_0.big_fn
use __root.big_root
use __inst_a.big_inst_a
use __inst_b.small_inst_b
"
T82_COL_SUM="big_fn(1) + big_root(1) + big_inst_a(1) + small_inst_b(1) + entryHelper(1)"
for T82_I in 1 2 3 4 5 6 7 8 9 10 11 12; do
    cat > "$T82_COL/src/m${T82_I}.sdr" << EOF
pub def f${T82_I}(x: Int): Int = x + ${T82_I}
pub def g${T82_I}(x: Int): Int = f${T82_I}(x) * 2
EOF
    T82_COL_USES="${T82_COL_USES}use m${T82_I}.g${T82_I}
"
    T82_COL_SUM="${T82_COL_SUM} + g${T82_I}(1)"
done
{
    printf 'pub def big_fn(x: Int): Int = {\n    let acc = cell x;\n'
    T82_K=0
    while [ "$T82_K" -lt 1600 ]; do
        printf '    acc <- @acc + 1;\n'
        T82_K=$((T82_K + 1))
    done
    printf '    @acc\n}\n'
} > "$T82_COL/src/__small_0.sdr"
{
    printf 'pub def big_root(x: Int): Int = {\n    let acc = cell x;\n'
    T82_K=0
    while [ "$T82_K" -lt 1600 ]; do
        printf '    acc <- @acc + 1;\n'
        T82_K=$((T82_K + 1))
    done
    printf '    @acc\n}\n'
} > "$T82_COL/src/__root.sdr"
{
    printf 'pub def big_inst_a(x: Int): Int = {\n    let acc = cell x;\n'
    T82_K=0
    while [ "$T82_K" -lt 1600 ]; do
        printf '    acc <- @acc + 1;\n'
        T82_K=$((T82_K + 1))
    done
    printf '    @acc\n}\n'
} > "$T82_COL/src/__inst_a.sdr"
cat > "$T82_COL/src/__inst_b.sdr" << 'EOF'
pub def small_inst_b(x: Int): Int = x + 7
EOF
cat > "$T82_COL/src/main.sdr" << EOF
use std.str.intToStr
${T82_COL_USES}
def entryHelper(x: Int): Int = x + 5
def main(): Void = printLn(intToStr(${T82_COL_SUM}))
EOF
T82_COL_BUILD="$(cd "$T82_COL" && SIDRA_CACHE_DIR="$T82_COL/build/cache" SIDRA_CACHE_STATS=1 SIDRA_JOBS=4 "$ABS_SIDRA_82" build --dev --runtime "$ABS_RT_82" 2>&1)"
assert_eq "p22_small0_collision_out" "4997" "$("$T82_COL/build/t82_small0_col")"
if [ "$IS_WIN" -eq 0 ] && command -v nm >/dev/null 2>&1; then
    T82_BIG_OBJ=""
    T82_ROOT_OBJ=""
    T82_INSTA_OBJ=""
    for T82_O in "$T82_COL/build/cache/cgu"/*.o; do
        if nm -g "$T82_O" 2>/dev/null | grep -E " [Tt] .*__small_0\.big_fn" >/dev/null 2>&1; then
            T82_BIG_OBJ="$T82_O"
        fi
        if nm -g "$T82_O" 2>/dev/null | grep -E " [Tt] .*__root\.big_root" >/dev/null 2>&1; then
            T82_ROOT_OBJ="$T82_O"
        fi
        if nm -g "$T82_O" 2>/dev/null | grep -E " [Tt] .*__inst_a\.big_inst_a" >/dev/null 2>&1; then
            T82_INSTA_OBJ="$T82_O"
        fi
    done
    if [ -z "$T82_BIG_OBJ" ] || [ -z "$T82_ROOT_OBJ" ] || [ -z "$T82_INSTA_OBJ" ]; then
        echo "FAIL [p22_disjoint_dedicated_objs]: missing dedicated object (small0='$T82_BIG_OBJ' root='$T82_ROOT_OBJ' insta='$T82_INSTA_OBJ')" >&2
        exit 1
    fi
    if nm -g "$T82_BIG_OBJ" 2>/dev/null | grep -E " [Tt] .*(m[0-9]+\.f[0-9]+|m[0-9]+\.g[0-9]+)" >/dev/null 2>&1; then
        echo "FAIL [p22_small0_dedicated_obj]: large module __small_0 collided with small modules in $T82_BIG_OBJ" >&2
        exit 1
    fi
    if nm -g "$T82_ROOT_OBJ" 2>/dev/null | grep -E " [Tt] .*entryHelper" >/dev/null 2>&1; then
        echo "FAIL [p22_root_dedicated_obj]: large module __root collided with entryHelper in $T82_ROOT_OBJ" >&2
        exit 1
    fi
    if nm -g "$T82_INSTA_OBJ" 2>/dev/null | grep -E " [Tt] .*__inst_b\.small_inst_b" >/dev/null 2>&1; then
        echo "FAIL [p22_insta_dedicated_obj]: large module __inst_a collided with __inst_b in $T82_INSTA_OBJ" >&2
        exit 1
    fi
fi

# 82h. Nested module path containing `.inner.closure.` is not truncated into `$entry` (neither for isolation nor module count)
T82_IC="$TMP_DIR/t82_inner_closure_mod"
rm -rf "$T82_IC"
mkdir -p "$T82_IC/src/alpha/inner/closure"
cat > "$T82_IC/sidra.toml" << 'EOF'
name = "t82_inner_closure_mod"
version = "0.1.0"
entry = "src/main.sdr"
EOF
T82_IC_USES="use alpha.inner.closure.large.big_ic
"
T82_IC_SUM="big_ic(1) + entryHelper(1) + __inst_entryHelper(1)"
for T82_I in 1 2 3 4 5 6 7 8 9 10 11; do
    cat > "$T82_IC/src/s${T82_I}.sdr" << EOF
pub def sf${T82_I}(x: Int): Int = x + ${T82_I}
pub def sg${T82_I}(x: Int): Int = sf${T82_I}(x) * 2
EOF
    T82_IC_USES="${T82_IC_USES}use s${T82_I}.sg${T82_I}
"
    T82_IC_SUM="${T82_IC_SUM} + sg${T82_I}(1)"
done
{
    printf 'pub def big_ic(x: Int): Int = {\n    let f = (v: Int) -> v + 1;\n    let acc = cell f(x);\n'
    T82_K=0
    while [ "$T82_K" -lt 1600 ]; do
        printf '    acc <- @acc + 1;\n'
        T82_K=$((T82_K + 1))
    done
    printf '    @acc\n}\n'
} > "$T82_IC/src/alpha/inner/closure/large.sdr"
cat > "$T82_IC/src/main.sdr" << EOF
use std.str.intToStr
${T82_IC_USES}
def entryHelper(x: Int): Int = x + 3
def __inst_entryHelper(x: Int): Int = x + 4
def main(): Void = printLn(intToStr(${T82_IC_SUM}))
EOF
T82_IC_COLD="$(cd "$T82_IC" && SIDRA_CACHE_DIR="$T82_IC/build/cache" SIDRA_CACHE_STATS=1 SIDRA_JOBS=4 "$ABS_SIDRA_82" build --dev --runtime "$ABS_RT_82" 2>&1)"
assert_eq "p22_inner_closure_mod_out" "1765" "$("$T82_IC/build/t82_inner_closure_mod")"
T82_IC_TOT="$(printf '%s\n' "$T82_IC_COLD" | sed -n 's/.*cgu_total=\([0-9]*\).*/\1/p' | tail -n 1)"
if [ -z "$T82_IC_TOT" ] || [ "$T82_IC_TOT" -ge 13 ]; then
    echo "FAIL [p22_inner_closure_coalesce_count]: expected 11 small + 1 nested + entry (13 user keys) to coalesce (< 13 CGUs), got '$T82_IC_TOT' ($T82_IC_COLD)" >&2
    exit 1
fi
if [ "$IS_WIN" -eq 0 ] && command -v nm >/dev/null 2>&1; then
    T82_IC_OBJ=""
    for T82_O in "$T82_IC/build/cache/cgu"/*.o; do
        if nm -g "$T82_O" 2>/dev/null | grep -E " [Tt] .*alpha\.inner\.closure\.large\.big_ic" >/dev/null 2>&1; then
            T82_IC_OBJ="$T82_O"
            break
        fi
    done
    if [ -z "$T82_IC_OBJ" ]; then
        echo "FAIL [p22_inner_closure_dedicated_obj]: could not locate object defining alpha.inner.closure.large.big_ic" >&2
        exit 1
    fi
    if nm -g "$T82_IC_OBJ" 2>/dev/null | grep -E " [Tt] .*(entryHelper|__inst_entryHelper)" >/dev/null 2>&1; then
        echo "FAIL [p22_inner_closure_dedicated_obj]: alpha.inner.closure.large collided with entry helpers in $T82_IC_OBJ" >&2
        exit 1
    fi
fi

# 82f. Weight threshold promotion (mw < 8000 -> >= 8000) re-buckets cleanly, then steady-state edit yields cgu_miss=1
{
    printf 'pub def f3(x: Int): Int = {\n    let acc = cell (x + 13);\n'
    T82_K=0
    while [ "$T82_K" -lt 1600 ]; do
        printf '    acc <- @acc + 0;\n'
        T82_K=$((T82_K + 1))
    done
    printf '    @acc\n}\n'
    printf 'pub def g3(x: Int): Int = f3(x) * 2\n'
} > "$T82_PROJ/src/m3.sdr"
T82_PROMO="$(cd "$T82_PROJ" && SIDRA_CACHE_DIR="$T82_PROJ/build/cache" SIDRA_CACHE_STATS=1 SIDRA_JOBS=4 "$ABS_SIDRA_82" build --dev --runtime "$ABS_RT_82" 2>&1)"
assert_eq "p22_promo_output" "324" "$("$T82_PROJ/build/t82_cgu_stream")"
if ! printf '%s\n' "$T82_PROMO" | grep -q "cgu_miss=2 "; then
    echo "FAIL [p22_promo_miss2]: expected cgu_miss=2 when m3 crosses weight threshold, got: $T82_PROMO" >&2
    exit 1
fi
{
    printf 'pub def f3(x: Int): Int = {\n    let acc = cell (x + 14);\n'
    T82_K=0
    while [ "$T82_K" -lt 1600 ]; do
        printf '    acc <- @acc + 0;\n'
        T82_K=$((T82_K + 1))
    done
    printf '    @acc\n}\n'
    printf 'pub def g3(x: Int): Int = f3(x) * 2\n'
} > "$T82_PROJ/src/m3.sdr"
T82_STEADY="$(cd "$T82_PROJ" && SIDRA_CACHE_DIR="$T82_PROJ/build/cache" SIDRA_CACHE_STATS=1 SIDRA_JOBS=4 "$ABS_SIDRA_82" build --dev --runtime "$ABS_RT_82" 2>&1)"
assert_eq "p22_promo_steady_output" "326" "$("$T82_PROJ/build/t82_cgu_stream")"
if ! printf '%s\n' "$T82_STEADY" | grep -q "cgu_miss=1 "; then
    echo "FAIL [p22_promo_steady_miss1]: expected cgu_miss=1 on steady-state large module edit, got: $T82_STEADY" >&2
    exit 1
fi

# 82g. Crossing the 12 -> 13 module coalescing threshold transitions cleanly with exact output
T82_THR="$TMP_DIR/t82_mod13_thr"
rm -rf "$T82_THR"
mkdir -p "$T82_THR/src"
cat > "$T82_THR/sidra.toml" << 'EOF'
name = "t82_mod13_thr"
version = "0.1.0"
entry = "src/main.sdr"
EOF
T82_T12_USES=""
T82_T12_SUM="0"
for T82_I in 1 2 3 4 5 6 7 8 9 10 11 12 13; do
    cat > "$T82_THR/src/k${T82_I}.sdr" << EOF
pub def h${T82_I}(x: Int): Int = x + ${T82_I}
pub def j${T82_I}(x: Int): Int = h${T82_I}(x) * 2
EOF
    if [ "$T82_I" -le 12 ]; then
        T82_T12_USES="${T82_T12_USES}use k${T82_I}.j${T82_I}
"
        T82_T12_SUM="${T82_T12_SUM} + j${T82_I}(1)"
    fi
done
cat > "$T82_THR/src/main.sdr" << EOF
use std.str.intToStr
${T82_T12_USES}
def main(): Void = printLn(intToStr(${T82_T12_SUM}))
EOF
T82_12_OUT="$(cd "$T82_THR" && SIDRA_CACHE_DIR="$T82_THR/build/cache" SIDRA_CACHE_STATS=1 SIDRA_JOBS=4 "$ABS_SIDRA_82" build --dev --runtime "$ABS_RT_82" 2>&1)"
assert_eq "p22_mod12_output" "180" "$("$T82_THR/build/t82_mod13_thr")"
T82_12_TOT="$(printf '%s\n' "$T82_12_OUT" | sed -n 's/.*cgu_total=\([0-9]*\).*/\1/p' | tail -n 1)"
cat > "$T82_THR/src/main.sdr" << EOF
use std.str.intToStr
${T82_T12_USES}
use k13.j13
def main(): Void = printLn(intToStr(${T82_T12_SUM} + j13(1)))
EOF
T82_13_OUT="$(cd "$T82_THR" && SIDRA_CACHE_DIR="$T82_THR/build/cache" SIDRA_CACHE_STATS=1 SIDRA_JOBS=4 "$ABS_SIDRA_82" build --dev --runtime "$ABS_RT_82" 2>&1)"
assert_eq "p22_mod13_output" "208" "$("$T82_THR/build/t82_mod13_thr")"
T82_13_TOT="$(printf '%s\n' "$T82_13_OUT" | sed -n 's/.*cgu_total=\([0-9]*\).*/\1/p' | tail -n 1)"
if [ -z "$T82_12_TOT" ] || [ -z "$T82_13_TOT" ] || [ "$T82_13_TOT" -ge "$T82_12_TOT" ]; then
    echo "FAIL [p22_mod13_coalesce_transition]: expected cgu_total to drop when crossing 12->13 modules ($T82_12_TOT -> $T82_13_TOT)" >&2
    exit 1
fi
echo "PASS [p22_cgu_stream_and_coalesce]: streaming pipelined CGU emit/clang, disjoint keys, threshold transition, cgu_miss=1 & failure cleanup verified"
PASS=$((PASS + 1))

# 83. P2.3 Content-addressed `.sdrmeta` check & upstream package interface cache
T83_ROOT="$TMP_DIR/t83_sdrmeta"
rm -rf "$T83_ROOT"
mkdir -p "$T83_ROOT/shome" "$T83_ROOT/dep/src" "$T83_ROOT/app/src"
ABS_SIDRA_83="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
T83_HOME="$T83_ROOT/shome"

cat > "$T83_ROOT/dep/sidra.toml" << 'EOF'
name = "dep"
version = "0.1.0"
EOF
cat > "$T83_ROOT/dep/src/lib.sdr" << 'EOF'
use std.list.{listMap, listFold}

pub concept PureTag a {
    def tagVal(x: a): Int
}

pub def addSum(x: Int): Int = {
    let xs = listMap([1, 2, 3], v -> v + x);
    listFold(xs, 0, (a, b) -> a + b)
}

pub def implicitEq(x: a, y: a): Bool = x == y

pub def idClosure(f: Int -> Int): Int -> Int = f

pub def (PureTag a) => checkedTag(x: a): Int
    requires tagVal(x) >= 0
= tagVal(x)

pub def warnsDeprecated(x: Int): Int = intToI64(x) + 1
EOF

cat > "$T83_ROOT/app/sidra.toml" << 'EOF'
name = "app"
version = "0.1.0"
entry = "src/main.sdr"

[deps]
dep = { path = "../dep" }
EOF
cat > "$T83_ROOT/app/src/main.sdr" << 'EOF'
use dep.lib.{addSum, implicitEq, idClosure, warnsDeprecated}

def main(): Void = {
    let a = addSum(10);
    let _ = implicitEq(a, 36);
    let f = idClosure(x -> x + 1);
    let _ = warnsDeprecated(f(1));
    ()
}
EOF

# 83a. Cold check populates Layer 1 + Layer 2 .sdrmeta; repeat check hits Layer 1 and replays warnings verbatim in text & --json
T83_COLD_ERR="$T83_ROOT/cold.err"
T83_HIT_ERR="$T83_ROOT/hit.err"
T83_COLD_OUT="$(cd "$T83_ROOT/app" && SIDRA_HOME="$T83_HOME" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_83" check 2>"$T83_COLD_ERR")"
case "$T83_COLD_OUT" in
    "OK: "*"main.sdr") ;;
    *) echo "FAIL [p23_cold_ok]: unexpected output '$T83_COLD_OUT'" >&2; exit 1 ;;
esac
if ! grep -q "check=miss " "$T83_COLD_ERR"; then
    echo "FAIL [p23_cold_miss]: expected check=miss on cold run, got: $(cat "$T83_COLD_ERR")" >&2
    exit 1
fi
if ! grep -q "warning\[deprecated\]" "$T83_COLD_ERR"; then
    echo "FAIL [p23_cold_warn]: expected deprecated warning on cold run, got: $(cat "$T83_COLD_ERR")" >&2
    exit 1
fi
T83_HIT_OUT="$(cd "$T83_ROOT/app" && SIDRA_HOME="$T83_HOME" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_83" check 2>"$T83_HIT_ERR")"
assert_eq "p23_hit_ok" "$T83_COLD_OUT" "$T83_HIT_OUT"
if ! grep -q "check=hit" "$T83_HIT_ERR"; then
    echo "FAIL [p23_warm_hit]: expected check=hit on repeat run, got: $(cat "$T83_HIT_ERR")" >&2
    exit 1
fi
# Exact warning parity between cold miss and warm hit (excluding [sidra-cache] stats line)
grep -v "^\[sidra-cache\]" "$T83_COLD_ERR" > "$T83_ROOT/cold.warn"
grep -v "^\[sidra-cache\]" "$T83_HIT_ERR" > "$T83_ROOT/hit.warn"
if ! cmp -s "$T83_ROOT/cold.warn" "$T83_ROOT/hit.warn"; then
    echo "FAIL [p23_warn_replay_text]: text warnings differed between cold and cached hit" >&2
    diff -u "$T83_ROOT/cold.warn" "$T83_ROOT/hit.warn" >&2 || true
    exit 1
fi
# JSON parity between --no-cache and warm hit
T83_JSON_NOCACHE="$(cd "$T83_ROOT/app" && SIDRA_HOME="$T83_HOME" "$ABS_SIDRA_83" check --json --no-cache)"
T83_JSON_HIT="$(cd "$T83_ROOT/app" && SIDRA_HOME="$T83_HOME" "$ABS_SIDRA_83" check --json)"
assert_eq "p23_json_warn_parity" "$T83_JSON_NOCACHE" "$T83_JSON_HIT"

# 83b. --no-cache bypasses Layer 1 and Layer 2
T83_NC_ERR="$T83_ROOT/nc.err"
(cd "$T83_ROOT/app" && SIDRA_HOME="$T83_HOME" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_83" check --no-cache >/dev/null 2>"$T83_NC_ERR")
if grep -q "check=hit" "$T83_NC_ERR"; then
    echo "FAIL [p23_nocache_bypass]: --no-cache should never hit check cache" >&2
    exit 1
fi

# 83c. Warm-edit root file misses Layer 1, hits Layer 2 (meta_pkg_hit >= 2), and STILL emits upstream warnings
cat > "$T83_ROOT/app/src/main.sdr" << 'EOF'
use dep.lib.{addSum, implicitEq, idClosure, warnsDeprecated}

def main(): Void = {
    let a = addSum(20);
    let _ = implicitEq(a, 66);
    let f = idClosure(x -> x + 2);
    let _ = warnsDeprecated(f(1));
    ()
}
EOF
T83_EDIT_ERR="$T83_ROOT/edit.err"
(cd "$T83_ROOT/app" && SIDRA_HOME="$T83_HOME" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_83" check >/dev/null 2>"$T83_EDIT_ERR")
if ! grep -q "meta_pkg_hit=2 meta_pkg_miss=0" "$T83_EDIT_ERR"; then
    echo "FAIL [p23_layer2_warm_edit]: expected meta_pkg_hit=2 meta_pkg_miss=0 on root edit, got: $(cat "$T83_EDIT_ERR")" >&2
    exit 1
fi
if ! grep -q "warning\[deprecated\]" "$T83_EDIT_ERR"; then
    echo "FAIL [p23_layer2_preserves_warn]: expected upstream deprecated warning on warm-edit check" >&2
    exit 1
fi

# 83d. Soundness on warm-edit: (1) type error, (2) inferred constraint on upstream fn, (3) mode coupling + spawn, (4) impure instance vs upstream contract
cat > "$T83_ROOT/app/src/main.sdr" << 'EOF'
use dep.lib.addSum
def main(): Void = { let _ = addSum("bad"); () }
EOF
if (cd "$T83_ROOT/app" && SIDRA_HOME="$T83_HOME" "$ABS_SIDRA_83" check >/dev/null 2>&1); then
    echo "FAIL [p23_sound_type_err]: expected warm-edit type error to fail" >&2
    exit 1
fi

cat > "$T83_ROOT/app/src/main.sdr" << 'EOF'
use dep.lib.implicitEq
data NoEq { x: Int }
def main(): Void = { let _ = implicitEq(NoEq { x: 1 }, NoEq { x: 2 }); () }
EOF
if (cd "$T83_ROOT/app" && SIDRA_HOME="$T83_HOME" "$ABS_SIDRA_83" check >/dev/null 2>&1); then
    echo "FAIL [p23_sound_inferred_constraint]: expected missing Eq constraint on upstream implicitEq to fail" >&2
    exit 1
fi

cat > "$T83_ROOT/app/src/main.sdr" << 'EOF'
use dep.lib.idClosure
use std.conc.{spawn, await}
def main(): Void = {
    let c = cell 1;
    let g = idClosure(x -> { c <- @c + x; @c });
    let t = spawn(() -> g(1));
    let _ = await(t);
    ()
}
EOF
if (cd "$T83_ROOT/app" && SIDRA_HOME="$T83_HOME" "$ABS_SIDRA_83" check >/dev/null 2>&1); then
    echo "FAIL [p23_sound_local_closure_spawn]: expected non-Send closure through upstream idClosure to fail" >&2
    exit 1
fi

cat > "$T83_ROOT/app/src/main.sdr" << 'EOF'
use dep.lib.{PureTag, checkedTag}
data BadTag { n: Int }
instance PureTag BadTag {
    def tagVal(b) = {
        let c = cell b.n;
        c <- @c + 1;
        @c
    }
}
def main(): Void = { let _ = checkedTag(BadTag { n: 1 }); () }
EOF
if (cd "$T83_ROOT/app" && SIDRA_HOME="$T83_HOME" "$ABS_SIDRA_83" check >/dev/null 2>&1); then
    echo "FAIL [p23_sound_impure_instance_contract]: expected impure instance for upstream contract concept to fail" >&2
    exit 1
fi

# 83e. Corrupt .sdrmeta cache files recover gracefully; upstream dep edit & shadowing file invalidate immediately
cat > "$T83_ROOT/app/src/main.sdr" << 'EOF'
use dep.lib.addSum
def main(): Void = { let _ = addSum(1); () }
EOF
(cd "$T83_ROOT/app" && SIDRA_HOME="$T83_HOME" "$ABS_SIDRA_83" check >/dev/null 2>&1)
for T83_CF in "$T83_HOME/cache/build/proj/sdrmeta"/*.sdrmeta; do
    printf '#sdrmeta-corrupt\tbroken\n' > "$T83_CF"
done
(cd "$T83_ROOT/app" && SIDRA_HOME="$T83_HOME" "$ABS_SIDRA_83" check >/dev/null 2>&1)
# Upstream dep edit introducing an error must invalidate immediately
printf '\npub def brokenDep(): Int = "oops"\n' >> "$T83_ROOT/dep/src/lib.sdr"
if (cd "$T83_ROOT/app" && SIDRA_HOME="$T83_HOME" "$ABS_SIDRA_83" check >/dev/null 2>&1); then
    echo "FAIL [p23_dep_edit_invalidation]: expected upstream dep edit to invalidate cache and fail" >&2
    exit 1
fi
# Multi-module library package: dropping a newly added broken module in src/ invalidates Layer 1 immediately
T83_LIB="$T83_ROOT/multimod_lib"
mkdir -p "$T83_LIB/src"
cat > "$T83_LIB/sidra.toml" << 'EOF'
name = "multimod_lib"
version = "0.1.0"
EOF
cat > "$T83_LIB/src/ok_mod.sdr" << 'EOF'
pub def val(): Int = 42
EOF
(cd "$T83_LIB" && SIDRA_HOME="$T83_HOME" "$ABS_SIDRA_83" check >/dev/null 2>&1)
(cd "$T83_LIB" && SIDRA_HOME="$T83_HOME" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_83" check >/dev/null 2>"$T83_ROOT/lib_hit.err")
if ! grep -q "check=hit" "$T83_ROOT/lib_hit.err"; then
    echo "FAIL [p23_multimod_hit]: expected check=hit on multi-module library repeat check" >&2
    exit 1
fi
cat > "$T83_LIB/src/newly_added_bad.sdr" << 'EOF'
pub def badNew(): Int = "broken"
EOF
if (cd "$T83_LIB" && SIDRA_HOME="$T83_HOME" "$ABS_SIDRA_83" check >/dev/null 2>&1); then
    echo "FAIL [p23_multimod_new_file_invalidation]: adding src/newly_added_bad.sdr must invalidate check cache" >&2
    exit 1
fi
# 83f. Multi-srcRoot shadowing precedence invalidates Layer 1 (negative probe tracking)
T83_SH="$T83_ROOT/shadow_roots"
mkdir -p "$T83_SH/entry" "$T83_SH/src"
cat > "$T83_SH/src/util.sdr" << 'EOF'
pub def val(): Int = 1
EOF
cat > "$T83_SH/entry/main.sdr" << 'EOF'
use util.val
def main(): Void = { let _ = val(); () }
EOF
(cd "$T83_SH" && SIDRA_HOME="$T83_HOME" "$ABS_SIDRA_83" check entry/main.sdr --src-root src >/dev/null 2>&1)
cat > "$T83_SH/entry/util.sdr" << 'EOF'
pub def val(): Int = intToI64(2)
EOF
T83_SH_WARM="$T83_ROOT/shadow_warm.err"
T83_SH_NC="$T83_ROOT/shadow_nc.err"
(cd "$T83_SH" && SIDRA_HOME="$T83_HOME" "$ABS_SIDRA_83" check entry/main.sdr --src-root src >/dev/null 2>"$T83_SH_WARM")
(cd "$T83_SH" && SIDRA_HOME="$T83_HOME" "$ABS_SIDRA_83" check --no-cache entry/main.sdr --src-root src >/dev/null 2>"$T83_SH_NC")
if ! grep -q "warning\[deprecated\]" "$T83_SH_WARM" || ! cmp -s "$T83_SH_WARM" "$T83_SH_NC"; then
    echo "FAIL [p23_srcroot_shadow]: higher-priority srcRoot shadowing file must invalidate Layer 1" >&2
    exit 1
fi

# 83g. Changing sidra.toml pkgName (uno -> dos) invalidates Layer 1
T83_PN="$T83_ROOT/pkgname_change"
mkdir -p "$T83_PN/src/uno" "$T83_PN/src/dos"
cat > "$T83_PN/sidra.toml" << 'EOF'
name = "uno"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$T83_PN/src/uno/util.sdr" << 'EOF'
pub def pick(): Int = 1
EOF
cat > "$T83_PN/src/dos/util.sdr" << 'EOF'
pub def pick(): Int = intToI64(2)
EOF
cat > "$T83_PN/src/main.sdr" << 'EOF'
use util.pick
def main(): Void = { let _ = pick(); () }
EOF
(cd "$T83_PN" && SIDRA_HOME="$T83_HOME" "$ABS_SIDRA_83" check >/dev/null 2>&1)
cat > "$T83_PN/sidra.toml" << 'EOF'
name = "dos"
version = "0.1.0"
entry = "src/main.sdr"
EOF
T83_PN_WARM="$T83_ROOT/pn_warm.err"
T83_PN_NC="$T83_ROOT/pn_nc.err"
(cd "$T83_PN" && SIDRA_HOME="$T83_HOME" "$ABS_SIDRA_83" check >/dev/null 2>"$T83_PN_WARM")
(cd "$T83_PN" && SIDRA_HOME="$T83_HOME" "$ABS_SIDRA_83" check --no-cache >/dev/null 2>"$T83_PN_NC")
if ! grep -q "warning\[deprecated\]" "$T83_PN_WARM" || ! cmp -s "$T83_PN_WARM" "$T83_PN_NC"; then
    echo "FAIL [p23_pkgname_key]: changing sidra.toml package name must invalidate Layer 1" >&2
    exit 1
fi

# 83h. Layer 2 preserves exact purity for skipped upstream polymorphic-op fns (`same(x: Int) = x == x`)
T83_PUR="$T83_ROOT/purity_l2"
mkdir -p "$T83_PUR/dep/src" "$T83_PUR/app/src"
cat > "$T83_PUR/dep/sidra.toml" << 'EOF'
name = "pdep"
version = "0.1.0"
EOF
cat > "$T83_PUR/dep/src/lib.sdr" << 'EOF'
pub def same(x: Int): Bool = x == x
EOF
cat > "$T83_PUR/app/sidra.toml" << 'EOF'
name = "papp"
version = "0.1.0"
entry = "src/main.sdr"
[deps]
pdep = { path = "../dep" }
EOF
cat > "$T83_PUR/app/src/main.sdr" << 'EOF'
use pdep.lib.same
data Counter { n: Int }
instance Eq Counter {
    def (==)(a, b) = {
        let c = cell a.n;
        c <- @c + b.n;
        @c > 0
    }
}
def okFn(x: Int): Int
    requires same(x)
= x + 1
def main(): Void = { let _ = okFn(1); () }
EOF
(cd "$T83_PUR/app" && SIDRA_HOME="$T83_HOME" "$ABS_SIDRA_83" check >/dev/null 2>&1)
printf '\n// harmless comment edit\n' >> "$T83_PUR/app/src/main.sdr"
T83_PUR_ERR="$T83_ROOT/pur.err"
if ! (cd "$T83_PUR/app" && SIDRA_HOME="$T83_HOME" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_83" check >/dev/null 2>"$T83_PUR_ERR"); then
    echo "FAIL [p23_l2_purity_false_positive]: warm-edit check falsely rejected pure contract calling skipped upstream same(x)" >&2
    cat "$T83_PUR_ERR" >&2
    exit 1
fi
if ! grep -q "meta_pkg_hit=1 " "$T83_PUR_ERR"; then
    echo "FAIL [p23_l2_purity_hit]: expected meta_pkg_hit=1 on purity warm-edit, got: $(cat "$T83_PUR_ERR")" >&2
    exit 1
fi

# 83i. Script `?` fallback must not publish un-observed conceptClean=1 hiding concept default warnings
T83_SCR="$T83_ROOT/script_fallback"
mkdir -p "$T83_SCR/dep/src" "$T83_SCR/app/src"
cat > "$T83_SCR/dep/sidra.toml" << 'EOF'
name = "sdep"
version = "0.1.0"
EOF
cat > "$T83_SCR/dep/src/lib.sdr" << 'EOF'
pub concept Tag a {
    def tag(x: a): Int = intToI64(1)
}
pub instance Tag Int {}
EOF
cat > "$T83_SCR/app/sidra.toml" << 'EOF'
name = "sapp"
version = "0.1.0"
entry = "src/main.sdr"
[deps]
sdep = { path = "../dep" }
EOF
cat > "$T83_SCR/app/src/main.sdr" << 'EOF'
use std.option.{Option, Some}
use std.result.{Result}
use sdep.lib.{Tag, tag}
let _ = Some(tag(1))?;
()
EOF
(cd "$T83_SCR/app" && SIDRA_HOME="$T83_HOME" "$ABS_SIDRA_83" check >/dev/null 2>&1)
cat > "$T83_SCR/app/src/main.sdr" << 'EOF'
use std.option.{Option, Some}
use std.result.{Result}
use sdep.lib.{Tag, tag}
def main(): Void = { let _ = tag(1); () }
EOF
T83_SCR_WARM="$T83_ROOT/scr_warm.err"
T83_SCR_NC="$T83_ROOT/scr_nc.err"
(cd "$T83_SCR/app" && SIDRA_HOME="$T83_HOME" "$ABS_SIDRA_83" check >/dev/null 2>"$T83_SCR_WARM")
(cd "$T83_SCR/app" && SIDRA_HOME="$T83_HOME" "$ABS_SIDRA_83" check --no-cache >/dev/null 2>"$T83_SCR_NC")
if ! grep -q "warning\[deprecated\]" "$T83_SCR_WARM" || ! cmp -s "$T83_SCR_WARM" "$T83_SCR_NC"; then
    echo "FAIL [p23_script_fallback_concept_warn]: script ? fallback lost concept default warning on subsequent main check" >&2
    exit 1
fi

# 83j. Cold check with cache enabled preserves exact warning order and column numbers vs --no-cache
T83_ORD="$T83_ROOT/warn_order"
mkdir -p "$T83_ORD/dep/src" "$T83_ORD/app/src"
cat > "$T83_ORD/dep/sidra.toml" << 'EOF'
name = "odep"
version = "0.1.0"
EOF
cat > "$T83_ORD/dep/src/lib.sdr" << 'EOF'
use std.buf.StringBuf
pub def f1(x: Int): Int = intToI64(x)
pub def f2(b: StringBuf): StringBuf = b
EOF
cat > "$T83_ORD/app/sidra.toml" << 'EOF'
name = "oapp"
version = "0.1.0"
entry = "src/main.sdr"
[deps]
odep = { path = "../dep" }
EOF
cat > "$T83_ORD/app/src/main.sdr" << 'EOF'
use odep.lib.{f1, f2}
def main(): Void = { let _ = f1(1); () }
EOF
T83_ORD_HOME="$T83_ROOT/ord_home"
mkdir -p "$T83_ORD_HOME"
T83_ORD_COLD="$T83_ROOT/ord_cold.err"
T83_ORD_NC="$T83_ROOT/ord_nc.err"
(cd "$T83_ORD/app" && SIDRA_HOME="$T83_ORD_HOME" "$ABS_SIDRA_83" check >/dev/null 2>"$T83_ORD_COLD")
(cd "$T83_ORD/app" && SIDRA_HOME="$T83_ORD_HOME" "$ABS_SIDRA_83" check --no-cache >/dev/null 2>"$T83_ORD_NC")
if ! cmp -s "$T83_ORD_COLD" "$T83_ORD_NC"; then
    echo "FAIL [p23_cold_warn_order]: cold check warning order/columns differed from --no-cache" >&2
    diff -u "$T83_ORD_NC" "$T83_ORD_COLD" >&2 || true
    exit 1
fi

# 83k. Root type-alias change altering expanded instance target invalidates Layer 2 package hash
T83_ALI="$T83_ROOT/alias_inst"
mkdir -p "$T83_ALI/dep/src" "$T83_ALI/app/src"
cat > "$T83_ALI/dep/sidra.toml" << 'EOF'
name = "adep"
version = "0.1.0"
EOF
cat > "$T83_ALI/dep/src/lib.sdr" << 'EOF'
pub concept Marker a { def mark(x: a): Int }
pub def idInt(x: Int): Int = x
EOF
cat > "$T83_ALI/app/sidra.toml" << 'EOF'
name = "aapp"
version = "0.1.0"
entry = "src/main.sdr"
[deps]
adep = { path = "../dep" }
EOF
cat > "$T83_ALI/app/src/main.sdr" << 'EOF'
use adep.lib.{Marker, mark, idInt}
data First { v: Int }
data Second { v: Int }
type Chosen = First
instance Marker Chosen { def mark(_x) = 1 }
def main(): Void = { let _ = idInt(mark(First { v: 1 })); () }
EOF
(cd "$T83_ALI/app" && SIDRA_HOME="$T83_HOME" "$ABS_SIDRA_83" check >/dev/null 2>&1)
cat > "$T83_ALI/app/src/main.sdr" << 'EOF'
use adep.lib.{Marker, mark, idInt}
data First { v: Int }
data Second { v: Int }
type Chosen = Second
instance Marker Chosen { def mark(_x) = 1 }
def main(): Void = { let _ = idInt(mark(Second { v: 2 })); () }
EOF
T83_ALI_ERR="$T83_ROOT/ali.err"
(cd "$T83_ALI/app" && SIDRA_HOME="$T83_HOME" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_83" check >/dev/null 2>"$T83_ALI_ERR")
if ! grep -q "meta_pkg_hit=0 " "$T83_ALI_ERR"; then
    echo "FAIL [p23_alias_instance_fp]: changing type alias target of instance must invalidate Layer 2, got: $(cat "$T83_ALI_ERR")" >&2
    exit 1
fi

# 83l. 1-byte payload corruption inside cached warning text fails SHA-256 integrity check and recomputes
T83_COR_HOME="$T83_ROOT/cor_home"
mkdir -p "$T83_COR_HOME"
(cd "$T83_ORD/app" && SIDRA_HOME="$T83_COR_HOME" "$ABS_SIDRA_83" check >/dev/null 2>&1)
for T83_CF in "$T83_COR_HOME/cache/build/proj/sdrmeta"/chk_*.sdrmeta; do
    sed 's/deprecated/deprecateX/' "$T83_CF" > "$T83_CF.mut" && mv "$T83_CF.mut" "$T83_CF"
done
T83_COR_ERR="$T83_ROOT/cor.err"
(cd "$T83_ORD/app" && SIDRA_HOME="$T83_COR_HOME" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_83" check >/dev/null 2>"$T83_COR_ERR")
if grep -q "deprecateX" "$T83_COR_ERR" || ! grep -q "check=miss " "$T83_COR_ERR"; then
    echo "FAIL [p23_payload_sha256_integrity]: 1-byte payload corruption was not rejected: $(cat "$T83_COR_ERR")" >&2
    exit 1
fi

# 83m. Real entry file literally named `<check-pkg>` must still be hashed and invalidated on edit
if [ "$IS_WIN" -eq 0 ]; then
    T83_SYN="$T83_ROOT/syn_name"
    mkdir -p "$T83_SYN"
    cat > "$T83_SYN/<check-pkg>" << 'EOF'
def main(): Void = ()
EOF
    (cd "$T83_SYN" && SIDRA_HOME="$T83_HOME" "$ABS_SIDRA_83" check "<check-pkg>" >/dev/null 2>&1)
    cat > "$T83_SYN/<check-pkg>" << 'EOF'
def main(): Int = "broken"
EOF
    if (cd "$T83_SYN" && SIDRA_HOME="$T83_HOME" "$ABS_SIDRA_83" check "<check-pkg>" >/dev/null 2>&1); then
        echo "FAIL [p23_literal_check_pkg_filename]: real file named <check-pkg> must not bypass content hashing" >&2
        exit 1
    fi
fi

# 83n. Mutating conceptClean header flag in pkg_*.sdrmeta fails payload SHA-256 integrity check
T83_HDR_HOME="$T83_ROOT/hdr_home"
mkdir -p "$T83_HDR_HOME"
(cd "$T83_PUR/app" && SIDRA_HOME="$T83_HDR_HOME" "$ABS_SIDRA_83" check >/dev/null 2>&1)
for T83_PF in "$T83_HDR_HOME/cache/build/proj/sdrmeta"/pkg_*.sdrmeta; do
    awk -F '\t' 'BEGIN{OFS="\t"} NR==1{$4=($4=="1"?"0":"1")} {print}' "$T83_PF" > "$T83_PF.mut" && mv "$T83_PF.mut" "$T83_PF"
done
printf '\n// trigger layer2 lookup\n' >> "$T83_PUR/app/src/main.sdr"
T83_HDR_ERR="$T83_ROOT/hdr.err"
(cd "$T83_PUR/app" && SIDRA_HOME="$T83_HDR_HOME" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_83" check >/dev/null 2>"$T83_HDR_ERR")
if ! grep -q "meta_pkg_hit=0 " "$T83_HDR_ERR"; then
    echo "FAIL [p23_pkg_header_sha256]: mutating conceptClean header flag must fail integrity check: $(cat "$T83_HDR_ERR")" >&2
    exit 1
fi

# 83o. Symlink retargeting to SIDRA_HOME/cache/p with identical bytes invalidates Layer 1 diagnostic classification
if [ "$IS_WIN" -eq 0 ]; then
    T83_SYM="$T83_ROOT/sym_diag"
    T83_SYM_HOME="$T83_ROOT/sym_home"
    mkdir -p "$T83_SYM/local_dir" "$T83_SYM_HOME/cache/p/fake_pkg"
    cat > "$T83_SYM/local_dir/entry.sdr" << 'EOF'
def main(): Void = { let _ = intToI64(1); () }
EOF
    cp "$T83_SYM/local_dir/entry.sdr" "$T83_SYM_HOME/cache/p/fake_pkg/entry.sdr"
    ln -s "$T83_SYM/local_dir/entry.sdr" "$T83_SYM/link.sdr"
    T83_SYM1="$T83_ROOT/sym1.err"
    (cd "$T83_SYM" && SIDRA_HOME="$T83_SYM_HOME" "$ABS_SIDRA_83" check link.sdr >/dev/null 2>"$T83_SYM1")
    if ! grep -q "warning\[deprecated\]" "$T83_SYM1"; then
        echo "FAIL [p23_sym_initial_warn]: expected deprecation warning for local symlink target" >&2
        exit 1
    fi
    ln -sf "$T83_SYM_HOME/cache/p/fake_pkg/entry.sdr" "$T83_SYM/link.sdr"
    T83_SYM2="$T83_ROOT/sym2.err"
    T83_SYM2_NC="$T83_ROOT/sym2_nc.err"
    (cd "$T83_SYM" && SIDRA_HOME="$T83_SYM_HOME" "$ABS_SIDRA_83" check link.sdr >/dev/null 2>"$T83_SYM2")
    (cd "$T83_SYM" && SIDRA_HOME="$T83_SYM_HOME" "$ABS_SIDRA_83" check --no-cache link.sdr >/dev/null 2>"$T83_SYM2_NC")
    if ! cmp -s "$T83_SYM2" "$T83_SYM2_NC"; then
        echo "FAIL [p23_sym_cache_p_retarget]: symlink retargeting to cache/p with identical bytes must match --no-cache" >&2
        diff -u "$T83_SYM2_NC" "$T83_SYM2" >&2 || true
        exit 1
    fi
fi

# 83p. Unused-result warning type variable naming is deterministic across cold, Layer 2 warm-edit, and --no-cache
T83_UR="$T83_ROOT/unused_res_var"
T83_UR_HOME="$T83_ROOT/ur_home"
mkdir -p "$T83_UR/dep/src" "$T83_UR/app/src" "$T83_UR_HOME"
cat > "$T83_UR/dep/sidra.toml" << 'EOF'
name = "urdep"
version = "0.1.0"
EOF
cat > "$T83_UR/dep/src/lib.sdr" << 'EOF'
pub def inc(x: Int): Int = x + 1
EOF
cat > "$T83_UR/app/sidra.toml" << 'EOF'
name = "urapp"
version = "0.1.0"
entry = "src/main.sdr"
[deps]
urdep = { path = "../dep" }
EOF
cat > "$T83_UR/app/src/main.sdr" << 'EOF'
use std.result.Ok
use urdep.lib.inc
def main(): Void = {
    let res = Ok(inc(1));
    ()
}
EOF
(cd "$T83_UR/app" && SIDRA_HOME="$T83_UR_HOME" "$ABS_SIDRA_83" check >/dev/null 2>&1)
printf '\n// warm edit\n' >> "$T83_UR/app/src/main.sdr"
T83_UR_WARM="$T83_ROOT/ur_warm.err"
T83_UR_NC="$T83_ROOT/ur_nc.err"
(cd "$T83_UR/app" && SIDRA_HOME="$T83_UR_HOME" "$ABS_SIDRA_83" check >/dev/null 2>"$T83_UR_WARM")
(cd "$T83_UR/app" && SIDRA_HOME="$T83_UR_HOME" "$ABS_SIDRA_83" check --no-cache >/dev/null 2>"$T83_UR_NC")
if ! grep -q "warning\[unused-result\]" "$T83_UR_WARM" || ! cmp -s "$T83_UR_WARM" "$T83_UR_NC"; then
    echo "FAIL [p23_unused_result_stable_tvar]: unused-result warning differed between Layer 2 warm-edit and --no-cache" >&2
    diff -u "$T83_UR_NC" "$T83_UR_WARM" >&2 || true
    exit 1
fi

# sidra cache clean --proj cleans sdrmeta cache cleanly
T83_CLEAN="$(SIDRA_HOME="$T83_HOME" "$ABS_SIDRA_83" cache clean --proj)"
if ! printf '%s\n' "$T83_CLEAN" | grep -q "Cleaned "; then
    echo "FAIL [p23_cache_clean]: expected sidra cache clean --proj to clean sdrmeta files, got: $T83_CLEAN" >&2
    exit 1
fi
echo "PASS [p23_sdrmeta_cache]: Layer 1/2 .sdrmeta cache, negative probes, pkgName key, purity preservation, warning order parity, expanded instance fp & integrity checksum verified"
PASS=$((PASS + 1))

# 84. P3.1 parallel wave frontend determinism, fast string equality (`@__sdr_str_eq_len`), memcmp collision guard & leaf-loop hashString parity
T84_ROOT="$TMP_DIR/p31_parallel_frontend"
rm -rf "$T84_ROOT"
mkdir -p "$T84_ROOT/proj/src" "$T84_ROOT/errproj/src" "$T84_ROOT/memcmp_proj/src"
ABS_SIDRA_84="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT_84="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"

# 84a. Multi-module wave determinism: SIDRA_JOBS=1 vs SIDRA_JOBS=4 must emit byte-for-byte identical LLVM IR & check output
cat > "$T84_ROOT/proj/sidra.toml" << 'EOF'
name = "p31_det"
version = "0.1.0"
entry = "src/main.sdr"
EOF
for k in 1 2 3 4 5 6 7 8; do
cat > "$T84_ROOT/proj/src/m${k}.sdr" << EOF
use std.hash.hash
use std.map.{Map, mapNew, mapInsert, mapGet}
use std.option.{Option, Some, None}
pub def f${k}(s: String): Int = {
    let m: Map String Int = mapNew();
    mapInsert(m, "alpha", ${k});
    mapInsert(m, "beta_${k}", hash(s) & 1023);
    match mapGet(m, s) {
        Some(v) -> v,
        None -> if (s == "alpha") 99 else if (s != "") ${k} + 1 else 0,
    }
}
EOF
done
cat > "$T84_ROOT/proj/src/main.sdr" << 'EOF'
use std.str.intToStr
use m1.f1
use m2.f2
use m3.f3
use m4.f4
use m5.f5
use m6.f6
use m7.f7
use m8.f8
def main(): Void = {
    let s1 = "alpha";
    let s2 = "al" + "pha";
    let ok = (s1 == s1) && (s1 == s2) && !(s1 != s2) && ("" == "") && !("" == s1) && !("ab" == "abc");
    if (!ok) panic("string eq failed");
    let total = f1(s2) + f2("beta_2") + f3("missing") + f4("") + f5("alpha") + f6("x") + f7("y") + f8("z");
    printLn(intToStr(total))
}
EOF
(cd "$T84_ROOT/proj" && SIDRA_JOBS=1 "$ABS_SIDRA_84" build --emit-llvm --release --no-cache -o "$T84_ROOT/ir_j1.ll")
(cd "$T84_ROOT/proj" && SIDRA_JOBS=4 "$ABS_SIDRA_84" build --emit-llvm --release --no-cache -o "$T84_ROOT/ir_j4.ll")
if ! cmp -s "$T84_ROOT/ir_j1.ll" "$T84_ROOT/ir_j4.ll"; then
    echo "FAIL [p31_wave_ir_determinism]: SIDRA_JOBS=1 and SIDRA_JOBS=4 produced different LLVM IR" >&2
    diff -u "$T84_ROOT/ir_j1.ll" "$T84_ROOT/ir_j4.ll" | head -n 40 >&2 || true
    exit 1
fi
if ! grep -q "define internal i1 @__sdr_str_eq_len" "$T84_ROOT/ir_j4.ll"; then
    echo "FAIL [p31_str_eq_helper]: expected internal @__sdr_str_eq_len helper in emitted IR" >&2
    exit 1
fi
(cd "$T84_ROOT/proj" && SIDRA_JOBS=4 "$ABS_SIDRA_84" build --release --no-cache --runtime "$ABS_RT_84" -o "$T84_ROOT/p31_det_bin")
T84_OUT="$("$T84_ROOT/p31_det_bin")"
if [ -z "$T84_OUT" ]; then
    echo "FAIL [p31_det_run]: empty output from p31_det_bin" >&2
    exit 1
fi

# 84b. Deterministic parse-error ordering under parallel wave parsing (multiple broken files in same wave)
cat > "$T84_ROOT/errproj/sidra.toml" << 'EOF'
name = "p31_err"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$T84_ROOT/errproj/src/a_bad.sdr" << 'EOF'
pub def brokenA(): Int = 1 +
EOF
cat > "$T84_ROOT/errproj/src/b_bad.sdr" << 'EOF'
pub def brokenB(): Int = @@@
EOF
cat > "$T84_ROOT/errproj/src/main.sdr" << 'EOF'
use a_bad.brokenA
use b_bad.brokenB
def main(): Void = { let _ = brokenA() + brokenB(); () }
EOF
set +e
(cd "$T84_ROOT/errproj" && SIDRA_JOBS=1 "$ABS_SIDRA_84" check --no-cache >"$T84_ROOT/err_j1.out" 2>"$T84_ROOT/err_j1.err")
RC_E1=$?
(cd "$T84_ROOT/errproj" && SIDRA_JOBS=4 "$ABS_SIDRA_84" check --no-cache >"$T84_ROOT/err_j4.out" 2>"$T84_ROOT/err_j4.err")
RC_E4=$?
set -e
if [ "$RC_E1" -eq 0 ] || [ "$RC_E4" -eq 0 ] || ! cmp -s "$T84_ROOT/err_j1.err" "$T84_ROOT/err_j4.err"; then
    echo "FAIL [p31_wave_err_determinism]: parallel wave error differed from SIDRA_JOBS=1" >&2
    diff -u "$T84_ROOT/err_j1.err" "$T84_ROOT/err_j4.err" >&2 || true
    exit 1
fi

# 84c. User `extern "memcmp"` import AND `pub extern "memcmp"` C-export collision guards (multi-CGU & --single-cgu)
cat > "$T84_ROOT/memcmp_proj/src/main.sdr" << 'EOF'
extern "memcmp" def rawMemcmp(a: Ptr, b: Ptr, n: Int): Int32
def main(): Void = {
    let a = "hello";
    let b = "hel" + "lo";
    if (!(a == b) || a == "world") panic("memcmp guard eq failed");
    printLn("1")
}
EOF
"$ABS_SIDRA_84" "$T84_ROOT/memcmp_proj/src/main.sdr" --release --no-cache --runtime "$ABS_RT_84" -o "$T84_ROOT/p31_memcmp_bin"
T84_MC_OUT="$("$T84_ROOT/p31_memcmp_bin")"
if [ "$T84_MC_OUT" != "1" ]; then
    echo "FAIL [p31_memcmp_guard]: expected 1, got '$T84_MC_OUT'" >&2
    exit 1
fi
mkdir -p "$T84_ROOT/memcmp_exp/src"
cat > "$T84_ROOT/memcmp_exp/sidra.toml" << 'EOF'
name = "p31_memcmp_exp"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$T84_ROOT/memcmp_exp/src/capi.sdr" << 'EOF'
pub extern "memcmp" def compareViaC(a: Int, b: Int): Int = a - b
EOF
cat > "$T84_ROOT/memcmp_exp/src/main.sdr" << 'EOF'
use capi.compareViaC
def main(): Void = {
    if (compareViaC(7, 3) != 4) panic("c export failed");
    printLn("ok")
}
EOF
(cd "$T84_ROOT/memcmp_exp" && "$ABS_SIDRA_84" build --release --no-cache --runtime "$ABS_RT_84" -o "$T84_ROOT/p31_mcexp_multi")
(cd "$T84_ROOT/memcmp_exp" && "$ABS_SIDRA_84" build --release --single-cgu --no-cache --runtime "$ABS_RT_84" -o "$T84_ROOT/p31_mcexp_single")

# 84e. Arbitrary user while loop with strLen/strByteAt retains GC safepoint poll, and >4096B hashString matches FNV-1a across chunks
cat > "$T84_ROOT/str_loop_sp.sdr" << 'EOF'
use std.hash.hash
use std.bytes.{bytesNew, bytesPushByte, bytesToString}
def countA(s: String, limit: Int): Int = {
    let i = cell 0;
    let c = cell 0;
    while (@i < limit && @i < strLen(s)) {
        if (strByteAt(s, @i) == 97) c <- @c + 1;
        i <- @i + 1
    };
    @c
}
def refHash(s: String): Int = {
    let n = strLen(s);
    let h = cell (-2128831035);
    let i = cell 0;
    while (@i < n) {
        h <- (@h ^ strByteAt(s, @i)) * 16777619;
        i <- @i + 1
    };
    let h1 = (@h ^ (@h >>> 16)) * 73244475;
    let h2 = (h1 ^ (h1 >>> 16)) * 73244475;
    (h2 ^ (h2 >>> 16)) & 2147483647
}
def main(): Void = {
    let b = bytesNew();
    let i = cell 0;
    while (@i < 5000) {
        bytesPushByte(b, 97 + (@i % 26));
        i <- @i + 1
    };
    let big = bytesToString(b);
    if (hash(big) != refHash(big)) panic("big string hash mismatch");
    if (hash("") != refHash("")) panic("empty hash mismatch");
    if (countA("abaca", 5) != 3) panic("countA mismatch");
    printLn("ok")
}
EOF
"$ABS_SIDRA_84" "$T84_ROOT/str_loop_sp.sdr" --emit-llvm --release --no-cache -o "$T84_ROOT/str_loop_sp.ll"
if ! awk '/^define .*@countA\(/{f=1} f{print} f && /^}$/{exit}' "$T84_ROOT/str_loop_sp.ll" | grep -q "gc_safepoint_slow"; then
    echo "FAIL [p31_str_loop_safepoint]: countA while loop lost GC safepoint poll" >&2
    exit 1
fi
if ! grep -q "call i64 @__sdr_str_hash_len(" "$T84_ROOT/str_loop_sp.ll"; then
    echo "FAIL [p31_builtin_hash_callsite]: expected genuine builtin std.hash.hashString to lower to @__sdr_str_hash_len" >&2
    exit 1
fi
"$ABS_SIDRA_84" "$T84_ROOT/str_loop_sp.sdr" --release --no-cache --runtime "$ABS_RT_84" -o "$T84_ROOT/str_loop_sp_bin"
if [ "$("$T84_ROOT/str_loop_sp_bin")" != "ok" ]; then
    echo "FAIL [p31_big_hash_run]: unexpected output from str_loop_sp_bin" >&2
    exit 1
fi

# 84f. User package named `std` defining `hash.hashString` must NOT be mis-specialized to builtin `@__sdr_str_hash_len`
mkdir -p "$T84_ROOT/custom_std/hash" "$T84_ROOT/custom_app"
cat > "$T84_ROOT/custom_std/hash.sdr" << 'EOF'
pub def hashString(s: String): Int = {
    let i = cell 0;
    let n = cell 0;
    while (@i < strLen(s)) {
        if (strByteAt(s, @i) >= 0) n <- @n + 1;
        i <- @i + 1
    };
    12345 + @n
}
EOF
cat > "$T84_ROOT/custom_app/main.sdr" << 'EOF'
use std.str.intToStr
use custom.hash.hashString
def main(): Void = printLn(intToStr(hashString("abc")))
EOF
for mode in "--dev" "--release"; do
    for cgu in "" "--single-cgu"; do
        "$ABS_SIDRA_84" "$T84_ROOT/custom_app/main.sdr" --pkg "std=$T84_ROOT/custom_std" --dep "custom=std" $mode $cgu --no-cache --runtime "$ABS_RT_84" -o "$T84_ROOT/custom_std_bin"
        T84_CS_OUT="$("$T84_ROOT/custom_std_bin")"
        if [ "$T84_CS_OUT" != "12348" ]; then
            echo "FAIL [p31_custom_std_hash_provenance] ($mode $cgu): expected 12348, got '$T84_CS_OUT'" >&2
            exit 1
        fi
    done
done

# 84d. Purity check fast-path guard: bare `old(x)`, first-class `old`, bare `forall`, and impure `requires` must all still be rejected
cat > "$T84_ROOT/bare_old.sdr" << 'EOF'
def badOld(x: Int): Int = old(x)
def main(): Void = { let _ = badOld(1); () }
EOF
if "$ABS_SIDRA_84" check --no-cache "$T84_ROOT/bare_old.sdr" >/dev/null 2>&1; then
    echo "FAIL [p31_purity_old_guard]: bare old(x) outside ensures should fail check" >&2
    exit 1
fi
cat > "$T84_ROOT/bare_old_val.sdr" << 'EOF'
def badOldVal(): Void = { let _ = old; () }
def main(): Void = badOldVal()
EOF
if "$ABS_SIDRA_84" check --no-cache "$T84_ROOT/bare_old_val.sdr" >/dev/null 2>&1; then
    echo "FAIL [p31_purity_old_val_guard]: first-class old outside ensures should fail check" >&2
    exit 1
fi
cat > "$T84_ROOT/bare_forall.sdr" << 'EOF'
def badForall(): Bool = forall (x: Int) -> x == x
def main(): Void = { let _ = badForall(); () }
EOF
if "$ABS_SIDRA_84" check --no-cache "$T84_ROOT/bare_forall.sdr" >/dev/null 2>&1; then
    echo "FAIL [p31_purity_forall_guard]: bare forall outside spec should fail check" >&2
    exit 1
fi
cat > "$T84_ROOT/impure_req.sdr" << 'EOF'
def sideEffect(): Bool = { printLn("hi"); true }
def badReq(x: Int): Int requires sideEffect() = x
def main(): Void = { let _ = badReq(1); () }
EOF
if "$ABS_SIDRA_84" check --no-cache "$T84_ROOT/impure_req.sdr" >/dev/null 2>&1; then
    echo "FAIL [p31_purity_impure_req_guard]: impure function in requires should fail check" >&2
    exit 1
fi
echo "PASS [p31_parallel_frontend_intern]: wave-parallel IR/error determinism, internal @__sdr_str_eq_len, memcmp collision guard, purity fast-path guard & leaf-loop string hashing verified"
PASS=$((PASS + 1))

# 85. P3.2: Direct-SSA IR compaction, zero-disk pipe-to-clang, and --dev layout-only escape parity
T85_ROOT="$TMP_DIR/t85_p32"
mkdir -p "$T85_ROOT/proj/src" "$T85_ROOT/cache"
ABS_SIDRA_85="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT_85="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"

# 85a. Direct-SSA omits entry allocas when !debug, preserves allocas + DILocalVariable under -g,
# and preserves exact semantics for params, lets, pattern bindings, closures & self-recursive closures
cat > "$T85_ROOT/ssa_prog.sdr" << 'EOF'
use std.str.intToStr
use std.option.{Option, Some, None}

data PairBox { PairBox(Int, Int) }
data Tree { Leaf(Int), Branch(Tree, Tree) }
data Cyc { Cyc(Cyc) }

def ssaLeaf(a: Int, b: Int): Int = {
    let x = a + b;
    let y = x * 3;
    match PairBox(x, y) {
        PairBox(p, q) -> p + q,
    }
}

def makeRecAdder(base: Int): (Int -> Int) = {
    let go = (n: Int) -> if (n <= 0) base else n + go(n - 1);
    go
}

def sumTree(t: Tree): Int = match t {
    Leaf(v) -> v,
    Branch(l, r) -> sumTree(l) + sumTree(r),
}

def optVal(o: Option Int): Int = match o {
    Some(v) -> v,
    None -> -1,
}

def main(): Void = {
    let r1 = ssaLeaf(4, 5);
    let f = makeRecAdder(10);
    let r2 = f(5);
    let g = (k: Int) -> {
        let h = (m: Int) -> if (m <= 0) k else m * 2 + h(m - 1);
        h(4)
    };
    let r3 = g(7);
    let t = Branch(Branch(Leaf(3), Leaf(4)), Leaf(5));
    let r4 = sumTree(t) + optVal(Some(8)) + optVal(None);
    printLn(intToStr(r1) + "|" + intToStr(r2) + "|" + intToStr(r3) + "|" + intToStr(r4))
}
EOF
"$ABS_SIDRA_85" "$T85_ROOT/ssa_prog.sdr" --emit-llvm --dev --no-cache -o "$T85_ROOT/ssa_nodbg.ll"
"$ABS_SIDRA_85" "$T85_ROOT/ssa_prog.sdr" --emit-llvm --dev -g --no-cache -o "$T85_ROOT/ssa_dbg.ll"
if awk '/^define .*@ssaLeaf\(/{f=1} f{print} f && /^}$/{exit}' "$T85_ROOT/ssa_nodbg.ll" | grep -q "alloca "; then
    echo "FAIL [p32_direct_ssa_no_alloca]: expected @ssaLeaf without -g to emit zero allocas" >&2
    exit 1
fi
if ! awk '/^define .*@ssaLeaf\(/{f=1} f{print} f && /^}$/{exit}' "$T85_ROOT/ssa_dbg.ll" | grep -q "alloca "; then
    echo "FAIL [p32_debug_keeps_alloca]: expected @ssaLeaf with -g to preserve entry allocas for LLDB" >&2
    exit 1
fi
if ! grep -q "DILocalVariable(" "$T85_ROOT/ssa_dbg.ll"; then
    echo "FAIL [p32_debug_metadata]: expected DILocalVariable metadata under -g" >&2
    exit 1
fi
for mode in "--dev" "--release" "--dev -g"; do
    "$ABS_SIDRA_85" "$T85_ROOT/ssa_prog.sdr" $mode --no-cache --runtime "$ABS_RT_85" -o "$T85_ROOT/ssa_bin"
    T85_OUT="$("$T85_ROOT/ssa_bin")"
    if [ "$T85_OUT" != "36|25|27|19" ]; then
        echo "FAIL [p32_ssa_parity] ($mode): expected 36|25|27|19, got '$T85_OUT'" >&2
        exit 1
    fi
done

# 85c. --release -g preserves Phase 2 escape analysis (fn-stack / scope-let) while --dev uses layout-only escape
if [ -f "tests/scope_alloc.sdr" ]; then
    "$ABS_SIDRA_85" tests/scope_alloc.sdr --release -g --dump-core "$T85_ROOT/scope_rel_g.core" -e -o "$T85_ROOT/scope_rel_g.ll"
    if ! grep -q "fn-stack" "$T85_ROOT/scope_rel_g.core" || ! grep -q "scope-let" "$T85_ROOT/scope_rel_g.core"; then
        echo "FAIL [p32_release_debug_keeps_escape]: expected --release -g to preserve Phase 2 escape metadata" >&2
        exit 1
    fi
    "$ABS_SIDRA_85" tests/scope_alloc.sdr --dev --dump-core "$T85_ROOT/scope_dev.core" -e -o "$T85_ROOT/scope_dev.ll"
    if grep -q "fn-stack" "$T85_ROOT/scope_dev.core" || grep -q "scope-let" "$T85_ROOT/scope_dev.core"; then
        echo "FAIL [p32_dev_layout_only_escape]: expected --dev to skip Phase 2 fn-stack/scope-let metadata" >&2
        exit 1
    fi
fi

# 85b. Zero-disk pipe-to-clang: verify stdin IR delivery via CC wrapper, zero temp files, and early-exit EPIPE cleanup
cat > "$T85_ROOT/proj/sidra.toml" << 'EOF'
name = "p32_pipe"
version = "0.1.0"
entry = "src/main.sdr"
EOF
for k in 1 2 3 4; do
    cat > "$T85_ROOT/proj/src/m${k}.sdr" << EOF
pub def f${k}a(x: Int): Int = x + ${k}
pub def f${k}b(x: Int): Int = f${k}a(x) * 2
pub def f${k}c(x: Int): Int = f${k}b(x) + 3
pub def f${k}d(x: Int): Int = f${k}c(x) - 1
pub def f${k}e(x: Int): Int = f${k}d(x) + ${k}
EOF
done
cat > "$T85_ROOT/proj/src/main.sdr" << 'EOF'
use std.str.intToStr
use m1.f1e
use m2.f2e
use m3.f3e
use m4.f4e
def main(): Void = printLn(intToStr(f1e(10) + f2e(10) + f3e(10) + f4e(10)))
EOF
if [ -z "$EXE_EXT" ]; then
    T85_PIPE_LOG="$T85_ROOT/pipe_hits.log"
    cat > "$T85_ROOT/check_pipe_cc.sh" << EOF
#!/bin/sh
prev=""
saw_xir=0
saw_stdin=0
for arg in "\$@"; do
    case "\$arg" in
        *.ll) echo "UNEXPECTED_LL_FILE:\$arg" >&2; exit 99 ;;
    esac
    if [ "\$prev" = "-x" ] && [ "\$arg" = "ir" ]; then saw_xir=1; fi
    if [ "\$saw_xir" = "1" ] && [ "\$arg" = "-" ]; then saw_stdin=1; fi
    prev="\$arg"
done
if [ "\$saw_xir" = "1" ]; then
    if [ "\$saw_stdin" != "1" ]; then
        echo "MISSING_STDIN_DASH" >&2
        exit 98
    fi
    ir_tmp="$T85_ROOT/stdin_\$\$.ll"
    cat > "\$ir_tmp"
    if ! grep -q "define " "\$ir_tmp"; then
        rm -f "\$ir_tmp"
        echo "EMPTY_STDIN_IR" >&2
        exit 97
    fi
    echo "STDIN_OK" >> "$T85_PIPE_LOG"
    "$CC" "\$@" < "\$ir_tmp"
    rc=\$?
    rm -f "\$ir_tmp"
    exit \$rc
fi
exec "$CC" "\$@"
EOF
    chmod +x "$T85_ROOT/check_pipe_cc.sh"
    (cd "$T85_ROOT/proj" && SIDRA_HOME="$T85_ROOT/home" CC="$T85_ROOT/check_pipe_cc.sh" "$ABS_SIDRA_85" build --dev --runtime "$ABS_RT_85" -o "$T85_ROOT/pipe_dev_bin")
    if [ "$("$T85_ROOT/pipe_dev_bin")" != "118" ]; then
        echo "FAIL [p32_pipe_dev_run]: expected 118" >&2
        exit 1
    fi
    if [ ! -s "$T85_PIPE_LOG" ]; then
        echo "FAIL [p32_pipe_stdin_proof]: CC wrapper never observed '-x ir -' with stdin IR" >&2
        exit 1
    fi
else
    (cd "$T85_ROOT/proj" && SIDRA_HOME="$T85_ROOT/home" "$ABS_SIDRA_85" build --dev --runtime "$ABS_RT_85" -o "$T85_ROOT/pipe_dev_bin")
    if [ "$("$T85_ROOT/pipe_dev_bin")" != "118" ]; then
        echo "FAIL [p32_pipe_dev_run]: expected 118" >&2
        exit 1
    fi
fi
(cd "$T85_ROOT/proj" && SIDRA_HOME="$T85_ROOT/home" "$ABS_SIDRA_85" build --release --runtime "$ABS_RT_85" -o "$T85_ROOT/pipe_rel_bin")
if [ "$("$T85_ROOT/pipe_rel_bin")" != "118" ]; then
    echo "FAIL [p32_pipe_rel_run]: expected 118" >&2
    exit 1
fi
T85_LEFTOVER="$(find "$T85_ROOT/home" "$T85_ROOT/proj" \( -name '*.tmp*.ll' -o -name '*.tmp.*.o' \) 2>/dev/null || true)"
if [ -n "$T85_LEFTOVER" ]; then
    echo "FAIL [p32_pipe_zero_tmp]: unexpected temp files left in cache: $T85_LEFTOVER" >&2
    exit 1
fi
# Early-exit CC wrapper: writes partial .o and exits 23 without reading stdin; verifies EPIPE handling, exit code relay & cleanup
if [ -z "$EXE_EXT" ]; then
    cat > "$T85_ROOT/fail_cc.sh" << 'EOF'
#!/bin/sh
prev=""
for arg in "$@"; do
    if [ "$prev" = "-o" ]; then
        printf 'partial' > "$arg"
    fi
    prev="$arg"
done
exit 23
EOF
    chmod +x "$T85_ROOT/fail_cc.sh"
    mkdir -p "$T85_ROOT/fail_home"
    set +e
    T85_FAIL_ERR="$(cd "$T85_ROOT/proj" && SIDRA_HOME="$T85_ROOT/fail_home" CC="$T85_ROOT/fail_cc.sh" "$ABS_SIDRA_85" build --dev --no-cache --runtime "$ABS_RT_85" -o "$T85_ROOT/pipe_fail_bin" 2>&1)"
    T85_FAIL_RC=$?
    set -e
    if [ "$T85_FAIL_RC" -eq 0 ] || [ "$T85_FAIL_RC" -eq 141 ] || ! printf '%s' "$T85_FAIL_ERR" | grep -q "exit 23"; then
        echo "FAIL [p32_pipe_epipe]: expected non-zero failure reporting 'exit 23', got rc=$T85_FAIL_RC err=$T85_FAIL_ERR" >&2
        exit 1
    fi
    T85_FAIL_LEFTOVER="$(find "$T85_ROOT/fail_home" "$T85_ROOT/proj" \( -name '*.tmp*.ll' -o -name '*.tmp.*.o' \) 2>/dev/null || true)"
    if [ -n "$T85_FAIL_LEFTOVER" ]; then
        echo "FAIL [p32_pipe_fail_cleanup]: temp files left after CC failure: $T85_FAIL_LEFTOVER" >&2
        exit 1
    fi
fi
echo "PASS [p32_direct_ssa_pipe_dev_escape]: Direct-SSA IR compaction, -g debug allocas, zero-disk pipe-to-clang & --dev layout-only escape verified"
PASS=$((PASS + 1))

# 86. P3.3: Build-path typed-def `.sdrbuild` cache (package + intra-package module) & pre-emit structural CGU `.ref` cache
T86_ROOT="$TMP_DIR/t86_p33"
mkdir -p "$T86_ROOT/pkgA/src" "$T86_ROOT/pkgB/src" "$T86_ROOT/app/src" "$T86_ROOT/home"
ABS_SIDRA_86="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT_86="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"

cat > "$T86_ROOT/pkgA/sidra.toml" << 'EOF'
name = "pkga"
version = "0.1.0"
EOF
cat > "$T86_ROOT/pkgA/src/lib.sdr" << 'EOF'
pub data CellBox a { slot: Cell a, bias: Int }
pub verified def readBox(b: CellBox a): a = @b.slot
pub def boxVal(b: CellBox Int): Int = readBox(b) + b.bias
pub def negZeroSign(): Int = {
    let nz: Float = -0.0;
    if (floatToBits64(nz) < 0) 1 else 0
}
pub def f32Val(): Int = f32ToInt(2.5f32 * 4.0f32)
EOF

cat > "$T86_ROOT/pkgB/sidra.toml" << 'EOF'
name = "pkgb"
version = "0.1.0"
[deps]
pkga = { path = "../pkgA" }
EOF
cat > "$T86_ROOT/pkgB/src/mid.sdr" << 'EOF'
use pkga.lib.{CellBox, boxVal}
pub def computeB(x: Int): Int = {
    let b = CellBox { slot: cell x, bias: 10 };
    boxVal(b) * 2
}
EOF

cat > "$T86_ROOT/app/sidra.toml" << 'EOF'
name = "p33_app"
version = "0.1.0"
entry = "src/main.sdr"
[deps]
pkga = { path = "../pkgA" }
pkgb = { path = "../pkgB" }
EOF
cat > "$T86_ROOT/app/src/target1.sdr" << 'EOF'
pub def pickVal(): Int = 100
EOF
cat > "$T86_ROOT/app/src/target2.sdr" << 'EOF'
pub def pickVal(): Int = 200
EOF
cat > "$T86_ROOT/app/src/reexp.sdr" << 'EOF'
pub use target1.pickVal
EOF
cat > "$T86_ROOT/app/src/consumer.sdr" << 'EOF'
use reexp.pickVal
pub def readPicked(): Int = pickVal() + 1
pub def padC1(x: Int): Int = x + 1
pub def padC2(x: Int): Int = padC1(x) + 2
pub def padC3(x: Int): Int = padC2(x) + 3
pub def padC4(x: Int): Int = padC3(x) + 4
EOF
cat > "$T86_ROOT/app/src/priv_unann.sdr" << 'EOF'
def helperPriv(x) = x + 5
pub def fromPrivUnann(n: Int): Int = helperPriv(n)
pub def padP1(x: Int): Int = x + 1
pub def padP2(x: Int): Int = padP1(x) + 2
pub def padP3(x: Int): Int = padP2(x) + 3
pub def padP4(x: Int): Int = padP3(x) + 4
EOF
cat > "$T86_ROOT/app/src/main.sdr" << 'EOF'
use std.str.intToStr
use pkga.lib.{negZeroSign, f32Val}
use pkgb.mid.computeB
use consumer.{readPicked, padC4}
use priv_unann.{fromPrivUnann, padP4}
def main(): Void = {
    let bump = 0;
    printLn(
        intToStr(computeB(5) + bump) + "|" + intToStr(negZeroSign()) + "|" + intToStr(f32Val())
        + "|" + intToStr(readPicked()) + "|" + intToStr(fromPrivUnann(7))
        + "|" + intToStr(padC4(1) + padP4(1))
    )
}
EOF

# 86a. Cold build populates .sdrbuild & cgu_s_*.ref; 1-line edit hits pkg + sibling mods + pre-emit CGUs
(cd "$T86_ROOT/app" && SIDRA_HOME="$T86_ROOT/home" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/app_dev_bin" 2>"$T86_ROOT/cold_dev.stats")
assert_eq "p33_cold_dev_run" "30|1|10|101|12|22" "$("$T86_ROOT/app_dev_bin")"
"$PYTHON" -c 'import pathlib, sys; p = pathlib.Path(sys.argv[1]); p.write_text(p.read_text().replace("let bump = 0;", "let bump = 7;"))' "$T86_ROOT/app/src/main.sdr"
(cd "$T86_ROOT/app" && SIDRA_HOME="$T86_ROOT/home" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/app_dev_bin" 2>"$T86_ROOT/warm_dev.stats")
assert_eq "p33_warm_dev_run" "37|1|10|101|12|22" "$("$T86_ROOT/app_dev_bin")"
if ! grep -q "build_pkg_hit=3 build_pkg_miss=0" "$T86_ROOT/warm_dev.stats"; then
    echo "FAIL [p33_pkg_cache_hit]: expected build_pkg_hit=3, got: $(cat "$T86_ROOT/warm_dev.stats")" >&2
    exit 1
fi
if ! grep -q "build_mod_hit=3 build_mod_miss=1" "$T86_ROOT/warm_dev.stats"; then
    echo "FAIL [p33_mod_cache_hit]: expected build_mod_hit=3 build_mod_miss=1, got: $(cat "$T86_ROOT/warm_dev.stats")" >&2
    exit 1
fi
if ! grep -Eq "cgu_pre_hit=[1-9]" "$T86_ROOT/warm_dev.stats"; then
    echo "FAIL [p33_cgu_pre_hit]: expected cgu_pre_hit>=1, got: $(cat "$T86_ROOT/warm_dev.stats")" >&2
    exit 1
fi
# Release parity using warm build cache
(cd "$T86_ROOT/app" && SIDRA_HOME="$T86_ROOT/home" "$ABS_SIDRA_86" build --release --runtime "$ABS_RT_86" -o "$T86_ROOT/app_rel_bin")
assert_eq "p33_warm_rel_run" "37|1|10|101|12|22" "$("$T86_ROOT/app_rel_bin")"

# 86b. Soundness invalidation: re-export swap in reexp.sdr (without touching consumer.sdr) & upstream pkgA edit
cat > "$T86_ROOT/app/src/reexp.sdr" << 'EOF'
pub use target2.pickVal
EOF
(cd "$T86_ROOT/app" && SIDRA_HOME="$T86_ROOT/home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/app_dev_bin")
assert_eq "p33_reexport_invalidation" "37|1|10|201|12|22" "$("$T86_ROOT/app_dev_bin")"

"$PYTHON" -c 'import pathlib, sys; p = pathlib.Path(sys.argv[1]); p.write_text(p.read_text().replace("bias: 10", "bias: 20"))' "$T86_ROOT/pkgB/src/mid.sdr"
(cd "$T86_ROOT/app" && SIDRA_HOME="$T86_ROOT/home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/app_dev_bin")
assert_eq "p33_upstream_pkg_invalidation" "57|1|10|201|12|22" "$("$T86_ROOT/app_dev_bin")"

# 86c. Resilience (split per fallback path):
# Reset cgu cache dir and do one clean --dev build so every .ref/.o belongs to this exact build.
rm -rf "$T86_ROOT/home/cache/build/cgu" "$T86_ROOT/app_dev_bin"
(cd "$T86_ROOT/app" && SIDRA_HOME="$T86_ROOT/home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/app_dev_bin")
assert_eq "p33_clean_cgu_seed" "57|1|10|201|12|22" "$("$T86_ROOT/app_dev_bin")"
# (1) Corrupt ONLY 1 active cgu_s_*.ref -> rebuild misses pre-emit for 1 CGU but reuses existing .o (cgu_miss=0)
T86_ONE_REF="$(ls "$T86_ROOT/home/cache/build/cgu/"cgu_s_*.ref 2>/dev/null | head -n1)"
if [ -z "$T86_ONE_REF" ]; then
    echo "FAIL [p33_ref_exists]: expected at least one cgu_s_*.ref file" >&2
    exit 1
fi
T86_ONE_OBJ="$(awk -F '\t' '{print $3}' "$T86_ONE_REF")"
if [ -z "$T86_ONE_OBJ" ] || [ ! -f "$T86_ROOT/home/cache/build/cgu/$T86_ONE_OBJ" ]; then
    echo "FAIL [p33_ref_obj_exists]: expected valid .o referenced by $T86_ONE_REF, got '$T86_ONE_OBJ'" >&2
    exit 1
fi
printf '#cgu-ref-v1\tbad\t../escape.o\t0000\n' > "$T86_ONE_REF"
rm -f "$T86_ROOT/app_dev_bin"
(cd "$T86_ROOT/app" && SIDRA_HOME="$T86_ROOT/home" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/app_dev_bin" 2>"$T86_ROOT/corrupt_ref.stats")
assert_eq "p33_corrupt_ref_recovery" "57|1|10|201|12|22" "$("$T86_ROOT/app_dev_bin")"
if ! grep -q "cgu_miss=0" "$T86_ROOT/corrupt_ref.stats"; then
    echo "FAIL [p33_corrupt_ref_reuses_obj]: expected cgu_miss=0 after corrupting only .ref, got: $(cat "$T86_ROOT/corrupt_ref.stats")" >&2
    exit 1
fi
# (2) Delete ONLY 1 active .o referenced by that .ref -> rebuild recompiles exactly 1 CGU (cgu_miss=1)
rm -f "$T86_ROOT/home/cache/build/cgu/$T86_ONE_OBJ" "$T86_ROOT/app_dev_bin"
(cd "$T86_ROOT/app" && SIDRA_HOME="$T86_ROOT/home" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/app_dev_bin" 2>"$T86_ROOT/missing_obj.stats")
assert_eq "p33_missing_obj_recovery" "57|1|10|201|12|22" "$("$T86_ROOT/app_dev_bin")"
if ! grep -q "cgu_miss=1" "$T86_ROOT/missing_obj.stats"; then
    echo "FAIL [p33_missing_obj_recompiles_one]: expected cgu_miss=1 after deleting one .o, got: $(cat "$T86_ROOT/missing_obj.stats")" >&2
    exit 1
fi
# (3) Corrupt .sdrbuild and .sdrpub with truncated / malformed payload -> rebuild recovers cleanly
for bf in "$T86_ROOT/home/cache/build/proj/sdrbuild/"*.sdrbuild "$T86_ROOT/home/cache/build/proj/sdrbuild/"*.sdrpub; do
    [ -f "$bf" ] && printf 'CORRUPTED_TRUNCATED' > "$bf"
done
rm -f "$T86_ROOT/app_dev_bin"
(cd "$T86_ROOT/app" && SIDRA_HOME="$T86_ROOT/home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/app_dev_bin")
assert_eq "p33_corrupt_sdrbuild_recovery" "57|1|10|201|12|22" "$("$T86_ROOT/app_dev_bin")"

# 86d. Blocker 1 regression: newly inferred generic constraint (`x + x` on `pub def ident(x: a): a`) invalidates sibling caller
mkdir -p "$T86_ROOT/gen_proj/src" "$T86_ROOT/gen_home"
cat > "$T86_ROOT/gen_proj/sidra.toml" << 'EOF'
name = "p33_gen_constraint"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$T86_ROOT/gen_proj/src/mod_a.sdr" << 'EOF'
pub def ident(x: a): a = x
EOF
cat > "$T86_ROOT/gen_proj/src/mod_b.sdr" << 'EOF'
use mod_a.ident
pub def callBool(): Bool = ident(true)
EOF
cat > "$T86_ROOT/gen_proj/src/main.sdr" << 'EOF'
use mod_b.callBool
def main(): Void = if (callBool()) printLn("ok") else printLn("no")
EOF
(cd "$T86_ROOT/gen_proj" && SIDRA_HOME="$T86_ROOT/gen_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/gen_bin")
assert_eq "p33_gen_constraint_init" "ok" "$("$T86_ROOT/gen_bin")"
cat > "$T86_ROOT/gen_proj/src/mod_a.sdr" << 'EOF'
pub def ident(x: a): a = x + x
EOF
set +e
T86_GEN_ERR="$(cd "$T86_ROOT/gen_proj" && SIDRA_HOME="$T86_ROOT/gen_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/gen_bin" 2>&1)"
T86_GEN_RC=$?
set -e
if [ "$T86_GEN_RC" -eq 0 ] || ! printf '%s' "$T86_GEN_ERR" | grep -q "No instance of 'Add'"; then
    echo "FAIL [p33_gen_constraint_invalidation]: expected Add constraint error on warm build, got rc=$T86_GEN_RC err=$T86_GEN_ERR" >&2
    exit 1
fi

# 86e. Blocker 2 regression: `assert(forall ...)` purity error when callee becomes impure on warm build
mkdir -p "$T86_ROOT/pur_proj/src" "$T86_ROOT/pur_home"
cat > "$T86_ROOT/pur_proj/sidra.toml" << 'EOF'
name = "p33_quant_purity"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$T86_ROOT/pur_proj/src/mod_a.sdr" << 'EOF'
pub def good(x: Int): Bool = x >= 0 || x < 0
EOF
cat > "$T86_ROOT/pur_proj/src/mod_b.sdr" << 'EOF'
use mod_a.good
pub def checkProp(): Void = {
    assert(forall (i: Int) -> good(i));
    ()
}
EOF
cat > "$T86_ROOT/pur_proj/src/main.sdr" << 'EOF'
use mod_b.checkProp
def main(): Void = { checkProp(); printLn("pure") }
EOF
(cd "$T86_ROOT/pur_proj" && SIDRA_HOME="$T86_ROOT/pur_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/pur_bin")
assert_eq "p33_quant_purity_init" "pure" "$("$T86_ROOT/pur_bin")"
cat > "$T86_ROOT/pur_proj/src/mod_a.sdr" << 'EOF'
pub def good(x: Int): Bool = { printLn("impure"); x >= 0 || x < 0 }
EOF
set +e
T86_PUR_ERR="$(cd "$T86_ROOT/pur_proj" && SIDRA_HOME="$T86_ROOT/pur_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/pur_bin" 2>&1)"
T86_PUR_RC=$?
set -e
if [ "$T86_PUR_RC" -eq 0 ] || ! printf '%s' "$T86_PUR_ERR" | grep -q "Purity error"; then
    echo "FAIL [p33_quant_purity_invalidation]: expected Purity error on warm build, got rc=$T86_PUR_RC err=$T86_PUR_ERR" >&2
    exit 1
fi

# 86f. R2 Blocker 1 regression: forward-referenced private helper backfilling constraint onto pub def
mkdir -p "$T86_ROOT/fwd_proj/src" "$T86_ROOT/fwd_home"
cat > "$T86_ROOT/fwd_proj/sidra.toml" << 'EOF'
name = "p33_fwd_backfill"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$T86_ROOT/fwd_proj/src/ops.sdr" << 'EOF'
pub def ident(x: a): a = helper(x)
def helper(x: a): a = x
EOF
cat > "$T86_ROOT/fwd_proj/src/caller.sdr" << 'EOF'
use ops.ident
pub def callBool(): Bool = ident(true)
EOF
cat > "$T86_ROOT/fwd_proj/src/main.sdr" << 'EOF'
use caller.callBool
def main(): Void = if (callBool()) printLn("yes") else printLn("no")
EOF
(cd "$T86_ROOT/fwd_proj" && SIDRA_HOME="$T86_ROOT/fwd_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/fwd_bin")
assert_eq "p33_fwd_backfill_init" "yes" "$("$T86_ROOT/fwd_bin")"
cat > "$T86_ROOT/fwd_proj/src/ops.sdr" << 'EOF'
pub def ident(x: a): a = helper(x)
def helper(x: a): a = x + x
EOF
set +e
T86_FWD_ERR="$(cd "$T86_ROOT/fwd_proj" && SIDRA_HOME="$T86_ROOT/fwd_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/fwd_bin" 2>&1)"
T86_FWD_RC=$?
set -e
if [ "$T86_FWD_RC" -eq 0 ] || ! printf '%s' "$T86_FWD_ERR" | grep -q "No instance of 'Add'"; then
    echo "FAIL [p33_fwd_backfill_invalidation]: expected Add constraint error on warm build, got rc=$T86_FWD_RC err=$T86_FWD_ERR" >&2
    exit 1
fi

# 86g. R2 Blocker 2 regression: instanceless concept default method containing assert(forall ...)
mkdir -p "$T86_ROOT/cdef_proj/src" "$T86_ROOT/cdef_home"
cat > "$T86_ROOT/cdef_proj/sidra.toml" << 'EOF'
name = "p33_concept_default_quant"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$T86_ROOT/cdef_proj/src/pred.sdr" << 'EOF'
pub def good(x: Int): Bool = x >= 0 || x < 0
EOF
cat > "$T86_ROOT/cdef_proj/src/law.sdr" << 'EOF'
use pred.good
pub concept Law a {
    def check(_: a): Void = {
        assert(forall (i: Int) -> good(i));
        ()
    }
}
EOF
cat > "$T86_ROOT/cdef_proj/src/main.sdr" << 'EOF'
use law.Law
def main(): Void = printLn("ok")
EOF
(cd "$T86_ROOT/cdef_proj" && SIDRA_HOME="$T86_ROOT/cdef_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/cdef_bin")
assert_eq "p33_concept_default_quant_init" "ok" "$("$T86_ROOT/cdef_bin")"
cat > "$T86_ROOT/cdef_proj/src/pred.sdr" << 'EOF'
pub def good(x: Int): Bool = { printLn("impure"); x >= 0 || x < 0 }
EOF
set +e
T86_CDEF_ERR="$(cd "$T86_ROOT/cdef_proj" && SIDRA_HOME="$T86_ROOT/cdef_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/cdef_bin" 2>&1)"
T86_CDEF_RC=$?
set -e
if [ "$T86_CDEF_RC" -eq 0 ] || ! printf '%s' "$T86_CDEF_ERR" | grep -q "Purity error"; then
    echo "FAIL [p33_concept_default_quant_invalidation]: expected Purity error on warm build, got rc=$T86_CDEF_RC err=$T86_CDEF_ERR" >&2
    exit 1
fi

# 86h. R2 Blocker 3 regression: ExAbs -> non-ExAbs topVal reclassification invalidating wrapper purity summary
mkdir -p "$T86_ROOT/tval_proj/src" "$T86_ROOT/tval_home"
cat > "$T86_ROOT/tval_proj/sidra.toml" << 'EOF'
name = "p33_topval_purity"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$T86_ROOT/tval_proj/src/pred.sdr" << 'EOF'
pub def good: Int -> Bool = x -> x >= 0 || x < 0
EOF
cat > "$T86_ROOT/tval_proj/src/api.sdr" << 'EOF'
use pred.good
pub def wrapper(x: Int): Bool = good(x)
EOF
cat > "$T86_ROOT/tval_proj/src/main.sdr" << 'EOF'
use api.wrapper
def main(): Void = {
    assert(forall (i: Int) -> wrapper(i));
    printLn("ok")
}
EOF
(cd "$T86_ROOT/tval_proj" && SIDRA_HOME="$T86_ROOT/tval_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/tval_bin")
assert_eq "p33_topval_purity_init" "ok" "$("$T86_ROOT/tval_bin")"
cat > "$T86_ROOT/tval_proj/src/pred.sdr" << 'EOF'
pub def good: Int -> Bool = if (true) (x -> x >= 0 || x < 0) else (x -> x >= 0 || x < 0)
EOF
set +e
T86_TVAL_ERR="$(cd "$T86_ROOT/tval_proj" && SIDRA_HOME="$T86_ROOT/tval_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/tval_bin" 2>&1)"
T86_TVAL_RC=$?
set -e
if [ "$T86_TVAL_RC" -eq 0 ] || ! printf '%s' "$T86_TVAL_ERR" | grep -q "Purity error"; then
    echo "FAIL [p33_topval_purity_invalidation]: expected Purity error on warm build, got rc=$T86_TVAL_RC err=$T86_TVAL_ERR" >&2
    exit 1
fi

# 86i. R3 Blocker 1 regression: external package referencing bare entry-module def (`hidden()`) must not reuse stale .sdrbuild
mkdir -p "$T86_ROOT/bare_pkg/src" "$T86_ROOT/bare_app/src" "$T86_ROOT/bare_home"
cat > "$T86_ROOT/bare_pkg/sidra.toml" << 'EOF'
name = "barepkg"
version = "0.1.0"
EOF
cat > "$T86_ROOT/bare_pkg/src/lib.sdr" << 'EOF'
pub data One { One }
pub data Two { Two }
pub concept Num a {
    def num(x: a): Int
}
instance Num One {
    def num(_) = 11
}
instance Num Two {
    def num(_) = 22
}
pub def run(): Int = num(hidden())
EOF
cat > "$T86_ROOT/bare_app/sidra.toml" << 'EOF'
name = "bare_app"
version = "0.1.0"
entry = "src/main.sdr"

[deps]
barepkg = { path = "../bare_pkg" }
EOF
cat > "$T86_ROOT/bare_app/src/main.sdr" << 'EOF'
use std.str.intToStr
use barepkg.lib.{One, Two, run}
def hidden(): One = One
def main(): Void = printLn(intToStr(run()))
EOF
(cd "$T86_ROOT/bare_app" && SIDRA_HOME="$T86_ROOT/bare_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/bare_bin")
assert_eq "p33_bare_pkg_extref_init" "11" "$("$T86_ROOT/bare_bin")"
cat > "$T86_ROOT/bare_app/src/main.sdr" << 'EOF'
use std.str.intToStr
use barepkg.lib.{One, Two, run}
def hidden(): Two = Two
def main(): Void = printLn(intToStr(run()))
EOF
(cd "$T86_ROOT/bare_app" && SIDRA_HOME="$T86_ROOT/bare_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/bare_bin")
assert_eq "p33_bare_pkg_extref_edit" "22" "$("$T86_ROOT/bare_bin")"

# 86j. R3 Blocker 2 regression: private entry-module def (`def hidden`) gaining implicit constraint invalidates sibling module
mkdir -p "$T86_ROOT/priv_proj/src" "$T86_ROOT/priv_home"
cat > "$T86_ROOT/priv_proj/sidra.toml" << 'EOF'
name = "p33_priv_entry"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$T86_ROOT/priv_proj/src/client.sdr" << 'EOF'
pub def run(x: Bool): Bool = hidden(x)
EOF
cat > "$T86_ROOT/priv_proj/src/main.sdr" << 'EOF'
use client.run
def hidden(x: a): a = x
def main(): Void = if (run(true)) printLn("yes") else printLn("no")
EOF
(cd "$T86_ROOT/priv_proj" && SIDRA_HOME="$T86_ROOT/priv_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/priv_bin")
assert_eq "p33_priv_entry_init" "yes" "$("$T86_ROOT/priv_bin")"
cat > "$T86_ROOT/priv_proj/src/main.sdr" << 'EOF'
use client.run
def hidden(x: a): a = x + x
def main(): Void = if (run(true)) printLn("yes") else printLn("no")
EOF
set +e
T86_PRIV_ERR="$(cd "$T86_ROOT/priv_proj" && SIDRA_HOME="$T86_ROOT/priv_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/priv_bin" 2>&1)"
T86_PRIV_RC=$?
set -e
if [ "$T86_PRIV_RC" -eq 0 ] || ! printf '%s' "$T86_PRIV_ERR" | grep -q "No instance of 'Add'"; then
    echo "FAIL [p33_priv_entry_invalidation]: expected Add constraint error on warm build, got rc=$T86_PRIV_RC err=$T86_PRIV_ERR" >&2
    exit 1
fi

# 86k. R3 Major regression: partial-hit error falls back to full uncached inference so diagnostic matches cold build
mkdir -p "$T86_ROOT/diag_proj/src" "$T86_ROOT/diag_home"
cat > "$T86_ROOT/diag_proj/sidra.toml" << 'EOF'
name = "p33_diag_parity"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$T86_ROOT/diag_proj/src/prov.sdr" << 'EOF'
pub def ident(x: a): a = x
EOF
cat > "$T86_ROOT/diag_proj/src/use_prov.sdr" << 'EOF'
use prov.ident
pub def firstCall(): Bool = ident(true)
pub def secondCall(): Void = { assert(true); ident(()) }
EOF
cat > "$T86_ROOT/diag_proj/src/main.sdr" << 'EOF'
use use_prov.{firstCall, secondCall}
def main(): Void = { secondCall(); if (firstCall()) printLn("ok") else printLn("no") }
EOF
(cd "$T86_ROOT/diag_proj" && SIDRA_HOME="$T86_ROOT/diag_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/diag_bin")
assert_eq "p33_diag_parity_init" "ok" "$("$T86_ROOT/diag_bin")"
cat > "$T86_ROOT/diag_proj/src/prov.sdr" << 'EOF'
pub def ident(x: a): a = x + x
EOF
set +e
T86_DIAG_WARM="$(cd "$T86_ROOT/diag_proj" && SIDRA_HOME="$T86_ROOT/diag_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/diag_bin" 2>&1)"
T86_DIAG_WARM_RC=$?
T86_DIAG_COLD="$(cd "$T86_ROOT/diag_proj" && SIDRA_HOME="$T86_ROOT/diag_home" "$ABS_SIDRA_86" build --dev --no-cache --runtime "$ABS_RT_86" -o "$T86_ROOT/diag_bin" 2>&1)"
T86_DIAG_COLD_RC=$?
set -e
if [ "$T86_DIAG_WARM_RC" -eq 0 ] || [ "$T86_DIAG_WARM" != "$T86_DIAG_COLD" ]; then
    echo "FAIL [p33_diag_parity]: expected warm diagnostic to match cold diagnostic exactly! warm_rc=$T86_DIAG_WARM_RC cold_rc=$T86_DIAG_COLD_RC" >&2
    echo "WARM: $T86_DIAG_WARM" >&2
    echo "COLD: $T86_DIAG_COLD" >&2
    exit 1
fi

# 86l. R4 Blocker 1a regression: package using untyped field inference (`x -> x.amount`) must not reuse stale bpkg when field moves across entry structs
mkdir -p "$T86_ROOT/fld_pkg/src" "$T86_ROOT/fld_app/src" "$T86_ROOT/fld_home"
cat > "$T86_ROOT/fld_pkg/sidra.toml" << 'EOF'
name = "fldpkg"
version = "0.1.0"
EOF
cat > "$T86_ROOT/fld_pkg/src/lib.sdr" << 'EOF'
pub concept Select a {
    def pick(f: a -> Int): Int
}
pub def run(): Int = pick(x -> x.amount)
EOF
cat > "$T86_ROOT/fld_app/sidra.toml" << 'EOF'
name = "fld_app"
version = "0.1.0"
entry = "src/main.sdr"

[deps]
fldpkg = { path = "../fld_pkg" }
EOF
cat > "$T86_ROOT/fld_app/src/main.sdr" << 'EOF'
use std.str.intToStr
use fldpkg.lib.{Select, run}
pub data A { amount: Int }
pub data B { other: Int }
instance Select A {
    def pick(_) = 11
}
instance Select B {
    def pick(_) = 22
}
def main(): Void = printLn(intToStr(run()))
EOF
(cd "$T86_ROOT/fld_app" && SIDRA_HOME="$T86_ROOT/fld_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/fld_bin")
assert_eq "p33_field_infer_pkg_init" "11" "$("$T86_ROOT/fld_bin")"
cat > "$T86_ROOT/fld_app/src/main.sdr" << 'EOF'
use std.str.intToStr
use fldpkg.lib.{Select, run}
pub data A { other: Int }
pub data B { amount: Int }
instance Select A {
    def pick(_) = 11
}
instance Select B {
    def pick(_) = 22
}
def main(): Void = printLn(intToStr(run()))
EOF
(cd "$T86_ROOT/fld_app" && SIDRA_HOME="$T86_ROOT/fld_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/fld_bin")
assert_eq "p33_field_infer_pkg_moved" "22" "$("$T86_ROOT/fld_bin")"

# 86m. R4 Blocker 1b regression: adding a colliding struct field in entry module triggers ambiguity error on warm build
mkdir -p "$T86_ROOT/amb_pkg/src" "$T86_ROOT/amb_app/src" "$T86_ROOT/amb_home"
cat > "$T86_ROOT/amb_pkg/sidra.toml" << 'EOF'
name = "ambpkg"
version = "0.1.0"
EOF
cat > "$T86_ROOT/amb_pkg/src/lib.sdr" << 'EOF'
pub data P { amount: Int }
pub def run(): Int = {
    let f = (x -> x.amount);
    f(P { amount: 7 })
}
EOF
cat > "$T86_ROOT/amb_app/sidra.toml" << 'EOF'
name = "amb_app"
version = "0.1.0"
entry = "src/main.sdr"

[deps]
ambpkg = { path = "../amb_pkg" }
EOF
cat > "$T86_ROOT/amb_app/src/main.sdr" << 'EOF'
use std.str.intToStr
use ambpkg.lib.run
def main(): Void = printLn(intToStr(run()))
EOF
(cd "$T86_ROOT/amb_app" && SIDRA_HOME="$T86_ROOT/amb_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/amb_bin")
assert_eq "p33_field_ambig_pkg_init" "7" "$("$T86_ROOT/amb_bin")"
cat > "$T86_ROOT/amb_app/src/main.sdr" << 'EOF'
use std.str.intToStr
use ambpkg.lib.run
pub data M { amount: Int }
def main(): Void = printLn(intToStr(run()))
EOF
set +e
T86_AMB_WARM="$(cd "$T86_ROOT/amb_app" && SIDRA_HOME="$T86_ROOT/amb_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/amb_bin" 2>&1)"
T86_AMB_WARM_RC=$?
T86_AMB_COLD="$(cd "$T86_ROOT/amb_app" && SIDRA_HOME="$T86_ROOT/amb_home" "$ABS_SIDRA_86" build --dev --no-cache --runtime "$ABS_RT_86" -o "$T86_ROOT/amb_bin" 2>&1)"
T86_AMB_COLD_RC=$?
set -e
if [ "$T86_AMB_WARM_RC" -eq 0 ] || [ "$T86_AMB_WARM" != "$T86_AMB_COLD" ]; then
    echo "FAIL [p33_field_ambig_pkg_parity]: expected non-zero field ambiguity matching cold build! warm_rc=$T86_AMB_WARM_RC cold_rc=$T86_AMB_COLD_RC" >&2
    echo "WARM: $T86_AMB_WARM" >&2
    echo "COLD: $T86_AMB_COLD" >&2
    exit 1
fi

# 86n. R4 Blocker 2 regression: skipped forward-referenced def keeps cold-build monomorphic placeholder timing
mkdir -p "$T86_ROOT/fwdph_proj/src" "$T86_ROOT/fwdph_home"
cat > "$T86_ROOT/fwdph_proj/sidra.toml" << 'EOF'
name = "p33_fwd_ph"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$T86_ROOT/fwdph_proj/src/client.sdr" << 'EOF'
pub def run(): Bool = true
EOF
cat > "$T86_ROOT/fwdph_proj/src/main.sdr" << 'EOF'
use client.run
def hidden(x: a): a = x
def main(): Void = if (run()) printLn("yes") else printLn("no")
EOF
(cd "$T86_ROOT/fwdph_proj" && SIDRA_HOME="$T86_ROOT/fwdph_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/fwdph_bin")
assert_eq "p33_fwd_ph_init" "yes" "$("$T86_ROOT/fwdph_bin")"
cat > "$T86_ROOT/fwdph_proj/src/client.sdr" << 'EOF'
pub def run(): Bool = { let _ = hidden(1); hidden(true) }
EOF
set +e
T86_FWDPH_WARM="$(cd "$T86_ROOT/fwdph_proj" && SIDRA_HOME="$T86_ROOT/fwdph_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/fwdph_bin" 2>&1)"
T86_FWDPH_WARM_RC=$?
T86_FWDPH_COLD="$(cd "$T86_ROOT/fwdph_proj" && SIDRA_HOME="$T86_ROOT/fwdph_home" "$ABS_SIDRA_86" build --dev --no-cache --runtime "$ABS_RT_86" -o "$T86_ROOT/fwdph_bin" 2>&1)"
T86_FWDPH_COLD_RC=$?
set -e
if [ "$T86_FWDPH_WARM_RC" -eq 0 ] || [ "$T86_FWDPH_WARM" != "$T86_FWDPH_COLD" ]; then
    echo "FAIL [p33_fwd_ph_invalidation]: expected warm error to match cold error! warm_rc=$T86_FWDPH_WARM_RC cold_rc=$T86_FWDPH_COLD_RC" >&2
    echo "WARM: $T86_FWDPH_WARM" >&2
    echo "COLD: $T86_FWDPH_COLD" >&2
    exit 1
fi

# 86o. R5 Blocker 1a regression: external ADT field type change reachable via FunDep (`Fetch Int Payload`) invalidates bpkg
mkdir -p "$T86_ROOT/fd_pkg/src" "$T86_ROOT/fd_app/src" "$T86_ROOT/fd_home"
cat > "$T86_ROOT/fd_pkg/sidra.toml" << 'EOF'
name = "fdpkg"
version = "0.1.0"
EOF
cat > "$T86_ROOT/fd_pkg/src/lib.sdr" << 'EOF'
pub data One { One }
pub data Two { Two }
pub concept Fetch a b | a -> b {
    def get(k: a): b
}
pub concept Rank a {
    def rank(x: a): Int
}
instance Rank One {
    def rank(_) = 11
}
instance Rank Two {
    def rank(_) = 22
}
pub def run(): Int = rank(get(0).amount)
EOF
cat > "$T86_ROOT/fd_app/sidra.toml" << 'EOF'
name = "fd_app"
version = "0.1.0"
entry = "src/main.sdr"

[deps]
fdpkg = { path = "../fd_pkg" }
EOF
cat > "$T86_ROOT/fd_app/src/main.sdr" << 'EOF'
use std.str.intToStr
use fdpkg.lib.{One, Two, Fetch, run}
pub data Payload { amount: One }
instance Fetch Int Payload {
    def get(_) = Payload { amount: One }
}
def main(): Void = printLn(intToStr(run()))
EOF
(cd "$T86_ROOT/fd_app" && SIDRA_HOME="$T86_ROOT/fd_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/fd_bin")
assert_eq "p33_fundep_adt_field_init" "11" "$("$T86_ROOT/fd_bin")"
cat > "$T86_ROOT/fd_app/src/main.sdr" << 'EOF'
use std.str.intToStr
use fdpkg.lib.{One, Two, Fetch, run}
pub data Payload { amount: Two }
instance Fetch Int Payload {
    def get(_) = Payload { amount: Two }
}
def main(): Void = printLn(intToStr(run()))
EOF
(cd "$T86_ROOT/fd_app" && SIDRA_HOME="$T86_ROOT/fd_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/fd_bin")
assert_eq "p33_fundep_adt_field_edit" "22" "$("$T86_ROOT/fd_bin")"

# 86p. R5 Blocker 1b regression: external ADT field changing from Int to Cell Int invalidates bpkg Send constraint check
mkdir -p "$T86_ROOT/snd_pkg/src" "$T86_ROOT/snd_app/src" "$T86_ROOT/snd_home"
cat > "$T86_ROOT/snd_pkg/sidra.toml" << 'EOF'
name = "sndpkg"
version = "0.1.0"
EOF
cat > "$T86_ROOT/snd_pkg/src/lib.sdr" << 'EOF'
pub concept Fetch a b | a -> b {
    def get(k: a): b
}
pub def (Send a) => label: a -> Int = _ -> 11
pub def run(): Int = label(get(0))
EOF
cat > "$T86_ROOT/snd_app/sidra.toml" << 'EOF'
name = "snd_app"
version = "0.1.0"
entry = "src/main.sdr"

[deps]
sndpkg = { path = "../snd_pkg" }
EOF
cat > "$T86_ROOT/snd_app/src/main.sdr" << 'EOF'
use std.str.intToStr
use sndpkg.lib.{Fetch, run}
pub data Payload { value: Int }
instance Fetch Int Payload {
    def get(_) = Payload { value: 1 }
}
def main(): Void = printLn(intToStr(run()))
EOF
(cd "$T86_ROOT/snd_app" && SIDRA_HOME="$T86_ROOT/snd_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/snd_bin")
assert_eq "p33_fundep_adt_send_init" "11" "$("$T86_ROOT/snd_bin")"
cat > "$T86_ROOT/snd_app/src/main.sdr" << 'EOF'
use std.str.intToStr
use sndpkg.lib.{Fetch, run}
pub data Payload { value: Cell Int }
instance Fetch Int Payload {
    def get(_) = Payload { value: cell 1 }
}
def main(): Void = printLn(intToStr(run()))
EOF
set +e
T86_SND_WARM="$(cd "$T86_ROOT/snd_app" && SIDRA_HOME="$T86_ROOT/snd_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/snd_bin" 2>&1)"
T86_SND_WARM_RC=$?
T86_SND_COLD="$(cd "$T86_ROOT/snd_app" && SIDRA_HOME="$T86_ROOT/snd_home" "$ABS_SIDRA_86" build --dev --no-cache --runtime "$ABS_RT_86" -o "$T86_ROOT/snd_bin" 2>&1)"
T86_SND_COLD_RC=$?
set -e
if [ "$T86_SND_WARM_RC" -eq 0 ] || [ "$T86_SND_WARM" != "$T86_SND_COLD" ]; then
    echo "FAIL [p33_fundep_adt_send_invalidation]: expected Send error matching cold build! warm_rc=$T86_SND_WARM_RC cold_rc=$T86_SND_COLD_RC" >&2
    echo "WARM: $T86_SND_WARM" >&2
    echo "COLD: $T86_SND_COLD" >&2
    exit 1
fi

# 86q. R6 Blocker regression: entry-module taintedTopSet change (`def n: Int = 0` -> `{ let tmp = cell 0; @tmp }`) invalidates bpkg
mkdir -p "$T86_ROOT/tnt_pkg/src" "$T86_ROOT/tnt_app/src" "$T86_ROOT/tnt_home"
cat > "$T86_ROOT/tnt_pkg/sidra.toml" << 'EOF'
name = "tntpkg"
version = "0.1.0"
EOF
cat > "$T86_ROOT/tnt_pkg/src/lib.sdr" << 'EOF'
pub def (Send a) => label: a -> Int = _ -> 1
pub def run(n: Int): Int = label(() -> n)
EOF
cat > "$T86_ROOT/tnt_app/sidra.toml" << 'EOF'
name = "tnt_app"
version = "0.1.0"
entry = "src/main.sdr"

[deps]
tntpkg = { path = "../tnt_pkg" }
EOF
cat > "$T86_ROOT/tnt_app/src/main.sdr" << 'EOF'
use tntpkg.lib.run
def n: Int = 0
def main(): Void = if (run(n) == 1) printLn("ok") else printLn("no")
EOF
(cd "$T86_ROOT/tnt_app" && SIDRA_HOME="$T86_ROOT/tnt_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/tnt_bin")
assert_eq "p33_pkg_taint_init" "ok" "$("$T86_ROOT/tnt_bin")"
cat > "$T86_ROOT/tnt_app/src/main.sdr" << 'EOF'
use tntpkg.lib.run
def n: Int = { let tmp = cell 0; @tmp }
def main(): Void = if (run(n) == 1) printLn("ok") else printLn("no")
EOF
set +e
T86_TNT_WARM="$(cd "$T86_ROOT/tnt_app" && SIDRA_HOME="$T86_ROOT/tnt_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/tnt_bin" 2>&1)"
T86_TNT_WARM_RC=$?
T86_TNT_COLD="$(cd "$T86_ROOT/tnt_app" && SIDRA_HOME="$T86_ROOT/tnt_home" "$ABS_SIDRA_86" build --dev --no-cache --runtime "$ABS_RT_86" -o "$T86_ROOT/tnt_bin" 2>&1)"
T86_TNT_COLD_RC=$?
set -e
if [ "$T86_TNT_WARM_RC" -eq 0 ] || [ "$T86_TNT_WARM" != "$T86_TNT_COLD" ]; then
    echo "FAIL [p33_pkg_taint_invalidation]: expected non-Send error matching cold build! warm_rc=$T86_TNT_WARM_RC cold_rc=$T86_TNT_COLD_RC" >&2
    echo "WARM: $T86_TNT_WARM" >&2
    echo "COLD: $T86_TNT_COLD" >&2
    exit 1
fi

# 86r. R7 Blocker 1 regression: package leaking named type var into ctx.subst.tsNamed (`let _pin: a = 1i32`) must not cache/lose binding
mkdir -p "$T86_ROOT/ntv_pkg/src" "$T86_ROOT/ntv_app/src" "$T86_ROOT/ntv_home"
cat > "$T86_ROOT/ntv_pkg/sidra.toml" << 'EOF'
name = "ntvpkg"
version = "0.1.0"
EOF
cat > "$T86_ROOT/ntv_pkg/src/lib.sdr" << 'EOF'
pub def seedType(): Int = {
    let _pin: pinTy = 1i32;
    0
}
EOF
cat > "$T86_ROOT/ntv_app/sidra.toml" << 'EOF'
name = "ntv_app"
version = "0.1.0"
entry = "src/main.sdr"

[deps]
ntvpkg = { path = "../ntv_pkg" }
EOF
cat > "$T86_ROOT/ntv_app/src/main.sdr" << 'EOF'
use std.str.intToStr
use ntvpkg.lib.seedType
pub concept Rank r {
    def rank(x: r): Int
}
instance Rank Int32 {
    def rank(_) = 32
}
instance Rank Int {
    def rank(_) = 64
}
def main(): Void = {
    let _ = seedType();
    let stamp: pinTy = 7;
    printLn(intToStr(rank(stamp)))
}
EOF
(cd "$T86_ROOT/ntv_app" && SIDRA_HOME="$T86_ROOT/ntv_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/ntv_bin")
assert_eq "p33_named_tyvar_pkg_init" "32" "$("$T86_ROOT/ntv_bin")"
"$PYTHON" -c 'import pathlib, sys; p = pathlib.Path(sys.argv[1]); p.write_text(p.read_text().replace("= 7;", "= 8;"))' "$T86_ROOT/ntv_app/src/main.sdr"
(cd "$T86_ROOT/ntv_app" && SIDRA_HOME="$T86_ROOT/ntv_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/ntv_bin")
assert_eq "p33_named_tyvar_pkg_warm" "32" "$("$T86_ROOT/ntv_bin")"

# 86s. R7 Blocker 2 regression: same-package module changing leaked named tyvar (`1i32` -> `1i64`) invalidates entry module
mkdir -p "$T86_ROOT/ntvm_app/src" "$T86_ROOT/ntvm_home"
cat > "$T86_ROOT/ntvm_app/sidra.toml" << 'EOF'
name = "ntvm_app"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$T86_ROOT/ntvm_app/src/seed.sdr" << 'EOF'
pub def seedType(): Int = {
    let _pin: pinTy = 1i32;
    0
}
EOF
cat > "$T86_ROOT/ntvm_app/src/main.sdr" << 'EOF'
use std.str.intToStr
use seed.seedType
pub concept Rank r {
    def rank(x: r): Int
}
instance Rank Int32 {
    def rank(_) = 32
}
instance Rank Int {
    def rank(_) = 64
}
def main(): Void = {
    let _ = seedType();
    let stamp: pinTy = 8;
    printLn(intToStr(rank(stamp)))
}
EOF
(cd "$T86_ROOT/ntvm_app" && SIDRA_HOME="$T86_ROOT/ntvm_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/ntvm_bin")
assert_eq "p33_named_tyvar_mod_init" "32" "$("$T86_ROOT/ntvm_bin")"
"$PYTHON" -c 'import pathlib, sys; p = pathlib.Path(sys.argv[1]); p.write_text(p.read_text().replace("1i32", "1i64"))' "$T86_ROOT/ntvm_app/src/seed.sdr"
(cd "$T86_ROOT/ntvm_app" && SIDRA_HOME="$T86_ROOT/ntvm_home" "$ABS_SIDRA_86" build --dev --runtime "$ABS_RT_86" -o "$T86_ROOT/ntvm_bin")
assert_eq "p33_named_tyvar_mod_warm" "64" "$("$T86_ROOT/ntvm_bin")"

# 86t. R8 Major regression: warm `check` with cached dep package falls back to full inference when a new named-tyvar binding is introduced
mkdir -p "$T86_ROOT/chkntv_pkg/src" "$T86_ROOT/chkntv_app/src" "$T86_ROOT/chkntv_home"
cat > "$T86_ROOT/chkntv_pkg/sidra.toml" << 'EOF'
name = "chkntvpkg"
version = "0.1.0"
EOF
cat > "$T86_ROOT/chkntv_pkg/src/lib.sdr" << 'EOF'
pub def run(): Bool = {
    let id = (x: pinTy) -> x;
    id(true)
}
EOF
cat > "$T86_ROOT/chkntv_app/sidra.toml" << 'EOF'
name = "chkntv_app"
version = "0.1.0"
entry = "src/main.sdr"

[deps]
chkntvpkg = { path = "../chkntv_pkg" }
EOF
cat > "$T86_ROOT/chkntv_app/src/seed.sdr" << 'EOF'
pub def seed(): Int = {
    let _pin: Int = 1;
    0
}
EOF
cat > "$T86_ROOT/chkntv_app/src/main.sdr" << 'EOF'
use seed.seed
use chkntvpkg.lib.run
def main(): Void = {
    let _ = seed();
    if (run()) printLn("ok") else printLn("no")
}
EOF
(cd "$T86_ROOT/chkntv_app" && SIDRA_HOME="$T86_ROOT/chkntv_home" "$ABS_SIDRA_86" check >/dev/null)
"$PYTHON" -c 'import pathlib, sys; p = pathlib.Path(sys.argv[1]); p.write_text(p.read_text().replace("let _pin: Int = 1;", "let _pin: pinTy = 1;"))' "$T86_ROOT/chkntv_app/src/seed.sdr"
set +e
T86_CHKNTV_WARM1="$(cd "$T86_ROOT/chkntv_app" && SIDRA_HOME="$T86_ROOT/chkntv_home" "$ABS_SIDRA_86" check 2>&1)"
T86_CHKNTV_WARM1_RC=$?
T86_CHKNTV_WARM2="$(cd "$T86_ROOT/chkntv_app" && SIDRA_HOME="$T86_ROOT/chkntv_home" "$ABS_SIDRA_86" check 2>&1)"
T86_CHKNTV_WARM2_RC=$?
T86_CHKNTV_COLD="$(cd "$T86_ROOT/chkntv_app" && SIDRA_HOME="$T86_ROOT/chkntv_home" "$ABS_SIDRA_86" check --no-cache 2>&1)"
T86_CHKNTV_COLD_RC=$?
set -e
if [ "$T86_CHKNTV_WARM1_RC" -eq 0 ] || [ "$T86_CHKNTV_WARM2_RC" -eq 0 ] || [ "$T86_CHKNTV_WARM1" != "$T86_CHKNTV_COLD" ] || [ "$T86_CHKNTV_WARM2" != "$T86_CHKNTV_COLD" ]; then
    echo "FAIL [p33_check_named_tyvar_fallback]: expected warm check 1 & 2 to fail identically to --no-cache! rc1=$T86_CHKNTV_WARM1_RC rc2=$T86_CHKNTV_WARM2_RC cold_rc=$T86_CHKNTV_COLD_RC" >&2
    echo "WARM1: $T86_CHKNTV_WARM1" >&2
    echo "COLD: $T86_CHKNTV_COLD" >&2
    exit 1
fi

# --no-cache writes zero new .sdrbuild or .ref files into a fresh cache dir
mkdir -p "$T86_ROOT/nocache_proj/src" "$T86_ROOT/nocache_home"
cp "$T86_ROOT/app/sidra.toml" "$T86_ROOT/nocache_proj/sidra.toml"
cp "$T86_ROOT/app/src/"*.sdr "$T86_ROOT/nocache_proj/src/"
(cd "$T86_ROOT/nocache_proj" && SIDRA_HOME="$T86_ROOT/nocache_home" "$ABS_SIDRA_86" build --dev --no-cache --runtime "$ABS_RT_86" -o "$T86_ROOT/nocache_bin")
assert_eq "p33_nocache_run" "57|1|10|201|12|22" "$("$T86_ROOT/nocache_bin")"
T86_NC_FILES="$(find "$T86_ROOT/nocache_proj" "$T86_ROOT/nocache_home" \( -name '*.sdrbuild' -o -name '*.sdrpub' -o -name 'cgu_s_*.ref' \) 2>/dev/null || true)"
if [ -n "$T86_NC_FILES" ]; then
    echo "FAIL [p33_nocache_no_write]: --no-cache wrote cache files: $T86_NC_FILES" >&2
    exit 1
fi
echo "PASS [p33_build_incremental_cache]: package & per-module .sdrbuild cache, pre-emit CGU .ref cache, re-export/upstream invalidation & corruption recovery verified"
PASS=$((PASS + 1))

# 87. P4.1: GC Allocation Fast-Path (Uninit Masked TLAB, Inline Noscan Slab, Batch Pacer)
T87_ROOT="$TMP_DIR/t87_p41_gc_alloc"
mkdir -p "$T87_ROOT"
cat > "$T87_ROOT/p41_alloc.sdr" << 'EOF'
use std.conc.{spawn, waitAll}
use std.str.{intToStr}
use sys.gc.{trim as gcTrim}

data NoscanPair {
    NP(Int, Int),
    NP2(Int, Int, Int, Int)
}
data NoscanWide {
    NW(Int, Int, Int, Int, Int, Int, Int, Int, Int, Int),
    NW2(Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int)
}
data PtrNode {
    PLeaf(Int),
    PBranch(String, PtrNode, PtrNode)
}

def makeNoscanPair(a: Int, b: Int): NoscanPair = NP(a, b)
def makeNoscanWide(a: Int): NoscanWide = NW(a, a+1, a+2, a+3, a+4, a+5, a+6, a+7, a+8, a+9)
def makePtrNode(s: String, l: PtrNode, r: PtrNode): PtrNode = PBranch(s, l, r)

def sumNoscan(n: Int): Int = {
    let i = cell 0;
    let acc = cell 0;
    while (@i < n) {
        let k = @i;
        let p = makeNoscanPair(k, k * 2);
        let w = makeNoscanWide(k);
        let c = cell (k + 3);
        let pv = match p { NP(a, b) -> a + b, NP2(a, b, _, _) -> a + b };
        let wv = match w { NW(a, _, _, _, _, _, _, _, _, j) -> a + j, NW2(a, _, _, _, _, _, _, _, _, _, _, l) -> a + l };
        acc <- @acc + pv + wv + @c;
        i <- k + 1
    };
    @acc
}

def mkPtrTree(d: Int, s: Int): PtrNode =
    if (d <= 0) PLeaf(s)
    else {
        let tag = "n" + intToStr(s);
        let f = (x: Int) -> x + strLen(tag);
        PBranch(tag, mkPtrTree(d - 1, f(s)), mkPtrTree(d - 1, s + 1))
    }

def walkPtrTree(t: PtrNode): Int = match t {
    PLeaf(v) -> v,
    PBranch(s, l, r) -> strLen(s) + walkPtrTree(l) + walkPtrTree(r),
}

def buildAndSumTree(depth: Int, seed: Int): Int =
    walkPtrTree(mkPtrTree(depth, seed))

def main(): Void = {
    let s1 = sumNoscan(400);
    let t1 = buildAndSumTree(8, 1);
    let xs = cell Nil;
    let i = cell 0;
    while (@i < 200) {
        xs <- Cons("s" + intToStr(@i), @xs);
        i <- @i + 1
    };
    let tasks = [
        spawn(() -> sumNoscan(300) + buildAndSumTree(7, 3)),
        spawn(() -> sumNoscan(300) + buildAndSumTree(7, 5)),
        spawn(() -> sumNoscan(300) + buildAndSumTree(7, 7)),
        spawn(() -> sumNoscan(300) + buildAndSumTree(7, 9))
    ];
    let res = waitAll(tasks);
    let wsum = cell 0;
    let cur = cell res;
    while (match @cur { Cons(_, _) -> true, Nil -> false }) {
        match @cur {
            Cons(v, r) -> { wsum <- @wsum + v; cur <- r },
            Nil -> (),
        }
    };
    gcTrim();
    let listLenSum = cell 0;
    let lc = cell @xs;
    while (match @lc { Cons(_, _) -> true, Nil -> false }) {
        match @lc {
            Cons(s, r) -> { listLenSum <- @listLenSum + strLen(s); lc <- r },
            Nil -> (),
        }
    };
    printLn(intToStr(s1) + "|" + intToStr(t1) + "|" + intToStr(@wsum) + "|" + intToStr(@listLenSum))
}
EOF
"$SIDRA_BIN" -e -o "$T87_ROOT/p41_alloc.ll" "$T87_ROOT/p41_alloc.sdr"
# Verify @__sdr_tlab_alloc_masked has NO zloop and falls back to @gc_alloc_masked_uninit
T87_MASKED_IR="$(awk '/^define internal noalias nonnull ptr @__sdr_tlab_alloc_masked\(/,/^}/' "$T87_ROOT/p41_alloc.ll")"
if printf "%s\n" "$T87_MASKED_IR" | grep -q "zloop\|llvm.cttz"; then
    echo "FAIL [p41_masked_no_zloop]: @__sdr_tlab_alloc_masked should not emit pointer-zeroing zloop" >&2
    printf "%s\n" "$T87_MASKED_IR" >&2
    exit 1
fi
if ! printf "%s\n" "$T87_MASKED_IR" | grep -q "tail call ptr @gc_alloc_masked_uninit("; then
    echo "FAIL [p41_masked_uninit_slow]: @__sdr_tlab_alloc_masked should fall back to @gc_alloc_masked_uninit" >&2
    printf "%s\n" "$T87_MASKED_IR" >&2
    exit 1
fi
# Verify @__sdr_tlab_alloc_atomic emits inline noscan slab fast path and versioned ABI slow-path symbol
T87_ATOMIC_IR="$(awk '/^define internal noalias nonnull ptr @__sdr_tlab_alloc_atomic\(/,/^}/' "$T87_ROOT/p41_alloc.ll")"
if ! printf "%s\n" "$T87_ATOMIC_IR" | grep -q "llvm.cttz.i64" || ! printf "%s\n" "$T87_ATOMIC_IR" | grep -q "getelementptr inbounds i8, ptr %page, i64 48"; then
    echo "FAIL [p41_atomic_inline_slab]: expected inline noscan slab fast path in @__sdr_tlab_alloc_atomic" >&2
    printf "%s\n" "$T87_ATOMIC_IR" >&2
    exit 1
fi
if ! printf "%s\n" "$T87_ATOMIC_IR" | grep -q "tail call ptr @gc_alloc_atomic_uninit_slab_v1("; then
    echo "FAIL [p41_atomic_versioned_abi]: @__sdr_tlab_alloc_atomic must fall back to versioned @gc_alloc_atomic_uninit_slab_v1" >&2
    printf "%s\n" "$T87_ATOMIC_IR" >&2
    exit 1
fi
# Verify constant-size noscan ADT call sites emit exact (bucketOff, slotSz) arguments
# NoscanPair: { i32 tag, [4 x i64] } = 40B payload -> 48B total -> cls 4 -> bucketOff = 256 + 4*8 = 288, slotSz = 48
if ! awk '/^define .*@makeNoscanPair\(/,/^}/' "$T87_ROOT/p41_alloc.ll" | grep -qE '@__sdr_tlab_alloc_atomic\(i64 288, i64 48, i64 [0-9]+, i64 40\)'; then
    echo "FAIL [p41_noscan_pair_bucket]: expected NoscanPair (40B payload -> 48B total, cls=4, off=288, slot=48)" >&2
    awk '/^define .*@makeNoscanPair\(/,/^}/' "$T87_ROOT/p41_alloc.ll" >&2
    exit 1
fi
# NoscanWide: { i32 tag, [12 x i64] } = 104B payload -> 112B total -> cls 9 -> bucketOff = 256 + 9*8 = 328, slotSz = 112
if ! awk '/^define .*@makeNoscanWide\(/,/^}/' "$T87_ROOT/p41_alloc.ll" | grep -qE '@__sdr_tlab_alloc_atomic\(i64 328, i64 112, i64 [0-9]+, i64 104\)'; then
    echo "FAIL [p41_noscan_wide_bucket]: expected NoscanWide (104B payload -> 112B total, cls=9, off=328, slot=112)" >&2
    awk '/^define .*@makeNoscanWide\(/,/^}/' "$T87_ROOT/p41_alloc.ll" >&2
    exit 1
fi
# Negative ABI link test: a noscan-only object MUST fail to link against a legacy runtime lacking gc_alloc_atomic_uninit_slab_v1
cat > "$T87_ROOT/noscan_only.sdr" << 'EOF'
data SmallPair {
    SP(Int, Int),
    SP2(Int, Int, Int, Int)
}
pub def mkPair(a: Int, b: Int): SmallPair = SP(a, b)
def main(): Void = {
    let _ = mkPair(1, 2);
    ()
}
EOF
"$SIDRA_BIN" -c --no-main --export mkPair -o "$T87_ROOT/noscan_only.o" "$T87_ROOT/noscan_only.sdr"
cat > "$T87_ROOT/legacy_rt_stub.c" << 'EOF'
#include <stddef.h>
#include <stdint.h>
_Thread_local void *__sdr_tls_thread = NULL;
int32_t __sdr_gc_stw_requested = 0;
void *gc_alloc_atomic_uninit(size_t n) { (void)n; return NULL; }
void gc_safepoint_slow(void) {}
void sdr_match_fail(void) {}
extern void *mkPair(int64_t a, int64_t b);
int main(void) { return mkPair(1, 2) != NULL ? 0 : 1; }
EOF
set +e
T87_LINK_ERR="$("$CC" $HOST_CC_TARGET -O2 "$T87_ROOT/legacy_rt_stub.c" "$T87_ROOT/noscan_only.o" -o "$T87_ROOT/legacy_link_should_fail$EXE_EXT" 2>&1)"
T87_LINK_RC=$?
set -e
if [ "$T87_LINK_RC" -eq 0 ] || ! printf "%s\n" "$T87_LINK_ERR" | grep -q "gc_alloc_atomic_uninit_slab_v1"; then
    echo "FAIL [p41_legacy_rt_link_rejected]: expected undefined symbol gc_alloc_atomic_uninit_slab_v1 when linking against legacy runtime stub (rc=$T87_LINK_RC)" >&2
    printf "%s\n" "$T87_LINK_ERR" >&2
    exit 1
fi

"$SIDRA_BIN" --runtime "$SIDRA_RUNTIME" -o "$T87_ROOT/p41_alloc$EXE_EXT" "$T87_ROOT/p41_alloc.sdr"
T87_EXPECTED="483600|4234|1101765|690"
assert_eq "p41_alloc_native" "$T87_EXPECTED" "$("$T87_ROOT/p41_alloc$EXE_EXT")"
assert_eq "p41_alloc_stress_poison" "$T87_EXPECTED" "$(SIDRA_GC_STRESS=1 SIDRA_GC_POISON=1 SIDRA_GC_VERIFY_WB=1 "$T87_ROOT/p41_alloc$EXE_EXT")"
assert_eq "p41_alloc_mem_limit" "$T87_EXPECTED" "$(SIDRA_GC_MEM_LIMIT=4194304 "$T87_ROOT/p41_alloc$EXE_EXT")"

# Verify C API contract: gc_alloc_masked still zeroes masked pointer slots and gc_alloc_masked_uninit works under poison
cat > "$T87_ROOT/test_masked_c_api.c" << 'EOF'
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include "gc.h"

int main(void) {
    int anchor = 0;
    gc_init_with_stack(131072, &anchor);
    gc_enable_generational();
    /* Force nursery creation and recycle under poison so reused memory contains 0xDE */
    for (int r = 0; r < 64; r++) {
        uint64_t *tmp = (uint64_t *)gc_alloc_masked_uninit(64, 0x5ULL);
        tmp[0] = 0;
        tmp[1] = 0x1122334455667788ULL;
        tmp[2] = 0;
        tmp[3] = 0x8877665544332211ULL;
    }
    gc_collect_major();
    /* Public C API gc_alloc_masked MUST zero all masked pointer words (bits 0 and 2) */
    uint64_t *z = (uint64_t *)gc_alloc_masked(64, 0x5ULL);
    assert(z[0] == 0);
    assert(z[2] == 0);
    /* gc_alloc_masked_uninit returns a valid object whose slots the caller immediately populates */
    uint64_t *u = (uint64_t *)gc_alloc_masked_uninit(64, 0x3ULL);
    u[0] = (uintptr_t)z;
    u[1] = 0;
    u[2] = 0xCAFEBABEULL;
    gc_collect_major();
    assert(u[0] == (uintptr_t)z);
    assert(u[1] == 0);
    assert(u[2] == 0xCAFEBABEULL);
    gc_trim();
    puts("MASKED_C_API_OK");
    return 0;
}
EOF
"$CC" $HOST_CC_TARGET -O2 -Iruntime/include $HOST_CC_PTHREAD "$T87_ROOT/test_masked_c_api.c" "$SIDRA_RUNTIME" $HOST_CC_LIBS -o "$T87_ROOT/test_masked_c_api$EXE_EXT"
assert_eq "p41_masked_c_api_poison" "MASKED_C_API_OK" "$(SIDRA_GC_STRESS=1 SIDRA_GC_POISON=1 SIDRA_GC_VERIFY_WB=1 "$T87_ROOT/test_masked_c_api$EXE_EXT")"
assert_eq "p41_masked_c_api_normal" "MASKED_C_API_OK" "$("$T87_ROOT/test_masked_c_api$EXE_EXT")"

# Whitebox regression: verify gc_set_mem_limit(256 MiB) preserves the <= 8 MiB large-block cache cap and drains >8 MiB cached blocks
cat > "$T87_ROOT/test_mem_limit_cache_cap.c" << 'EOF'
#include "gc_bitmap.c"
#include <assert.h>

void sdr_conc_mark_roots(void) {}
void sdr_conc_sweep_unreachable(void) {}
void sdr_conc_on_shutdown(void) {}
int32_t sdr_conc_num_cpu(void) { return 1; }

static const size_t mib = 1024u * 1024u;

__attribute__((noinline)) static void make_12mib_garbage(void) {
    for (int i = 0; i < 12; ++i) {
        void *p = gc_alloc_atomic_uninit(mib - 1024u);
        memset(p, 5, mib - 1024u);
    }
}

int main(void) {
    int anchor = 0;
    gc_init_with_stack(131072, &anchor);
    gc_enable_generational();
    gc_set_thresholds(256u * mib, 512u * mib);
    int64_t retained = gc_handle_new(gc_alloc_atomic_uninit(104u * mib));
    gc_collect_major();
    make_12mib_garbage();
    gc_collect_major();
    assert(_large_cache_bytes > 8u * mib && _large_cache_bytes <= 16u * mib);
    gc_set_mem_limit(256u * mib);
    assert(_large_cache_limit_bytes == 8u * mib);
    assert(_large_cache_bytes == 0u);
    gc_trim();
    assert(_large_cache_bytes == 0u);
    gc_handle_free(retained);
    puts("MEM_LIMIT_CACHE_CAP_OK");
    return 0;
}
EOF
"$CC" $HOST_CC_TARGET -O2 -Iruntime/include -Iruntime/runtime $HOST_CC_PTHREAD \
    "$T87_ROOT/test_mem_limit_cache_cap.c" $HOST_CC_LIBS -o "$T87_ROOT/test_mem_limit_cache_cap$EXE_EXT"
assert_eq "p41_mem_limit_cache_cap" "MEM_LIMIT_CACHE_CAP_OK" "$( (unset SIDRA_GC_STRESS SIDRA_GC_POISON SIDRA_GC_MEM_LIMIT SIDRA_GC_PERCENT SIDRA_GC_HEAP_WORDS; "$T87_ROOT/test_mem_limit_cache_cap$EXE_EXT") )"

# Verify compiler batch GC pacer respects SIDRA_GC_PERCENT override (scrub inherited GC env vars first)
T87_GC_DEF="$( (unset SIDRA_GC_PERCENT SIDRA_GC_MEM_LIMIT SIDRA_GC_HEAP_WORDS SIDRA_GC_STRESS; SIDRA_GC_STATS=1 "$SIDRA_BIN" check --no-cache "$T87_ROOT/p41_alloc.sdr") 2>&1 )"
T87_GC_LOW="$( (unset SIDRA_GC_PERCENT SIDRA_GC_MEM_LIMIT SIDRA_GC_HEAP_WORDS SIDRA_GC_STRESS; SIDRA_GC_STATS=1 SIDRA_GC_PERCENT=50 "$SIDRA_BIN" check --no-cache "$T87_ROOT/p41_alloc.sdr") 2>&1 )"
T87_GC_OK="$("$PYTHON" - "$T87_GC_DEF" "$T87_GC_LOW" << 'PY'
import re, sys
def parse(s):
    m = re.search(r'\[sidra-gc\] minor=(\d+) major=(\d+)', s)
    if not m or 'OK:' not in s:
        return None
    return int(m.group(1)) + int(m.group(2))
d = parse(sys.argv[1])
l = parse(sys.argv[2])
print(f"OK:{d}:{l}" if (d is not None and l is not None and l > d) else f"BAD:{d}:{l}")
PY
)"
if ! printf "%s\n" "$T87_GC_OK" | grep -q "^OK:"; then
    echo "FAIL [p41_gc_percent_override]: expected SIDRA_GC_PERCENT=50 to trigger more GC cycles than default batch pacer ($T87_GC_OK)" >&2
    echo "DEFAULT: $T87_GC_DEF" >&2
    echo "PCT50:   $T87_GC_LOW" >&2
    exit 1
fi
echo "PASS [p41_gc_alloc_fastpath]: uninit masked TLAB, inline noscan slab + versioned ABI link guard, mem_limit 8MiB cap, C API zeroing contract, poison stress & batch pacer verified ($T87_GC_OK)"
PASS=$((PASS + 1))

# 88. P4.2 Incremental `.sdri` check, `--dev` CGU fast-path, racy-mtime guard & cross-worktree shared cache
T88_ROOT="$TMP_DIR/t88_p42_sdri_crosswt"
rm -rf "$T88_ROOT"
mkdir -p "$T88_ROOT/wtA/src" "$T88_ROOT/shared_cache" "$T88_ROOT/homeA" "$T88_ROOT/homeB"
ABS_SIDRA_88="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT_88="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"

cat > "$T88_ROOT/wtA/sidra.toml" << 'EOF'
name = "p42_demo"
version = "0.1.0"
entry = "src/main.sdr"
EOF

cat > "$T88_ROOT/wtA/src/types.sdr" << 'EOF'
pub data Boxed {
    val: Int,
}
pub concept Scorable a {
    def score(x: a): Int
}
pub instance Scorable Boxed {
    def score(b) = b.val * 3
}
pub def genId(x: a): a = x
EOF

cat > "$T88_ROOT/wtA/src/clean_warn.sdr" << 'EOF'
pub def cleanWithWarn(x: Int): Int = i64ToInt(intToI64(x)) + 1
EOF

cat > "$T88_ROOT/wtA/src/worker.sdr" << 'EOF'
use types.{Boxed, score, genId}
pub def compute(x: Int): Int = {
    let b = Boxed { val: x + 10 };
    genId(score(b))
}
pub def helper(x: Int): Int = compute(x) + 2
EOF

cat > "$T88_ROOT/wtA/src/consumer.sdr" << 'EOF'
use worker.helper
use clean_warn.cleanWithWarn
pub def runAll(x: Int): Int = helper(x) + cleanWithWarn(x)
EOF

cat > "$T88_ROOT/wtA/src/main.sdr" << 'EOF'
use std.str.intToStr
use consumer.runAll
def main(): Void = printLn(intToStr(runAll(5)))
EOF

# 88a. Warm 1-line body edit `check` hits `.sdri` and matches `--no-cache` byte-for-byte (text + --json + warnings)
(cd "$T88_ROOT/wtA" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check >/dev/null 2>&1)
"$PYTHON" -c 'import pathlib, sys; p = pathlib.Path(sys.argv[1]); p.write_text(p.read_text().replace("x + 10", "x + 20"))' "$T88_ROOT/wtA/src/worker.sdr"
T88_CHK_WARM_OUT="$(cd "$T88_ROOT/wtA" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_88" check 2>"$T88_ROOT/chk_warm.err")"
if ! grep -q "check=sdri_hit dirty_mods=1 " "$T88_ROOT/chk_warm.err"; then
    echo "FAIL [p42_check_sdri_hit]: expected check=sdri_hit dirty_mods=1, got: $(cat "$T88_ROOT/chk_warm.err")" >&2
    exit 1
fi
T88_CHK_WARM_PLAIN="$(cd "$T88_ROOT/wtA" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check 2>"$T88_ROOT/chk_plain.err")"
T88_CHK_COLD_PLAIN="$(cd "$T88_ROOT/wtA" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check --no-cache 2>"$T88_ROOT/chk_cold.err")"
assert_eq "p42_check_text_stdout_parity" "$T88_CHK_COLD_PLAIN" "$T88_CHK_WARM_PLAIN"
if ! cmp -s "$T88_ROOT/chk_plain.err" "$T88_ROOT/chk_cold.err"; then
    echo "FAIL [p42_check_warn_parity]: warm stderr != --no-cache stderr" >&2
    diff -u "$T88_ROOT/chk_cold.err" "$T88_ROOT/chk_plain.err" >&2 || true
    exit 1
fi
# Body edit with `--json` must also hit `.sdri` and match `--no-cache --json` byte-for-byte
"$PYTHON" -c 'import pathlib, sys; p = pathlib.Path(sys.argv[1]); p.write_text(p.read_text().replace("x + 20", "x + 30"))' "$T88_ROOT/wtA/src/worker.sdr"
T88_JSON_WARM="$(cd "$T88_ROOT/wtA" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check --json 2>/dev/null)"
T88_JSON_COLD="$(cd "$T88_ROOT/wtA" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check --no-cache --json 2>/dev/null)"
assert_eq "p42_check_json_parity" "$T88_JSON_COLD" "$T88_JSON_WARM"
if ! printf '%s' "$T88_JSON_WARM" | grep -q "warning\[deprecated\]"; then
    echo "FAIL [p42_check_json_clean_warn]: expected clean-module deprecation warning in --json output: $T88_JSON_WARM" >&2
    exit 1
fi

# 88b. Signature edit invalidates downstream consumer cleanly (twice in a row + parity with --no-cache + recovery)
"$PYTHON" -c 'import pathlib, sys; p = pathlib.Path(sys.argv[1]); p.write_text(p.read_text().replace("pub def helper(x: Int): Int = compute(x) + 2", "pub def helper(x: Int): String = \"bad\""))' "$T88_ROOT/wtA/src/worker.sdr"
set +e
T88_SIG_W1="$(cd "$T88_ROOT/wtA" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check 2>&1)"
T88_SIG_RC1=$?
T88_SIG_W2="$(cd "$T88_ROOT/wtA" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check 2>&1)"
T88_SIG_RC2=$?
T88_SIG_COLD="$(cd "$T88_ROOT/wtA" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check --no-cache 2>&1)"
T88_SIG_RCC=$?
set -e
if [ "$T88_SIG_RC1" -eq 0 ] || [ "$T88_SIG_RC2" -eq 0 ] || [ "$T88_SIG_W1" != "$T88_SIG_COLD" ] || [ "$T88_SIG_W2" != "$T88_SIG_COLD" ]; then
    echo "FAIL [p42_sig_invalidation]: rc1=$T88_SIG_RC1 rc2=$T88_SIG_RC2 rcc=$T88_SIG_RCC" >&2
    exit 1
fi
# Revert back to valid
"$PYTHON" -c 'import pathlib, sys; p = pathlib.Path(sys.argv[1]); p.write_text(p.read_text().replace("pub def helper(x: Int): String = \"bad\"", "pub def helper(x: Int): Int = compute(x) + 2"))' "$T88_ROOT/wtA/src/worker.sdr"
(cd "$T88_ROOT/wtA" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check >/dev/null 2>&1)

# 88c. Racy-mtime guard: rapid same-second same-byte-length edits MUST NOT reuse stale content hash
"$PYTHON" -c 'import pathlib, sys; p = pathlib.Path(sys.argv[1]); p.write_text(p.read_text().replace("x + 30", "x + 31"))' "$T88_ROOT/wtA/src/worker.sdr"
(cd "$T88_ROOT/wtA" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" build --dev --runtime "$ABS_RT_88" -o "$T88_ROOT/binA" >/dev/null 2>&1)
assert_eq "p42_racy_edit_1" "116" "$("$T88_ROOT/binA")"
"$PYTHON" -c 'import pathlib, sys; p = pathlib.Path(sys.argv[1]); p.write_text(p.read_text().replace("x + 31", "x + 32"))' "$T88_ROOT/wtA/src/worker.sdr"
T88_DEV_FAST="$(cd "$T88_ROOT/wtA" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_88" build --dev --runtime "$ABS_RT_88" -o "$T88_ROOT/binA" 2>&1)"
assert_eq "p42_racy_edit_2" "119" "$("$T88_ROOT/binA")"
if ! printf '%s\n' "$T88_DEV_FAST" | grep -q "dev_fast_hit=1 dirty_mods=1 "; then
    echo "FAIL [p42_dev_fast_hit]: expected dev_fast_hit=1 dirty_mods=1, got: $T88_DEV_FAST" >&2
    exit 1
fi
if ! printf '%s\n' "$T88_DEV_FAST" | grep -q "cgu_miss=1 "; then
    echo "FAIL [p42_dev_fast_cgu_miss1]: expected cgu_miss=1, got: $T88_DEV_FAST" >&2
    exit 1
fi

# 88d. Dev fast-path soundness: new generic instantiation & instance method edit invalidate cleanly
"$PYTHON" -c 'import pathlib, sys; p = pathlib.Path(sys.argv[1]); p.write_text(p.read_text().replace("genId(score(b))", "score(genId(b))"))' "$T88_ROOT/wtA/src/worker.sdr"
(cd "$T88_ROOT/wtA" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" build --dev --runtime "$ABS_RT_88" -o "$T88_ROOT/binA" >/dev/null 2>&1)
assert_eq "p42_dev_new_mono_inst" "119" "$("$T88_ROOT/binA")"
"$PYTHON" -c 'import pathlib, sys; p = pathlib.Path(sys.argv[1]); p.write_text(p.read_text().replace("b.val * 3", "b.val * 4"))' "$T88_ROOT/wtA/src/types.sdr"
(cd "$T88_ROOT/wtA" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" build --dev --runtime "$ABS_RT_88" -o "$T88_ROOT/binA" >/dev/null 2>&1)
assert_eq "p42_dev_instance_edit" "156" "$("$T88_ROOT/binA")"

# 88e. Cross-worktree shared cache: copy wtA -> brand-new wtB sharing SIDRA_CACHE_DIR
# Populate wtA check & dev build caches first
(cd "$T88_ROOT/wtA" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check >/dev/null 2>&1)
(cd "$T88_ROOT/wtA" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" build --dev --runtime "$ABS_RT_88" -o "$T88_ROOT/binA" >/dev/null 2>&1)
mkdir -p "$T88_ROOT/wtB/src"
cp "$T88_ROOT/wtA/sidra.toml" "$T88_ROOT/wtB/sidra.toml"
cp "$T88_ROOT/wtA/src/"*.sdr "$T88_ROOT/wtB/src/"

if [ "$IS_WIN" = "1" ] && command -v cygpath >/dev/null 2>&1; then
    T88_REAL_ROOT="$(cygpath -m "$(cd "$T88_ROOT" && pwd -P)")"
else
    T88_REAL_ROOT="$(cd "$T88_ROOT" && pwd -P)"
fi

# (1) wtB's VERY FIRST 0-edit `check` hits wtA's cache and prints warnings under wtB (NEVER wtA!)
(cd "$T88_ROOT/wtB" && SIDRA_HOME="$T88_ROOT/homeB" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_88" check >/dev/null 2>"$T88_ROOT/wtB_chk0.err")
if ! grep -q "check=hit" "$T88_ROOT/wtB_chk0.err"; then
    echo "FAIL [p42_crosswt_check0_hit]: expected check=hit on wtB first check, got: $(cat "$T88_ROOT/wtB_chk0.err")" >&2
    exit 1
fi
T88_WTB_CHK0_NORM="$(tr '\\' '/' < "$T88_ROOT/wtB_chk0.err")"
if printf '%s\n' "$T88_WTB_CHK0_NORM" | grep -qi "/wtA/src/" || ! printf '%s\n' "$T88_WTB_CHK0_NORM" | grep -Fqi "$T88_REAL_ROOT/wtB/src/"; then
    echo "FAIL [p42_crosswt_check0_paths]: warning path leaked wtA or missed wtB: $(cat "$T88_ROOT/wtB_chk0.err")" >&2
    exit 1
fi

# (2) wtB's VERY FIRST 0-edit `build --dev` hits wtA's CGU `.o` cache (`dev_fast_hit=1 dirty_mods=0`, `cgu_miss=0`)
T88_WTB_B0="$(cd "$T88_ROOT/wtB" && SIDRA_HOME="$T88_ROOT/homeB" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_88" build --dev --runtime "$ABS_RT_88" -o "$T88_ROOT/binB" 2>&1)"
assert_eq "p42_crosswt_build0_out" "156" "$("$T88_ROOT/binB")"
if ! printf '%s\n' "$T88_WTB_B0" | grep -q "dev_fast_hit=1 dirty_mods=0" || ! printf '%s\n' "$T88_WTB_B0" | grep -q "cgu_miss=0 "; then
    echo "FAIL [p42_crosswt_build0_hit]: expected dev_fast_hit=1 dirty_mods=0 & cgu_miss=0, got: $T88_WTB_B0" >&2
    exit 1
fi

# (3) Brand-new wtC with a 1-line edit already applied BEFORE its very first check/build hits wtA's `.sdri` & `.sdrcgu`!
mkdir -p "$T88_ROOT/wtC/src"
cp "$T88_ROOT/wtA/sidra.toml" "$T88_ROOT/wtC/sidra.toml"
cp "$T88_ROOT/wtA/src/"*.sdr "$T88_ROOT/wtC/src/"
"$PYTHON" -c 'import pathlib, sys; p = pathlib.Path(sys.argv[1]); p.write_text(p.read_text().replace("x + 32", "x + 40"))' "$T88_ROOT/wtC/src/worker.sdr"
(cd "$T88_ROOT/wtC" && SIDRA_HOME="$T88_ROOT/homeB" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_88" check >/dev/null 2>"$T88_ROOT/wtC_chk1.err")
if ! grep -q "check=sdri_hit dirty_mods=1 " "$T88_ROOT/wtC_chk1.err"; then
    echo "FAIL [p42_crosswt_check1_sdri_hit]: expected check=sdri_hit on wtC first check, got: $(cat "$T88_ROOT/wtC_chk1.err")" >&2
    exit 1
fi
T88_WTC_CHK1_NORM="$(tr '\\' '/' < "$T88_ROOT/wtC_chk1.err")"
if printf '%s\n' "$T88_WTC_CHK1_NORM" | grep -qi "/wtA/src/" || ! printf '%s\n' "$T88_WTC_CHK1_NORM" | grep -Fqi "$T88_REAL_ROOT/wtC/src/"; then
    echo "FAIL [p42_crosswt_check1_paths]: warning path leaked wtA or missed wtC: $(cat "$T88_ROOT/wtC_chk1.err")" >&2
    exit 1
fi
T88_WTC_B1="$(cd "$T88_ROOT/wtC" && SIDRA_HOME="$T88_ROOT/homeB" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_88" build --dev --runtime "$ABS_RT_88" -o "$T88_ROOT/binC" 2>&1)"
assert_eq "p42_crosswt_build1_out" "188" "$("$T88_ROOT/binC")"
if ! printf '%s\n' "$T88_WTC_B1" | grep -q "dev_fast_hit=1 dirty_mods=1 " || ! printf '%s\n' "$T88_WTC_B1" | grep -q "cgu_miss=1 "; then
    echo "FAIL [p42_crosswt_build1_hit]: expected dev_fast_hit=1 dirty_mods=1 & cgu_miss=1, got: $T88_WTC_B1" >&2
    exit 1
fi

# 88f. Multi-module library package (no entry) `.sdri` hit & `--no-cache` writes ZERO files of any kind to SIDRA_CACHE_DIR
mkdir -p "$T88_ROOT/libpkg/src" "$T88_ROOT/nc_cache"
cat > "$T88_ROOT/libpkg/sidra.toml" << 'EOF'
name = "p42_lib"
version = "0.1.0"
EOF
cat > "$T88_ROOT/libpkg/src/a.sdr" << 'EOF'
pub def fa(x: Int): Int = x + 1
EOF
cat > "$T88_ROOT/libpkg/src/b.sdr" << 'EOF'
use a.fa
pub def fb(x: Int): Int = fa(x) * 2
EOF
(cd "$T88_ROOT/libpkg" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check >/dev/null 2>&1)
"$PYTHON" -c 'import pathlib, sys; p = pathlib.Path(sys.argv[1]); p.write_text(p.read_text().replace("x + 1", "x + 9"))' "$T88_ROOT/libpkg/src/a.sdr"
(cd "$T88_ROOT/libpkg" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_88" check >/dev/null 2>"$T88_ROOT/lib_sdri.err")
if ! grep -q "check=sdri_hit dirty_mods=1 " "$T88_ROOT/lib_sdri.err"; then
    echo "FAIL [p42_lib_sdri_hit]: expected check=sdri_hit on multi-module lib, got: $(cat "$T88_ROOT/lib_sdri.err")" >&2
    exit 1
fi
(cd "$T88_ROOT/wtA" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/nc_cache" "$ABS_SIDRA_88" check --no-cache >/dev/null 2>&1)
(cd "$T88_ROOT/wtA" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/nc_cache" "$ABS_SIDRA_88" build --dev --no-cache --runtime "$ABS_RT_88" -o "$T88_ROOT/binNC" >/dev/null 2>&1)
T88_NC_FILES="$(find "$T88_ROOT/nc_cache" -type f 2>/dev/null || true)"
if [ -n "$T88_NC_FILES" ]; then
    echo "FAIL [p42_nocache_no_write]: --no-cache wrote cache files into SIDRA_CACHE_DIR: $T88_NC_FILES" >&2
    exit 1
fi

# 88g. Unannotated private generic fn body edit must invalidate stale specialization under warm `build --dev`
mkdir -p "$T88_ROOT/b1_poly/src"
cat > "$T88_ROOT/b1_poly/sidra.toml" << 'EOF'
name = "p42_b1_poly"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$T88_ROOT/b1_poly/src/util.sdr" << 'EOF'
def pick(x, y) = x
pub def run(a: Int, b: Int): Int = pick(a, b)
EOF
cat > "$T88_ROOT/b1_poly/src/main.sdr" << 'EOF'
use std.str.intToStr
use util.run
def main(): Void = printLn(intToStr(run(5, 2)))
EOF
(cd "$T88_ROOT/b1_poly" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" build --dev --runtime "$ABS_RT_88" -o "$T88_ROOT/binB1" >/dev/null 2>&1)
assert_eq "p42_b1_poly_before" "5" "$("$T88_ROOT/binB1")"
"$PYTHON" -c 'import pathlib, sys; p = pathlib.Path(sys.argv[1]); p.write_text(p.read_text().replace("def pick(x, y) = x", "def pick(x, y) = y"))' "$T88_ROOT/b1_poly/src/util.sdr"
(cd "$T88_ROOT/b1_poly" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" build --dev --runtime "$ABS_RT_88" -o "$T88_ROOT/binB1" >/dev/null 2>&1)
assert_eq "p42_b1_poly_after" "2" "$("$T88_ROOT/binB1")"

# 88h. Removing last private import invalidates unreachable instances and removes dropped leaf warnings
mkdir -p "$T88_ROOT/b2_inst/src"
cat > "$T88_ROOT/b2_inst/sidra.toml" << 'EOF'
name = "p42_b2_inst"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$T88_ROOT/b2_inst/src/types.sdr" << 'EOF'
pub data Wrap { v: Int }
pub concept Score a {
    def score(x: a): Int
}
EOF
cat > "$T88_ROOT/b2_inst/src/provider.sdr" << 'EOF'
use types.{Wrap, Score}
pub def marker: Int = 1
pub instance Score Wrap {
    def score(w) = w.v + 1
}
EOF
cat > "$T88_ROOT/b2_inst/src/worker.sdr" << 'EOF'
use types.{Wrap, score}
use provider.marker
pub def calc(x: Int): Int = score(Wrap { v: x }) + marker
EOF
cat > "$T88_ROOT/b2_inst/src/main.sdr" << 'EOF'
use std.str.intToStr
use worker.calc
def main(): Void = printLn(intToStr(calc(4)))
EOF
(cd "$T88_ROOT/b2_inst" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check >/dev/null 2>&1)
cat > "$T88_ROOT/b2_inst/src/worker.sdr" << 'EOF'
use types.{Wrap, score}
pub def calc(x: Int): Int = score(Wrap { v: x }) + 1
EOF
set +e
T88_B2I_WARM="$(cd "$T88_ROOT/b2_inst" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check 2>&1)"
T88_B2I_RCW=$?
T88_B2I_COLD="$(cd "$T88_ROOT/b2_inst" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check --no-cache 2>&1)"
T88_B2I_RCC=$?
set -e
if [ "$T88_B2I_RCW" -eq 0 ] || [ "$T88_B2I_RCC" -eq 0 ] || [ "$T88_B2I_WARM" != "$T88_B2I_COLD" ]; then
    echo "FAIL [p42_b2_removed_inst_import]: rcw=$T88_B2I_RCW rcc=$T88_B2I_RCC warm='$T88_B2I_WARM' cold='$T88_B2I_COLD'" >&2
    exit 1
fi

mkdir -p "$T88_ROOT/b2_warn/src"
cat > "$T88_ROOT/b2_warn/sidra.toml" << 'EOF'
name = "p42_b2_warn"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$T88_ROOT/b2_warn/src/leaf.sdr" << 'EOF'
pub def oldVal(x: Int): Int = i64ToInt(intToI64(x)) + 1
EOF
cat > "$T88_ROOT/b2_warn/src/worker.sdr" << 'EOF'
use leaf.oldVal
pub def calc(x: Int): Int = oldVal(x)
EOF
cat > "$T88_ROOT/b2_warn/src/main.sdr" << 'EOF'
use std.str.intToStr
use worker.calc
def main(): Void = printLn(intToStr(calc(4)))
EOF
(cd "$T88_ROOT/b2_warn" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check >/dev/null 2>&1)
cat > "$T88_ROOT/b2_warn/src/worker.sdr" << 'EOF'
pub def calc(x: Int): Int = x + 1
EOF
(cd "$T88_ROOT/b2_warn" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check >/dev/null 2>"$T88_ROOT/b2w_warm.err")
(cd "$T88_ROOT/b2_warn" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check --no-cache >/dev/null 2>"$T88_ROOT/b2w_cold.err")
if ! cmp -s "$T88_ROOT/b2w_warm.err" "$T88_ROOT/b2w_cold.err" || [ -s "$T88_ROOT/b2w_warm.err" ]; then
    echo "FAIL [p42_b2_removed_leaf_warn_text]: expected 0 warnings after removing leaf import, got: $(cat "$T88_ROOT/b2w_warm.err")" >&2
    exit 1
fi
T88_B2W_JW="$(cd "$T88_ROOT/b2_warn" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check --json 2>/dev/null)"
T88_B2W_JC="$(cd "$T88_ROOT/b2_warn" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check --no-cache --json 2>/dev/null)"
assert_eq "p42_b2_removed_leaf_warn_json" "$T88_B2W_JC" "$T88_B2W_JW"

# 88i. Transitive contract purity check detects impure unannotated private helper in untouched module
mkdir -p "$T88_ROOT/b3_purity/src"
cat > "$T88_ROOT/b3_purity/sidra.toml" << 'EOF'
name = "p42_b3_purity"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$T88_ROOT/b3_purity/src/helper.sdr" << 'EOF'
def logIt(x) = { printLn("log"); x > 0 }
pub def isGood(x: Int): Bool = logIt(x)
EOF
cat > "$T88_ROOT/b3_purity/src/main.sdr" << 'EOF'
use helper.isGood
pub verified def checkPos(x: Int): Int
    requires x > 0
= x + 1
def main(): Void = if (isGood(checkPos(1))) printLn("ok") else printLn("no")
EOF
(cd "$T88_ROOT/b3_purity" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check --contracts=check >/dev/null 2>&1)
"$PYTHON" -c 'import pathlib, sys; p = pathlib.Path(sys.argv[1]); p.write_text(p.read_text().replace("requires x > 0", "requires isGood(x)"))' "$T88_ROOT/b3_purity/src/main.sdr"
set +e
T88_B3_WARM="$(cd "$T88_ROOT/b3_purity" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check --contracts=check 2>&1)"
T88_B3_RCW=$?
T88_B3_COLD="$(cd "$T88_ROOT/b3_purity" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check --contracts=check --no-cache 2>&1)"
T88_B3_RCC=$?
set -e
if [ "$T88_B3_RCW" -eq 0 ] || [ "$T88_B3_RCC" -eq 0 ] || [ "$T88_B3_WARM" != "$T88_B3_COLD" ]; then
    echo "FAIL [p42_b3_transitive_purity]: rcw=$T88_B3_RCW rcc=$T88_B3_RCC warm='$T88_B3_WARM' cold='$T88_B3_COLD'" >&2
    exit 1
fi

# 88j. Project-internal symlink retargeting invalidates warm check & build --dev immediately
if [ "$IS_WIN" = "0" ]; then
    mkdir -p "$T88_ROOT/b4_sym/src"
    cat > "$T88_ROOT/b4_sym/sidra.toml" << 'EOF'
name = "p42_b4_sym"
version = "0.1.0"
entry = "src/main.sdr"
EOF
    cat > "$T88_ROOT/b4_sym/src/one.sdr" << 'EOF'
pub def val(): Int = 11
EOF
    cat > "$T88_ROOT/b4_sym/src/two.sdr" << 'EOF'
pub def val(): Int = 22
EOF
    cat > "$T88_ROOT/b4_sym/src/bad.sdr" << 'EOF'
pub def val(): String = "oops"
EOF
    ln -sf one.sdr "$T88_ROOT/b4_sym/src/mod.sdr"
    cat > "$T88_ROOT/b4_sym/src/main.sdr" << 'EOF'
use std.str.intToStr
use mod.val
def main(): Void = printLn(intToStr(val()))
EOF
    (cd "$T88_ROOT/b4_sym" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check >/dev/null 2>&1)
    (cd "$T88_ROOT/b4_sym" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" build --dev --runtime "$ABS_RT_88" -o "$T88_ROOT/binB4" >/dev/null 2>&1)
    assert_eq "p42_b4_sym_one" "11" "$("$T88_ROOT/binB4")"
    ln -sf two.sdr "$T88_ROOT/b4_sym/src/mod.sdr"
    (cd "$T88_ROOT/b4_sym" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" build --dev --runtime "$ABS_RT_88" -o "$T88_ROOT/binB4" >/dev/null 2>&1)
    assert_eq "p42_b4_sym_two" "22" "$("$T88_ROOT/binB4")"
    ln -sf bad.sdr "$T88_ROOT/b4_sym/src/mod.sdr"
    set +e
    T88_B4_WARM="$(cd "$T88_ROOT/b4_sym" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check 2>&1)"
    T88_B4_RCW=$?
    T88_B4_COLD="$(cd "$T88_ROOT/b4_sym" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check --no-cache 2>&1)"
    T88_B4_RCC=$?
    set -e
    if [ "$T88_B4_RCW" -eq 0 ] || [ "$T88_B4_RCC" -eq 0 ] || [ "$T88_B4_WARM" != "$T88_B4_COLD" ]; then
        echo "FAIL [p42_b4_sym_retarget_err]: rcw=$T88_B4_RCW rcc=$T88_B4_RCC warm='$T88_B4_WARM' cold='$T88_B4_COLD'" >&2
        exit 1
    fi
fi

# 88k. Cross-worktree `build --dev --contracts=check` must report contract failure paths under wtB (NEVER wtA!)
mkdir -p "$T88_ROOT/m1_wtA/src" "$T88_ROOT/m1_wtB/src"
cat > "$T88_ROOT/m1_wtA/sidra.toml" << 'EOF'
name = "p42_m1_contracts"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$T88_ROOT/m1_wtA/src/check_mod.sdr" << 'EOF'
pub def mustPos(x: Int): Int
    requires x > 0
= x
EOF
cat > "$T88_ROOT/m1_wtA/src/main.sdr" << 'EOF'
use std.str.intToStr
use check_mod.mustPos
def main(): Void = printLn(intToStr(mustPos(-1)))
EOF
cp "$T88_ROOT/m1_wtA/sidra.toml" "$T88_ROOT/m1_wtB/sidra.toml"
cp "$T88_ROOT/m1_wtA/src/"*.sdr "$T88_ROOT/m1_wtB/src/"
(cd "$T88_ROOT/m1_wtA" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" build --dev --contracts=check --runtime "$ABS_RT_88" -o "$T88_ROOT/binM1A" >/dev/null 2>&1)
(cd "$T88_ROOT/m1_wtB" && SIDRA_HOME="$T88_ROOT/homeB" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" build --dev --contracts=check --runtime "$ABS_RT_88" -o "$T88_ROOT/binM1B" >/dev/null 2>&1)
set +e
T88_M1_OUT="$("$T88_ROOT/binM1B" 2>&1)"
T88_M1_RC=$?
set -e
T88_M1_NORM="$(printf '%s\n' "$T88_M1_OUT" | tr '\\' '/')"
if [ "$T88_M1_RC" -eq 0 ] || printf '%s\n' "$T88_M1_NORM" | grep -qi "m1_wtA" || ! printf '%s\n' "$T88_M1_NORM" | grep -qi "m1_wtB"; then
    echo "FAIL [p42_m1_contracts_crosswt]: rc=$T88_M1_RC out='$T88_M1_OUT'" >&2
    exit 1
fi

# 88l. Warning replay preserves literal `$SIDRA_WT_ROOT` in source excerpts & corrupted `stat_v1.idx` recovers cleanly
mkdir -p "$T88_ROOT/mlit_wtA/src" "$T88_ROOT/mlit_wtB/src"
cat > "$T88_ROOT/mlit_wtA/sidra.toml" << 'EOF'
name = "p42_mlit"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$T88_ROOT/mlit_wtA/src/lit.sdr" << 'EOF'
pub def showMarker(x: Int): String = { let _ = i64ToInt(intToI64(x)); "$SIDRA_WT_ROOT/demo" }
EOF
cat > "$T88_ROOT/mlit_wtA/src/main.sdr" << 'EOF'
use lit.showMarker
def main(): Void = printLn(showMarker(1))
EOF
cp "$T88_ROOT/mlit_wtA/sidra.toml" "$T88_ROOT/mlit_wtB/sidra.toml"
cp "$T88_ROOT/mlit_wtA/src/"*.sdr "$T88_ROOT/mlit_wtB/src/"
(cd "$T88_ROOT/mlit_wtA" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check >/dev/null 2>&1)
(cd "$T88_ROOT/mlit_wtB" && SIDRA_HOME="$T88_ROOT/homeB" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check >/dev/null 2>"$T88_ROOT/mlit_warm.err")
(cd "$T88_ROOT/mlit_wtB" && SIDRA_HOME="$T88_ROOT/homeB" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check --no-cache >/dev/null 2>"$T88_ROOT/mlit_cold.err")
if ! cmp -s "$T88_ROOT/mlit_warm.err" "$T88_ROOT/mlit_cold.err"; then
    echo "FAIL [p42_minor1_warn_literal_parity]: warm != cold stderr" >&2
    diff -u "$T88_ROOT/mlit_cold.err" "$T88_ROOT/mlit_warm.err" >&2 || true
    exit 1
fi
if [ -f "$T88_ROOT/shared_cache/stat_v1.idx" ]; then
    printf 'corrupted-stat-index-payload\n' > "$T88_ROOT/shared_cache/stat_v1.idx"
    (cd "$T88_ROOT/wtA" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check >/dev/null 2>&1)
fi

# 88m. R2 Blocker 1: Swapping import order updates top-level init side-effect order and warning JSON order
mkdir -p "$T88_ROOT/r2_b1_ord/src"
cat > "$T88_ROOT/r2_b1_ord/sidra.toml" << 'EOF'
name = "p42_r2_b1_ord"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$T88_ROOT/r2_b1_ord/src/alpha.sdr" << 'EOF'
pub def aVal: Int = { printLn("A"); i64ToInt(intToI64(1)) }
EOF
cat > "$T88_ROOT/r2_b1_ord/src/beta.sdr" << 'EOF'
pub def bVal: Int = { printLn("B"); i64ToInt(intToI64(2)) }
EOF
cat > "$T88_ROOT/r2_b1_ord/src/worker.sdr" << 'EOF'
use alpha.aVal
use beta.bVal
pub def runSum(): Int = aVal + bVal
EOF
cat > "$T88_ROOT/r2_b1_ord/src/main.sdr" << 'EOF'
use std.str.intToStr
use worker.runSum
def main(): Void = printLn(intToStr(runSum()))
EOF
(cd "$T88_ROOT/r2_b1_ord" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check >/dev/null 2>&1)
(cd "$T88_ROOT/r2_b1_ord" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" build --dev --runtime "$ABS_RT_88" -o "$T88_ROOT/binR2B1" >/dev/null 2>&1)
assert_eq "p42_r2_b1_ord_before" "A|B|3" "$("$T88_ROOT/binR2B1" | tr -d '\r' | paste -sd '|' -)"
cat > "$T88_ROOT/r2_b1_ord/src/worker.sdr" << 'EOF'
use beta.bVal
use alpha.aVal
pub def runSum(): Int = aVal + bVal
EOF
T88_R2B1_JW="$(cd "$T88_ROOT/r2_b1_ord" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check --json 2>/dev/null)"
T88_R2B1_JC="$(cd "$T88_ROOT/r2_b1_ord" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check --no-cache --json 2>/dev/null)"
assert_eq "p42_r2_b1_ord_warn_json" "$T88_R2B1_JC" "$T88_R2B1_JW"
(cd "$T88_ROOT/r2_b1_ord" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" build --dev --runtime "$ABS_RT_88" -o "$T88_ROOT/binR2B1" >/dev/null 2>&1)
assert_eq "p42_r2_b1_ord_after" "B|A|3" "$("$T88_ROOT/binR2B1" | tr -d '\r' | paste -sd '|' -)"

# 88n. R2 Blocker 2: Whole-project hit (`project_hit=1`) invalidates when a higher-priority negative-probe module appears
mkdir -p "$T88_ROOT/r2_b2_neg/src" "$T88_ROOT/r2_b2_neg/lib"
cat > "$T88_ROOT/r2_b2_neg/sidra.toml" << 'EOF'
name = "p42_r2_b2_neg"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$T88_ROOT/r2_b2_neg/lib/util.sdr" << 'EOF'
pub def val(x: Int): Int = x + 1
EOF
cat > "$T88_ROOT/r2_b2_neg/src/main.sdr" << 'EOF'
use std.str.intToStr
use util.val
def main(): Void = printLn(intToStr(val(1)))
EOF
(cd "$T88_ROOT/r2_b2_neg" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" build --dev --runtime "$ABS_RT_88" -o "$T88_ROOT/r2_b2_seed" >/dev/null 2>&1)
assert_eq "p42_r2_b2_seed" "2" "$("$T88_ROOT/r2_b2_seed")"
(cd "$T88_ROOT/r2_b2_neg" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" build --dev --runtime "$ABS_RT_88" -o "$T88_ROOT/r2_b2_fresh" >/dev/null 2>&1)
assert_eq "p42_r2_b2_fresh_before" "2" "$("$T88_ROOT/r2_b2_fresh")"
cat > "$T88_ROOT/r2_b2_neg/src/util.sdr" << 'EOF'
pub def val(x: Int): Int = x + 9
EOF
(cd "$T88_ROOT/r2_b2_neg" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" build --dev --runtime "$ABS_RT_88" -o "$T88_ROOT/r2_b2_fresh" >/dev/null 2>&1)
assert_eq "p42_r2_b2_fresh_after" "10" "$("$T88_ROOT/r2_b2_fresh")"

# 88o. R2 Major: Comment-line shift updates generic runtime contract line number under `--dev --contracts=check`
mkdir -p "$T88_ROOT/r2_m1_line/src"
cat > "$T88_ROOT/r2_m1_line/sidra.toml" << 'EOF'
name = "p42_r2_m1_line"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$T88_ROOT/r2_m1_line/src/worker.sdr" << 'EOF'
def pick(x, b) = { assert(b); x }
pub def run(b: Bool): Int = pick(1, b)
EOF
cat > "$T88_ROOT/r2_m1_line/src/main.sdr" << 'EOF'
use std.str.intToStr
use worker.run
def main(): Void = printLn(intToStr(run(false)))
EOF
(cd "$T88_ROOT/r2_m1_line" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" build --dev --contracts=check --runtime "$ABS_RT_88" -o "$T88_ROOT/binR2M1" >/dev/null 2>&1)
set +e
T88_R2M1_OUT1="$("$T88_ROOT/binR2M1" 2>&1)"
T88_R2M1_RC1=$?
set -e
if [ "$T88_R2M1_RC1" -eq 0 ] || ! printf '%s\n' "$T88_R2M1_OUT1" | grep -q "worker.sdr:1:"; then
    echo "FAIL [p42_r2_m1_line_before]: rc=$T88_R2M1_RC1 out='$T88_R2M1_OUT1'" >&2
    exit 1
fi
cat > "$T88_ROOT/r2_m1_line/src/worker.sdr" << 'EOF'
// shift line 1 to line 2
def pick(x, b) = { assert(b); x }
pub def run(b: Bool): Int = pick(1, b)
EOF
(cd "$T88_ROOT/r2_m1_line" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" build --dev --contracts=check --runtime "$ABS_RT_88" -o "$T88_ROOT/binR2M1" >/dev/null 2>&1)
set +e
T88_R2M1_OUT2="$("$T88_ROOT/binR2M1" 2>&1)"
T88_R2M1_RC2=$?
set -e
if [ "$T88_R2M1_RC2" -eq 0 ] || printf '%s\n' "$T88_R2M1_OUT2" | grep -q "worker.sdr:1:" || ! printf '%s\n' "$T88_R2M1_OUT2" | grep -q "worker.sdr:2:"; then
    echo "FAIL [p42_r2_m1_line_after]: rc=$T88_R2M1_RC2 out='$T88_R2M1_OUT2'" >&2
    exit 1
fi

# 88p. R2 Minor: Truncating immutable `.sdrcgu`/`.sdri` files to 0 bytes self-heals on rebuild and restores dev fast-path
mkdir -p "$T88_ROOT/r2_heal/src" "$T88_ROOT/heal_cache"
cat > "$T88_ROOT/r2_heal/sidra.toml" << 'EOF'
name = "p42_r2_heal"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$T88_ROOT/r2_heal/src/worker.sdr" << 'EOF'
pub def calc(x: Int): Int = x + 5
EOF
cat > "$T88_ROOT/r2_heal/src/main.sdr" << 'EOF'
use std.str.intToStr
use worker.calc
def main(): Void = printLn(intToStr(calc(10)))
EOF
(cd "$T88_ROOT/r2_heal" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/heal_cache" "$ABS_SIDRA_88" build --dev --runtime "$ABS_RT_88" -o "$T88_ROOT/binHeal" >/dev/null 2>&1)
assert_eq "p42_r2_heal_cold" "15" "$("$T88_ROOT/binHeal")"
T88_HEAL_COUNT=0
for hf in "$T88_ROOT/heal_cache/proj/sdri/"*.sdrcgu "$T88_ROOT/heal_cache/proj/sdri/"*.sdri; do
    if [ -f "$hf" ]; then
        : > "$hf"
        T88_HEAL_COUNT=$((T88_HEAL_COUNT + 1))
    fi
done
if [ "$T88_HEAL_COUNT" -lt 2 ]; then
    echo "FAIL [p42_r2_heal_setup]: expected >=2 immutable snapshot files, found $T88_HEAL_COUNT" >&2
    exit 1
fi
rm -f "$T88_ROOT/binHeal"
(cd "$T88_ROOT/r2_heal" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/heal_cache" "$ABS_SIDRA_88" build --dev --runtime "$ABS_RT_88" -o "$T88_ROOT/binHeal" >/dev/null 2>&1)
assert_eq "p42_r2_heal_rebuild" "15" "$("$T88_ROOT/binHeal")"
for hf in "$T88_ROOT/heal_cache/proj/sdri/"*.sdrcgu "$T88_ROOT/heal_cache/proj/sdri/"*.sdri; do
    if [ -f "$hf" ] && [ ! -s "$hf" ]; then
        echo "FAIL [p42_r2_heal_still_empty]: corrupted 0-byte snapshot did not self-heal: $hf" >&2
        exit 1
    fi
done
"$PYTHON" -c 'import pathlib, sys; p = pathlib.Path(sys.argv[1]); p.write_text(p.read_text().replace("x + 5", "x + 7"))' "$T88_ROOT/r2_heal/src/worker.sdr"
T88_HEAL_FAST="$(cd "$T88_ROOT/r2_heal" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/heal_cache" SIDRA_CACHE_STATS=1 "$ABS_SIDRA_88" build --dev --runtime "$ABS_RT_88" -o "$T88_ROOT/binHeal" 2>&1)"
assert_eq "p42_r2_heal_fast_after" "17" "$("$T88_ROOT/binHeal")"
if ! printf '%s\n' "$T88_HEAL_FAST" | grep -q "dev_fast_hit=1 dirty_mods=1 "; then
    echo "FAIL [p42_r2_heal_fast_hit]: expected dev_fast_hit=1 after self-heal, got: $T88_HEAL_FAST" >&2
    exit 1
fi

# 88q. R3 Blocker (POSIX): literal backslash dir `nested\src` must stay distinct from `nested/src`
if [ "$IS_WIN" = "0" ]; then
    mkdir -p "$T88_ROOT/r3_bs/nested\src" "$T88_ROOT/r3_bs/nested/src"
    cat > "$T88_ROOT/r3_bs/sidra.toml" << 'EOF'
name = "p42_r3_bs"
version = "0.1.0"
src_dir = 'nested\src'
entry = 'nested\src/main.sdr'
EOF
    cat > "$T88_ROOT/r3_bs/nested\src/worker.sdr" << 'EOF'
pub def val(x: Int): Int = x + 3
EOF
    cat > "$T88_ROOT/r3_bs/nested\src/main.sdr" << 'EOF'
use std.str.intToStr
use worker.val
def main(): Void = printLn(intToStr(val(1)))
EOF
    cp "$T88_ROOT/r3_bs/nested\src/"*.sdr "$T88_ROOT/r3_bs/nested/src/"
    (cd "$T88_ROOT/r3_bs" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check >/dev/null 2>&1)
    (cd "$T88_ROOT/r3_bs" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" build --dev --runtime "$ABS_RT_88" -o "$T88_ROOT/binR3Bs" >/dev/null 2>&1)
    assert_eq "p42_r3_bs_before" "4" "$("$T88_ROOT/binR3Bs")"
    cat > "$T88_ROOT/r3_bs/nested\src/worker.sdr" << 'EOF'
pub def val(x: Int): Int = x + 6
EOF
    (cd "$T88_ROOT/r3_bs" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" build --dev --runtime "$ABS_RT_88" -o "$T88_ROOT/binR3Bs" >/dev/null 2>&1)
    assert_eq "p42_r3_bs_after" "7" "$("$T88_ROOT/binR3Bs")"
    cat > "$T88_ROOT/r3_bs/nested\src/worker.sdr" << 'EOF'
pub def val(x: Int): String = "bad"
EOF
    set +e
    T88_R3BS_WARM="$(cd "$T88_ROOT/r3_bs" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check 2>&1)"
    T88_R3BS_RCW=$?
    T88_R3BS_COLD="$(cd "$T88_ROOT/r3_bs" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check --no-cache 2>&1)"
    T88_R3BS_RCC=$?
    set -e
    if [ "$T88_R3BS_RCW" -eq 0 ] || [ "$T88_R3BS_RCC" -eq 0 ] || [ "$T88_R3BS_WARM" != "$T88_R3BS_COLD" ]; then
        echo "FAIL [p42_r3_bs_check_err]: rcw=$T88_R3BS_RCW rcc=$T88_R3BS_RCC warm='$T88_R3BS_WARM' cold='$T88_R3BS_COLD'" >&2
        exit 1
    fi

    # 88r. R3 Major (POSIX): switching entry between two symlinks to the same file updates cached warning path
    mkdir -p "$T88_ROOT/r3_sym2/src"
    cat > "$T88_ROOT/r3_sym2/sidra.toml" << 'EOF'
name = "p42_r3_sym2"
version = "0.1.0"
entry = "src/first.sdr"
EOF
    cat > "$T88_ROOT/r3_sym2/src/main.sdr" << 'EOF'
use std.str.intToStr
def main(): Void = printLn(intToStr(i64ToInt(intToI64(1))))
EOF
    ln -sf main.sdr "$T88_ROOT/r3_sym2/src/first.sdr"
    ln -sf main.sdr "$T88_ROOT/r3_sym2/src/second.sdr"
    (cd "$T88_ROOT/r3_sym2" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check --json >/dev/null 2>&1)
    cat > "$T88_ROOT/r3_sym2/sidra.toml" << 'EOF'
name = "p42_r3_sym2"
version = "0.1.0"
entry = "src/second.sdr"
EOF
    T88_R3S2_JW="$(cd "$T88_ROOT/r3_sym2" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check --json 2>/dev/null)"
    T88_R3S2_JC="$(cd "$T88_ROOT/r3_sym2" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check --no-cache --json 2>/dev/null)"
    assert_eq "p42_r3_two_sym_entry_json" "$T88_R3S2_JC" "$T88_R3S2_JW"
    if printf '%s' "$T88_R3S2_JW" | grep -q "first.sdr" || ! printf '%s' "$T88_R3S2_JW" | grep -q "second.sdr"; then
        echo "FAIL [p42_r3_two_sym_entry_path]: expected second.sdr only, got: $T88_R3S2_JW" >&2
        exit 1
    fi

    # 88s. R4 Major (POSIX): switching `src_dir` between two directory symlinks updates both check warning and runtime contract path
    mkdir -p "$T88_ROOT/r4_dirsym/app" "$T88_ROOT/r4_dirsym/real_src"
    cat > "$T88_ROOT/r4_dirsym/real_src/worker.sdr" << 'EOF'
pub def boom(x: Int): Int = { assert(false); i64ToInt(intToI64(x)) }
EOF
    cat > "$T88_ROOT/r4_dirsym/app/main.sdr" << 'EOF'
use std.str.intToStr
use worker.boom
def main(): Void = printLn(intToStr(boom(1)))
EOF
    ln -s real_src "$T88_ROOT/r4_dirsym/first"
    ln -s real_src "$T88_ROOT/r4_dirsym/second"
    cat > "$T88_ROOT/r4_dirsym/sidra.toml" << 'EOF'
name = "p42_r4_dirsym"
version = "0.1.0"
src_dir = "first"
entry = "app/main.sdr"
EOF
    (cd "$T88_ROOT/r4_dirsym" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check --json >/dev/null 2>&1)
    (cd "$T88_ROOT/r4_dirsym" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" build --dev --contracts=check --runtime "$ABS_RT_88" -o "$T88_ROOT/binR4Dir" >/dev/null 2>&1)
    cat > "$T88_ROOT/r4_dirsym/sidra.toml" << 'EOF'
name = "p42_r4_dirsym"
version = "0.1.0"
src_dir = "second"
entry = "app/main.sdr"
EOF
    T88_R4D_JW="$(cd "$T88_ROOT/r4_dirsym" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check --json 2>/dev/null)"
    T88_R4D_JC="$(cd "$T88_ROOT/r4_dirsym" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check --no-cache --json 2>/dev/null)"
    assert_eq "p42_r4_dirsym_check_json" "$T88_R4D_JC" "$T88_R4D_JW"
    if printf '%s' "$T88_R4D_JW" | grep -q "first/worker.sdr" || ! printf '%s' "$T88_R4D_JW" | grep -q "second/worker.sdr"; then
        echo "FAIL [p42_r4_dirsym_check_path]: expected second/worker.sdr only, got: $T88_R4D_JW" >&2
        exit 1
    fi
    (cd "$T88_ROOT/r4_dirsym" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" build --dev --contracts=check --runtime "$ABS_RT_88" -o "$T88_ROOT/binR4Dir" >/dev/null 2>&1)
    set +e
    T88_R4D_OUT="$("$T88_ROOT/binR4Dir" 2>&1)"
    T88_R4D_RC=$?
    set -e
    if [ "$T88_R4D_RC" -eq 0 ] || printf '%s\n' "$T88_R4D_OUT" | grep -q "first/worker.sdr" || ! printf '%s\n' "$T88_R4D_OUT" | grep -q "second/worker.sdr:1:"; then
        echo "FAIL [p42_r4_dirsym_contract_path]: rc=$T88_R4D_RC out='$T88_R4D_OUT'" >&2
        exit 1
    fi

    # 88t. R4 Minor (POSIX): colon-containing directory `:source/main.sdr` preserves exact leading '/' in cached warning JSON
    mkdir -p "$T88_ROOT/r4_colon/:source"
    cat > "$T88_ROOT/r4_colon/sidra.toml" << 'EOF'
name = "p42_r4_colon"
version = "0.1.0"
src_dir = ":source"
entry = ":source/main.sdr"
EOF
    cat > "$T88_ROOT/r4_colon/:source/main.sdr" << 'EOF'
use std.str.intToStr
def main(): Void = printLn(intToStr(i64ToInt(intToI64(1))))
EOF
    (cd "$T88_ROOT/r4_colon" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check --json >/dev/null 2>&1)
    T88_R4C_JW="$(cd "$T88_ROOT/r4_colon" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check --json 2>/dev/null)"
    T88_R4C_JC="$(cd "$T88_ROOT/r4_colon" && SIDRA_HOME="$T88_ROOT/homeA" SIDRA_CACHE_DIR="$T88_ROOT/shared_cache" "$ABS_SIDRA_88" check --no-cache --json 2>/dev/null)"
    assert_eq "p42_r4_colon_dir_json" "$T88_R4C_JC" "$T88_R4C_JW"
    if ! printf '%s' "$T88_R4C_JW" | grep -q "/:source/main.sdr:2:"; then
        echo "FAIL [p42_r4_colon_dir_slash]: expected /:source/main.sdr:2:, got: $T88_R4C_JW" >&2
        exit 1
    fi
fi

echo "PASS [p42_incremental_sdri_and_crosswt]: .sdri per-module check, dev CGU fast-path, racy-mtime guard, soundness & cross-worktree cache verified"
PASS=$((PASS + 1))

# 89. P4.3 TyFresh(Int), O(N) Pass 6 Generalization & SymId Interning
echo "=== Section 89: P4.3 TyFresh(Int), O(N) Pass 6 & SymId Interning ==="
T89_ROOT="$TMP_DIR/t89_p43"
mkdir -p "$T89_ROOT"

# Case A: End-to-end semantic test (mode-polymorphic ADT instance, FunDeps, UIP,
# nested ExLet/ExField deferred zonking, and chained/recursive unannotated defs)
cat > "$T89_ROOT/p43_infer.sdr" << 'EOF'
use std.str.{intToStr}

data Wrap a { Wrap { unwrap: a, fnHold: Int -> a } }
data Box { Box { inner: Inner } }
data Inner { Inner { val: Int } }

concept Extract c v | c -> v {
    def extract(x: c): v
}

instance Extract (Wrap Int) Int {
    def extract(w) = w.unwrap + w.fnHold(10)
}

concept Tag a b {
    def tagVal(x: a): b
}

instance Tag Bool Int {
    def tagVal(b) = if (b) 7 else 3
}

// Forward-referenced & mutually dependent unannotated defs (tests O(N) Pass 6 watched-slot tracker)
def unannTop(x) = unannMid(x) + 1
def unannMid(y) = unannLeaf(y) * 2
def unannLeaf(z) = z + 5

def nestedLetAndField(b: Box): Int = {
    let a = b.inner;
    let c = a.val;
    let localPoly = x -> x;
    let d = localPoly(c);
    let e = localPoly(d + 1);
    e
}

def main(): Void = {
    let w = Wrap { unwrap: 12, fnHold: n -> n * 3 };
    let r1 = extract(w);
    let r2 = tagVal(true);
    let r3 = unannTop(4);
    let r4 = nestedLetAndField(Box { inner: Inner { val: 8 } });
    printLn(intToStr(r1) + ":" + intToStr(r2) + ":" + intToStr(r3) + ":" + intToStr(r4))
}
EOF
"$SIDRA_BIN" --dev --runtime "$SIDRA_RUNTIME" -o "$T89_ROOT/p43_infer$EXE_EXT" "$T89_ROOT/p43_infer.sdr"
assert_eq "p43_infer_semantics" "42:7:19:9" "$("$T89_ROOT/p43_infer$EXE_EXT")"

# Case B: Occurs check (infinite type) with TyFresh(Int)
cat > "$T89_ROOT/p43_occurs.sdr" << 'EOF'
def bad(x) = x(x)
def main(): Void = ()
EOF
if "$SIDRA_BIN" check --no-cache "$T89_ROOT/p43_occurs.sdr" >"$T89_ROOT/occurs.out" 2>&1; then
    echo "FAIL [p43_tyfresh_occurs_check]: expected occurs check error, but check succeeded" >&2
    exit 1
fi
if ! grep -q "Infinite type" "$T89_ROOT/occurs.out"; then
    echo "FAIL [p43_tyfresh_occurs_check]: expected 'Infinite type', got:" >&2
    cat "$T89_ROOT/occurs.out" >&2
    exit 1
fi

# Case C: Deprecated symbol fast-dispatch parity (deprecated symbols warn; non-deprecated with matching 2-char prefix don't)
cat > "$T89_ROOT/p43_dep.sdr" << 'EOF'
def bitHelper(x: Int): Int = x + 1
def stateVal(x: Int): Int = bitHelper(x)
def main(): Void = {
    let _ = eq(stateVal(1), 2);
    let _ = bitAnd(3, 1);
    ()
}
EOF
T89_DEP_OUT="$("$SIDRA_BIN" check --no-cache "$T89_ROOT/p43_dep.sdr" 2>&1)"
if ! printf "%s\n" "$T89_DEP_OUT" | grep -q "'eq' is deprecated" || ! printf "%s\n" "$T89_DEP_OUT" | grep -q "'bitAnd' is deprecated"; then
    echo "FAIL [p43_deprecated_hint_parity]: missing expected deprecation warnings" >&2
    printf "%s\n" "$T89_DEP_OUT" >&2
    exit 1
fi
if printf "%s\n" "$T89_DEP_OUT" | grep -q "'bitHelper'\|'stateVal'"; then
    echo "FAIL [p43_deprecated_hint_parity]: unexpected warning on non-deprecated symbol" >&2
    printf "%s\n" "$T89_DEP_OUT" >&2
    exit 1
fi

# Case D: Astra R1 regressions — Pass 6 explicit-annot between unannotated forward refs,
# generic ADT constructor expected-type propagation (Int32/Float32), >2M slot identity & overlapUnify
cat > "$T89_ROOT/p43_pass6_blocker.sdr" << 'EOF'
def getter() = later
def touch: Int -> Void = x -> { let _ = later(x); () }
def consume(): Bool = getter()(1)
def later(x) = 42
def main(): Void = ()
EOF
if "$SIDRA_BIN" check --no-cache "$T89_ROOT/p43_pass6_blocker.sdr" >"$T89_ROOT/p43_blocker.out" 2>&1; then
    echo "FAIL [p43_pass6_premature_gen]: expected type error for contradictory forward-ref return type" >&2
    exit 1
fi
if ! grep -q "Bool\|Int" "$T89_ROOT/p43_blocker.out"; then
    echo "FAIL [p43_pass6_premature_gen]: unexpected error output:" >&2
    cat "$T89_ROOT/p43_blocker.out" >&2
    exit 1
fi

# Astra R2 regressions: named tyvar bridging active unannotated placeholder (both orders + Bool positive case)
cat > "$T89_ROOT/p43_named_bridge_1.sdr" << 'EOF'
def pin: Int -> Void = x -> { let _tmp: a = later; () }
def touch: Int -> Void = x -> { let _ = later(x); () }
def getter() = later
def consume(): Bool = getter()(1)
def later(x) = 42
def main(): Void = ()
EOF
if "$SIDRA_BIN" check --no-cache "$T89_ROOT/p43_named_bridge_1.sdr" >"$T89_ROOT/p43_named_1.out" 2>&1; then
    echo "FAIL [p43_named_bridge_1]: expected type error when named tyvar bridges active placeholder" >&2
    exit 1
fi
cat > "$T89_ROOT/p43_named_bridge_2.sdr" << 'EOF'
def getter() = later
def pin: Int -> Void = x -> { let _tmp: a = later; () }
def touch: Int -> Void = x -> { let _ = later(x); () }
def consume(): Bool = getter()(1)
def later(x) = 42
def main(): Void = ()
EOF
if "$SIDRA_BIN" check --no-cache "$T89_ROOT/p43_named_bridge_2.sdr" >"$T89_ROOT/p43_named_2.out" 2>&1; then
    echo "FAIL [p43_named_bridge_2]: expected type error with getter first" >&2
    exit 1
fi
cat > "$T89_ROOT/p43_named_bridge_ok.sdr" << 'EOF'
def pin: Int -> Void = x -> { let _tmp: a = later; () }
def touch: Int -> Void = x -> { let _ = later(x); () }
def getter() = later
def consume(): Bool = getter()(1)
def later(x) = x == 1
def main(): Void = ()
EOF
"$SIDRA_BIN" check --no-cache "$T89_ROOT/p43_named_bridge_ok.sdr" >/dev/null

# Astra R3 regressions: read-only FTV query must NOT path-compress temporary FunDep `tsNamed` bindings into placeholders
cat > "$T89_ROOT/p43_fundep_readonly_unsafe.sdr" << 'EOF'
concept Fd k v | k -> v { def proj(x: k): v }
instance Fd Int Int { def proj(x) = x }
def pin: Int -> Void = x -> { let _tmp: a = later; () }
def getter() = later
def (Fd k a, Fd k Int) => castAt(key: k, x: a): Int = x
def consume(): Bool = getter()
def later = 42
def main(): Void = ()
EOF
if "$SIDRA_BIN" check --no-cache "$T89_ROOT/p43_fundep_readonly_unsafe.sdr" >"$T89_ROOT/p43_fd_unsafe.out" 2>&1; then
    echo "FAIL [p43_fundep_readonly_unsafe]: expected type error (Int vs Bool)" >&2
    exit 1
fi
cat > "$T89_ROOT/p43_fundep_readonly_ok.sdr" << 'EOF'
concept Fd k v | k -> v { def proj(x: k): v }
instance Fd Int Int { def proj(x) = x }
def pin: Int -> Void = x -> { let _tmp: a = later; () }
def (Fd k a, Fd k Int) => castAt(key: k, x: a): Int = x
def later = true
def main(): Void = { pin(0); printLn(if (later && castAt(1, 7) == 7) "ok" else "bad") }
EOF
"$SIDRA_BIN" --dev --runtime "$SIDRA_RUNTIME" -o "$T89_ROOT/p43_fd_ok$EXE_EXT" "$T89_ROOT/p43_fundep_readonly_ok.sdr"
assert_eq "p43_fundep_readonly_ok" "ok" "$("$T89_ROOT/p43_fd_ok$EXE_EXT")"

# Astra R4 regressions: annotated def rigid type param `a` must save/restore any outer `tsNamed["a"]`
cat > "$T89_ROOT/p43_named_scope_bad.sdr" << 'EOF'
concept Fd k v | k -> v { def proj(x: k): v }
def pin: Int -> Void = x -> { let _tmp: a = later; () }
def getter() = later
def observe(): Int = { let _tmp: a = 42; getter() }
def (Fd k a, Fd k Int) => castAt(key: k, x: a): Int = x
def later = true
def main(): Void = ()
EOF
if "$SIDRA_BIN" check --no-cache "$T89_ROOT/p43_named_scope_bad.sdr" >"$T89_ROOT/p43_named_scope_bad.out" 2>&1; then
    echo "FAIL [p43_named_scope_bad]: expected type error (Bool vs Int)" >&2
    exit 1
fi
cat > "$T89_ROOT/p43_named_scope_ok.sdr" << 'EOF'
concept Fd k v | k -> v { def proj(x: k): v }
def pin: Int -> Void = x -> { let _tmp: a = later; () }
def getter() = later
def observe(): Int = { let _tmp: a = 42; getter() }
def (Fd k a, Fd k Int) => castAt(key: k, x: a): Int = x
def later = 42
def main(): Void = ()
EOF
"$SIDRA_BIN" check --no-cache "$T89_ROOT/p43_named_scope_ok.sdr" >/dev/null

# Astra R5 regressions: simultaneous outer tsNamed["a"] and rigid quantified param `a` must have distinct scoped identities
cat > "$T89_ROOT/p43_rigid_alpha_bad.sdr" << 'EOF'
def pin: Int -> Void = x -> { let _tmp: a = later; () }
def lock: Int -> Void = x -> { let _tmp: a = 42; () }
def (Eq a) => pick(x: a): a = later
def later = 42
def main(): Void = if (pick(true)) () else ()
EOF
if "$SIDRA_BIN" check --no-cache "$T89_ROOT/p43_rigid_alpha_bad.sdr" >"$T89_ROOT/p43_rigid_alpha_bad.out" 2>&1; then
    echo "FAIL [p43_rigid_alpha_bad]: expected rigid type param error for pick(x: a): a = later" >&2
    exit 1
fi
cat > "$T89_ROOT/p43_rigid_alpha_ok.sdr" << 'EOF'
def pin: Int -> Void = x -> { let _tmp: a = later; () }
def lock: Int -> Void = x -> { let _tmp: a = 42; () }
def (Eq a) => pick(x: a): a = x
def later = 42
def main(): Void = printLn(if (pick(true)) "ok" else "bad")
EOF
"$SIDRA_BIN" --dev --runtime "$SIDRA_RUNTIME" -o "$T89_ROOT/p43_rigid_alpha_ok$EXE_EXT" "$T89_ROOT/p43_rigid_alpha_ok.sdr"
assert_eq "p43_rigid_alpha_native" "ok" "$("$T89_ROOT/p43_rigid_alpha_ok$EXE_EXT")"

# Astra R6 regressions: skolem escape via forward placeholder, post-def outer `a`, legal polymorphic forward call, clean diagnostic name
cat > "$T89_ROOT/p43_rigid_escape.sdr" << 'EOF'
def seed: Int -> Void = x -> { let _t: z = 0; () }
def (Eq a) => pick(x: a): a = later
def bind: Int -> Void = x -> { let _t: a = 42; () }
def later = true
def useIt(): Int = pick(0)
def main(): Void = ()
EOF
if "$SIDRA_BIN" check --no-cache "$T89_ROOT/p43_rigid_escape.sdr" >"$T89_ROOT/p43_rigid_escape.out" 2>&1; then
    echo "FAIL [p43_rigid_escape]: expected rigid type parameter escape error" >&2
    exit 1
fi
cat > "$T89_ROOT/p43_post_a.sdr" << 'EOF'
def (Eq a) => ident(x: a): a = x
def seed: Int -> Void = x -> { let _t: a = 42; () }
def main(): Void = printLn(if (ident(true)) "ok" else "bad")
EOF
"$SIDRA_BIN" --dev --runtime "$SIDRA_RUNTIME" -o "$T89_ROOT/p43_post_a$EXE_EXT" "$T89_ROOT/p43_post_a.sdr"
assert_eq "p43_post_a_native" "ok" "$("$T89_ROOT/p43_post_a$EXE_EXT")"
cat > "$T89_ROOT/p43_legal_fwd.sdr" << 'EOF'
def seed: Int -> Void = x -> { let _t: z = 0; () }
def (Eq a) => pick(x: a): a = later(x)
def later(y) = y
def main(): Void = printLn(if (pick(true)) "ok" else "bad")
EOF
"$SIDRA_BIN" --dev --runtime "$SIDRA_RUNTIME" -o "$T89_ROOT/p43_legal_fwd$EXE_EXT" "$T89_ROOT/p43_legal_fwd.sdr"
assert_eq "p43_legal_fwd_native" "ok" "$("$T89_ROOT/p43_legal_fwd$EXE_EXT")"
cat > "$T89_ROOT/p43_rig_diag_name.sdr" << 'EOF'
def seed: Int -> Void = x -> { let _t: z = 0; () }
def (Eq a) => bad(x: a): Int = [x]
def main(): Void = ()
EOF
if "$SIDRA_BIN" check --no-cache "$T89_ROOT/p43_rig_diag_name.sdr" >"$T89_ROOT/p43_rig_diag.out" 2>&1; then
    echo "FAIL [p43_rig_diag_name]: expected type error" >&2
    exit 1
fi
if grep -q '\$rig_' "$T89_ROOT/p43_rig_diag.out"; then
    echo "FAIL [p43_rig_diag_name]: internal \$rig_ leaked into diagnostic:" >&2
    cat "$T89_ROOT/p43_rig_diag.out" >&2
    exit 1
fi

# Astra R7 regressions: two distinct polymorphic defs sharing an unannotated forward polymorphic identity
# (both same-name a/a and distinct-name a/b), while still rejecting same-def rigid collapse through a forward def
cat > "$T89_ROOT/p43_shared_fwd_aa.sdr" << 'EOF'
def (Eq a) => first(x: a): a = later(x)
def (Eq a) => second(x: a): a = later(x)
def later(y) = y
def main(): Void = printLn(if (first(true) && second(1) == 1) "ok" else "bad")
EOF
"$SIDRA_BIN" --dev --runtime "$SIDRA_RUNTIME" -o "$T89_ROOT/p43_shared_fwd_aa$EXE_EXT" "$T89_ROOT/p43_shared_fwd_aa.sdr"
assert_eq "p43_shared_fwd_aa_native" "ok" "$("$T89_ROOT/p43_shared_fwd_aa$EXE_EXT")"
cat > "$T89_ROOT/p43_shared_fwd_ab.sdr" << 'EOF'
def (Eq a) => first(x: a): a = later(x)
def (Eq b) => second(x: b): b = later(x)
def later(y) = y
def main(): Void = printLn(if (first(true) && second(1) == 1) "ok" else "bad")
EOF
"$SIDRA_BIN" --dev --runtime "$SIDRA_RUNTIME" -o "$T89_ROOT/p43_shared_fwd_ab$EXE_EXT" "$T89_ROOT/p43_shared_fwd_ab.sdr"
assert_eq "p43_shared_fwd_ab_native" "ok" "$("$T89_ROOT/p43_shared_fwd_ab$EXE_EXT")"
cat > "$T89_ROOT/p43_same_def_collapse.sdr" << 'EOF'
def (Eq a, Eq b) => bad(x: a, y: b): a = later(x, y)
def later(u, v) = v
def main(): Void = ()
EOF
if "$SIDRA_BIN" check --no-cache "$T89_ROOT/p43_same_def_collapse.sdr" >"$T89_ROOT/p43_collapse.out" 2>&1; then
    echo "FAIL [p43_same_def_collapse]: expected rigid type param collapse error" >&2
    exit 1
fi

cat > "$T89_ROOT/p43_ctor_expected.sdr" << 'EOF'
use std.str.{intToStr}

data PosBox a { PosBox(a) }
data RecBox a { RecBox { value: a } }

def boxedPos(): PosBox Int32 = PosBox(1)
def boxedRec(): RecBox Int32 = RecBox { value: 2 }
def boxedF32(): PosBox Float32 = PosBox(1.5)

def main(): Void = {
    let a = match boxedPos() { PosBox(v) -> i32ToInt(v) };
    let b = match boxedRec() { RecBox { value: v } -> i32ToInt(v) };
    let c = match boxedF32() { PosBox(v) -> floatToInt(f32ToFloat(v) * 2.0) };
    printLn(intToStr(a) + ":" + intToStr(b) + ":" + intToStr(c))
}
EOF
"$SIDRA_BIN" --dev --runtime "$SIDRA_RUNTIME" -o "$T89_ROOT/p43_ctor_expected$EXE_EXT" "$T89_ROOT/p43_ctor_expected.sdr"
assert_eq "p43_ctor_expected_types" "1:2:3" "$("$T89_ROOT/p43_ctor_expected$EXE_EXT")"

# Case E: SymTable + >2M fresh-slot identity + overlapUnify whitebox unit test
T89_SYM="$T89_ROOT/sym_unit"
mkdir -p "$T89_SYM/src/infer"
cp src/sym.sdr "$T89_SYM/src/sym.sdr"
cp src/ast.sdr "$T89_SYM/src/ast.sdr"
cp src/diag.sdr "$T89_SYM/src/diag.sdr"
cp src/infer/unify.sdr "$T89_SYM/src/infer/unify.sdr"
cat > "$T89_SYM/src/parser.sdr" << 'EOF'
use ast.{Scheme, ScmMono, TyVoid}
pub def parseTypeSchemeFromStr(_: String): Scheme = ScmMono(TyVoid)
EOF
cat > "$T89_SYM/sidra.toml" << 'EOF'
name = "t89_sym_unit"
version = "0.1.0"
entry = "src/main.sdr"
EOF
cat > "$T89_SYM/src/main.sdr" << 'EOF'
use std.option.{Some, None}
use std.result.{Ok, Err}
use std.map.{mapNew}
use std.str.{intToStr}
use ast.{emptySpan, TyVar, TyFresh, TyCon, TyTuple, typesEqual}
use sym.{symTableNew, symIntern, symLookupOrNeg, symResolve, symCount}
use infer.unify.{
    initInferCtx, freshVar, freshModeVar,
    tySubstNew, tySubstWithCap, substGet, substGetSlot, substInsertSlot, substRemove, substLen,
    unifyTypes, overlapUnify
}

def main(): Void = {
    let st = symTableNew();
    let a = symIntern(st, "Add");
    let b = symIntern(st, "Eq");
    let a2 = symIntern(st, "Add");
    let miss = symLookupOrNeg(st, "Missing");
    let hit = symLookupOrNeg(st, "Eq");

    // >2,000,000 and >2,000,000,000 fresh var & mode var identity parity across dense/sparse TySubst
    let ctx = initInferCtx();
    ctx.unique <- 2000000;
    let fv = freshVar(ctx);
    let fm = freshModeVar(ctx);
    ctx.unique <- 2000000000;
    let fv2b = freshVar(ctx);
    let eqHi = typesEqual(fv, TyVar(".2000001")) && typesEqual(fm, TyVar(".$m2000002")) && typesEqual(fv2b, TyVar(".2000000001"));
    let denseSub = tySubstWithCap(8);
    let sparseSub = tySubstNew();
    let occursBad = match (
        unifyTypes(denseSub, fv, TyTuple([TyVar(".2000001")]), emptySpan()),
        unifyTypes(denseSub, fv2b, TyTuple([TyVar(".2000000001")]), emptySpan())
    ) {
        (Err(_), Err(_)) -> true,
        _ -> false,
    };
    substInsertSlot(denseSub, 4000002, TyCon("Int"));
    substInsertSlot(sparseSub, 4000005, TyCon("$Local"));
    let rdOk = match (substGet(denseSub, ".2000001"), substGet(sparseSub, ".$m2000002")) {
        (Some(TyCon("Int")), Some(TyCon("$Local"))) -> true,
        _ -> false,
    };
    substRemove(denseSub, ".2000001");
    substRemove(sparseSub, ".$m2000002");
    let rmOk = match (substGetSlot(denseSub, 4000002), substGetSlot(sparseSub, 4000005)) {
        (None, None) -> substLen(denseSub) == 0 && substLen(sparseSub) == 0,
        _ -> false,
    };
    let ovOk = overlapUnify(mapNew(), TyFresh(2), TyVar(".1")) && overlapUnify(mapNew(), TyVar(".1"), TyFresh(2));

    let flags =
        (if (eqHi) "1" else "0")
        + (if (occursBad) "1" else "0")
        + (if (rdOk) "1" else "0")
        + (if (rmOk) "1" else "0")
        + (if (ovOk) "1" else "0");
    printLn(intToStr(a) + "|" + intToStr(b) + "|" + intToStr(a2) + "|" + intToStr(miss) + "|" + intToStr(hit) + "|" + symResolve(st, b) + "|" + intToStr(symCount(st)) + "|" + flags)
}
EOF
ABS_SIDRA_89="$(cd "$(dirname "$SIDRA_BIN")" && pwd)/$(basename "$SIDRA_BIN")"
ABS_RT_89="$(cd "$(dirname "$SIDRA_RUNTIME")" && pwd)/$(basename "$SIDRA_RUNTIME")"
(cd "$T89_SYM" && "$ABS_SIDRA_89" build --dev --runtime "$ABS_RT_89" -o "$T89_ROOT/t89_sym$EXE_EXT")
assert_eq "p43_sym_table_unit" "0|1|0|-1|1|Eq|2|11111" "$("$T89_ROOT/t89_sym$EXE_EXT")"

"$SIDRA_BIN" --dev -e -o "$T89_ROOT/det1.ll" "$T89_ROOT/p43_infer.sdr"
"$SIDRA_BIN" --dev -e -o "$T89_ROOT/det2.ll" "$T89_ROOT/p43_infer.sdr"
if ! diff -u "$T89_ROOT/det1.ll" "$T89_ROOT/det2.ll" >/dev/null; then
    echo "FAIL [p43_ir_determinism]: repeated emit-llvm runs produced different IR" >&2
    exit 1
fi


# Case R8a: Cross-def shared polymorphic placeholder returning tuple (distinct rigid names)
# Must map the canonical shared root back to each caller's own rigid param in Pass 7 so
# monomorphization never sees a free type var from another def (`extractvalue { i1, i8 }`).
cat > "$T89_ROOT/p43_r8_tuple.sdr" << 'EOF'
def (Eq a) => first(x: a): a = { let (v, _) = later(x); v }
def (Eq b) => second(x: b): b = { let (_, v) = later(x); v }
def later(x) = (x, x)
def main(): Void = printLn(if (first(true) && second(7) == 7) "ok" else "bad")
EOF
"$SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$T89_ROOT/p43_r8_tuple$EXE_EXT" "$T89_ROOT/p43_r8_tuple.sdr"
assert_eq "p43_r8_tuple_native" "ok" "$("$T89_ROOT/p43_r8_tuple$EXE_EXT")"

# Case R8b: 3-def chain sharing an unannotated forward tuple helper
cat > "$T89_ROOT/p43_r8_tuple3.sdr" << 'EOF'
def (Eq a) => first(x: a): a = { let (v, _) = later(x); v }
def (Eq b) => second(x: b): b = { let (_, v) = later(x); v }
def (Eq c) => third(x: c): c = { let (v, _) = later(x); v }
def later(x) = (x, x)
def main(): Void = printLn(if (first(true) && second(7) == 7 && third("x") == "x") "ok" else "bad")
EOF
"$SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$T89_ROOT/p43_r8_tuple3$EXE_EXT" "$T89_ROOT/p43_r8_tuple3.sdr"
assert_eq "p43_r8_tuple3_native" "ok" "$("$T89_ROOT/p43_r8_tuple3$EXE_EXT")"

# Case R8c: 2-param distinct-vars forward helper shared across two callers with distinct param names
cat > "$T89_ROOT/p43_r8_pair2.sdr" << 'EOF'
def (Eq a, Eq b) => first(x: a, y: b): a = { let (u, _) = later(x, y); u }
def (Eq c, Eq d) => second(x: c, y: d): d = { let (_, v) = later(x, y); v }
def later(x, y) = (x, y)
def main(): Void = printLn(if (first(true, 1) && second("a", 7) == 7) "ok" else "bad")
EOF
"$SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$T89_ROOT/p43_r8_pair2$EXE_EXT" "$T89_ROOT/p43_r8_pair2.sdr"
assert_eq "p43_r8_pair2_native" "ok" "$("$T89_ROOT/p43_r8_pair2$EXE_EXT")"

# Case R8d: FunDep givenEqSub proves `a = b` inside `first` while sharing forward `later` with `second`
cat > "$T89_ROOT/p43_r8_fd_shared.sdr" << 'EOF'
concept Out k v | k -> v { def out(x: k): v }
instance Out Int Bool { def out(x) = x == 1 }
def (Out k a, Out k b) => first(key: k, x: a, y: b): a = later(x, y)
def (Eq c) => second(x: c): c = later(x, x)
def later(x, y) = y
def main(): Void = printLn(if (first(1, false, true) && second(7) == 7) "ok" else "bad")
EOF
"$SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$T89_ROOT/p43_r8_fd_shared$EXE_EXT" "$T89_ROOT/p43_r8_fd_shared.sdr"
assert_eq "p43_r8_fd_shared_native" "ok" "$("$T89_ROOT/p43_r8_fd_shared$EXE_EXT")"

# Case R9a: Two callers both spell their independent rigid param `a` and each constrains
# a distinct parameter of a forward unannotated `later(x, y)`. Unrenaming `later`'s
# generalized scheme must disambiguate `$rig_1_a` and `$rig_2_a` instead of collapsing to `[a, a]`.
cat > "$T89_ROOT/p43_r9_pair_aa.sdr" << 'EOF'
def (Eq a) => first(x: a): a = { let _f = y -> later(x, y); x }
def (Eq a) => second(x: a): a = { let _g = y -> later(y, x); x }
def later(x, y) = (x, y)
def main(): Void = { let (b, n) = later(true, 7); printLn(if (first(b) && second(n) == 7) "ok" else "bad") }
EOF
"$SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$T89_ROOT/p43_r9_pair_aa$EXE_EXT" "$T89_ROOT/p43_r9_pair_aa.sdr"
assert_eq "p43_r9_pair_aa_native" "ok" "$("$T89_ROOT/p43_r9_pair_aa$EXE_EXT")"

# Case R9b: 3 independent callers all spelling `a`, constraining 3 distinct params of `later3`
cat > "$T89_ROOT/p43_r9_triple_aaa.sdr" << 'EOF'
def (Eq a) => f1(x: a): a = { let _k = (y, z) -> later3(x, y, z); x }
def (Eq a) => f2(x: a): a = { let _k = (y, z) -> later3(y, x, z); x }
def (Eq a) => f3(x: a): a = { let _k = (y, z) -> later3(y, z, x); x }
def later3(x, y, z) = (x, y, z)
def main(): Void = { let (b, n, s) = later3(true, 7, "ok"); printLn(if (f1(b) && f2(n) == 7) f3(s) else "bad") }
EOF
"$SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$T89_ROOT/p43_r9_triple_aaa$EXE_EXT" "$T89_ROOT/p43_r9_triple_aaa.sdr"
assert_eq "p43_r9_triple_aaa_native" "ok" "$("$T89_ROOT/p43_r9_triple_aaa$EXE_EXT")"

# Case R10a: Nested polymorphic `let pair = (x, y) -> later(x, y)` before `later` when two earlier
# callers both spell their rigid param `a`. `ExLet` binder `vd.vscm` must share the exact same
# globally-injective foreign unrenaming as its RHS `v`.
cat > "$T89_ROOT/p43_r10_local_aa.sdr" << 'EOF'
def (Eq a) => first(x: a): a = { let _f = y -> later(x, y); x }
def (Eq a) => second(x: a): a = { let _g = y -> later(y, x); x }
def test(): Bool = { let pair = (x, y) -> later(x, y); let (b, n) = pair(true, 7); b && n == 7 }
def later(x, y) = (x, y)
def main(): Void = printLn(if (test() && first(true) && second(7) == 7) "ok" else "bad")
EOF
"$SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$T89_ROOT/p43_r10_local_aa$EXE_EXT" "$T89_ROOT/p43_r10_local_aa.sdr"
assert_eq "p43_r10_local_aa_native" "ok" "$("$T89_ROOT/p43_r10_local_aa$EXE_EXT")"

# Case R10b: Nested polymorphic `let pair = y -> ...` capturing outer rigid `x: a` while quantifying
# a foreign `$rig_1_a` (also originally spelled `a`). Foreign `$rig_1_a` must map to `a$1` instead
# of capturing `test`'s own `a`.
cat > "$T89_ROOT/p43_r10_capture_aa.sdr" << 'EOF'
def (Eq a) => first(x: a): a = { let _g = y -> later(y, x); x }
def (Eq a) => test(x: a): Bool = {
    let pair = y -> { let _ = later(x, y); (x, y) };
    let (v, n) = pair(7);
    v == x && n == 7
}
def later(x, y) = (x, y)
def main(): Void = printLn(if (test(true)) "ok" else "bad")
EOF
"$SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$T89_ROOT/p43_r10_capture_aa$EXE_EXT" "$T89_ROOT/p43_r10_capture_aa.sdr"
assert_eq "p43_r10_capture_aa_native" "ok" "$("$T89_ROOT/p43_r10_capture_aa$EXE_EXT")"

# Case R10c: Nested polymorphic `let pair = y -> ...` where outer rigid `x: a` appears ONLY in the
# captured closure body (NOT in `pair`'s scheme `forall a$1. a$1 -> a$1`).
cat > "$T89_ROOT/p43_r10_env_aa.sdr" << 'EOF'
def (Eq a) => first(x: a): a = { let _g = y -> later(y, x); x }
def (Eq a) => test(x: a): Bool = {
    let pair = y -> { let _ = later(x, y); if (x == x) y else y };
    let n = pair(7);
    n == 7
}
def later(x, y) = (x, y)
def main(): Void = printLn(if (test(true)) "ok" else "bad")
EOF
"$SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$T89_ROOT/p43_r10_env_aa$EXE_EXT" "$T89_ROOT/p43_r10_env_aa.sdr"
assert_eq "p43_r10_env_aa_native" "ok" "$("$T89_ROOT/p43_r10_env_aa$EXE_EXT")"

# Case R11a/b: Plain-annotated `first(x: a): a` (no constraint, raw `TyVar("a")`) alongside
# constrained `(Eq a) => test(x: a): Bool` (`$rig_1_a`). Escaping pre-existing raw `a` in `test`
# to `a$raw` before restoring `$rig_1_a -> a` prevents capture in both tuple-return and body-only env cases.
cat > "$T89_ROOT/p43_r11_plain_capture_aa.sdr" << 'EOF'
def first(x: a): a = { let _g = y -> later(y, x); x }
def (Eq a) => test(x: a): Bool = {
    let pair = y -> { let _ = later(x, y); (x, y) };
    let (v, n) = pair(7);
    v == x && n == 7
}
def later(x, y) = (x, y)
def main(): Void = printLn(if (test(true)) "ok" else "bad")
EOF
"$SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$T89_ROOT/p43_r11_plain_capture_aa$EXE_EXT" "$T89_ROOT/p43_r11_plain_capture_aa.sdr"
assert_eq "p43_r11_plain_capture_aa_native" "ok" "$("$T89_ROOT/p43_r11_plain_capture_aa$EXE_EXT")"

cat > "$T89_ROOT/p43_r11_plain_env_aa.sdr" << 'EOF'
def first(x: a): a = { let _g = y -> later(y, x); x }
def (Eq a) => test(x: a): Bool = {
    let pair = y -> { let _ = later(x, y); if (x == x) y else y };
    let n = pair(7);
    n == 7
}
def later(x, y) = (x, y)
def main(): Void = printLn(if (test(true)) "ok" else "bad")
EOF
"$SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$T89_ROOT/p43_r11_plain_env_aa$EXE_EXT" "$T89_ROOT/p43_r11_plain_env_aa.sdr"
assert_eq "p43_r11_plain_env_aa_native" "ok" "$("$T89_ROOT/p43_r11_plain_env_aa$EXE_EXT")"

# Case R12a/b/c: Local polymorphic `let id = y -> laterA(y)` inside `second(x: b)` when `laterB(x)`
# later unifies `second`'s rigid param with `first`'s `$rig_1_a` (cross-def mapping). Must alpha-avoid
# `id`'s bound `$rig_1_a` before `zonkForm` and respect `ExLet` shadowing during `localSub`, both
# without and with capturing outer `x: b` inside `id`.
cat > "$T89_ROOT/p43_r12_short_ba.sdr" << 'EOF'
def (Eq a) => first(x: a): a = laterA(x)
def (Eq b) => second(x: b): b = {
    let id = y -> laterA(y);
    let n: Int = id(7);
    if (n == 7) laterB(x) else x
}
def laterB(y) = laterA(y)
def laterA(y) = y
def main(): Void = printLn(if (first(1) == 1 && second(true)) "ok" else "bad")
EOF
"$SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$T89_ROOT/p43_r12_short_ba$EXE_EXT" "$T89_ROOT/p43_r12_short_ba.sdr"
assert_eq "p43_r12_short_ba_native" "ok" "$("$T89_ROOT/p43_r12_short_ba$EXE_EXT")"

cat > "$T89_ROOT/p43_r12_short_aa.sdr" << 'EOF'
def (Eq a) => first(x: a): a = laterA(x)
def (Eq a) => second(x: a): a = {
    let id = y -> laterA(y);
    let n: Int = id(7);
    if (n == 7) laterB(x) else x
}
def laterB(y) = laterA(y)
def laterA(y) = y
def main(): Void = printLn(if (first(1) == 1 && second(true)) "ok" else "bad")
EOF
"$SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$T89_ROOT/p43_r12_short_aa$EXE_EXT" "$T89_ROOT/p43_r12_short_aa.sdr"
assert_eq "p43_r12_short_aa_native" "ok" "$("$T89_ROOT/p43_r12_short_aa$EXE_EXT")"

cat > "$T89_ROOT/p43_r12_short_ba_capture.sdr" << 'EOF'
def (Eq a) => first(x: a): a = laterA(x)
def (Eq b) => second(x: b): b = {
    let id = y -> (laterA(y), x);
    let (n, v) = id(7);
    if (n == 7) laterB(v) else x
}
def laterB(y) = laterA(y)
def laterA(y) = y
def main(): Void = printLn(if (first(1) == 1 && second(true)) "ok" else "bad")
EOF
"$SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$T89_ROOT/p43_r12_short_ba_capture$EXE_EXT" "$T89_ROOT/p43_r12_short_ba_capture.sdr"
assert_eq "p43_r12_short_ba_capture_native" "ok" "$("$T89_ROOT/p43_r12_short_ba_capture$EXE_EXT")"

cat > "$T89_ROOT/p43_r12_unann_capture.sdr" << 'EOF'
def (Eq a) => first(x: a): a = laterA(x)
def second(x) = {
    let id = y -> (laterA(y), x);
    let (n, v) = id(7);
    let _ = laterA(x);
    if (n == 7) v else x
}
def laterA(y) = y
def main(): Void = printLn(if (first(1) == 1 && second(true)) "ok" else "bad")
EOF
"$SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$T89_ROOT/p43_r12_unann_capture$EXE_EXT" "$T89_ROOT/p43_r12_unann_capture.sdr"
assert_eq "p43_r12_unann_capture_native" "ok" "$("$T89_ROOT/p43_r12_unann_capture$EXE_EXT")"

# Case R13a/b/c: Plain-annotated `first(x: a): a` (raw `TyVar("a")`) sharing forward `laterA`/`laterB`
# with constrained `(Eq b) => second(x: b): b` (and same-name `(Eq a)` + local capture + invalid collapse).
cat > "$T89_ROOT/p43_r13_plain_forward.sdr" << 'EOF'
def first(x: a): a = laterA(x)
def (Eq b) => second(x: b): b = laterB(x)
def laterB(y) = laterA(y)
def laterA(y) = y
def main(): Void = printLn(if (first(1) == 1 && second(true)) "ok" else "bad")
EOF
"$SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$T89_ROOT/p43_r13_plain_forward$EXE_EXT" "$T89_ROOT/p43_r13_plain_forward.sdr"
assert_eq "p43_r13_plain_forward_native" "ok" "$("$T89_ROOT/p43_r13_plain_forward$EXE_EXT")"

cat > "$T89_ROOT/p43_r13_plain_forward_aa_cap.sdr" << 'EOF'
def first(x: a): a = laterA(x)
def (Eq a) => second(x: a): a = {
    let id = y -> (laterA(y), x);
    let (n, v) = id(7);
    if (n == 7) laterB(v) else x
}
def laterB(y) = laterA(y)
def laterA(y) = y
def main(): Void = printLn(if (first(1) == 1 && second(true)) "ok" else "bad")
EOF
"$SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$T89_ROOT/p43_r13_plain_forward_aa_cap$EXE_EXT" "$T89_ROOT/p43_r13_plain_forward_aa_cap.sdr"
assert_eq "p43_r13_plain_forward_aa_cap_native" "ok" "$("$T89_ROOT/p43_r13_plain_forward_aa_cap$EXE_EXT")"

cat > "$T89_ROOT/p43_r13_plain_collapse_bad.sdr" << 'EOF'
def first(x: a): a = later(x, x)
def (Eq b, Eq c) => second(x: b, y: c): b = later(x, y)
def later(x, y) = y
def main(): Void = printLn(if (first(1) == 1 && second(true, 7)) "ok" else "bad")
EOF
if "$SIDRA_BIN" check --no-cache "$T89_ROOT/p43_r13_plain_collapse_bad.sdr" >/dev/null 2>&1; then
    echo "FAIL [p43_r13_plain_collapse_bad]: expected rigid param collapse to be rejected" >&2
    exit 1
fi

# Case R14a/b: Structured FunDep equality `Out k a, Out k (List b)` (`a = List b`) with foreign `b -> c`
# must accept valid forwarding (`a -> List c`) while still rejecting concrete escape (`b -> Int`).
cat > "$T89_ROOT/p43_r14_structured_fd.sdr" << 'EOF'
concept Out k v | k -> v { def out(key: k): v }
instance Out Int (List Bool) { def out(key) = [true] }
def (Out k a, Out k (List b)) => first(key: k, xs: a, y: b): a = later(xs, y)
def second(x: c): List c = later([x], x)
def later(xs, y) = xs
def main(): Void = {
    let as1 = first(0, [true], false);
    let as2 = second(7);
    printLn(if (match (as1, as2) { (Cons(b, _), Cons(n, _)) -> b && n == 7, _ -> false }) "ok" else "bad")
}
EOF
"$SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$T89_ROOT/p43_r14_structured_fd$EXE_EXT" "$T89_ROOT/p43_r14_structured_fd.sdr"
assert_eq "p43_r14_structured_fd_native" "ok" "$("$T89_ROOT/p43_r14_structured_fd$EXE_EXT")"

cat > "$T89_ROOT/p43_r14_structured_fd_escape_bad.sdr" << 'EOF'
concept Out k v | k -> v { def out(key: k): v }
instance Out Int (List Bool) { def out(key) = [true] }
def (Out k a, Out k (List b)) => first(key: k, xs: a, y: b): a = later(xs, y)
def second(): List Int = later([1], 1)
def later(xs, y) = xs
def main(): Void = printLn("bad")
EOF
if "$SIDRA_BIN" check --no-cache "$T89_ROOT/p43_r14_structured_fd_escape_bad.sdr" >/dev/null 2>&1; then
    echo "FAIL [p43_r14_structured_fd_escape_bad]: expected concrete escape of b to Int to be rejected" >&2
    exit 1
fi

# Case R15a/b: Structural FunDep match `a = List b` vs `List c` WITHOUT passing `witness: b` to `later`
# (both plain `second(x: c)` and constrained `(Eq c) => second(x: c)`), plus concrete escape negative.
cat > "$T89_ROOT/p43_r15_witness.sdr" << 'EOF'
concept Out k v | k -> v { def out(key: k): v }
instance Out Int (List Bool) { def out(key) = [true] }
def (Out k a, Out k (List b)) => first(key: k, xs: a, witness: b): a = later(xs)
def second(x: c): List c = later([x])
def later(xs) = xs
def main(): Void = printLn(match (first(0, [true], false), second(7)) { (Cons(true, _), Cons(7, _)) -> "ok", _ -> "bad" })
EOF
"$SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$T89_ROOT/p43_r15_witness$EXE_EXT" "$T89_ROOT/p43_r15_witness.sdr"
assert_eq "p43_r15_witness_native" "ok" "$("$T89_ROOT/p43_r15_witness$EXE_EXT")"

cat > "$T89_ROOT/p43_r15_witness_eq.sdr" << 'EOF'
concept Out k v | k -> v { def out(key: k): v }
instance Out Int (List Bool) { def out(key) = [true] }
def (Out k a, Out k (List b)) => first(key: k, xs: a, witness: b): a = later(xs)
def (Eq c) => second(x: c): List c = later([x])
def later(xs) = xs
def main(): Void = printLn(match (first(0, [true], false), second(7)) { (Cons(true, _), Cons(7, _)) -> "ok", _ -> "bad" })
EOF
"$SIDRA_BIN" --dev --no-cache --runtime "$SIDRA_RUNTIME" -o "$T89_ROOT/p43_r15_witness_eq$EXE_EXT" "$T89_ROOT/p43_r15_witness_eq.sdr"
assert_eq "p43_r15_witness_eq_native" "ok" "$("$T89_ROOT/p43_r15_witness_eq$EXE_EXT")"

cat > "$T89_ROOT/p43_r15_witness_bool_bad.sdr" << 'EOF'
concept Out k v | k -> v { def out(key: k): v }
instance Out Int (List Bool) { def out(key) = [true] }
def (Out k a, Out k (List b)) => first(key: k, xs: a, witness: b): a = later(xs)
def second(): List Bool = later([true])
def later(xs) = xs
def main(): Void = printLn("bad")
EOF
if "$SIDRA_BIN" check --no-cache "$T89_ROOT/p43_r15_witness_bool_bad.sdr" >/dev/null 2>&1; then
    echo "FAIL [p43_r15_witness_bool_bad]: expected concrete List Bool escape to be rejected" >&2
    exit 1
fi

echo "PASS [p43_tyfresh_pass6_symid]: TyFresh(Int) unification/occurs-check/mode-ADT instances, O(N) Pass 6 forward-unann, SymId concept index, deprecated dispatch & IR determinism verified"
PASS=$((PASS + 1))

echo "All $PASS end-to-end test suites passed!"

