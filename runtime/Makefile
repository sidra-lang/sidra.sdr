# Makefile for Sidra runtime library

ifeq ($(origin CC), default)
CC := clang
endif
CFLAGS = -c -O2 -Wall
CFLAGS_COLD = $(CFLAGS) -Oz
IR_CFLAGS = -c -O2 -Wno-override-module -x ir
IR_CFLAGS_COLD = $(IR_CFLAGS) -Oz
DEBUG_FLAGS = -D__DEBUG
SIDRA ?= ../build/sidra2
STAGE0_DIR ?= ../build/stage0
ifeq ($(origin STAGE0_SIDRA),undefined)
  STAGE0_SIDRA := $(STAGE0_DIR)/bin/sidra
  STAGE0_SIDRA_EXPLICIT := 0
else
  STAGE0_SIDRA_EXPLICIT := 1
endif
STAGE0_LOCK ?= ../bootstrap/stage0.json
FETCH_STAGE0 ?= ../scripts/fetch_stage0.py
PYTHON ?= python3
COMPILER_STAMP := .compiler_stamp
RT_NON_COMPILER_GOALS := clean sdr_pal.o sdr_os_fs.o sdr_os_net.o sdr_os_poll.o sdr_os_proc.o
RT_NEED_COMPILER := $(if $(MAKECMDGOALS),$(if $(filter-out $(RT_NON_COMPILER_GOALS),$(MAKECMDGOALS)),1,0),1)
ifeq ($(RT_NEED_COMPILER),1)
  COMPILER_STAMP_STATUS := $(shell $(PYTHON) -c 'import hashlib, os, subprocess, sys; \
sidra, s0, s0_exp, s0_dir, s0_lock, fetcher, stamp = sys.argv[1:8]; \
is_exec = lambda p: bool(p) and os.path.isfile(p) and os.access(p, os.X_OK); \
comp = sidra if is_exec(sidra) else s0; \
(subprocess.run([sys.executable, fetcher, "--lock", s0_lock, "--dest", s0_dir], stdout=sys.stderr, check=True) if (not is_exec(sidra) and s0_exp == "0") else None); \
(sys.stderr.write(f"runtime/Makefile: compiler not executable: {comp}\n"), sys.exit(1)) if not is_exec(comp) else None; \
h = hashlib.sha256(); \
f = open(comp, "rb"); \
[h.update(c) for c in iter(lambda: f.read(1048576), b"")]; \
f.close(); \
val = f"{os.path.realpath(comp)}|{os.path.getsize(comp)}|{h.hexdigest()}\n"; \
old = open(stamp, "r", encoding="utf-8", errors="ignore").read() if os.path.isfile(stamp) else None; \
(open(stamp + ".tmp", "w", encoding="utf-8").write(val), os.replace(stamp + ".tmp", stamp), [os.remove(p) for p in ("runtime_sdr.ll", "conc_sdr.ll", "sys_fs_sdr.ll") if os.path.isfile(p)]) if old != val else None; \
print("OK")' "$(SIDRA)" "$(STAGE0_SIDRA)" "$(STAGE0_SIDRA_EXPLICIT)" "$(STAGE0_DIR)" "$(STAGE0_LOCK)" "$(FETCH_STAGE0)" "$(COMPILER_STAMP)")
  ifneq ($(COMPILER_STAMP_STATUS),OK)
    $(error Failed to prepare or stamp Sidra compiler for runtime build)
  endif
endif
RUNTIME_COMPILER_DEP := $(COMPILER_STAMP)
RUNTIME_SRCS := $(wildcard src/*.sdr src/*/*.sdr)

# Source files
SRCS = $(RUNTIME_SRCS) sdr_pal.c sdr_os_fs.c sdr_os_net.c sdr_os_poll.c sdr_os_proc.c
OBJS = runtime_sdr.o conc_sdr.o sys_fs_sdr.o sdr_pal.o sdr_os_fs.o sdr_os_net.o sdr_os_poll.o sdr_os_proc.o

# Output directory (project root)
OUT_DIR = ../..

.PHONY: all clean debug

all: $(OUT_DIR)/runtime.o

# Emit freestanding IR from the unified pure Sidra runtime package (fallback to Stage-0 binary if sidra2 is absent)
runtime_sdr.ll: $(RUNTIME_SRCS) $(RUNTIME_COMPILER_DEP)
	@COMP="$(SIDRA)"; \
	if [ ! -x "$$COMP" ]; then COMP="$(STAGE0_SIDRA)"; fi; \
	"$$COMP" --freestanding --no-project --src-root src -e src/runtime.sdr -o $@

conc_sdr.ll: src/conc.sdr src/rc_types.sdr src/rc_types/kernel.sdr src/rc_cycle_kernel.sdr src/rt_externs.sdr $(RUNTIME_COMPILER_DEP)
	@COMP="$(SIDRA)"; \
	if [ ! -x "$$COMP" ]; then COMP="$(STAGE0_SIDRA)"; fi; \
	"$$COMP" --freestanding --no-project --src-root src -e src/conc.sdr -o $@

sys_fs_sdr.ll: src/sys_fs.sdr src/rt_externs.sdr $(RUNTIME_COMPILER_DEP)
	@COMP="$(SIDRA)"; \
	if [ ! -x "$$COMP" ]; then COMP="$(STAGE0_SIDRA)"; fi; \
	"$$COMP" --freestanding --no-project --src-root src -e src/sys_fs.sdr -o $@

sys_fs_sdr.o: sys_fs_sdr.ll
	$(CC) $(IR_CFLAGS_COLD) -o $@ $<

sdr_os_fs.o: sdr_os_fs.c include/*.h
	$(CC) $(CFLAGS_COLD) -Iinclude -o $@ $<

sdr_os_net.o: sdr_os_net.c include/*.h
	$(CC) $(CFLAGS_COLD) -Iinclude -o $@ $<

sdr_os_proc.o: sdr_os_proc.c include/*.h
	$(CC) $(CFLAGS_COLD) -Iinclude -o $@ $<

%.o: %.ll
	$(CC) $(IR_CFLAGS) -o $@ $<

%.o: %.c include/*.h
	$(CC) $(CFLAGS) -Iinclude -o $@ $<

# Combine into single runtime object using partial linking
$(OUT_DIR)/runtime.o: $(OBJS)
	ld -r -o $@ $(OBJS)

# Debug build with tracing output
debug: CFLAGS += $(DEBUG_FLAGS)
debug: clean all

clean:
	rm -f runtime_sdr.ll conc_sdr.ll sys_fs_sdr.ll $(COMPILER_STAMP) $(OBJS) $(OUT_DIR)/runtime.o
