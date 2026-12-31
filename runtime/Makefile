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
SIDRA_READY := $(if $(filter 1,$(shell test -x "$(SIDRA)" && echo 1)),1,0)
ifeq ($(SIDRA_READY),1)
  RUNTIME_COMPILER_DEP := $(SIDRA)
else ifeq ($(STAGE0_SIDRA_EXPLICIT),1)
  RUNTIME_COMPILER_DEP := $(STAGE0_SIDRA)
else
  RUNTIME_COMPILER_DEP := ensure-stage0
endif
RUNTIME_SRCS := $(wildcard src/*.sdr src/*/*.sdr)

# Source files
SRCS = $(RUNTIME_SRCS) sdr_pal.c sdr_os_fs.c sdr_os_net.c sdr_os_poll.c sdr_os_proc.c
OBJS = runtime_sdr.o conc_sdr.o sys_fs_sdr.o sdr_pal.o sdr_os_fs.o sdr_os_net.o sdr_os_poll.o sdr_os_proc.o

# Output directory (project root)
OUT_DIR = ../..

.PHONY: all clean debug ensure-stage0

all: $(OUT_DIR)/runtime.o

ensure-stage0:
	$(PYTHON) "$(FETCH_STAGE0)" --lock "$(STAGE0_LOCK)" --dest "$(STAGE0_DIR)"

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
	rm -f runtime_sdr.ll conc_sdr.ll sys_fs_sdr.ll $(OBJS) $(OUT_DIR)/runtime.o
