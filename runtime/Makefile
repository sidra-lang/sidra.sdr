# Makefile for Sidra runtime library

ifeq ($(origin CC), default)
CC := clang
endif
CFLAGS = -c -O2 -Wall
CFLAGS_COLD = $(filter-out -O0 -O1 -O2 -O3 -Os -Ofast -Oz,$(CFLAGS)) -Oz
IR_CFLAGS = -c -O2 -Wno-override-module -x ir
IR_CFLAGS_COLD = $(filter-out -O0 -O1 -O2 -O3 -Os -Ofast -Oz,$(IR_CFLAGS)) -Oz
DEBUG_FLAGS = -D__DEBUG
SIDRA ?= ../build/sidra2
RUNTIME_SEED ?= ../bootstrap/stage0_runtime.ll.xz
CONC_SEED ?= ../bootstrap/stage0_conc.ll.xz
BASE_FMT_SEED ?= ../bootstrap/stage0_base_fmt.ll.xz
GC_VERIFY_SEED ?= ../bootstrap/stage0_gc_verify.ll.xz
SYS_FS_SEED ?= ../bootstrap/stage0_sys_fs.ll.xz
HAVE_SIDRA := $(wildcard $(SIDRA))
HAVE_BASE_FMT_SEED := $(wildcard $(BASE_FMT_SEED))
USE_BASE_FMT := $(if $(HAVE_SIDRA),1,$(if $(HAVE_BASE_FMT_SEED),1,))
RUNTIME_DEP := $(if $(HAVE_SIDRA),$(SIDRA),$(RUNTIME_SEED))
CONC_DEP := $(if $(HAVE_SIDRA),$(SIDRA),$(CONC_SEED))
BASE_FMT_DEP := $(if $(HAVE_SIDRA),$(SIDRA),$(HAVE_BASE_FMT_SEED))
GC_VERIFY_DEP := $(if $(HAVE_SIDRA),$(SIDRA),$(GC_VERIFY_SEED))
SYS_FS_DEP := $(if $(HAVE_SIDRA),$(SIDRA),$(SYS_FS_SEED))
RUNTIME_SRCS := $(wildcard src/*.sdr)

# Source files
SRCS = $(RUNTIME_SRCS) sdr_pal.c sdr_os_fs.c sdr_os_net.c sdr_os_poll.c sdr_os_proc.c
OBJS = runtime_sdr.o conc_sdr.o $(if $(USE_BASE_FMT),base_fmt_sdr.o,) gc_verify_sdr.o sys_fs_sdr.o sdr_pal.o sdr_os_fs.o sdr_os_net.o sdr_os_poll.o sdr_os_proc.o

# Output directory (project root)
OUT_DIR = ../..

.PHONY: all clean debug

all: $(OUT_DIR)/runtime.o

# Emit freestanding IR from the unified pure Sidra runtime package (fallback to bootstrap seed if sidra2 is absent)
runtime_sdr.ll: $(RUNTIME_SRCS) $(RUNTIME_DEP)
	@if [ -x "$(SIDRA)" ]; then \
		"$(SIDRA)" --freestanding --no-project --src-root src -e src/runtime.sdr -o $@; \
	else \
		xz -dc "$(RUNTIME_SEED)" > $@; \
	fi

conc_sdr.ll: src/conc.sdr src/rt_types.sdr src/rt_externs.sdr $(CONC_DEP)
	@if [ -x "$(SIDRA)" ]; then \
		"$(SIDRA)" --freestanding --no-project --src-root src -e src/conc.sdr -o $@; \
	else \
		xz -dc "$(CONC_SEED)" > $@; \
	fi

base_fmt_sdr.ll: src/base_fmt.sdr src/rt_externs.sdr $(BASE_FMT_DEP)
	@if [ -x "$(SIDRA)" ]; then \
		"$(SIDRA)" --freestanding --no-project --src-root src -e src/base_fmt.sdr -o $@; \
	else \
		xz -dc "$(BASE_FMT_SEED)" > $@; \
	fi

gc_verify_sdr.ll: src/gc_verify.sdr src/rt_types.sdr src/rt_externs.sdr $(GC_VERIFY_DEP)
	@if [ -x "$(SIDRA)" ]; then \
		"$(SIDRA)" --freestanding --no-project --src-root src -e src/gc_verify.sdr -o $@; \
	else \
		xz -dc "$(GC_VERIFY_SEED)" > $@; \
	fi

sys_fs_sdr.ll: src/sys_fs.sdr src/rt_externs.sdr $(SYS_FS_DEP)
	@if [ -x "$(SIDRA)" ]; then \
		"$(SIDRA)" --freestanding --no-project --src-root src -e src/sys_fs.sdr -o $@; \
	else \
		xz -dc "$(SYS_FS_SEED)" > $@; \
	fi

base_fmt_sdr.o: base_fmt_sdr.ll
	$(CC) $(IR_CFLAGS_COLD) -o $@ $<

gc_verify_sdr.o: gc_verify_sdr.ll
	$(CC) $(IR_CFLAGS_COLD) -o $@ $<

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
	rm -f runtime_sdr.ll conc_sdr.ll base_fmt_sdr.ll gc_verify_sdr.ll sys_fs_sdr.ll $(OBJS) $(OUT_DIR)/runtime.o
