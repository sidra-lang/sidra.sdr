# Makefile for Sidra runtime library

ifeq ($(origin CC), default)
CC := clang
endif
CFLAGS = -c -O2 -Wall
IR_CFLAGS = -c -O2 -Wno-override-module -x ir
DEBUG_FLAGS = -D__DEBUG
SIDRA ?= ../build/sidra2
BASE_SEED ?= ../bootstrap/stage0_base.ll.xz
BASE_DEP := $(if $(wildcard $(SIDRA)),$(SIDRA),$(BASE_SEED))

# Source files
SRCS = base.sdr conc.sdr gc_aux.sdr gc.sdr sdr_sys.c
OBJS = base.o conc.o gc_aux.o gc.o sdr_sys.o

# Output directory (project root)
OUT_DIR = ../..

.PHONY: all clean debug

all: $(OUT_DIR)/runtime.o

# Emit freestanding IR from pure Sidra runtime modules (fallback to bootstrap seeds if sidra2 is absent)
base.ll: base.sdr $(BASE_DEP)
	@if [ -x "$(SIDRA)" ]; then \
		"$(SIDRA)" --freestanding -e base.sdr -o $@; \
	else \
		xz -dc "$(BASE_SEED)" > $@; \
	fi

conc.ll: conc.sdr $(BASE_DEP)
	@if [ -x "$(SIDRA)" ]; then \
		"$(SIDRA)" --freestanding -e conc.sdr -o $@; \
	else \
		xz -dc ../bootstrap/stage0_conc.ll.xz > $@; \
	fi

gc_aux.ll: gc_aux.sdr $(BASE_DEP)
	@if [ -x "$(SIDRA)" ]; then \
		"$(SIDRA)" --freestanding -e gc_aux.sdr -o $@; \
	else \
		xz -dc ../bootstrap/stage0_gc_aux.ll.xz > $@; \
	fi

gc.ll: gc.sdr $(BASE_DEP)
	@if [ -x "$(SIDRA)" ]; then \
		"$(SIDRA)" --freestanding -e gc.sdr -o $@; \
	else \
		xz -dc ../bootstrap/stage0_gc.ll.xz > $@; \
	fi

%.o: %.ll
	$(CC) $(IR_CFLAGS) -o $@ $<

sdr_sys.o: sdr_sys.c sdr_sys_win32.inc include/gc_bitmap.h include/gc.h include/sdrvalue.h include/sdr_os_thread.h
	$(CC) $(CFLAGS) -Iinclude -o $@ sdr_sys.c

# Combine into single runtime object using partial linking
$(OUT_DIR)/runtime.o: $(OBJS)
	ld -r -o $@ $(OBJS)

# Debug build with tracing output
debug: CFLAGS += $(DEBUG_FLAGS)
debug: clean all

clean:
	rm -f base.ll conc.ll gc_aux.ll gc.ll $(OBJS) $(OUT_DIR)/runtime.o
