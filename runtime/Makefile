# Makefile for Sidra runtime library

CC = cc
CFLAGS = -c -O2 -Wall
DEBUG_FLAGS = -D__DEBUG

# Source files (base runtime is now pure Sidra in runtime/base.sdr, built by root Makefile)
SRCS = runtime/gc_bitmap.c
OBJS = gc_bitmap.o

# Output directory (project root)
OUT_DIR = ../..

.PHONY: all clean debug

all: $(OUT_DIR)/runtime.o

# Compile gc_bitmap.c
gc_bitmap.o: runtime/gc_bitmap.c include/gc_bitmap.h include/gc.h include/sdrvalue.h
	$(CC) $(CFLAGS) -o $@ runtime/gc_bitmap.c

# Combine into single runtime object using partial linking
$(OUT_DIR)/runtime.o: gc_bitmap.o
	ld -r -o $@ gc_bitmap.o

# Debug build with tracing output
debug: CFLAGS += $(DEBUG_FLAGS)
debug: clean all

clean:
	rm -f $(OBJS) $(OUT_DIR)/runtime.o
