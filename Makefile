BOOTSTRAP ?= /data/workspace/Bun/pano/bin/pano

.PHONY: build bootstrap selfhost check test bench clean

# Default `make build` uses the self-hosted compiler directly (zero Python, zero legacy repo!).
build:
	@chmod +x bin/pano-build bin/pano-test bin/pano-bench
	@if [ -x bin/pano ]; then \
		$(MAKE) selfhost; \
	else \
		$(MAKE) bootstrap; \
	fi

# One-time Stage-0 bootstrap from legacy repo, then promotes to Stage-1 self-hosted binary.
bootstrap:
	@chmod +x bin/pano-build bin/pano-test bin/pano-bench
	$(BOOTSTRAP) build compiler/main.pn -o /tmp/pano-s0 --release
	/tmp/pano-s0 emit-full compiler/main.pn -o /tmp/pano-s1.c
	gcc -O2 -pipe /tmp/pano-s1.c -lm -o bin/pano
	rm -f /tmp/pano-s0 /tmp/pano-s1.c

# True Stage-2 self-hosting fixed-point verification: Stage-1.c == Stage-2.c bit-for-bit!
selfhost:
	./bin/pano emit-full compiler/main.pn -o /tmp/pano-s1.c
	gcc -O2 -pipe /tmp/pano-s1.c -lm -o /tmp/pano-s1
	/tmp/pano-s1 emit-full compiler/main.pn -o /tmp/pano-s2.c
	diff -u /tmp/pano-s1.c /tmp/pano-s2.c
	gcc -O2 -pipe /tmp/pano-s2.c -lm -o bin/pano
	rm -f /tmp/pano-s1 /tmp/pano-s1.c /tmp/pano-s2.c
	@echo "selfhost OK: Stage-1.c == Stage-2.c (bit-for-bit identical!)"

check:
	./bin/pano check --batch compiler/*.pn

test:
	./bin/pano-test

bench:
	./bin/pano-bench

clean:
	rm -f bin/pano /tmp/pano-s* /tmp/pano_bench_*
