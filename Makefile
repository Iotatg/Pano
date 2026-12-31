.PHONY: build bootstrap selfhost check test bench clean

# Default `make build` uses the self-hosted compiler directly (zero Python!).
build:
	@chmod +x bin/pano-build bin/pano-test bin/pano-bench
	@if [ -x bin/pano ]; then \
		$(MAKE) selfhost; \
	else \
		$(MAKE) bootstrap; \
	fi

# Fresh-clone bootstrap compiles the verified C snapshot (zero Python, zero external repo!).
bootstrap:
	@chmod +x bin/pano-build bin/pano-test bin/pano-bench
	gcc -O2 -pipe bootstrap/pano.c -lm -o bin/pano

# True Stage-2 self-hosting fixed-point verification: Stage-1.c == Stage-2.c bit-for-bit!
selfhost:
	./bin/pano emit-full compiler/main.pn -o /tmp/pano-s1.c
	gcc -O2 -pipe /tmp/pano-s1.c -lm -o /tmp/pano-s1
	/tmp/pano-s1 emit-full compiler/main.pn -o /tmp/pano-s2.c
	diff -u /tmp/pano-s1.c /tmp/pano-s2.c
	gcc -O3 -march=native -pipe /tmp/pano-s2.c -lm -o bin/pano
	cp /tmp/pano-s2.c bootstrap/pano.c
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
