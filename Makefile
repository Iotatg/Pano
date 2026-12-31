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

# True Stage-2 self-hosting fixed-point verification: Stage-N.c == Stage-(N+1).c bit-for-bit!
# Automatically performs a 3rd stage when runtime_c.pn / web_runtime.pn changed.
selfhost:
	./bin/pano emit-full compiler/main.pn -o /tmp/pano-s1.c
	gcc -O2 -pipe /tmp/pano-s1.c -lm -o /tmp/pano-s1
	/tmp/pano-s1 emit-full compiler/main.pn -o /tmp/pano-s2.c
	@if ! diff -q /tmp/pano-s1.c /tmp/pano-s2.c >/dev/null 2>&1; then \
		echo "runtime changed — running Stage-3 verification..."; \
		gcc -O2 -pipe /tmp/pano-s2.c -lm -o /tmp/pano-s2 && \
		/tmp/pano-s2 emit-full compiler/main.pn -o /tmp/pano-s3.c && \
		diff -u /tmp/pano-s2.c /tmp/pano-s3.c && \
		mv /tmp/pano-s3.c /tmp/pano-s2.c; \
	fi
	gcc -O3 -march=native -pipe /tmp/pano-s2.c -lm -o bin/pano
	cp /tmp/pano-s2.c bootstrap/pano.c
	rm -f /tmp/pano-s1 /tmp/pano-s2 /tmp/pano-s1.c /tmp/pano-s2.c /tmp/pano-s3.c
	@echo "selfhost OK: fixed-point verified (bit-for-bit identical!)"

check:
	./bin/pano check --batch compiler/*.pn

test:
	./bin/pano-test

bench:
	./bin/pano-bench

clean:
	rm -f bin/pano /tmp/pano-s* /tmp/pano_bench_*
