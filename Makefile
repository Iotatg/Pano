BOOTSTRAP ?= /data/workspace/Bun/pano/bin/pano

.PHONY: build check test bench clean

build:
	@chmod +x bin/pano-build bin/pano-test bin/pano-bench
	$(BOOTSTRAP) build compiler/main.pn -o bin/pano --release

check: build
	./bin/pano check --batch compiler/token.pn compiler/diagnostics.pn compiler/lexer.pn compiler/ast.pn compiler/parser.pn compiler/checker.pn compiler/codegen.pn compiler/vm.pn compiler/fmt.pn compiler/main.pn

test: build
	./bin/pano-test

bench: build
	./bin/pano-bench

clean:
	rm -f bin/pano /tmp/pano_bench_*
