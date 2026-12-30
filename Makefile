BOOTSTRAP ?= /data/workspace/Bun/pano/bin/pano

.PHONY: build check test bench clean

build:
	@chmod +x bin/pano-build
	$(BOOTSTRAP) build compiler/main.pn -o bin/pano --release

check: build
	./bin/pano check --batch compiler/token.pn compiler/diagnostics.pn compiler/lexer.pn compiler/ast.pn compiler/parser.pn compiler/checker.pn compiler/codegen.pn compiler/vm.pn compiler/fmt.pn compiler/main.pn

test: build
	python3 tests/run_tests.py

bench: build
	python3 tests/bench_vs_rustc.py

clean:
	rm -f bin/pano /tmp/pano_bench_*
