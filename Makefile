BOOTSTRAP ?= /data/workspace/Bun/pano/bin/pano

.PHONY: build check test bench clean

build:
	@chmod +x bin/pano-build
	$(BOOTSTRAP) build compiler/main.pn -o bin/pano --release

check: build
	./bin/pano check compiler/main.pn
	./bin/pano check compiler/lexer.pn
	./bin/pano check compiler/parser.pn
	./bin/pano check compiler/checker.pn
	./bin/pano check compiler/codegen.pn
	./bin/pano check compiler/vm.pn
	./bin/pano check compiler/diagnostics.pn
	./bin/pano check compiler/token.pn
	./bin/pano check compiler/ast.pn
	./bin/pano check compiler/fmt.pn

test: build
	python3 tests/run_tests.py

bench: build
	python3 tests/bench_vs_rustc.py

clean:
	rm -f bin/pano /tmp/pano_bench_*
