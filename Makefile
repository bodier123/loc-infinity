.PHONY: check build audit test full paper

export LEAN_NUM_THREADS ?= 2
export OPENBLAS_NUM_THREADS = 1
export PYTHONDONTWRITEBYTECODE = 1
PYTHON ?= python3

check: audit test

build:
	lake build

audit: build
	lake env lean Audit.lean

test:
	$(PYTHON) scripts/check_wheel.py
	$(PYTHON) scripts/check_pooling.py
	$(PYTHON) scripts/check_lending.py
	$(PYTHON) scripts/check_one_copy.py
	$(PYTHON) scripts/sanity.py
	@set -eu; tmp=$$(mktemp -d); trap 'rm -rf "$$tmp"' EXIT; \
	  mkdir "$$tmp/Werner" "$$tmp/scripts"; \
	  cp scripts/gen_tail.py "$$tmp/scripts/"; \
	  $(PYTHON) "$$tmp/scripts/gen_tail.py"; \
	  cmp Werner/Tail.lean "$$tmp/Werner/Tail.lean"

full: check
	$(PYTHON) scripts/check_one_copy.py --all
	$(PYTHON) scripts/check_controls.py
	$(PYTHON) scripts/verify_werner_joint.py
	$(PYTHON) scripts/schedule.py
	$(PYTHON) scripts/swap_rates.py
	$(PYTHON) scripts/verify_werner_swap.py
	$(PYTHON) checks/extend_725.py
	$(PYTHON) checks/extend_725.py --audit
	$(PYTHON) checks/haar/verify.py
	$(PYTHON) checks/haar/verify.py --audit

paper:
	mkdir -p build
	@set -eu; for src in paper/main.tex paper/correlated.tex paper/pooling.tex paper/haar.tex; do \
	  if command -v pdflatex >/dev/null 2>&1; then \
	    pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build "$$src"; \
	    pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build "$$src"; \
	  else \
	    tectonic -X compile --outdir build "$$src"; \
	  fi; \
	done
