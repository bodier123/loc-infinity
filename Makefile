.PHONY: check build audit test full paper replay

export LEAN_NUM_THREADS ?= 2
export OPENBLAS_NUM_THREADS = 1
export PYTHONDONTWRITEBYTECODE = 1
PYTHON ?= python3

check: audit test

build:
	lake build

audit: build
	lake env lean Audit.lean
	$(PYTHON) scripts/check_schedules.py

replay: build
	lake env lean --run checks/Replay.lean

test:
	$(PYTHON) scripts/check_angular.py
	$(PYTHON) scripts/check_sphere.py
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

paper:
	mkdir -p build
	@if command -v pdflatex >/dev/null; then \
	  set -e; for pass in 1 2; do \
	    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error \
	      -output-directory=build paper/main.tex; \
	  done; \
	else \
	  tectonic -X compile --outdir build paper/main.tex; \
	fi
