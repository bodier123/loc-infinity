.PHONY: check alln judge-proof build audit replay test meshes full paper

export LEAN_NUM_THREADS ?= 2
export OPENBLAS_NUM_THREADS = 1
export PYTHONDONTWRITEBYTECODE = 1
PYTHON ?= python3

check: audit test alln judge-proof

judge-proof: build
	lake env bash checks/judge/proof.sh

alln: build
	lake env lean checks/AllN.lean

# The judge reconstructs the pinned Lake file and adds Solution separately.
# Use a temporary config here too, building all helpers even if unreachable.
build:
	@set -eu; \
	  if [ ! -e Solution.lean ] && [ ! -e Solution ]; then exec lake build; fi; \
	  test -f Solution.lean || { echo 'Missing Solution.lean' >&2; exit 1; }; \
	  config=$$(mktemp ./solution-XXXXXXXX.toml); \
	  trap 'rm -f "$$config"' EXIT; \
	  cat lakefile.toml > "$$config"; \
	  printf '\n[[lean_lib]]\nname = "Solution"\nglobs = ["Solution.*"]\n' >> "$$config"; \
	  lake -f "$$config" build Goal Solution

audit: build
	lake env lean Audit.lean
	$(PYTHON) scripts/check_schedules.py

replay: build
	lake env lean --run checks/Replay.lean

test:
	$(PYTHON) scripts/check_alignment.py
	$(PYTHON) scripts/check_pairs.py
	$(PYTHON) scripts/check_angular.py
	$(PYTHON) scripts/check_wheel.py
	$(PYTHON) scripts/check_pooling.py
	$(PYTHON) scripts/check_sphere.py
	$(PYTHON) scripts/check_weighted.py
	$(PYTHON) scripts/check_lending.py
	$(PYTHON) scripts/check_one_copy.py
	$(PYTHON) scripts/check_reversed.py
	$(PYTHON) scripts/check_occupation.py
	$(PYTHON) scripts/spin_limit.py
	$(PYTHON) scripts/sanity.py
	@set -eu; tmp=$$(mktemp -d); trap 'rm -rf "$$tmp"' EXIT; \
	  mkdir "$$tmp/Werner" "$$tmp/scripts"; \
	  cp scripts/gen_tail.py "$$tmp/scripts/"; \
	  $(PYTHON) "$$tmp/scripts/gen_tail.py"; \
	  cmp Werner/Tail.lean "$$tmp/Werner/Tail.lean"

meshes:
	@set -eu; for checker in checks/extra/Werner_Correction_Checks/check_repair.py \
	    checks/extend_725.py checks/haar/verify.py; do \
	  echo "Checking $$checker on both meshes"; \
	  $(PYTHON) "$$checker"; \
	  $(PYTHON) "$$checker" --audit; \
	done

full: check meshes
	$(PYTHON) scripts/check_one_copy.py --all
	$(PYTHON) scripts/check_controls.py
	$(PYTHON) scripts/verify_werner_joint.py
	$(PYTHON) scripts/schedule.py
	$(PYTHON) scripts/swap_rates.py
	$(PYTHON) scripts/verify_werner_swap.py

paper:
	mkdir -p build
	@set -eu; for src in paper/*.tex; do \
	  if command -v pdflatex >/dev/null 2>&1; then \
	    for pass in 1 2; do \
	      pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error \
	        -output-directory=build "$$src"; \
	    done; \
	  else \
	    tectonic -X compile --keep-logs --outdir build "$$src"; \
	  fi; \
	  log="build/$$(basename "$$src" .tex).log"; \
	  test -s "$$log"; \
	  if grep -E 'undefined references|undefined citations|multiply defined' "$$log"; then exit 1; fi; \
	done
