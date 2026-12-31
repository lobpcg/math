PAPER = saddle_point_spectral_bounds
PYTHON ?= python3
PDFLATEX ?= pdflatex
export PYTHONDONTWRITEBYTECODE = 1
export SOURCE_DATE_EPOCH ?= 1796860800

.PHONY: all pdf check verify
all: pdf

pdf:
	mkdir -p build
	cd build && TZ=UTC FORCE_SOURCE_DATE=1 TEXINPUTS=".:..:../ams//:$${TEXINPUTS:-}:" $(PDFLATEX) -recorder -interaction=nonstopmode -halt-on-error $(PAPER).tex
	cd build && TZ=UTC FORCE_SOURCE_DATE=1 TEXINPUTS=".:..:../ams//:$${TEXINPUTS:-}:" $(PDFLATEX) -recorder -interaction=nonstopmode -halt-on-error $(PAPER).tex
	cd build && TZ=UTC FORCE_SOURCE_DATE=1 TEXINPUTS=".:..:../ams//:$${TEXINPUTS:-}:" $(PDFLATEX) -recorder -interaction=nonstopmode -halt-on-error $(PAPER).tex

check:
	$(PYTHON) -m unittest discover -v

verify: check
	$(PYTHON) verify_examples.py
	$(PYTHON) validation/math-identities.py
	$(PYTHON) validation/discussion-identities.py
	$(PYTHON) lean_certificate/records/citations/verify-citation-ledger.py $(PAPER).tex $(PAPER).pdf
	$(PYTHON) lean_certificate/records/coverage/verify-coverage.py $(PAPER).tex $(PAPER).pdf lean_certificate/records/replay/declarations.csv
