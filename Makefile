PYTHON ?= python3
export SOURCE_DATE_EPOCH = 1798502400
.PHONY: all check paper

all: check paper

check:
	$(PYTHON) experiments/checks.py
	$(PYTHON) experiments/schedule.py

paper:
	mkdir -p .build
	$(PYTHON) paper/figure.py
	cd paper && latexmk -pdf -halt-on-error -interaction=nonstopmode -outdir=../.build alternating-shells.tex
	cp .build/alternating-shells.pdf paper/alternating-shells.pdf
