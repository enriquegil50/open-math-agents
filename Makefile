PYTHON ?= python3
export SOURCE_DATE_EPOCH = 1798502400
.PHONY: all check paper

all: check paper

check:
	$(PYTHON) experiments/checks.py
	$(PYTHON) experiments/schedule.py
	$(PYTHON) experiments/lower_checks.py
	$(PYTHON) experiments/torus.py
	$(PYTHON) experiments/rounded.py
	$(PYTHON) experiments/joint_words.py
	$(PYTHON) experiments/record_cost.py
	$(PYTHON) experiments/energy_split.py
	$(PYTHON) experiments/sign_layers.py
	$(PYTHON) experiments/fixed_moment.py
	$(PYTHON) experiments/levels.py
	$(PYTHON) experiments/entropy.py
	$(PYTHON) experiments/witness_barrier.py
	$(PYTHON) experiments/voronoi.py
	$(PYTHON) experiments/cloud_cost.py
	$(PYTHON) experiments/sections.py
	$(PYTHON) experiments/global_tests.py
	$(PYTHON) experiments/initial_cost.py

paper:
	mkdir -p .build
	$(PYTHON) paper/figure.py
	cd paper && latexmk -pdf -halt-on-error -interaction=nonstopmode -outdir=../.build alternating-shells.tex
	cp .build/alternating-shells.pdf paper/alternating-shells.pdf
	cd paper && latexmk -pdf -halt-on-error -interaction=nonstopmode -outdir=../.build decreasing-caps.tex
	cp .build/decreasing-caps.pdf paper/decreasing-caps.pdf
	cd paper && latexmk -pdf -halt-on-error -interaction=nonstopmode -outdir=../.build paired-shifts.tex
	cp .build/paired-shifts.pdf paper/paired-shifts.pdf
	cd paper && latexmk -pdf -halt-on-error -interaction=nonstopmode -outdir=../.build torus-centres.tex
	cp .build/torus-centres.pdf paper/torus-centres.pdf
	cd paper && latexmk -pdf -halt-on-error -interaction=nonstopmode -outdir=../.build rounded-cuts.tex
	cp .build/rounded-cuts.pdf paper/rounded-cuts.pdf
	cd paper && latexmk -pdf -halt-on-error -interaction=nonstopmode -outdir=../.build record-cost.tex
	cp .build/record-cost.pdf paper/record-cost.pdf
	cd paper && latexmk -pdf -halt-on-error -interaction=nonstopmode -outdir=../.build entropy.tex
	cp .build/entropy.pdf paper/entropy.pdf
	cd paper && latexmk -pdf -halt-on-error -interaction=nonstopmode -outdir=../.build random-centres.tex
	cp .build/random-centres.pdf paper/random-centres.pdf
