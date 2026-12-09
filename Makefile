# One-command verification entry points for the PACT artifact.
# Usage: make verify | make rq1 ... make rq5 | make evidence

.PHONY: all build clean verify rq1 rq2 rq3 rq4 rq5 evidence audit mutation incremental anchor

NODE ?= node
LAKE ?= lake
RUN := $(NODE) verification/run.js

all: verify

build:
	$(LAKE) build

clean:
	$(LAKE) clean

verify: build
	$(RUN) --all

rq1: build
	$(RUN) --rq RQ1

rq2: build
	$(RUN) --rq RQ2 --json

rq3: build
	$(RUN) --rq RQ3

rq4: build
	$(RUN) --rq RQ4 --json

rq5: build
	$(RUN) --rq RQ5 --repeat 3

evidence: build
	$(RUN) --all --json --repeat 3 > verification/results.json

audit:
	$(LAKE) env lean -R src src/PACT/Explore.lean

mutation:
	$(NODE) scripts/mutation_test.js

incremental:
	$(NODE) verification/incremental_study.js --repeat 3

# Machine-extract protection tokens from the real host C sources and compare
# them with the guard projection claimed in PACT.CExpr.
anchor:
	$(NODE) verification/guard_anchor_check.js --json > verification/guard_anchor_results.json
