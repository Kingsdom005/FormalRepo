# Reproducible verification environment for the PACT Lean artifact.
# The toolchain is pinned by ./lean-toolchain (leanprover/lean4:v4.3.0).
FROM leanprover/lean4:v4.3.0

# Node.js is only used by the per-RQ harness (verification/run.js), not by Lean.
RUN apt-get update && apt-get install -y --no-install-recommends nodejs npm \
    && rm -rf /var/lib/apt/lists/*

WORKDIR /artifact
COPY lean-toolchain lakefile.lean lake-manifest.json ./
COPY src ./src
COPY verification ./verification
COPY scripts ./scripts

# Fail the image build if any Lean declaration does not check.
RUN lake build

# Default: run all five research questions with structured output.
CMD ["sh", "-c", "node verification/run.js --all --json --repeat 3"]
