# Lean 4 Formalization: The Poonen–Voloch Conjecture over Global Function Fields

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_poonen-voloch-conjecture-global-function-fields).

This directory formalizes in Lean 4 all main results and supporting lemmas of *The Poonen–Voloch (2010) Conjecture Proven over Global Function Fields* (Theorem 1.1, Corollary 1.2, the constant-ambient positive-proportion corollary, Lemma 2.1, Proposition 3.1, Theorem 4.1, Lemma 4.2, and Lemma 4.3), together with five unconditional Mathlib algebraic/analytic cores, unconditional Goursat stabilizer splitting, five source-level companion constructions (including end-to-end wiring into Theorem 4.1 on a single instance), and explicit non-vacuity witnesses. External algebraic-geometry inputs from the paper's references enter solely as explicit structure hypotheses with zero custom kernel foundations beyond Lean's three standard foundations (`propext`, `Classical.choice`, `Quot.sound`).

See [WHAT_TO_READ.md](WHAT_TO_READ.md) and [AUDIT_NOTES.md](AUDIT_NOTES.md) for a detailed guide to the formalization, external inputs, and independent verification checks.

## How to verify

Install Lean 4 via `elan` (matching `lean-toolchain`) and run from `lean/`:

```sh
bash scripts/check.sh
```

Expected final lines:

```text
Audited 21 distinct declarations across 21 mapped rows (0 unmapped).
PASS Published AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
