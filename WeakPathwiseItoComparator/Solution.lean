/-
Copyright (c) 2026 Lars Warren Ericson
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import WeakPathwiseIto

/-!
# Palomar Solution

Imports the `WeakPathwiseIto/` library. The comparator matches the compared
declarations named in `WeakPathwiseItoComparator/Challenge.lean` / `comparator.json`
against these proved theorems:

* Theorem 5.1: `theorem_5_1`, `theorem_5_1_tendsto`, `theorem_5_1_unique`
* Theorem 5.2: `theorem_5_2`, `theorem_5_2_deterministic`
* Proposition 5.3: `proposition_5_3`

The `WeakPathwiseIto/` library is sorry-free and declares no Lean `axiom`; every
listed theorem depends only on propext, Classical.choice and Quot.sound.
-/
@[expose] public section
