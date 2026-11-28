/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Bessel.NonnegPotential

/-!
# Basic facts about the nonnegative Bessel potential

Shared low-level lemmas about `BesselSpace.nonnegPotential` (Definition 2.7), factored out of
`Appendix.LemmaB1Steps` (`lemma_B_1.nonnegPotential_const_mul`) and `Bessel.Theorem29Steps`
(`theorem_2_9.besselCapacity_superlevel_le`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace BesselSpace

/-- **Subgoal** (Definition 2.7, homogeneity of `g_α ⋆ h`). Positive homogeneity of the potential: `g_α ⋆ (c h) = c (g_α ⋆ h)` for `c ≥ 0`, `α ≠ 0`. -/
theorem nonnegPotential_const_mul {d : ℕ} {α : ℝ} (hα : α ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (h : Rd d → ℝ) :
    nonnegPotential d α (fun x => c * h x) =
      fun x => ENNReal.ofReal c * nonnegPotential d α h x := by
  funext x
  simp only [nonnegPotential, hα, ite_false, ENNReal.ofReal_mul hc]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext y
  ring

end BesselSpace

end WeakPathwiseIto
