/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Sobolev.IsWeakDerivative

/-!
# Basic facts about weak derivatives

Shared low-level lemmas about `IsWeakDerivative` and `IsWeakDerivative.testDeriv` (Section 2.1),
factored out of `Main.Theorem51Steps` (`theorem_5_1.isWeakDerivative_ae_unique`),
`Main.Remark54Sufficient` (`memLp_hessian_coord`, `memWLoc_dim_zero`) and `Main.Remark54DimOne`
(`testDeriv_zero`) so that those modules share one proof without importing each other.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace IsWeakDerivative

/-- **Subgoal** (Section 2.1, uniqueness of weak derivatives). Weak derivatives are unique almost everywhere (fundamental lemma of the calculus of
variations). -/
theorem ae_unique {d : ℕ} {α : Fin d → ℕ} {f g g' : Rd d → ℝ}
    (hg : IsWeakDerivative α f g) (hg' : IsWeakDerivative α f g') : g =ᵐ[volume] g' := by
  obtain ⟨_, hgl, hgi⟩ := hg
  obtain ⟨_, hgl', hgi'⟩ := hg'
  have h0 := ae_eq_zero_of_integral_contDiff_smul_eq_zero (hgl.sub hgl') fun φ hφ hφc => by
    have hne : ((-1 : ℝ) ^ IsWeakDerivative.order α) ≠ 0 := pow_ne_zero _ (by norm_num)
    have heq : ∫ x, g x * φ x = ∫ x, g' x * φ x :=
      mul_left_cancel₀ hne ((hgi φ hφ hφc).symm.trans (hgi' φ hφ hφc))
    have hi : Integrable (fun x => φ x • g x) :=
      hgl.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
    have hi' : Integrable (fun x => φ x • g' x) :=
      hgl'.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub hi hi']
    simp only [smul_eq_mul, mul_comm (φ _)]
    rw [heq, sub_self]
  filter_upwards [h0] with x hx
  exact sub_eq_zero.1 hx

/-- **Subgoal** (Section 2.1, `D^0 φ = φ`). The order-`0` test derivative is the function itself: `D^0 ψ = ψ`. -/
theorem testDeriv_zero {d : ℕ} (ψ : Rd d → ℝ) (v : Rd d) :
    IsWeakDerivative.testDeriv 0 ψ v = ψ v := by
  have hdir : IsWeakDerivative.directions (0 : Fin d → ℕ) = [] := by
    simp [IsWeakDerivative.directions, List.flatMap_eq_nil_iff]
  unfold IsWeakDerivative.testDeriv
  generalize IsWeakDerivative.directions (0 : Fin d → ℕ) = l at hdir ⊢
  subst hdir
  simp

/-- **Subgoal** (Section 2.1, the multi-indices of order `≤ 1` are `0` and the `e_i`). -/
theorem multiIndex_cases {d : ℕ} (α : Fin d → ℕ) (h : IsWeakDerivative.order α ≤ 1) :
    α = 0 ∨ ∃ i, α = Pi.single i 1 := by
  unfold IsWeakDerivative.order at h
  by_cases h0 : α = 0
  · exact Or.inl h0
  · right
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
    refine ⟨i, funext fun j => ?_⟩
    have hle : ∀ j, α j ≤ 1 := fun j =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans h
    by_cases hj : j = i
    · subst hj; simp only [Pi.single_eq_same]; have := hle j; simp at hi; omega
    · simp only [Pi.single_eq_of_ne hj]
      have h2 : α i + α j ≤ ∑ k, α k := by
        rw [← Finset.sum_pair (Ne.symm hj)]
        exact Finset.sum_le_sum_of_subset (by simp)
      simp at hi; omega

end IsWeakDerivative

end WeakPathwiseIto
