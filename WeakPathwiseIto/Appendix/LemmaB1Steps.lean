/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Bessel.IsBrownianPolar
public import WeakPathwiseIto.Bessel.BesselKernel
public import WeakPathwiseIto.Appendix.PotentialProfile

/-! # Proof of Lemma B.1, step by step

Following the paper: for `d = 1`, `ν ≡ 1`; for `d ≥ 2`, `ν(|z|) ≤ C_d (1 + g_2(z))` (the
asymptotics (4) of `g_2` at the origin), so
`∫ |h(x)| ν(|x - x₀|) dx ≤ C ‖h‖_1 + C (g_2 ⋆ |h|)(x₀)`; the set `E = {g_2 ⋆ |h| = ∞}` has
`B_{2,1}(E) ≤ B_{2,1}(E_N) ≤ ‖h‖_1 / N` for all `N`, so it is `(2,1)`-null; by [AM71] it is
`(1,2)`-null, hence polar ([Fuk93]). -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace lemma_B_1

variable {d : ℕ}

/-- **Subgoal** (Lemma B.1, `T ≤ 0`): with no times `t ∈ (0, T]`, every set is polar. -/
theorem isBrownianPolar_of_nonpos {T : ℝ} (hT : T ≤ 0) (S : Set (Rd d)) :
    IsBrownianPolar d T S := by
  intro x
  have : {ω : CanonicalWienerSpace d T | ∃ t : Icc (0 : ℝ) T, 0 < (t : ℝ) ∧ ω t ∈ S} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro t ht
    exact absurd (ht.trans_le (t.2.2.trans hT)) (lt_irrefl 0)
  rw [this, measure_empty]

/-- **Subgoal** (Lemma B.1, `d ≤ 1`): "the case `d = 1` is trivial since `ν ≡ 1`" (and `ℝ⁰` is a
point, where `ν(0) = 0`), so `E = ∅` works. -/
theorem lintegral_lt_top_of_le_one (hd : d ≤ 1) {h : Rd d → ℝ} (hh : Integrable h) (x₀ : Rd d) :
    ∫⁻ x, ‖h x‖ₑ * ENNReal.ofReal (potentialProfile d ‖x - x₀‖) < ⊤ := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
  · have : ∀ x : Rd 0, ‖x - x₀‖ = 0 := fun x => by simp [Subsingleton.elim x x₀]
    simp [potentialProfile, this]
  · simp only [potentialProfile, ite_true, ENNReal.ofReal_one, mul_one]
    exact hh.2

/-- **Subgoal** (Lemma B.1, `g_2` at the origin for `d = 2`, the logarithmic case of (4)):
`g_2(x) ≥ c log(1/|x|)` near `0` for some `c > 0`. -/
theorem besselKernel_two_ge_log : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ x in 𝓝[≠] (0 : Rd 2), c * Real.log (1 / ‖x‖) ≤ besselKernel 2 2 x := by
  sorry

/-- **Subgoal** (Lemma B.1, `ν` is bounded away from the origin, `d ≥ 1`). -/
theorem potentialProfile_le_of_le {ε : ℝ} (hd : 1 ≤ d) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ r : ℝ, ε ≤ r → potentialProfile d r ≤ C := by
  sorry

/-- **Subgoal** (Lemma B.1, `ν(|z|) ≤ C_d (1 + g_2(z))` for `d ≥ 2`): near the origin from the
asymptotics (4) of `g_2` (`besselKernel.asymptotic_origin` for `d ≥ 3`,
`besselKernel_two_ge_log` for `d = 2`), elsewhere since `ν` is bounded and `g_2 ≥ 0`. -/
theorem potentialProfile_le_besselKernel (hd : 2 ≤ d) :
    ∃ C : ℝ, ∀ z : Rd d, z ≠ 0 → potentialProfile d ‖z‖ ≤ C * (1 + besselKernel d 2 z) := by
  have := @besselKernel_two_ge_log
  have := @potentialProfile_le_of_le
  have := @besselKernel.asymptotic_origin
  have := @besselKernel.nonneg
  sorry

/-- **Subgoal** (Lemma B.1, the integral bound): for `d ≥ 2` and `h ∈ L¹`,
`∫ |h(x)| ν(|x - x₀|) dx ≤ C ‖h‖_1 + C (g_2 ⋆ |h|)(x₀)` (the point `x = x₀` is null). -/
theorem lintegral_le_norm_add_potential (hd : 2 ≤ d) : ∃ C : ℝ≥0, ∀ (h : Rd d → ℝ) (x₀ : Rd d),
    ∫⁻ x, ‖h x‖ₑ * ENNReal.ofReal (potentialProfile d ‖x - x₀‖) ≤
      C * ∫⁻ x, ‖h x‖ₑ + C * BesselSpace.nonnegPotential d 2 (fun x => |h x|) x₀ := by
  have := @potentialProfile_le_besselKernel
  sorry

/-- **Subgoal** (Lemma B.1, the potential depends only on the a.e. class of `h`, `α ≠ 0`). -/
theorem nonnegPotential_congr_ae {α : ℝ} (hα : α ≠ 0) {h h' : Rd d → ℝ} (hh : h =ᵐ[volume] h') :
    BesselSpace.nonnegPotential d α h = BesselSpace.nonnegPotential d α h' := by
  funext x
  simp only [BesselSpace.nonnegPotential, hα, ite_false]
  exact lintegral_congr_ae (hh.mono fun y hy => by simp only [hy])

/-- **Subgoal** (Lemma B.1, homogeneity of the potential): `g_α ⋆ (c h) = c (g_α ⋆ h)` for
`c ≥ 0`, `α ≠ 0`. -/
theorem nonnegPotential_const_mul {α : ℝ} (hα : α ≠ 0) {c : ℝ} (hc : 0 ≤ c) (h : Rd d → ℝ) :
    BesselSpace.nonnegPotential d α (fun x => c * h x) =
      fun x => ENNReal.ofReal c * BesselSpace.nonnegPotential d α h x := by
  funext x
  simp only [BesselSpace.nonnegPotential, hα, ite_false, ENNReal.ofReal_mul hc]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext y
  ring

/-- **Subgoal** (Lemma B.1, a feasible `h` bounds the capacity, Definition 2.7). -/
theorem besselCapacity_le_of_feasible {α : ℝ} {p : ℝ≥0∞} {S : Set (Rd d)} {h : Rd d → ℝ}
    (hm : Measurable h) (h0 : 0 ≤ h) (hS : ∀ x ∈ S, 1 ≤ BesselSpace.nonnegPotential d α h x) :
    besselCapacity d α p S ≤ eLpNorm h p volume ^ p.toReal := by
  exact iInf_le_of_le h (iInf_le_of_le hm (iInf_le_of_le h0 (iInf_le _ hS)))

/-- **Subgoal** (Lemma B.1, `E = {g_2 ⋆ |h| = ∞}` is `(2,1)`-null): `E ⊂ E_N = {g_2 ⋆ |h| > N}`
and `h/N` (a Borel version) is feasible for `E_N`, so `B_{2,1}(E) ≤ ‖h‖_1 / N` for all `N`. -/
theorem isNull_potential_eq_top {h : Rd d → ℝ} (hh : Integrable h) :
    besselCapacity.IsNull d 2 1 {x | BesselSpace.nonnegPotential d 2 (fun y => |h y|) x = ⊤} := by
  have := @nonnegPotential_congr_ae
  have := @nonnegPotential_const_mul
  have := @besselCapacity_le_of_feasible
  set g : Rd d → ℝ := fun y => |hh.1.mk h y| with hg
  have hgm : Measurable g := hh.1.stronglyMeasurable_mk.measurable.abs
  have hpot : BesselSpace.nonnegPotential d 2 (fun y => |h y|) = BesselSpace.nonnegPotential d 2 g :=
    nonnegPotential_congr_ae two_ne_zero (hh.1.ae_eq_mk.mono fun y hy => by simp [hg, hy])
  have hgi : eLpNorm g 1 volume ≠ ⊤ := by
    have : Integrable g := (hh.congr hh.1.ae_eq_mk).abs
    exact (memLp_one_iff_integrable.2 this).eLpNorm_lt_top.ne
  have key : ∀ ε : ℝ, 0 < ε →
      besselCapacity d 2 1 {x | BesselSpace.nonnegPotential d 2 (fun y => |h y|) x = ⊤} ≤
        ENNReal.ofReal ε * eLpNorm g 1 volume := by
    intro ε hε
    refine (besselCapacity_le_of_feasible (h := fun x => ε * g x) (hgm.const_mul _)
      (fun x => mul_nonneg hε.le (abs_nonneg _)) fun x hx => ?_).trans_eq ?_
    · rw [nonnegPotential_const_mul two_ne_zero hε.le]
      simp only [mem_setOf_eq, hpot] at hx
      simp [hx, ENNReal.ofReal_pos.2 hε |>.ne']
    · have hsm : (fun x => ε * g x) = ε • g := rfl
      rw [hsm, eLpNorm_const_smul, ENNReal.toReal_one, ENNReal.rpow_one,
        Real.enorm_eq_ofReal hε.le]
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1)) * eLpNorm g 1 volume)
      atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat) (Or.inr hgi)
    simpa using this
  exact le_antisymm (ge_of_tendsto' ht fun n => key _ Nat.one_div_pos_of_nat) bot_le

/-- **Subgoal** (Lemma B.1, assembly; same statement as `lemma_B_1`): `E := {g_2 ⋆ |h| = ∞}` is
`(2,1)`-null, hence `(1,2)`-null [AM71], hence polar [Fuk93]; off `E` the integral bound is
finite. -/
theorem proof (T : ℝ) {h : Rd d → ℝ} (hh : Integrable h) :
    ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x₀ ∉ E,
      ∫⁻ x, ‖h x‖ₑ * ENNReal.ofReal (potentialProfile d ‖x - x₀‖) < ⊤ := by
  have := @isBrownianPolar_of_nonpos
  have := @lintegral_lt_top_of_le_one
  have := @lintegral_le_norm_add_potential
  have := @isNull_potential_eq_top
  have := @besselCapacity.IsNull.one_two_of_two_one
  have := @IsBrownianPolar.iff_isNull
  sorry

end lemma_B_1

end WeakPathwiseIto
