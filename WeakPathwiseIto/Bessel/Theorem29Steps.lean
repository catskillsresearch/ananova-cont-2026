/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Bessel.NonnegPotentialBasic
public import WeakPathwiseIto.Bessel.BesselCapacity
public import WeakPathwiseIto.Bessel.Theorem26
public import WeakPathwiseIto.Sobolev.MemW
public import WeakPathwiseIto.Sobolev.IsLebesguePoint
public import WeakPathwiseIto.Sobolev.LocalMaximalFunction
public import WeakPathwiseIto.Sobolev.HardyLittlewood

/-! # Proof of Theorem 2.9 ([BH93, Cor. 4]), step by step

`k = 0`: `(0, p)`-null sets are the Lebesgue-null sets, and non-Lebesgue points of an `L^p`
function form a null set (Lebesgue differentiation). `k ≥ 1`: by Theorem 2.6, `F = g_k ⋆ f` a.e.
with `f ∈ L^p`; approximate `f` by continuous compactly supported `f_j` with
`‖f - f_j‖_p ≤ 4^{-j}`; `M_1(g_k ⋆ |u|) ≤ g_k ⋆ M_1|u|` and the Hardy–Littlewood bound give the
capacitary weak-type estimate `B_{k,p}({M_1(g_k ⋆ |u|) > λ}) ≤ C λ^{-p} ‖u‖_p^p`; the sets
`S_j = {M_1(g_k ⋆ |f - f_j|) > 2^{-j}}` have summable capacities, so `limsup S_j` is null; off it,
`M_1|F - F_j|(x) → 0` with `F_j = g_k ⋆ f_j` continuous, so `x` is a Lebesgue point. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace theorem_2_9

variable {d : ℕ}

/-- **Subgoal** (Theorem 2.9, `k = 0`, Lebesgue differentiation): the non-Lebesgue points of a
locally integrable function form a Lebesgue-null set. -/
theorem volume_nonLebesgue_eq_zero {F : Rd d → ℝ} (hF : LocallyIntegrable F) :
    volume {x | ¬ IsLebesguePoint F x} = 0 := by
  sorry

/-- **Subgoal** (Theorem 2.9, `k = 0`): Lebesgue-null sets are `(0, p)`-null (`g_0 ⋆ h = h`; take
`h = 1` on a Borel null superset). -/
theorem isNull_zero_of_volume_eq_zero {p : ℝ} (hp : 0 < p) {S : Set (Rd d)}
    (hS : volume S = 0) : besselCapacity.IsNull d 0 (ENNReal.ofReal p) S := by
  set N := toMeasurable volume S with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : volume N = 0 := by rw [hN, measure_toMeasurable, hS]
  have hcap : besselCapacity d 0 (ENNReal.ofReal p) S ≤
      eLpNorm (N.indicator (1 : Rd d → ℝ)) (ENNReal.ofReal p) volume ^ (ENNReal.ofReal p).toReal :=
    iInf_le_of_le (N.indicator (1 : Rd d → ℝ)) (iInf_le_of_le (measurable_const.indicator hNm)
      (iInf_le_of_le (fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
        (iInf_le _ fun x hx => by
          have hxN : x ∈ N := subset_toMeasurable _ _ hx
          simp [BesselSpace.nonnegPotential, hxN])))
  rw [eLpNorm_congr_ae (indicator_meas_zero hN0), eLpNorm_zero, ENNReal.toReal_ofReal hp.le,
    ENNReal.zero_rpow_of_pos hp] at hcap
  exact le_antisymm hcap bot_le

/-- **Subgoal** (Theorem 2.9, Lebesgue points depend only on the a.e. class). -/
theorem isLebesguePoint_congr_ae {F F' : Rd d → ℝ} (h : F =ᵐ[volume] F') (x : Rd d) :
    IsLebesguePoint F x ↔ IsLebesguePoint F' x := by
  have key : ∀ c : ℝ, (fun r : ℝ => ⨍ y in Metric.ball x r, |F y - c|) =
      fun r : ℝ => ⨍ y in Metric.ball x r, |F' y - c| := fun c => by
    funext r
    exact average_congr (ae_restrict_of_ae (h.mono fun y hy => by simp only [hy]))
  simp only [IsLebesguePoint, key]

/-- **Subgoal** (Theorem 2.9, Bessel representation via Theorem 2.6): for `k ≥ 1`,
`F ∈ W^{k,p}` is `g_k ⋆ f` a.e. for some `f ∈ L^p`. -/
theorem exists_potential_rep {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 < p) {F : Rd d → ℝ}
    (hF : MemW k (ENNReal.ofReal p) F) :
    ∃ f : Rd d → ℝ, MemLp f (ENNReal.ofReal p) ∧
      F =ᵐ[volume] BesselSpace.potential d k f := by
  exact ((theorem_2_6.mem_iff hk hp) F).2 hF

/-- **Subgoal** (Theorem 2.9, density): `f ∈ L^p`, `p < ∞`, is approximated by continuous
compactly supported `f_j` with `‖f - f_j‖_p ≤ 4^{-j}`. -/
theorem exists_continuous_approx {p : ℝ} (hp : 1 < p) {f : Rd d → ℝ}
    (hf : MemLp f (ENNReal.ofReal p)) :
    ∃ fj : ℕ → Rd d → ℝ, (∀ j, Continuous (fj j) ∧ HasCompactSupport (fj j)) ∧
      ∀ j, eLpNorm (f - fj j) (ENNReal.ofReal p) volume ≤ (1 / 4 : ℝ≥0∞) ^ j := by
  sorry

/-- **Subgoal** (Theorem 2.9, potentials of continuous compactly supported functions are
continuous): `g_k ∈ L¹` for `k ≥ 1`. -/
theorem continuous_potential {k : ℕ} (hk : 1 ≤ k) {f : Rd d → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) : Continuous (BesselSpace.potential d k f) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hg := (besselKernel.integrable (d := d) (α := k) (by exact_mod_cast hk)).locallyIntegrable
  have := hfc.continuous_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hf hg (μ := volume)
  convert this using 1
  funext x
  simp only [BesselSpace.potential, hk0, if_false, convolution, ContinuousLinearMap.mul_apply']
  exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

/-- **Subgoal** (Theorem 2.9, maximal function of a potential): for `u ∈ L^p`, `p > 1`,
`M_1(g_k ⋆ u)(x) ≤ (g_k ⋆ M_1|u|)(x)` (Fubini: averages commute with convolution; `M_1|u|` is
finite a.e.). -/
theorem localMaximal_potential_le {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 < p) {u : Rd d → ℝ}
    (hu : MemLp u (ENNReal.ofReal p)) (x : Rd d) :
    localMaximalFunction 1 (BesselSpace.potential d k u) x ≤
      BesselSpace.nonnegPotential d k (fun y => (localMaximalFunction 1 u y).toReal) x := by
  sorry

/-- **Subgoal** (Theorem 2.9, superlevel sets of potentials, Definition 2.7): for measurable
`h ≥ 0` and `λ > 0`, `B_{α,p}({g_α ⋆ h > λ}) ≤ λ^{-p} ‖h‖_p^p` (`h/λ` is feasible). -/
theorem besselCapacity_superlevel_le {α : ℝ} (hα : α ≠ 0) {p : ℝ} (hp : 1 < p)
    {h : Rd d → ℝ} (hm : Measurable h) (h0 : 0 ≤ h) {c : ℝ} (hc : 0 < c) :
    besselCapacity d α (ENNReal.ofReal p) {x | ENNReal.ofReal c < BesselSpace.nonnegPotential d α h x} ≤
      ENNReal.ofReal (c ^ (-p)) * eLpNorm h (ENNReal.ofReal p) volume ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hci : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
  have hpot : BesselSpace.nonnegPotential d α (fun x => c⁻¹ * h x) =
      fun x => ENNReal.ofReal c⁻¹ * BesselSpace.nonnegPotential d α h x :=
    BesselSpace.nonnegPotential_const_mul hα hci h
  have hfeas : ∀ x ∈ {x | ENNReal.ofReal c < BesselSpace.nonnegPotential d α h x},
      1 ≤ BesselSpace.nonnegPotential d α (fun x => c⁻¹ * h x) x := by
    intro x hx
    rw [hpot]
    calc (1 : ℝ≥0∞) = ENNReal.ofReal c⁻¹ * ENNReal.ofReal c := by
          rw [← ENNReal.ofReal_mul hci, inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one]
      _ ≤ _ := mul_le_mul_right hx.le _
  have hcap : besselCapacity d α (ENNReal.ofReal p)
      {x | ENNReal.ofReal c < BesselSpace.nonnegPotential d α h x} ≤
      eLpNorm (fun x => c⁻¹ * h x) (ENNReal.ofReal p) volume ^ (ENNReal.ofReal p).toReal :=
    iInf_le_of_le (fun x => c⁻¹ * h x) (iInf_le_of_le (hm.const_mul _)
      (iInf_le_of_le (fun x => mul_nonneg hci (h0 x)) (iInf_le _ hfeas)))
  refine hcap.trans_eq ?_
  have hsm : (fun x => c⁻¹ * h x) = c⁻¹ • h := rfl
  rw [hsm, eLpNorm_const_smul, ENNReal.toReal_ofReal hp0.le,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le, Real.enorm_eq_ofReal hci,
    ENNReal.ofReal_rpow_of_nonneg hci hp0.le, Real.inv_rpow hc.le, Real.rpow_neg hc.le]

/-- **Subgoal** (Theorem 2.9, capacitary weak-type estimate): for `k ≥ 1` and `u ∈ L^p`,
`B_{k,p}({M_1(g_k ⋆ u) > λ}) ≤ C λ^{-p} ‖u‖_p^p` (the two previous steps and Hardy–Littlewood). -/
theorem besselCapacity_maximal_superlevel_le {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ (u : Rd d → ℝ), MemLp u (ENNReal.ofReal p) → ∀ c : ℝ, 0 < c →
      besselCapacity d k (ENNReal.ofReal p)
          {x | ENNReal.ofReal c < localMaximalFunction 1 (BesselSpace.potential d k u) x} ≤
        C * ENNReal.ofReal (c ^ (-p)) * eLpNorm u (ENNReal.ofReal p) volume ^ p := by
  have := @localMaximal_potential_le
  have := @besselCapacity_superlevel_le
  have := @hardyLittlewood.lintegral_rpow_le
  sorry

/-- **Subgoal** (Theorem 2.9, Borel–Cantelli for capacities): if `∑_j B_{α,p}(S_j) < ∞` then
`limsup_j S_j` is `(α, p)`-null (countable subadditivity). -/
theorem isNull_limsup_of_summable {α : ℝ} {p : ℝ≥0∞} {S : ℕ → Set (Rd d)}
    (h : ∑' j, besselCapacity d α p (S j) < ∞) :
    besselCapacity.IsNull d α p (Filter.limsup S atTop) := by
  have := @besselCapacity.iUnion_le
  sorry

/-- **Subgoal** (Theorem 2.9, Lebesgue points from maximal convergence): if continuous `F_j`
satisfy `M_1|F - F_j|(x) → 0`, then `x` is a Lebesgue point of `F` (with value `lim F_j(x)`). -/
theorem isLebesguePoint_of_tendsto_maximal {F : Rd d → ℝ} {Fj : ℕ → Rd d → ℝ}
    (hFj : ∀ j, Continuous (Fj j)) {x : Rd d}
    (h : Tendsto (fun j => localMaximalFunction 1 (F - Fj j) x) atTop (𝓝 0)) :
    IsLebesguePoint F x := by
  sorry

/-- **Subgoal** (Theorem 2.9, assembly; same statement as `theorem_2_9`). -/
theorem proof (d k : ℕ) {p : ℝ} (hp : 1 < p) {F : Rd d → ℝ}
    (hF : MemW k (ENNReal.ofReal p) F) :
    besselCapacity.IsNull d k (ENNReal.ofReal p) {x | ¬ IsLebesguePoint F x} := by
  have := @volume_nonLebesgue_eq_zero
  have := @isNull_zero_of_volume_eq_zero
  have := @isLebesguePoint_congr_ae
  have := @exists_potential_rep
  have := @exists_continuous_approx
  have := @continuous_potential
  have := @besselCapacity_maximal_superlevel_le
  have := @isNull_limsup_of_summable
  have := @isLebesguePoint_of_tendsto_maximal
  sorry

end theorem_2_9

end WeakPathwiseIto
