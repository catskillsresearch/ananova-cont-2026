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
  -- Step 1: open and closed balls of positive radius agree a.e. (spheres are null).
  have hbc : ∀ (x : Rd d) {r : ℝ}, 0 < r → Metric.ball x r =ᵐ[volume] Metric.closedBall x r := by
    intro x r hr
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have he : Metric.ball x r = Metric.closedBall x r := by
        ext y
        rw [Subsingleton.elim y x]
        simp [hr, hr.le]
      rw [he]
    · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      exact ae_eq_of_subset_of_measure_ge Metric.ball_subset_closedBall
        (Measure.addHaar_closedBall_eq_addHaar_ball volume x r).le
        measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne
  -- Step 2: Lebesgue differentiation along closed balls centred at `x` (Mathlib, Vitali family
  -- of the doubling measure `volume`), with `c = F x`.
  have h := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := volume) hF 1
  refine measure_mono_null ?_ (ae_iff.1 h)
  intro x hx hPx
  refine hx ⟨F x, ?_⟩
  have hx := hPx (fun _ : ℝ => x) id tendsto_id
    (eventually_nhdsWithin_of_forall fun r hr => by
      rw [one_mul]; exact Metric.mem_closedBall_self (le_of_lt (mem_Ioi.1 hr)))
  refine hx.congr' (eventually_nhdsWithin_of_forall fun r hr => ?_)
  simp only [id, Real.norm_eq_abs]
  exact (setAverage_congr (hbc x (mem_Ioi.1 hr))).symm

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
theorem exists_continuous_approx {p : ℝ} (_hp : 1 < p) {f : Rd d → ℝ}
    (hf : MemLp f (ENNReal.ofReal p)) :
    ∃ fj : ℕ → Rd d → ℝ, (∀ j, Continuous (fj j) ∧ HasCompactSupport (fj j)) ∧
      ∀ j, eLpNorm (f - fj j) (ENNReal.ofReal p) volume ≤ (1 / 4 : ℝ≥0∞) ^ j := by
  have hε : ∀ j : ℕ, (1 / 4 : ℝ≥0∞) ^ j ≠ 0 := fun j => pow_ne_zero _ (by simp)
  choose g hg₁ hg₂ hg₃ _ using fun j : ℕ =>
    hf.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofReal_ne_top (hε j)
  exact ⟨g, fun j => ⟨hg₃ j, hg₁ j⟩, hg₂⟩

/-- **Subgoal** (Theorem 2.9, potentials of continuous compactly supported functions are
continuous): `g_k ∈ L¹` for `k ≥ 1`. -/
theorem continuous_potential {k : ℕ} (hk : 1 ≤ k) {f : Rd d → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) : Continuous (BesselSpace.potential d k f) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hg := (besselKernel.integrable (d := d) (α := k) (by exact_mod_cast hk)).locallyIntegrable
  have := hfc.continuous_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hf hg (μ := volume)
  convert this using 1
  funext x
  simp only [BesselSpace.potential, hk0, ite_false, convolution, ContinuousLinearMap.mul_apply']
  exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

/-- **Subgoal** (Theorem 2.9, maximal function of a potential): for `u ∈ L^p`, `p > 1`,
`M_1(g_k ⋆ u)(x) ≤ (g_k ⋆ M_1|u|)(x)` (Fubini: averages commute with convolution; `M_1|u|` is
finite a.e.). -/
theorem localMaximal_potential_le {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 < p) {u : Rd d → ℝ}
    (hu : MemLp u (ENNReal.ofReal p)) (x : Rd d) :
    localMaximalFunction 1 (BesselSpace.potential d k u) x ≤
      BesselSpace.nonnegPotential d k (fun y => (localMaximalFunction 1 u y).toReal) x := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  set g := besselKernel d (k : ℝ) with hgdef
  have hg0 : ∀ z, 0 ≤ g z := fun z => besselKernel.nonneg hkpos z
  have hgm : AEMeasurable (fun z => ENNReal.ofReal (g z)) volume :=
    (besselKernel.integrable hkpos).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  -- a Borel representative of `u`
  set v := hu.aestronglyMeasurable.mk u with hvdef
  have hv : Measurable v := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have huv : u =ᵐ[volume] v := hu.aestronglyMeasurable.ae_eq_mk
  have hvL : MemLp v (ENNReal.ofReal p) := hu.ae_eq huv
  have hPot : BesselSpace.potential d k u = BesselSpace.potential d k v := by
    funext y
    simp only [BesselSpace.potential, hk0, ite_false]
    refine integral_congr_ae ?_
    filter_upwards [huv] with w hw
    rw [hw]
  rw [hPot, localMaximalFunction.congr_ae huv]
  set M := localMaximalFunction 1 v with hM
  -- `M_1 v < ∞` a.e. (Hardy–Littlewood)
  have hMfin : ∀ᵐ y ∂volume, M y < ∞ := by
    have hp0 : 0 < p := by linarith
    have hI := hardyLittlewood.lintegral_rpow_le hv hp
    have hvI : ∫⁻ y, ‖v y‖ₑ ^ p < ∞ := by
      have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_pos.2 hp0).ne'
        ENNReal.ofReal_ne_top hvL.eLpNorm_lt_top
      rwa [ENNReal.toReal_ofReal hp0.le] at this
    have hC : ENNReal.ofReal p * (2 * (2 ^ d) ^ 2) * (2 ^ (p - 1) / ENNReal.ofReal (p - 1)) ≠
        ∞ := by
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
          (ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)))) ?_
      exact ENNReal.div_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
        (ENNReal.ofReal_pos.2 (by linarith)).ne'
    have hlt : ∫⁻ y, M y ^ p ≠ ∞ :=
      (hI.trans_lt (ENNReal.mul_lt_top hC.lt_top hvI)).ne
    filter_upwards [ae_lt_top' ((localMaximalFunction.measurable v).pow_const p).aemeasurable hlt]
      with y hy
    exact (ENNReal.rpow_lt_top_iff_of_pos hp0).1 hy
  simp only [BesselSpace.nonnegPotential, hk0, ite_false]
  have hRHS : ∫⁻ y, ENNReal.ofReal (g (x - y)) * ENNReal.ofReal (M y).toReal =
      ∫⁻ z, ENNReal.ofReal (g z) * M (x - z) := by
    rw [lintegral_congr_ae (hMfin.mono fun y hy => by rw [ENNReal.ofReal_toReal hy.ne]),
      ← lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (g z) * M (x - z)) x]
    simp only [sub_sub_cancel]
  rw [hRHS]
  -- pointwise bound on the potential
  have hpt : ∀ y, ‖BesselSpace.potential d k v y‖ₑ ≤
      ∫⁻ z, ENNReal.ofReal (g z) * ‖v (y - z)‖ₑ := by
    intro y
    simp only [BesselSpace.potential, hk0, ite_false]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    rw [← lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (g z) * ‖v (y - z)‖ₑ) y]
    refine lintegral_congr fun w => ?_
    simp only [sub_sub_cancel]
    rw [enorm_mul, Real.enorm_of_nonneg (hg0 _)]
  unfold localMaximalFunction
  refine iSup_le fun r => iSup_le fun hr => iSup_le fun hr1 => ?_
  have hr1' : r < 1 := ENNReal.ofReal_lt_one.1 hr1
  set V := volume (Metric.ball x r) with hVdef
  have hV0 : V ≠ 0 := (Metric.measure_ball_pos volume x hr).ne'
  have hVt : V ≠ ∞ := measure_ball_lt_top.ne
  -- translated averages are bounded by `M_1 v`
  have htr : ∀ z, (∫⁻ y in Metric.ball x r, ‖v (y - z)‖ₑ) / V ≤ M (x - z) := by
    intro z
    have h1 : ∫⁻ y in Metric.ball x r, ‖v (y - z)‖ₑ =
        ∫⁻ w in Metric.ball (x - z) r, ‖v w‖ₑ := by
      rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
        ← lintegral_add_right_eq_self _ z]
      refine lintegral_congr fun w => ?_
      have hiff : w + z ∈ Metric.ball x r ↔ w ∈ Metric.ball (x - z) r := by
        simp only [Metric.mem_ball, dist_eq_norm]
        rw [show w + z - x = w - (x - z) by abel]
      by_cases hw : w ∈ Metric.ball (x - z) r
      · rw [indicator_of_mem (hiff.2 hw), indicator_of_mem hw]; simp
      · rw [indicator_of_notMem (mt hiff.1 hw), indicator_of_notMem hw]
    have h2 : V = volume (Metric.ball (x - z) r) := by
      rw [hVdef, Measure.addHaar_ball_center volume x r,
        Measure.addHaar_ball_center volume (x - z) r]
    rw [h1, h2]
    have := le_iSup_of_le r (le_iSup_of_le hr (le_iSup_of_le hr1 le_rfl)) (f := fun r =>
      ⨆ (_ : 0 < r) (_ : ENNReal.ofReal r < 1),
        laverage (volume.restrict (Metric.ball (x - z) r)) (fun y => ‖v y‖ₑ))
    simpa [hM, localMaximalFunction, laverage_eq, Measure.restrict_apply_univ] using this
  have hmeas : AEMeasurable (Function.uncurry fun y z => ENNReal.ofReal (g z) * ‖v (y - z)‖ₑ)
      ((volume.restrict (Metric.ball x r)).prod volume) :=
    hgm.comp_snd.mul (hv.comp (measurable_fst.sub measurable_snd)).enorm.aemeasurable
  calc laverage (volume.restrict (Metric.ball x r)) (fun y => ‖BesselSpace.potential d k v y‖ₑ)
      ≤ (∫⁻ y in Metric.ball x r, ∫⁻ z, ENNReal.ofReal (g z) * ‖v (y - z)‖ₑ) / V := by
        rw [laverage_eq, Measure.restrict_apply_univ]
        exact ENNReal.div_le_div_right (lintegral_mono hpt) _
    _ = (∫⁻ z, ENNReal.ofReal (g z) * ∫⁻ y in Metric.ball x r, ‖v (y - z)‖ₑ) / V := by
        rw [lintegral_lintegral_swap hmeas]
        congr 1
        refine lintegral_congr fun z => ?_
        exact lintegral_const_mul _ (hv.comp (measurable_id.sub_const z)).enorm
    _ = ∫⁻ z, ENNReal.ofReal (g z) * ((∫⁻ y in Metric.ball x r, ‖v (y - z)‖ₑ) / V) := by
        rw [ENNReal.div_eq_inv_mul, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hV0)]
        refine lintegral_congr fun z => ?_
        rw [ENNReal.div_eq_inv_mul]; ring
    _ ≤ ∫⁻ z, ENNReal.ofReal (g z) * M (x - z) :=
        lintegral_mono fun z => by gcongr; exact htr z

/-- **Subgoal** (Theorem 2.9, superlevel sets of potentials, Definition 2.7): for measurable
`h ≥ 0` and `λ > 0`, `B_{α,p}({g_α ⋆ h > λ}) ≤ λ^{-p} ‖h‖_p^p` (`h/λ` is feasible). -/
theorem besselCapacity_superlevel_le {α : ℝ} (hα : α ≠ 0) {p : ℝ} (hp : 1 < p)
    {h : Rd d → ℝ} (hm : Measurable h) (h0 : 0 ≤ h) {c : ℝ} (hc : 0 < c) :
    besselCapacity d α (ENNReal.ofReal p)
        {x | ENNReal.ofReal c < BesselSpace.nonnegPotential d α h x} ≤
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
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  set C' : ℝ≥0∞ := ENNReal.ofReal p * (2 * (2 ^ d) ^ 2) * (2 ^ (p - 1) / ENNReal.ofReal (p - 1))
    with hC'def
  have hC' : C' ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
        (ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)))) ?_
    exact ENNReal.div_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
      (by simpa using hp)
  refine ⟨C'.toNNReal, fun u hu c hc => ?_⟩
  rw [ENNReal.coe_toNNReal hC']
  have hLp : ∀ f : Rd d → ℝ, AEStronglyMeasurable f volume →
      eLpNorm f (ENNReal.ofReal p) volume ^ p = ∫⁻ y, ‖f y‖ₑ ^ p := fun f hf => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hf,
      ENNReal.toReal_ofReal hp0.le, one_div, ENNReal.rpow_inv_rpow hp0.ne']
  -- Step 1: `M_1(g_k ⋆ u) ≤ g_k ⋆ M_1 u`, so the superlevel set grows.
  set h : Rd d → ℝ := fun y => (localMaximalFunction 1 u y).toReal with hhdef
  have hhm : Measurable h := (localMaximalFunction.measurable u).ennreal_toReal
  have hsub : {x | ENNReal.ofReal c < localMaximalFunction 1 (BesselSpace.potential d k u) x} ⊆
      {x | ENNReal.ofReal c < BesselSpace.nonnegPotential d k h x} := fun x hx =>
    lt_of_lt_of_le hx (localMaximal_potential_le hk hp hu x)
  -- Step 2: the capacity of superlevel sets of potentials (Definition 2.7).
  refine (besselCapacity.mono hsub).trans
    ((besselCapacity_superlevel_le hk0 hp hhm (fun y => ENNReal.toReal_nonneg) hc).trans ?_)
  -- Step 3: Hardy–Littlewood for a Borel representative `v` of `u`.
  set v := hu.aestronglyMeasurable.mk u with hvdef
  have hv : Measurable v := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have huv : u =ᵐ[volume] v := hu.aestronglyMeasurable.ae_eq_mk
  have hMv : localMaximalFunction 1 u = localMaximalFunction 1 v :=
    localMaximalFunction.congr_ae huv
  rw [hLp h hhm.aestronglyMeasurable, hLp u hu.aestronglyMeasurable, mul_comm (C' : ℝ≥0∞),
    mul_assoc]
  gcongr
  calc ∫⁻ y, ‖h y‖ₑ ^ p ≤ ∫⁻ y, localMaximalFunction 1 v y ^ p := by
        refine lintegral_mono fun y => ?_
        gcongr
        rw [hhdef, ← hMv]
        exact (Real.enorm_eq_ofReal ENNReal.toReal_nonneg).le.trans ENNReal.ofReal_toReal_le
    _ ≤ C' * ∫⁻ y, ‖v y‖ₑ ^ p := hardyLittlewood.lintegral_rpow_le hv hp
    _ = C' * ∫⁻ y, ‖u y‖ₑ ^ p := by
        congr 1
        exact lintegral_congr_ae (huv.mono fun y hy => by simp only [hy])

/-- **Subgoal** (Theorem 2.9, Borel–Cantelli for capacities): if `∑_j B_{α,p}(S_j) < ∞` then
`limsup_j S_j` is `(α, p)`-null (countable subadditivity). -/
theorem isNull_limsup_of_summable {α : ℝ} {p : ℝ≥0∞} {S : ℕ → Set (Rd d)}
    (h : ∑' j, besselCapacity d α p (S j) < ∞) :
    besselCapacity.IsNull d α p (Filter.limsup S atTop) := by
  -- Step 1: `limsup S ⊆ ⋃_{j} S (j + n)` for every `n`, so the capacity is at most a tail sum.
  have hle : ∀ n, besselCapacity d α p (Filter.limsup S atTop) ≤
      ∑' j, besselCapacity d α p (S (j + n)) := fun n => by
    refine (besselCapacity.mono fun x hx => ?_).trans
      (besselCapacity.iUnion_le α p fun j => S (j + n))
    obtain ⟨i, hi, hxi⟩ := frequently_atTop.1 (Filter.mem_limsup_iff_frequently_mem.1 hx) n
    exact mem_iUnion.2 ⟨i - n, by rwa [Nat.sub_add_cancel hi]⟩
  -- Step 2: tails of a convergent series tend to `0`.
  have ht := ENNReal.tendsto_sum_nat_add (fun j => besselCapacity d α p (S j)) h.ne
  exact le_antisymm (ge_of_tendsto' ht hle) bot_le

/-- **Subgoal** (Theorem 2.9, Lebesgue points from maximal convergence): if continuous `F_j`
satisfy `M_1|F - F_j|(x) → 0`, then `x` is a Lebesgue point of `F` (with value `lim F_j(x)`). -/
theorem isLebesguePoint_of_tendsto_maximal {F : Rd d → ℝ} {Fj : ℕ → Rd d → ℝ}
    (hFj : ∀ j, Continuous (Fj j)) {x : Rd d}
    (h : Tendsto (fun j => localMaximalFunction 1 (F - Fj j) x) atTop (𝓝 0)) :
    IsLebesguePoint F x := by
  set M := fun j => localMaximalFunction 1 (F - Fj j) x with hM
  set L : ℝ → (Rd d → ℝ) → ℝ≥0∞ := fun r g =>
    ⨍⁻ y, ‖g y‖ₑ ∂(volume.restrict (Metric.ball x r)) with hL
  set A : ℝ → ℝ → ℝ := fun c r => ⨍ y in Metric.ball x r, |F y - c| with hA
  have hV0 : ∀ r, 0 < r → volume (Metric.ball x r) ≠ 0 := fun r hr =>
    (Metric.measure_ball_pos volume x hr).ne'
  have hVt : ∀ r, volume (Metric.ball x r) ≠ ∞ := fun r => measure_ball_lt_top.ne
  -- the maximal function bounds the averages over balls of radius `< 1`
  have hbnd : ∀ j r, 0 < r → r < 1 → L r (F - Fj j) ≤ M j := fun j r hr hr1 =>
    le_iSup_of_le r (le_iSup_of_le hr (le_iSup_of_le (ENNReal.ofReal_lt_one.2 hr1) le_rfl))
  -- averages of bounded functions
  have hconst : ∀ r (g : Rd d → ℝ) (K : ℝ≥0∞), (∀ y ∈ Metric.ball x r, ‖g y‖ₑ ≤ K) →
      L r g ≤ K := by
    intro r g K hK
    simp only [hL, laverage_eq, Measure.restrict_apply_univ]
    refine ENNReal.div_le_of_le_mul ?_
    calc ∫⁻ y in Metric.ball x r, ‖g y‖ₑ ≤ ∫⁻ _ in Metric.ball x r, K :=
          setLIntegral_mono_ae measurable_const.aemeasurable
            (Eventually.of_forall fun y hy => hK y hy)
      _ = K * volume (Metric.ball x r) := setLIntegral_const _ _
  -- subadditivity when one summand is a.e.-measurable
  have hsub : ∀ r (f g : Rd d → ℝ),
      AEMeasurable (fun y => ‖g y‖ₑ) (volume.restrict (Metric.ball x r)) →
      L r (fun y => f y + g y) ≤ L r f + L r g := by
    intro r f g hg
    simp only [hL, laverage_eq, ← ENNReal.add_div]
    refine ENNReal.div_le_div_right ?_ _
    rw [← lintegral_add_right' _ hg]
    exact lintegral_mono fun y => enorm_add_le _ _
  -- the Bochner average is bounded by the lower average
  have hAL : ∀ c r, A c r ≤ (L r (fun y => F y - c)).toReal := by
    intro c r
    simp only [hA, hL]
    by_cases hi : Integrable (fun y => |F y - c|) (volume.restrict (Metric.ball x r))
    · rw [average_eq, integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun y => abs_nonneg _) hi.aestronglyMeasurable, laverage_eq,
        ENNReal.toReal_div, smul_eq_mul, Measure.real, div_eq_inv_mul]
      refine le_of_eq ?_
      congr 2
      exact lintegral_congr fun y => (Real.enorm_eq_ofReal_abs _).symm
    · rw [average_eq, integral_undef hi, smul_zero]
      exact ENNReal.toReal_nonneg
  have hA0 : ∀ c r, 0 ≤ A c r := fun c r => by
    simp only [hA, average_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg fun _ => abs_nonneg _)
  -- conclusion from a good constant `c`
  have hfin : ∀ c : ℝ, (∀ ε > 0, ∃ j, M j < ENNReal.ofReal ε ∧ |Fj j x - c| < ε) →
      IsLebesguePoint F x := by
    intro c hc
    refine ⟨c, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
    obtain ⟨j, hMj, hcj⟩ := hc (ε / 3) (by positivity)
    obtain ⟨δ, hδ, hδc⟩ := Metric.continuous_iff.1 (hFj j) x (ε / 3) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ one_pos)] with r hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hA0 c r)]
    refine (hAL c r).trans_lt (ENNReal.toReal_lt_of_lt_ofReal ?_)
    have hsplit : (fun y => F y - c) = fun y => (F - Fj j) y + (Fj j y - c) := by
      funext y; simp
    rw [hsplit]
    refine (hsub r _ _ ((((hFj j).sub continuous_const).measurable.enorm).aemeasurable)).trans_lt ?_
    have h2 : L r (fun y => Fj j y - c) ≤ ENNReal.ofReal (2 * ε / 3) := by
      refine hconst r _ _ fun y hy => ?_
      rw [Real.enorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      have hy' : dist (Fj j y) (Fj j x) < ε / 3 :=
        hδc y (lt_of_lt_of_le (Metric.mem_ball.1 hy) (hr.2.le.trans (min_le_left _ _)))
      rw [Real.dist_eq] at hy'
      calc |Fj j y - c| ≤ |Fj j y - Fj j x| + |Fj j x - c| := abs_sub_le _ _ _
        _ ≤ 2 * ε / 3 := by linarith
    calc L r (F - Fj j) + L r (fun y => Fj j y - c)
        < ENNReal.ofReal (ε / 3) + ENNReal.ofReal (2 * ε / 3) :=
          ENNReal.add_lt_add_of_lt_of_le (h2.trans_lt ENNReal.ofReal_lt_top).ne
            ((hbnd j r hr.1 (hr.2.trans_le (min_le_right _ _))).trans_lt hMj) h2
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  by_cases hI : ∃ r0 > 0, IntegrableOn F (Metric.ball x r0)
  · -- Case I: `F` is integrable near `x`; `F_j(x)` is Cauchy
    obtain ⟨r0, hr0, hint⟩ := hI
    have hcauchy : ∀ j k, edist (Fj j x) (Fj k x) ≤ M j + M k := by
      intro j k
      refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
      obtain ⟨δ1, hδ1, h1⟩ := Metric.continuous_iff.1 (hFj j) x (η / 2) (by positivity)
      obtain ⟨δ2, hδ2, h2⟩ := Metric.continuous_iff.1 (hFj k) x (η / 2) (by positivity)
      set r := min (min δ1 δ2) (min r0 (1 / 2)) with hr
      have hrpos : 0 < r := lt_min (lt_min hδ1 hδ2) (lt_min hr0 (by norm_num))
      have hr1 : r < 1 := (min_le_right _ _).trans_lt
        ((min_le_right _ _).trans_lt (by norm_num))
      have hball : Metric.ball x r ⊆ Metric.ball x r0 :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
      -- `F - F_k` is a.e.-measurable on the ball
      have hmk : AEMeasurable (fun y => ‖(fun y => F y - Fj k y) y‖ₑ)
          (volume.restrict (Metric.ball x r)) :=
        (((hint.mono_set hball).aestronglyMeasurable.sub
          (hFj k).aestronglyMeasurable).aemeasurable).enorm
      set K := edist (Fj j x) (Fj k x)
      have hpt : ∀ y ∈ Metric.ball x r, K ≤ ‖(F - Fj j) y‖ₑ + ‖F y - Fj k y‖ₑ +
          ENNReal.ofReal η := by
        intro y hy
        have hy1 : dist (Fj j y) (Fj j x) < η / 2 :=
          h1 y (lt_of_lt_of_le (Metric.mem_ball.1 hy)
            ((min_le_left _ _).trans (min_le_left _ _)))
        have hy2 : dist (Fj k y) (Fj k x) < η / 2 :=
          h2 y (lt_of_lt_of_le (Metric.mem_ball.1 hy)
            ((min_le_left _ _).trans (min_le_right _ _)))
        rw [Real.dist_eq] at hy1 hy2
        have hreal : |Fj j x - Fj k x| ≤ |F y - Fj j y| + |F y - Fj k y| + η := by
          rw [abs_le]
          constructor <;> linarith [abs_lt.1 hy1, abs_lt.1 hy2, le_abs_self (F y - Fj j y),
            neg_abs_le (F y - Fj j y), le_abs_self (F y - Fj k y), neg_abs_le (F y - Fj k y)]
        simp only [K, edist_dist, Real.dist_eq, Pi.sub_apply, Real.enorm_eq_ofReal_abs]
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
          ← ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (abs_nonneg _)) η.coe_nonneg]
        exact ENNReal.ofReal_le_ofReal hreal
      have hint2 : K * volume (Metric.ball x r) ≤
          (∫⁻ y in Metric.ball x r, ‖(F - Fj j) y‖ₑ) +
            (∫⁻ y in Metric.ball x r, ‖F y - Fj k y‖ₑ) +
            ENNReal.ofReal η * volume (Metric.ball x r) := by
        rw [← setLIntegral_const (Metric.ball x r) (ENNReal.ofReal η),
          ← lintegral_add_right' _ hmk,
          ← lintegral_add_right' _ measurable_const.aemeasurable,
          ← setLIntegral_const (Metric.ball x r) K]
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        exact hpt y hy
      have hK : K ≤ L r (F - Fj j) + L r (fun y => F y - Fj k y) + ENNReal.ofReal η := by
        simp only [hL, laverage_eq, Measure.restrict_apply_univ]
        rw [← ENNReal.mul_div_cancel_right (a := ENNReal.ofReal η) (hV0 r hrpos) (hVt r),
          ← ENNReal.add_div, ← ENNReal.add_div, ENNReal.le_div_iff_mul_le (Or.inl (hV0 r hrpos))
          (Or.inl (hVt r))]
        exact hint2
      rw [ENNReal.ofReal_coe_nnreal] at hK
      refine hK.trans ?_
      gcongr
      · exact hbnd j r hrpos hr1
      · exact hbnd k r hrpos hr1
    have hC : CauchySeq (fun j => Fj j x) := EMetric.cauchySeq_iff'.2 fun ε hε => by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne')))
      exact ⟨N, fun n hn => (hcauchy n N).trans_lt (by
        calc M n + M N < ε / 2 + ε / 2 := ENNReal.add_lt_add (hN n hn) (hN N le_rfl)
          _ = ε := ENNReal.add_halves ε)⟩
    obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hC
    refine hfin c fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hc ε hε
    obtain ⟨j, hj1, hj2⟩ :=
      ((h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).and (eventually_ge_atTop N)).exists
    exact ⟨j, hj1, by simpa [Real.dist_eq] using hN j hj2⟩
  · -- Case II: `F` is integrable on no ball around `x`
    push Not at hI
    have hzero : ∀ c : ℝ, (∀ r > 0, ¬Integrable (fun y => |F y - c|)
        (volume.restrict (Metric.ball x r))) → IsLebesguePoint F x := fun c hc =>
      ⟨c, tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) => by
        simp only [average_eq, integral_undef (hc r hr), smul_zero])⟩
    by_cases h0 : ∃ r1 > 0, Integrable (fun y => |F y - 0|) (volume.restrict (Metric.ball x r1))
    · obtain ⟨r1, hr1, hi1⟩ := h0
      refine hzero 1 fun r hr hi2 => hI (min r1 r) (lt_min hr1 hr) ?_
      have i1 := hi1.mono_measure
        (Measure.restrict_mono (Metric.ball_subset_ball (min_le_left r1 r)) le_rfl)
      have i2 := hi2.mono_measure
        (Measure.restrict_mono (Metric.ball_subset_ball (min_le_right r1 r)) le_rfl)
      have hmeas : AEStronglyMeasurable F (volume.restrict (Metric.ball x (min r1 r))) := by
        have hF : F = fun y => ((|F y - 0|) ^ 2 - (|F y - 1|) ^ 2 + 1) / 2 := by
          funext y; simp only [sq_abs]; ring
        rw [hF]
        exact ((((i1.aemeasurable.pow_const 2).sub (i2.aemeasurable.pow_const 2)).add_const
          1).div_const 2).aestronglyMeasurable
      exact i1.mono' hmeas (Eventually.of_forall fun y => by simp [Real.norm_eq_abs])
    · push Not at h0
      exact hzero 0 h0

/-- **Subgoal** (Theorem 2.9, T9.1, case `k = 0`): `F ∈ L^p` is locally integrable, so its
non-Lebesgue points form a Lebesgue-null set (`volume_nonLebesgue_eq_zero`), which is
`(0, p)`-null (`isNull_zero_of_volume_eq_zero`). -/
theorem proof_zero {k : ℕ} (hk : k = 0) {p : ℝ} (hp : 1 < p) {F : Rd d → ℝ}
    (hF : MemW k (ENNReal.ofReal p) F) :
    besselCapacity.IsNull d k (ENNReal.ofReal p) {x | ¬ IsLebesguePoint F x} := by
  subst hk
  have hloc : LocallyIntegrable F :=
    hF.1.locallyIntegrable (by simpa using ENNReal.ofReal_le_ofReal hp.le)
  have := isNull_zero_of_volume_eq_zero (d := d) (zero_lt_one.trans hp)
    (volume_nonLebesgue_eq_zero hloc)
  simpa using this


/-- **Subgoal** (Theorem 2.9, T9.2, linearity): for `k ≥ 1`, `f ∈ L^p` and continuous
compactly supported `f_j`, `g_k ⋆ f - g_k ⋆ f_j = g_k ⋆ (f - f_j)` a.e. (T1.6a, `f_j ∈ L^p`). -/
theorem potential_sub_approx_ae {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 < p) {f g : Rd d → ℝ}
    (hf : MemLp f (ENNReal.ofReal p)) (hg : Continuous g) (hgc : HasCompactSupport g) :
    (BesselSpace.potential d k f - BesselSpace.potential d k g) =ᵐ[volume]
      BesselSpace.potential d k (f - g) := by
  have hg' : MemLp g (ENNReal.ofReal p) := hg.memLp_of_hasCompactSupport hgc
  exact theorem_2_6.potential_sub_ae (by exact_mod_cast hk)
    (by simpa using ENNReal.ofReal_le_ofReal hp.le) hf hg'

/-- **Subgoal** (Theorem 2.9, T9.3, capacity of one superlevel set): with
`S_j = {M_1(g_k ⋆ f - g_k ⋆ f_j) > 2^{-j}}` and `‖f - f_j‖_p ≤ 4^{-j}`,
`B_{k,p}(S_j) ≤ C (2^{-p})^j` (T9.2, `M_1` depends only on the a.e. class, and
`besselCapacity_maximal_superlevel_le`: `C 2^{jp} 4^{-jp} = C (2^{-p})^j`). -/
theorem besselCapacity_superlevel_approx_le {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 < p)
    {f : Rd d → ℝ} (hf : MemLp f (ENNReal.ofReal p)) {fj : ℕ → Rd d → ℝ}
    (hfj : ∀ j, Continuous (fj j) ∧ HasCompactSupport (fj j))
    (happ : ∀ j, eLpNorm (f - fj j) (ENNReal.ofReal p) volume ≤ (1 / 4 : ℝ≥0∞) ^ j) :
    ∃ C : ℝ≥0, ∀ j, besselCapacity d k (ENNReal.ofReal p)
      {x | ENNReal.ofReal ((1 / 2 : ℝ) ^ j) < localMaximalFunction 1
        (BesselSpace.potential d k f - BesselSpace.potential d k (fj j)) x} ≤
      C * ENNReal.ofReal ((1 / 2 : ℝ) ^ p) ^ j := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have real_aux : ∀ j : ℕ,
      ((1 / 2 : ℝ) ^ j) ^ (-p) * ((1 / 4 : ℝ) ^ j) ^ p = ((1 / 2 : ℝ) ^ p) ^ j := by
    intro j
    have ha : (0 : ℝ) < (1 / 2) ^ j := by positivity
    have h4 : (1 / 4 : ℝ) ^ j = ((1 / 2 : ℝ) ^ j) ^ (2 : ℝ) := by
      rw [Real.rpow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4, ← Real.rpow_mul ha.le, ← Real.rpow_add ha, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  obtain ⟨C, hC⟩ := besselCapacity_maximal_superlevel_le (d := d) hk hp
  refine ⟨C, fun j => ?_⟩
  have hgj : MemLp (fj j) (ENNReal.ofReal p) :=
    (hfj j).1.memLp_of_hasCompactSupport (hfj j).2
  have hM : localMaximalFunction 1
      (BesselSpace.potential d k f - BesselSpace.potential d k (fj j)) =
      localMaximalFunction 1 (BesselSpace.potential d k (f - fj j)) :=
    localMaximalFunction.congr_ae (potential_sub_approx_ae hk hp hf (hfj j).1 (hfj j).2)
  rw [hM]
  refine (hC (f - fj j) (hf.sub hgj) _ (by positivity)).trans ?_
  rw [mul_assoc]
  gcongr
  calc ENNReal.ofReal (((1 / 2 : ℝ) ^ j) ^ (-p)) * eLpNorm (f - fj j) (ENNReal.ofReal p) volume ^ p
      ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ j) ^ (-p)) * ((1 / 4 : ℝ≥0∞) ^ j) ^ p := by
        gcongr; exact happ j
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ p) ^ j := by
        have e4 : ((1 / 4 : ℝ≥0∞) ^ j) ^ p = ENNReal.ofReal (((1 / 4 : ℝ) ^ j) ^ p) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, ENNReal.ofReal_pow
            (by norm_num)]
          congr 2
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
        rw [e4, ← ENNReal.ofReal_mul (by positivity), real_aux, ENNReal.ofReal_pow (by positivity)]

/-- **Subgoal** (Theorem 2.9, T9.4, summability): the capacities of the `S_j` of T9.3 have a
finite sum (geometric series with ratio `2^{-p} < 1`). -/
theorem tsum_besselCapacity_superlevel_lt_top {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 < p)
    {f : Rd d → ℝ} (hf : MemLp f (ENNReal.ofReal p)) {fj : ℕ → Rd d → ℝ}
    (hfj : ∀ j, Continuous (fj j) ∧ HasCompactSupport (fj j))
    (happ : ∀ j, eLpNorm (f - fj j) (ENNReal.ofReal p) volume ≤ (1 / 4 : ℝ≥0∞) ^ j) :
    ∑' j, besselCapacity d k (ENNReal.ofReal p)
      {x | ENNReal.ofReal ((1 / 2 : ℝ) ^ j) < localMaximalFunction 1
        (BesselSpace.potential d k f - BesselSpace.potential d k (fj j)) x} < ⊤ := by
  obtain ⟨C, hC⟩ := besselCapacity_superlevel_approx_le hk hp hf hfj happ
  have hr : ENNReal.ofReal ((1 / 2 : ℝ) ^ p) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (zero_lt_one.trans hp)
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hC) ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.inv_lt_top.2 (tsub_pos_of_lt hr))

/-- **Subgoal** (Theorem 2.9, T9.5, Lebesgue points off the limsup): if `x ∉ limsup S_j` then
eventually `M_1(g_k ⋆ f - F_j)(x) ≤ 2^{-j} → 0` with `F_j = g_k ⋆ f_j` continuous, so `x` is a
Lebesgue point of `g_k ⋆ f` (`isLebesguePoint_of_tendsto_maximal`). -/
theorem isLebesguePoint_of_not_mem_limsup {k : ℕ} {f : Rd d → ℝ} {fj : ℕ → Rd d → ℝ}
    (hFj : ∀ j, Continuous (BesselSpace.potential d k (fj j))) {x : Rd d}
    (hx : x ∉ Filter.limsup (fun j => {x | ENNReal.ofReal ((1 / 2 : ℝ) ^ j) <
      localMaximalFunction 1 (BesselSpace.potential d k f - BesselSpace.potential d k (fj j)) x})
      atTop) :
    IsLebesguePoint (BesselSpace.potential d k f) x := by
  refine isLebesguePoint_of_tendsto_maximal hFj ?_
  rw [Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently] at hx
  have h2 : Tendsto (fun j : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ j)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => zero_le) (hx.mono fun j hj => ?_)
  simpa using hj

/-- **Subgoal** (Theorem 2.9, T9.6, inclusion): if `F = g_k ⋆ f` a.e., every non-Lebesgue point
of `F` lies in `limsup S_j` (T9.5 and `isLebesguePoint_congr_ae`). -/
theorem nonLebesgue_subset_limsup {k : ℕ} {F f : Rd d → ℝ} {fj : ℕ → Rd d → ℝ}
    (hF : F =ᵐ[volume] BesselSpace.potential d k f)
    (hFj : ∀ j, Continuous (BesselSpace.potential d k (fj j))) :
    {x | ¬ IsLebesguePoint F x} ⊆ Filter.limsup (fun j => {x | ENNReal.ofReal ((1 / 2 : ℝ) ^ j) <
      localMaximalFunction 1 (BesselSpace.potential d k f - BesselSpace.potential d k (fj j)) x})
      atTop := by
  intro x hx
  by_contra hn
  exact hx ((isLebesguePoint_congr_ae hF x).2 (isLebesguePoint_of_not_mem_limsup hFj hn))

/-- **Subgoal** (Theorem 2.9, T9.7, case `k ≥ 1`): `F = g_k ⋆ f` a.e. (`exists_potential_rep`),
`f_j` from `exists_continuous_approx`, `F_j = g_k ⋆ f_j` continuous (`continuous_potential`);
`limsup S_j` is null (T9.4, `isNull_limsup_of_summable`) and contains the non-Lebesgue points
of `F` (T9.6); conclude by monotonicity of the capacity. -/
theorem proof_pos {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 < p) {F : Rd d → ℝ}
    (hF : MemW k (ENNReal.ofReal p) F) :
    besselCapacity.IsNull d k (ENNReal.ofReal p) {x | ¬ IsLebesguePoint F x} := by
  obtain ⟨f, hf, hFf⟩ := exists_potential_rep hk hp hF
  obtain ⟨fj, hfj, happ⟩ := exists_continuous_approx hp hf
  have hFj : ∀ j, Continuous (BesselSpace.potential d k (fj j)) := fun j =>
    continuous_potential hk (hfj j).1 (hfj j).2
  have hnull := isNull_limsup_of_summable (tsum_besselCapacity_superlevel_lt_top hk hp hf hfj happ)
  exact le_antisymm ((besselCapacity.mono (nonLebesgue_subset_limsup hFf hFj)).trans
    (le_of_eq hnull)) zero_le

/-- **Subgoal** (Theorem 2.9, assembly; same statement as `theorem_2_9`). -/
theorem proof (d k : ℕ) {p : ℝ} (hp : 1 < p) {F : Rd d → ℝ}
    (hF : MemW k (ENNReal.ofReal p) F) :
    besselCapacity.IsNull d k (ENNReal.ofReal p) {x | ¬ IsLebesguePoint F x} := by
  -- Case split on `k`: T9.1 for `k = 0`, T9.7 for `k ≥ 1`.
  rcases Nat.eq_zero_or_pos k with hk | hk
  · exact proof_zero hk hp hF
  · exact proof_pos hk hp hF

end theorem_2_9

end WeakPathwiseIto
