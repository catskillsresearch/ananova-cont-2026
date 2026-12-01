/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Sobolev.WeakDerivativeBasic
public import WeakPathwiseIto.Sobolev.MemWLoc

/-! # Remark 5.4, dimension one: subgoal decomposition

Paper (Remark 5.4): "In dimension one, this corresponds to requiring that `F` be locally
absolutely continuous with `F' ∈ L²_loc(ℝ)`."

Route. `Rd 1 ≅ ℝ` through `v ↦ v⁰ = Rd.coord 0 v` (measure preserving, test functions and
first-order test derivatives correspond). (⇐) a locally absolutely continuous `G` satisfies the
integration-by-parts identity `∫ G φ' = -∫ G' φ` against test functions, so `G'` is the weak
derivative and `L²_loc` transfers. (⇒) the weak derivative `g ∈ L²_loc ⊂ L¹_loc` has the
absolutely continuous primitive `P(t) = ∫_0^t g`, with `P' = g` a.e. and weak derivative `g`;
`F - P` has weak derivative `0`, hence is a.e. constant (du Bois-Reymond), so `G := P + c`.

All bodies are `sorry` (decomposition only). -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace remark_5_4

namespace dim_one

/-! ### D1. The identification `Rd 1 ≅ ℝ` -/

/-- **Subgoal** (Remark 5.4 dim one, D1.1: the coordinate `v⁰ = ⟨v, e_0⟩` is `v 0`). -/
theorem coord_zero_apply (v : Rd 1) : Rd.coord 0 v = v 0 := by
  simp [Rd.coord, Rd.basisVec, EuclideanSpace.inner_single_right]

/-- **Subgoal** (Remark 5.4 dim one, D1.2: `(t e_0)⁰ = t`). -/
theorem coord_zero_single (t : ℝ) : Rd.coord 0 (EuclideanSpace.single (0 : Fin 1) t) = t := by
  simp [Rd.coord, Rd.basisVec, EuclideanSpace.inner_single_right]

/-- **Subgoal** (Remark 5.4 dim one, D1.3: `v = v⁰ e_0` in `ℝ¹`). -/
theorem single_coord_zero (v : Rd 1) : EuclideanSpace.single (0 : Fin 1) (Rd.coord 0 v) = v := by
  ext i
  fin_cases i
  simp [Rd.coord, Rd.basisVec, EuclideanSpace.inner_single_right]

/-- **Subgoal** (Remark 5.4 dim one, D1.3a: `v ↦ v⁰` is continuous). -/
theorem continuous_coord_zero : Continuous (Rd.coord (d := 1) 0) := by
  unfold Rd.coord
  exact continuous_id.inner continuous_const

/-- **Subgoal** (Remark 5.4 dim one, D1.3b: `t ↦ t e_0` is continuous). -/
theorem continuous_single_zero : Continuous fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
    (continuous_pi fun j => by rw [Fin.eq_zero j]; simpa using continuous_id')

/-- **Subgoal** (Remark 5.4 dim one, D1.3c: `v ↦ v⁰` is a measurable embedding, as the composite
of the measurable equivalences `ℝ¹ ≃ (Fin 1 → ℝ) ≃ ℝ`). -/
theorem measurableEmbedding_coord_zero : MeasurableEmbedding (Rd.coord (d := 1) 0) := by
  convert ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
    (MeasurableEquiv.funUnique (Fin 1) ℝ)).measurableEmbedding using 1
  funext v
  simp [coord_zero_apply, MeasurableEquiv.funUnique]

/-- **Subgoal** (Remark 5.4 dim one, D1.4: `v ↦ v⁰` is measurable). -/
theorem measurable_coord_zero : Measurable (Rd.coord (d := 1) 0) :=
  continuous_coord_zero.measurable

/-- **Subgoal** (Remark 5.4 dim one, D1.5: `v ↦ v⁰` maps Lebesgue measure on `ℝ¹` to Lebesgue
measure on `ℝ`). -/
theorem measurePreserving_coord_zero :
    MeasurePreserving (Rd.coord (d := 1) 0) (volume : Measure (Rd 1)) (volume : Measure ℝ) := by
  have := @measurable_coord_zero
  have := @coord_zero_single
  have := @single_coord_zero
  have e := (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  convert e using 1
  funext v
  simp [coord_zero_apply]

/-- **Subgoal** (Remark 5.4 dim one, D1.6: change of variables `∫_{ℝ¹} f(v⁰) dv = ∫_ℝ f`). -/
theorem integral_comp_coord_zero (f : ℝ → ℝ) :
    ∫ v : Rd 1, f (Rd.coord 0 v) = ∫ t, f t := by
  have := @measurePreserving_coord_zero
  have hemb := measurableEmbedding_coord_zero
  exact measurePreserving_coord_zero.integral_comp hemb f

/-- **Subgoal** (Remark 5.4 dim one, D1.7: a.e. statements transfer along `v ↦ v⁰`). -/
theorem ae_comp_coord_zero_iff {p : ℝ → Prop} :
    (∀ᵐ v : Rd 1, p (Rd.coord 0 v)) ↔ ∀ᵐ t : ℝ, p t := by
  have := @measurePreserving_coord_zero
  have hemb := measurableEmbedding_coord_zero
  rw [← measurePreserving_coord_zero.map_eq, hemb.ae_map_iff]

/-- **Subgoal** (Remark 5.4 dim one, D1.8: local integrability transfers along `v ↦ v⁰`). -/
theorem locallyIntegrable_comp_coord_zero_iff {u : ℝ → ℝ} :
    LocallyIntegrable (fun v : Rd 1 => u (Rd.coord 0 v)) ↔ LocallyIntegrable u := by
  have := @measurePreserving_coord_zero
  have := @integral_comp_coord_zero
  have hemb := measurableEmbedding_coord_zero
  have hmp := measurePreserving_coord_zero
  rw [locallyIntegrable_iff, locallyIntegrable_iff]
  constructor
  · intro h K hK
    have hK' : IsCompact (Rd.coord (d := 1) 0 ⁻¹' K) :=
      (hK.image continuous_single_zero).of_isClosed_subset
        (hK.isClosed.preimage continuous_coord_zero) fun v hv => ⟨_, hv, single_coord_zero v⟩
    exact (hmp.integrableOn_comp_preimage hemb).1 (h _ hK')
  · intro h K hK
    have hK' := h _ (hK.image continuous_coord_zero)
    exact ((hmp.integrableOn_comp_preimage hemb).2 hK').mono_set (subset_preimage_image _ _)

/-- **Subgoal** (Remark 5.4 dim one, D1.9: `L²` on compact sets of `ℝ¹` from `L²` on intervals). -/
theorem memLp_restrict_compact_of_Icc {h : ℝ → ℝ}
    (h2 : ∀ a b, MemLp h 2 (volume.restrict (Icc a b))) :
    ∀ K : Set (Rd 1), IsCompact K → MemLp (fun v => h (Rd.coord 0 v)) 2 (volume.restrict K) := by
  have := @measurePreserving_coord_zero
  intro K hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn continuous_coord_zero.continuousOn
  have hsub : K ⊆ Rd.coord 0 ⁻¹' Icc (-C) C := fun v hv => abs_le.1 (hC v hv)
  have hmap : Measure.map (Rd.coord 0) (volume.restrict (Rd.coord (d := 1) 0 ⁻¹' Icc (-C) C)) =
      volume.restrict (Icc (-C) C) := by
    rw [← measurableEmbedding_coord_zero.restrict_map, measurePreserving_coord_zero.map_eq]
  have := measurableEmbedding_coord_zero.memLp_map_measure_iff.1 (hmap ▸ h2 (-C) C)
  exact this.mono_measure (Measure.restrict_mono hsub le_rfl)

/-- **Subgoal** (Remark 5.4 dim one, D1.10: `L²` on intervals from `L²` on compact sets of
`ℝ¹`). -/
theorem memLp_Icc_of_restrict_compact {h : ℝ → ℝ}
    (h2 : ∀ K : Set (Rd 1), IsCompact K →
      MemLp (fun v => h (Rd.coord 0 v)) 2 (volume.restrict K)) :
    ∀ a b, MemLp h 2 (volume.restrict (Icc a b)) := by
  have := @measurePreserving_coord_zero
  intro a b
  have hpre : Rd.coord (d := 1) 0 ⁻¹' Icc a b =
      (fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t) '' Icc a b := by
    ext v
    refine ⟨fun hv => ⟨_, hv, single_coord_zero v⟩, ?_⟩
    rintro ⟨t, ht, rfl⟩
    simpa [mem_preimage, coord_zero_single] using ht
  have hK : IsCompact (Rd.coord (d := 1) 0 ⁻¹' Icc a b) := by
    rw [hpre]; exact isCompact_Icc.image continuous_single_zero
  have hmap : Measure.map (Rd.coord 0) (volume.restrict (Rd.coord (d := 1) 0 ⁻¹' Icc a b)) =
      volume.restrict (Icc a b) := by
    rw [← measurableEmbedding_coord_zero.restrict_map, measurePreserving_coord_zero.map_eq]
  rw [← hmap]
  exact measurableEmbedding_coord_zero.memLp_map_measure_iff.2 (h2 _ hK)

/-! ### D2. Test functions and multi-indices in dimension one -/

/-- **Subgoal** (Remark 5.4 dim one, D2.1: a test function on `ℝ¹` restricts to a test function
on `ℝ`). -/
theorem test_comp_single {ψ : Rd 1 → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => ψ (EuclideanSpace.single (0 : Fin 1) t)) ∧
      HasCompactSupport (fun t => ψ (EuclideanSpace.single (0 : Fin 1) t)) := by
  have hs : (fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t) = fun t => t • Rd.basisVec 0 := by
    funext t; ext i; fin_cases i; simp [Rd.basisVec]
  have hiso : Isometry (fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t) :=
    Isometry.of_dist_eq fun a b => by
      rw [EuclideanSpace.dist_eq]; simp [Real.dist_eq, Real.sqrt_sq_eq_abs]
  refine ⟨hψ.comp ?_, hψc.comp_isClosedEmbedding hiso.isClosedEmbedding⟩
  have e : (EuclideanSpace.single (0 : Fin 1) : ℝ → Rd 1) =
      ((id : ℝ → ℝ) • fun _ : ℝ => Rd.basisVec (d := 1) 0) := by funext t; exact congrFun hs t
  rw [e]; exact contDiff_id.smul contDiff_const

/-- **Subgoal** (Remark 5.4 dim one, D2.2: a test function on `ℝ` lifts to a test function on
`ℝ¹`). -/
theorem test_comp_coord_zero {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v : Rd 1 => φ (Rd.coord 0 v)) ∧
      HasCompactSupport (fun v : Rd 1 => φ (Rd.coord 0 v)) := by
  have := @single_coord_zero
  refine ⟨?_, ?_⟩
  · unfold Rd.coord
    exact hφ.comp (contDiff_id.inner ℝ contDiff_const)
  · refine HasCompactSupport.intro (hφc.image continuous_single_zero) fun v hv => ?_
    exact image_eq_zero_of_notMem_tsupport fun hmem => hv ⟨_, hmem, single_coord_zero v⟩

/-- **Subgoal** (Remark 5.4 dim one, D2.3: the test derivative `D^{e_0} ψ` is the ordinary
derivative along `ℝ`). -/
theorem testDeriv_single_eq_deriv {ψ : Rd 1 → ℝ} (hψ : ContDiff ℝ 1 ψ) (v : Rd 1) :
    IsWeakDerivative.testDeriv (Pi.single 0 1) ψ v =
      deriv (fun t => ψ (EuclideanSpace.single (0 : Fin 1) t)) (Rd.coord 0 v) := by
  have := @coord_zero_apply
  have := @coord_zero_single
  have hdir : IsWeakDerivative.directions (Pi.single (0 : Fin 1) 1 : Fin 1 → ℕ) =
      [Rd.basisVec 0] := by
    simp [IsWeakDerivative.directions, List.finRange_succ]
  have h1 : IsWeakDerivative.testDeriv (Pi.single 0 1) ψ v = fderiv ℝ ψ v (Rd.basisVec 0) := by
    unfold IsWeakDerivative.testDeriv
    generalize IsWeakDerivative.directions (Pi.single (0 : Fin 1) 1 : Fin 1 → ℕ) = l at hdir ⊢
    subst hdir
    simp [iteratedFDeriv_one_apply]
  rw [h1]
  have hγ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t)
      (Rd.basisVec 0) t := by
    intro t
    have : (fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t) =
        fun t => t • Rd.basisVec (d := 1) 0 := by
      funext t; ext i; fin_cases i; simp [Rd.basisVec]
    rw [this]
    simpa using (hasDerivAt_id t).smul_const (Rd.basisVec (d := 1) 0)
  have hd : DifferentiableAt ℝ ψ v := hψ.differentiable one_ne_zero v
  have hc := hd.hasFDerivAt
  rw [← single_coord_zero v] at hc
  have := hc.comp_hasDerivAt (Rd.coord 0 v) (hγ (Rd.coord 0 v))
  rw [show (fun t => ψ (EuclideanSpace.single (0 : Fin 1) t)) = ψ ∘ EuclideanSpace.single 0 from rfl,
    this.deriv, single_coord_zero]

/-- **Subgoal** (Remark 5.4 dim one, D2.4: the zeroth test derivative is the function). -/
theorem testDeriv_zero {d : ℕ} (ψ : Rd d → ℝ) (v : Rd d) :
    IsWeakDerivative.testDeriv 0 ψ v = ψ v := by
  exact IsWeakDerivative.testDeriv_zero ψ v

/-- **Subgoal** (Remark 5.4 dim one, D2.5: `|α| = α_0` for `α ∈ ℕ¹`). -/
theorem order_eq_apply_zero (α : Fin 1 → ℕ) : IsWeakDerivative.order α = α 0 := by
  simp [IsWeakDerivative.order]

/-- **Subgoal** (Remark 5.4 dim one, D2.6: the multi-indices of order `≤ 1` in `ℕ¹` are `0` and
`e_0`). -/
theorem multiIndex_cases (α : Fin 1 → ℕ) (h : IsWeakDerivative.order α ≤ 1) :
    α = 0 ∨ α = Pi.single 0 1 := by
  have := @order_eq_apply_zero
  rw [order_eq_apply_zero] at h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h1
  · left; funext i; rw [Fin.eq_zero i]; simpa using h0
  · right; funext i; rw [Fin.eq_zero i]; simpa using h1

/-- **Subgoal** (Remark 5.4 dim one, D2.7: `D^0 f = f` weakly for locally integrable `f`). -/
theorem isWeakDerivative_zero_self {d : ℕ} {f : Rd d → ℝ} (hf : LocallyIntegrable f) :
    IsWeakDerivative 0 f f := by
  have := @testDeriv_zero
  refine ⟨hf, hf, fun φ _ _ => ?_⟩
  simp only [testDeriv_zero, IsWeakDerivative.order, Pi.zero_apply, Finset.sum_const_zero,
    pow_zero, one_mul]

/-- **Subgoal** (Remark 5.4 dim one, D2.8: weak derivatives are insensitive to a.e. changes of
`f`). -/
theorem isWeakDerivative_congr_ae {d : ℕ} {α : Fin d → ℕ} {f f' g : Rd d → ℝ}
    (hff : f =ᵐ[volume] f') (h : IsWeakDerivative α f g) : IsWeakDerivative α f' g := by
  obtain ⟨hf, hg, hI⟩ := h
  refine ⟨hf.congr hff, hg, fun φ hφ hφc => ?_⟩
  rw [← hI φ hφ hφc]
  exact integral_congr_ae (hff.mono fun y hy => by simp only [hy])

/-- **Subgoal** (Remark 5.4 dim one, D2.9: the weak derivative `D^{e_0}` on `ℝ¹` is the
one-variable weak derivative on `ℝ`). -/
theorem isWeakDerivative_single_iff {u w : ℝ → ℝ} :
    IsWeakDerivative (Pi.single 0 1) (fun v : Rd 1 => u (Rd.coord 0 v))
        (fun v : Rd 1 => w (Rd.coord 0 v)) ↔
      LocallyIntegrable u ∧ LocallyIntegrable w ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
          ∫ t, u t * deriv φ t = -∫ t, w t * φ t := by
  have h1 : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  constructor
  · rintro ⟨hu, hw, hI⟩
    refine ⟨locallyIntegrable_comp_coord_zero_iff.1 hu,
      locallyIntegrable_comp_coord_zero_iff.1 hw, fun φ hφ hφc => ?_⟩
    obtain ⟨hψ, hψc⟩ := test_comp_coord_zero hφ hφc
    have h := hI _ hψ hψc
    have hT : ∀ v, IsWeakDerivative.testDeriv (Pi.single 0 1)
        (fun v : Rd 1 => φ (Rd.coord 0 v)) v = deriv φ (Rd.coord 0 v) := by
      intro v
      rw [testDeriv_single_eq_deriv (hψ.of_le h1)]
      simp only [coord_zero_single]
    simp only [hT, order_eq_apply_zero, Pi.single_eq_same, pow_one, neg_one_mul] at h
    have e1 := integral_comp_coord_zero (fun t => u t * deriv φ t)
    have e2 := integral_comp_coord_zero (fun t => w t * φ t)
    rw [e1, e2] at h
    exact h
  · rintro ⟨hu, hw, hI⟩
    refine ⟨locallyIntegrable_comp_coord_zero_iff.2 hu,
      locallyIntegrable_comp_coord_zero_iff.2 hw, fun ψ hψ hψc => ?_⟩
    obtain ⟨hφ, hφc⟩ := test_comp_single hψ hψc
    have hψe : ∀ v, ψ v = (fun t => ψ (EuclideanSpace.single (0 : Fin 1) t)) (Rd.coord 0 v) :=
      fun v => by simp only [single_coord_zero]
    have hT : ∀ v, IsWeakDerivative.testDeriv (Pi.single 0 1) ψ v =
        deriv (fun t => ψ (EuclideanSpace.single (0 : Fin 1) t)) (Rd.coord 0 v) :=
      fun v => testDeriv_single_eq_deriv (hψ.of_le h1) v
    simp only [hT, order_eq_apply_zero, Pi.single_eq_same, pow_one, neg_one_mul]
    have e2 : ∫ x, w (Rd.coord 0 x) * ψ x = ∫ x, w (Rd.coord 0 x) *
        (fun t => ψ (EuclideanSpace.single (0 : Fin 1) t)) (Rd.coord 0 x) :=
      integral_congr_ae (Eventually.of_forall fun x => by
        simp only [single_coord_zero])
    have e1 := integral_comp_coord_zero
      (fun t => u t * deriv (fun t => ψ (EuclideanSpace.single (0 : Fin 1) t)) t)
    have e3 := integral_comp_coord_zero
      (fun t => w t * (fun t => ψ (EuclideanSpace.single (0 : Fin 1) t)) t)
    rw [e2, e1, e3]
    exact hI _ hφ hφc

/-! ### D3. Locally absolutely continuous functions (⇐) -/

/-- **Subgoal** (Remark 5.4 dim one, D3.1: a locally absolutely continuous function is
continuous). -/
theorem continuous_of_ac {G : ℝ → ℝ} (hG : ∀ a b, AbsolutelyContinuousOnInterval G a b) :
    Continuous G := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h := (hG (x - 1) (x + 1)).continuousOn
  rw [uIcc_of_le (by linarith)] at h
  exact h.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- **Subgoal** (Remark 5.4 dim one, D3.2: continuous functions are `L²` on intervals). -/
theorem memLp_two_Icc_of_continuous {G : ℝ → ℝ} (hG : Continuous G) (a b : ℝ) :
    MemLp G 2 (volume.restrict (Icc a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hG.continuousOn
  exact MemLp.of_bound hG.aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hC))

/-- **Subgoal** (Remark 5.4 dim one, D3.3: `L²` on every interval implies locally integrable). -/
theorem locallyIntegrable_of_memLp_two_Icc {h : ℝ → ℝ}
    (h2 : ∀ a b, MemLp h 2 (volume.restrict (Icc a b))) : LocallyIntegrable h := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨a, ha⟩ := hK.bddBelow
  obtain ⟨b, hb⟩ := hK.bddAbove
  exact IntegrableOn.mono_set (t := Icc a b) ((h2 a b).integrable (by norm_num))
    fun x hx => ⟨ha hx, hb hx⟩

/-- **Subgoal** (Remark 5.4 dim one, D3.4: a test function vanishes, with its derivative, off a
bounded interval). -/
theorem exists_vanish_off_Ioo {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ ∀ t, t ∉ Ioo (-R) R → φ t = 0 ∧ deriv φ t = 0 := by
  obtain ⟨R, hR, hRb⟩ := hφc.isCompact.isBounded.exists_pos_norm_lt
  refine ⟨R, hR, fun t ht => ?_⟩
  have hts : t ∉ tsupport φ := fun h => ht (by
    have := hRb t h; rw [Real.norm_eq_abs, abs_lt] at this; exact this)
  exact ⟨image_eq_zero_of_notMem_tsupport hts,
    image_eq_zero_of_notMem_tsupport fun h => hts (tsupport_deriv_subset h)⟩

/-- **Subgoal** (Remark 5.4 dim one, D3.5: a test function is absolutely continuous on every
interval). -/
theorem ac_of_test {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (a b : ℝ) :
    AbsolutelyContinuousOnInterval φ a b := by
  exact ((hφ.of_le (by exact_mod_cast le_top)).contDiffOn).absolutelyContinuousOnInterval

/-- **Subgoal** (Remark 5.4 dim one, D3.6: an integral of a function vanishing off `(-R, R)` is
the interval integral over `[-R, R]`). -/
theorem integral_eq_intervalIntegral {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : ∀ t, t ∉ Ioo (-R) R → f t = 0) : ∫ t, f t = ∫ t in (-R)..R, f t := by
  have := @exists_vanish_off_Ioo
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf,
    intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]

/-- **Subgoal** (Remark 5.4 dim one, D3.7: integration by parts against test functions for a
locally absolutely continuous `G`: `∫ G φ' = -∫ G' φ`). -/
theorem integral_mul_deriv_of_ac {G : ℝ → ℝ} (hG : ∀ a b, AbsolutelyContinuousOnInterval G a b)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ∫ t, G t * deriv φ t = -∫ t, deriv G t * φ t := by
  obtain ⟨R, hR, hv⟩ := exists_vanish_off_Ioo hφ hφc
  have hRn : R ∉ Ioo (-R) R := fun h => lt_irrefl R h.2
  have hRm : -R ∉ Ioo (-R) R := fun h => lt_irrefl (-R) h.1
  rw [integral_eq_intervalIntegral (f := fun t => G t * deriv φ t) hR
      (fun t ht => by simp [(hv t ht).2]),
    integral_eq_intervalIntegral (f := fun t => deriv G t * φ t) hR
      (fun t ht => by simp [(hv t ht).1]),
    (hG (-R) R).integral_mul_deriv_eq_deriv_mul (ac_of_test hφ (-R) R),
    (hv R hRn).1, (hv (-R) hRm).1]
  ring

/-- **Subgoal** (Remark 5.4 dim one, D3.8: `F = G(v⁰)` a.e. with `G` continuous is `L²` on compact
sets of `ℝ¹`). -/
theorem memLp_restrict_compact_of_ae_eq {F : Rd 1 → ℝ} {G : ℝ → ℝ} (hG : Continuous G)
    (hFG : ∀ᵐ v, F v = G (Rd.coord 0 v)) :
    ∀ K : Set (Rd 1), IsCompact K → MemLp F 2 (volume.restrict K) := by
  have := @memLp_two_Icc_of_continuous
  have := @memLp_restrict_compact_of_Icc
  intro K hK
  have h := memLp_restrict_compact_of_Icc (memLp_two_Icc_of_continuous hG) K hK
  exact h.ae_eq (ae_restrict_of_ae (hFG.mono fun v hv => hv.symm))

/-- **Subgoal** (Remark 5.4 dim one, D3.9: `G'(v⁰)` is the weak derivative `D^{e_0} F`). -/
theorem isWeakDerivative_deriv_of_ac {F : Rd 1 → ℝ} {G : ℝ → ℝ}
    (hFG : ∀ᵐ v, F v = G (Rd.coord 0 v)) (hG : ∀ a b, AbsolutelyContinuousOnInterval G a b)
    (hG' : ∀ a b, MemLp (deriv G) 2 (volume.restrict (Icc a b))) :
    IsWeakDerivative (Pi.single 0 1) F (fun v => deriv G (Rd.coord 0 v)) := by
  have hGl : LocallyIntegrable G := (continuous_of_ac hG).locallyIntegrable
  have hd : LocallyIntegrable (deriv G) := locallyIntegrable_of_memLp_two_Icc hG'
  have h := isWeakDerivative_single_iff.2
    ⟨hGl, hd, fun φ hφ hφc => integral_mul_deriv_of_ac hG hφ hφc⟩
  exact isWeakDerivative_congr_ae (hFG.mono fun v hv => hv.symm) h

/-- **Subgoal** (Remark 5.4 dim one, D3.10: (⇐) locally absolutely continuous with `G' ∈ L²_loc`
gives `F ∈ W^{1,2}_loc`). -/
theorem memWLoc_of_ac (F : Rd 1 → ℝ) (h : ∃ G : ℝ → ℝ, (∀ᵐ v, F v = G (Rd.coord 0 v)) ∧
      (∀ a b, AbsolutelyContinuousOnInterval G a b) ∧
      ∀ a b, MemLp (deriv G) 2 (volume.restrict (Icc a b))) :
    MemWLoc 1 2 F := by
  obtain ⟨G, hFG, hG, hG'⟩ := h
  have hFK := memLp_restrict_compact_of_ae_eq (continuous_of_ac hG) hFG
  refine ⟨hFK, fun α hα => ?_⟩
  rcases multiIndex_cases α hα with rfl | rfl
  · refine ⟨F, isWeakDerivative_zero_self ?_, hFK⟩
    exact (locallyIntegrable_comp_coord_zero_iff.2
      (continuous_of_ac hG).locallyIntegrable).congr (hFG.mono fun v hv => hv.symm)
  · exact ⟨_, isWeakDerivative_deriv_of_ac hFG hG hG', memLp_restrict_compact_of_Icc hG'⟩

/-! ### D4. Zero weak derivative (du Bois-Reymond) -/

/-- **Subgoal** (Remark 5.4 dim one, D4.1: a test function of integral one). -/
theorem exists_test_integral_one :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ HasCompactSupport ψ ∧ ∫ t, ψ t = 1 := by
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  exact ⟨f.normed volume, f.contDiff_normed, f.hasCompactSupport_normed, f.integral_normed⟩

/-- **Subgoal** (Remark 5.4 dim one, D4.2: a test function of integral zero is the derivative of
a test function, `χ(t) = ∫_{-∞}^t ψ`). -/
theorem exists_primitive_test {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (h0 : ∫ t, ψ t = 0) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ HasCompactSupport χ ∧ deriv χ = ψ := by
  have := @exists_test_integral_one
  obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.subset_closedBall 0
  have hsupp : ∀ s, R < |s| → ψ s = 0 := by
    intro s hs
    by_contra h
    have := hR (subset_tsupport _ h)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    linarith
  set a : ℝ := -(|R| + 1) with ha
  have hcont := hψ.continuous
  refine ⟨fun t => ∫ s in a..t, ψ s, ?_, ?_, ?_⟩
  · have hd : ∀ t, HasDerivAt (fun t => ∫ s in a..t, ψ s) (ψ t) t := fun t =>
      (hcont.integral_hasStrictDerivAt a t).hasDerivAt
    have hderiv : deriv (fun t => ∫ s in a..t, ψ s) = ψ := funext fun t => (hd t).deriv
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (hd t).differentiableAt, ?_⟩
    rw [hderiv]; exact hψ
  · refine HasCompactSupport.intro (K := Icc a (|R| + 1)) isCompact_Icc fun t ht => ?_
    simp only [mem_Icc, not_and_or, not_le] at ht
    rcases ht with ht | ht
    · rw [intervalIntegral.integral_symm, neg_eq_zero]
      refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_).trans
        (by simp)
      rw [uIcc_of_le ht.le] at hs
      apply hsupp
      have : |s| ≥ -s := neg_le_abs s
      have hRa : R ≤ |R| := le_abs_self R
      linarith [hs.2]
    · rw [intervalIntegral.integral_eq_integral_of_support_subset, h0]
      intro s hs
      by_contra hn
      have hs' : |s| ≤ R := by
        by_contra h; exact hs (hsupp s (not_le.1 h))
      have hRa : R ≤ |R| := le_abs_self R
      rw [abs_le] at hs'
      exact hn ⟨by linarith, by linarith⟩
  · exact funext fun t => ((hcont.integral_hasStrictDerivAt a t).hasDerivAt).deriv

/-- **Subgoal** (Remark 5.4 dim one, D4.3: zero weak derivative gives
`∫ u φ = (∫ φ)(∫ u ψ₀)` for every test `φ`). -/
theorem integral_mul_eq_of_deriv_zero {u : ℝ → ℝ} (hu : LocallyIntegrable u)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      ∫ t, u t * deriv φ t = 0)
    {ψ₀ : ℝ → ℝ} (hψ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₀) (hψ₀c : HasCompactSupport ψ₀)
    (hψ₀1 : ∫ t, ψ₀ t = 1) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      ∫ t, u t * φ t = (∫ t, φ t) * ∫ t, u t * ψ₀ t := by
  intro φ hφ hφc
  set c := ∫ t, φ t
  have hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => φ t - c * ψ₀ t) :=
    hφ.sub (contDiff_const.mul hψ₀)
  have hχc : HasCompactSupport (fun t => φ t - c * ψ₀ t) :=
    hφc.sub (hψ₀c.mul_left (f := fun _ => c))
  have iφ : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφc
  have iψ : Integrable ψ₀ := hψ₀.continuous.integrable_of_hasCompactSupport hψ₀c
  have h0 : ∫ t, (φ t - c * ψ₀ t) = 0 := by
    rw [integral_sub iφ (iψ.const_mul c), integral_const_mul, hψ₀1, mul_one, sub_self]
  obtain ⟨χ, hχs, hχcs, hd⟩ := exists_primitive_test hχ hχc h0
  have hz := h χ hχs hχcs
  rw [hd] at hz
  have iuφ : Integrable (fun t => u t * φ t) :=
    (hu.integrable_smul_right_of_hasCompactSupport hφ.continuous hφc).congr
      (Eventually.of_forall fun t => by simp)
  have iuψ : Integrable (fun t => u t * ψ₀ t) :=
    (hu.integrable_smul_right_of_hasCompactSupport hψ₀.continuous hψ₀c).congr
      (Eventually.of_forall fun t => by simp)
  have e : ∀ t, u t * (φ t - c * ψ₀ t) = u t * φ t - c * (u t * ψ₀ t) := fun t => by ring
  simp_rw [e] at hz
  rw [integral_sub iuφ (iuψ.const_mul c), integral_const_mul] at hz
  linarith

/-- **Subgoal** (Remark 5.4 dim one, D4.4: du Bois-Reymond: zero weak derivative means a.e.
constant). -/
theorem ae_eq_const_of_deriv_zero {u : ℝ → ℝ} (hu : LocallyIntegrable u)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      ∫ t, u t * deriv φ t = 0) :
    ∃ c : ℝ, u =ᵐ[volume] fun _ => c := by
  obtain ⟨ψ₀, h1, h2, h3⟩ := exists_test_integral_one
  set c := ∫ t, u t * ψ₀ t
  refine ⟨c, ?_⟩
  have hz := ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (f := fun t => u t - c) (hu.sub (locallyIntegrable_const c)) (fun g hg hgc => by
      have key := integral_mul_eq_of_deriv_zero hu h h1 h2 h3 g hg hgc
      have ig : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
      have iug : Integrable (fun t => u t * g t) :=
        (hu.integrable_smul_right_of_hasCompactSupport hg.continuous hgc).congr
          (Eventually.of_forall fun t => by simp)
      have e : ∀ t, g t • (u t - c) = u t * g t - c * g t := fun t => by
        rw [smul_eq_mul]; ring
      simp_rw [e]
      rw [integral_sub iug (ig.const_mul c), integral_const_mul, key]
      ring)
  filter_upwards [hz] with t ht
  exact sub_eq_zero.1 ht

/-! ### D5. The primitive `P(t) = ∫_0^t g` (⇒) -/

/-- **Subgoal** (Remark 5.4 dim one, D5.1: the primitive of a locally integrable function is
absolutely continuous on every interval). -/
theorem ac_primitive {g : ℝ → ℝ} (hg : LocallyIntegrable g) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun t => ∫ s in (0 : ℝ)..t, g s) a b := by
  set m := min 0 (min a b)
  set M := max 0 (max a b)
  have hmM : m ≤ M := (min_le_left _ _).trans (le_max_left _ _)
  have hmem : ∀ y, m ≤ y → y ≤ M → y ∈ uIcc m M := fun y h1 h2 => by
    rw [uIcc_of_le hmM]; exact ⟨h1, h2⟩
  have hII : IntervalIntegrable g volume m M :=
    (hg.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hac := hII.absolutelyContinuousOnInterval_intervalIntegral
    (hmem 0 (min_le_left _ _) (le_max_left _ _))
  refine hac.mono (uIcc_subset_uIcc (hmem a ?_ ?_) (hmem b ?_ ?_))
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- **Subgoal** (Remark 5.4 dim one, D5.2: Lebesgue differentiation: `P' = g` a.e.). -/
theorem ae_deriv_primitive {g : ℝ → ℝ} (hg : LocallyIntegrable g) :
    deriv (fun t => ∫ s in (0 : ℝ)..t, g s) =ᵐ[volume] g := by
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hg] with x hx using (hx 0).deriv

/-- **Subgoal** (Remark 5.4 dim one, D5.3: `g` is the weak derivative of its primitive). -/
theorem integral_primitive_mul_deriv {g : ℝ → ℝ} (hg : LocallyIntegrable g) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ∫ t, (∫ s in (0 : ℝ)..t, g s) * deriv φ t = -∫ t, g t * φ t := by
  rw [integral_mul_deriv_of_ac (ac_primitive hg) hφ hφc]
  congr 1
  exact integral_congr_ae ((ae_deriv_primitive hg).mono fun t ht => by simp only [ht])

/-- **Subgoal** (Remark 5.4 dim one, D5.4: two functions with the same weak derivative differ by
a function of zero weak derivative). -/
theorem integral_sub_mul_deriv_eq_zero {u P w : ℝ → ℝ} (hu : LocallyIntegrable u)
    (hP : LocallyIntegrable P)
    (huw : ∀ φ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      ∫ t, u t * deriv φ t = -∫ t, w t * φ t)
    (hPw : ∀ φ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      ∫ t, P t * deriv φ t = -∫ t, w t * φ t) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      ∫ t, (u t - P t) * deriv φ t = 0 := by
  intro φ hφ hφc
  have hd : Continuous (deriv φ) :=
    hφ.continuous_deriv (by exact_mod_cast le_top)
  have hdc : HasCompactSupport (deriv φ) := hφc.deriv
  have iu : Integrable (fun t => u t * deriv φ t) :=
    (hu.integrable_smul_right_of_hasCompactSupport hd hdc).congr
      (Eventually.of_forall fun t => by simp)
  have iP : Integrable (fun t => P t * deriv φ t) :=
    (hP.integrable_smul_right_of_hasCompactSupport hd hdc).congr
      (Eventually.of_forall fun t => by simp)
  simp_rw [sub_mul]
  rw [integral_sub iu iP, huw φ hφ hφc, hPw φ hφ hφc, sub_self]

/-- **Subgoal** (Remark 5.4 dim one, D5.5: the primitive is locally integrable). -/
theorem locallyIntegrable_primitive {g : ℝ → ℝ} (hg : LocallyIntegrable g) :
    LocallyIntegrable (fun t => ∫ s in (0 : ℝ)..t, g s) := by
  have := @ac_primitive
  have := @continuous_of_ac
  exact (continuous_of_ac (ac_primitive hg)).locallyIntegrable

/-- **Subgoal** (Remark 5.4 dim one, D5.6: adding a constant keeps absolute continuity and the
derivative). -/
theorem ac_add_const {P : ℝ → ℝ} (hP : ∀ a b, AbsolutelyContinuousOnInterval P a b) (c : ℝ) :
    (∀ a b, AbsolutelyContinuousOnInterval (fun t => P t + c) a b) ∧
      deriv (fun t => P t + c) = deriv P := by
  refine ⟨fun a b => (hP a b).add (contDiffOn_const (c := c)).absolutelyContinuousOnInterval,
    funext fun t => deriv_add_const c⟩

/-- **Subgoal** (Remark 5.4 dim one, D5.7: `L²` on intervals passes to an a.e. equal function). -/
theorem memLp_Icc_of_ae_eq {h h' : ℝ → ℝ} (hh : h =ᵐ[volume] h')
    (h2 : ∀ a b, MemLp h' 2 (volume.restrict (Icc a b))) :
    ∀ a b, MemLp h 2 (volume.restrict (Icc a b)) := by
  exact fun a b => (h2 a b).ae_eq (ae_restrict_of_ae hh.symm)

/-- **Subgoal** (Remark 5.4 dim one, D5.8: the weak derivative of `F ∈ W^{1,2}_loc(ℝ¹)` read on
`ℝ`: `u := F(t e_0)` has weak derivative `g := D^{e_0}F(t e_0)`, `g ∈ L²` on intervals). -/
theorem exists_weakDeriv_real {F : Rd 1 → ℝ} (hF : MemWLoc 1 2 F) :
    ∃ g : ℝ → ℝ, LocallyIntegrable (fun t => F (EuclideanSpace.single (0 : Fin 1) t)) ∧
      LocallyIntegrable g ∧ (∀ a b, MemLp g 2 (volume.restrict (Icc a b))) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
        ∫ t, F (EuclideanSpace.single (0 : Fin 1) t) * deriv φ t = -∫ t, g t * φ t := by
  obtain ⟨-, hα⟩ := hF
  obtain ⟨g', hg', hg2⟩ := hα (Pi.single (0 : Fin 1) 1) (by rw [order_eq_apply_zero]; simp)
  have hw : IsWeakDerivative (Pi.single (0 : Fin 1) 1)
      (fun v => F (EuclideanSpace.single (0 : Fin 1) (Rd.coord 0 v)))
      (fun v => g' (EuclideanSpace.single (0 : Fin 1) (Rd.coord 0 v))) := by
    simp only [single_coord_zero]; exact hg'
  have hK : ∀ K : Set (Rd 1), IsCompact K → MemLp
      (fun v => g' (EuclideanSpace.single (0 : Fin 1) (Rd.coord 0 v))) 2 (volume.restrict K) := by
    simp only [single_coord_zero]; exact hg2
  obtain ⟨h1, h2, h3⟩ := (isWeakDerivative_single_iff
    (u := fun t => F (EuclideanSpace.single (0 : Fin 1) t))
    (w := fun t => g' (EuclideanSpace.single (0 : Fin 1) t))).1 hw
  exact ⟨_, h1, h2, memLp_Icc_of_restrict_compact hK, h3⟩

/-- **Subgoal** (Remark 5.4 dim one, D5.9: (⇒) `F ∈ W^{1,2}_loc` is a.e. a locally absolutely
continuous `G = P + c` with `G' ∈ L²_loc`). -/
theorem exists_ac_of_memWLoc (F : Rd 1 → ℝ) (hF : MemWLoc 1 2 F) :
    ∃ G : ℝ → ℝ, (∀ᵐ v, F v = G (Rd.coord 0 v)) ∧
      (∀ a b, AbsolutelyContinuousOnInterval G a b) ∧
      ∀ a b, MemLp (deriv G) 2 (volume.restrict (Icc a b)) := by
  obtain ⟨g, hu, hg, hg2, huw⟩ := exists_weakDeriv_real hF
  have hP := locallyIntegrable_primitive hg
  have hPw := fun φ (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) =>
    integral_primitive_mul_deriv hg hφ hφc
  obtain ⟨c, hc⟩ := ae_eq_const_of_deriv_zero
    (u := fun t => F (EuclideanSpace.single (0 : Fin 1) t) - ∫ s in (0 : ℝ)..t, g s)
    (hu.sub hP) (integral_sub_mul_deriv_eq_zero hu hP huw hPw)
  obtain ⟨hac, hder⟩ := ac_add_const (ac_primitive hg) c
  refine ⟨fun t => (∫ s in (0 : ℝ)..t, g s) + c, ?_, hac, ?_⟩
  · have ht : ∀ᵐ t : ℝ, F (EuclideanSpace.single (0 : Fin 1) t) =
        (∫ s in (0 : ℝ)..t, g s) + c := by
      filter_upwards [hc] with t ht
      linarith
    filter_upwards [ae_comp_coord_zero_iff.2 ht] with v hv
    rw [← hv, single_coord_zero]
  · rw [hder]
    exact memLp_Icc_of_ae_eq (ae_deriv_primitive hg) hg2

/-- **Subgoal** (Remark 5.4 dim one, D3.11: a locally integrable `F` on `ℝ¹` with a locally
integrable weak derivative `D^{e_0} F = g` has a continuous representative: `F = G(v⁰)` a.e.
with `G = P + c`, `P` the primitive of `g(t e_0)`). -/
theorem exists_continuous_rep_of_isWeakDerivative {F g : Rd 1 → ℝ}
    (hg : IsWeakDerivative (Pi.single 0 1) F g) :
    ∃ G : ℝ → ℝ, Continuous G ∧ ∀ᵐ v, F v = G (Rd.coord 0 v) := by
  have hw' : IsWeakDerivative (Pi.single (0 : Fin 1) 1)
      (fun v => F (EuclideanSpace.single (0 : Fin 1) (Rd.coord 0 v)))
      (fun v => g (EuclideanSpace.single (0 : Fin 1) (Rd.coord 0 v))) := by
    simp only [single_coord_zero]; exact hg
  obtain ⟨hu, hw, huw⟩ := (isWeakDerivative_single_iff
    (u := fun t => F (EuclideanSpace.single (0 : Fin 1) t))
    (w := fun t => g (EuclideanSpace.single (0 : Fin 1) t))).1 hw'
  have hP := locallyIntegrable_primitive hw
  have hPw := fun φ (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) =>
    integral_primitive_mul_deriv hw hφ hφc
  obtain ⟨c, hc⟩ := ae_eq_const_of_deriv_zero
    (u := fun t => F (EuclideanSpace.single (0 : Fin 1) t) -
      ∫ s in (0 : ℝ)..t, g (EuclideanSpace.single (0 : Fin 1) s))
    (hu.sub hP) (integral_sub_mul_deriv_eq_zero hu hP huw hPw)
  refine ⟨fun t => (∫ s in (0 : ℝ)..t, g (EuclideanSpace.single (0 : Fin 1) s)) + c,
    (continuous_of_ac (ac_primitive hw)).add continuous_const, ?_⟩
  have ht : ∀ᵐ t : ℝ, F (EuclideanSpace.single (0 : Fin 1) t) =
      (∫ s in (0 : ℝ)..t, g (EuclideanSpace.single (0 : Fin 1) s)) + c := by
    filter_upwards [hc] with t ht
    linarith
  filter_upwards [ae_comp_coord_zero_iff.2 ht] with v hv
  rw [← hv, single_coord_zero]

end dim_one

end remark_5_4

end WeakPathwiseIto
