/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Main.Proposition53Steps
public import WeakPathwiseIto.Main.IsL2ItoIntegral
public import WeakPathwiseIto.Main.DoobL2

/-! # The standard `L²` Itô integral used in the proof of Proposition 5.3

The paper invokes the standard `L²` stochastic integral (for the stopped integrals `J^R`, for
`J_m`, and for `D_m^R`) and the Burkholder–Davis–Gundy inequality. Neither is in Mathlib or the
vendored code for the `d`-dimensional canonical process, so they are built here.

* **L2.M** (martingale structure): increments are orthogonal to the past; conditional
  expectation of an elementary integral; common refinement of two elementary integrands;
  the isometry in `∫⁻` form; uniqueness of the `L²` integral; `E[I(t) | 𝓕_{t'}] = I(t')`.
* **L2.BDG** (`p = 2`): Doob's `L²` inequality along finite time sets, then the supremum over
  `[0, T]` by path continuity; this proves `proposition_5_3.bdg_two` with `C = 4`.
* **L2.E** (existence): density of elementary integrands in `L²(dℙ ⊗ ds)` for progressive
  integrands (bounded continuous adapted; bounded progressive; truncation), existence at a fixed
  time, and a version with continuous paths on `[0, T]`. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

open proposition_5_3

namespace itoL2

variable {d : ℕ} {T : ℝ}

/-- **Subgoal** (L2.M, increments are orthogonal to the past): for `a ≤ c ≤ b ≤ T`,
`ξ ∈ L²` `𝓕_a`-measurable and `A ∈ 𝓕_c`, `∫_A ⟨ξ, B(b) - B(c)⟩ dℙ_x = 0`. -/
theorem setIntegral_inner_increment_eq_zero (x : Rd d) {a b c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c)
    (hcb : c ≤ b) (hb : b ≤ T) {ξ : CanonicalWienerSpace d T → Rd d}
    (hξ : Measurable[IsItoIntegral.naturalSigma d T a] ξ)
    (hξ2 : MemLp ξ 2 (CanonicalWienerSpace.P (T := T) x)) {A : Set (CanonicalWienerSpace d T)}
    (hA : MeasurableSet[IsItoIntegral.naturalSigma d T c] A) :
    ∫ ω in A, ⟪ξ ω, CanonicalWienerSpace.B b ω - CanonicalWienerSpace.B c ω⟫
      ∂CanonicalWienerSpace.P (T := T) x = 0 := by
  set P := CanonicalWienerSpace.P (T := T) x
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  have hle : IsItoIntegral.naturalSigma d T a ≤ IsItoIntegral.naturalSigma d T c := by
    have hr : Measurable fun (g : {v : Icc (0 : ℝ) T // (v : ℝ) ≤ c} → Rd d)
        (v : {v : Icc (0 : ℝ) T // (v : ℝ) ≤ a}) => g ⟨v.1, v.2.trans hac⟩ :=
      measurable_pi_iff.2 fun _ => measurable_pi_apply _
    exact (hr.comp (comap_measurable (m := (inferInstance : MeasurableSpace
      ({v : Icc (0 : ℝ) T // (v : ℝ) ≤ c} → Rd d)))
      (fun (ω : CanonicalWienerSpace d T) (v : {v : Icc (0 : ℝ) T // (v : ℝ) ≤ c}) =>
        ω v))).comap_le
  have hξc : Measurable[IsItoIntegral.naturalSigma d T c] ξ := fun s hs => hle _ (hξ hs)
  have hAmb : IsItoIntegral.naturalSigma d T c ≤
      (inferInstance : MeasurableSpace (CanonicalWienerSpace d T)) := by
    have hpm : Measurable (fun (ω : CanonicalWienerSpace d T)
        (v : {v : Icc (0 : ℝ) T // (v : ℝ) ≤ c}) => ω v) :=
      measurable_pi_iff.2 fun v => ContinuousMap.measurable_eval v.1
    exact hpm.comap_le
  have hA' : MeasurableSet A := hAmb _ hA
  set η : CanonicalWienerSpace d T → Rd d := A.indicator ξ
  have hη : Measurable[IsItoIntegral.naturalSigma d T c] η := hξc.indicator hA
  have hη2 : MemLp η 2 P := hξ2.indicator hA'.nullMeasurableSet
  have hD2 := (increment_moments x (ha.trans hac) hcb hb).1
  have hmean := (increment_moments x (ha.trans hac) hcb hb).2.1
  have hηi : ∀ i, MemLp (fun ω => Rd.coord i (η ω)) 2 P := fun i => hη2.inner_const _
  have hDi : ∀ i, MemLp (fun ω => Rd.coord i
      (CanonicalWienerSpace.B b ω - CanonicalWienerSpace.B c ω)) 2 P := fun i => hD2.inner_const _
  have hinti : ∀ i, Integrable (fun ω => Rd.coord i (η ω) *
      Rd.coord i (CanonicalWienerSpace.B b ω - CanonicalWienerSpace.B c ω)) P :=
    fun i => (hηi i).integrable_mul (hDi i)
  have hint : Integrable (fun ω =>
      ⟪η ω, CanonicalWienerSpace.B b ω - CanonicalWienerSpace.B c ω⟫) P := by
    have hex : (fun ω => ⟪η ω, CanonicalWienerSpace.B b ω - CanonicalWienerSpace.B c ω⟫) =
        fun ω => ∑ i, Rd.coord i (η ω) *
          Rd.coord i (CanonicalWienerSpace.B b ω - CanonicalWienerSpace.B c ω) :=
      funext fun ω => inner_eq_sum_coord _ _
    rw [hex]
    exact integrable_finsetSum _ fun i _ => hinti i
  have hset : ∫ ω in A, ⟪ξ ω, CanonicalWienerSpace.B b ω - CanonicalWienerSpace.B c ω⟫ ∂P =
      ∫ ω, ⟪η ω, CanonicalWienerSpace.B b ω - CanonicalWienerSpace.B c ω⟫ ∂P := by
    rw [← integral_indicator hA']
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    by_cases h : ω ∈ A <;> simp [η, h, inner_zero_left]
  rw [hset]
  have hexp : (fun ω => ⟪η ω, CanonicalWienerSpace.B b ω - CanonicalWienerSpace.B c ω⟫) =
      fun ω => ∑ i, Rd.coord i (η ω) *
        Rd.coord i (CanonicalWienerSpace.B b ω - CanonicalWienerSpace.B c ω) :=
    funext fun ω => inner_eq_sum_coord _ _
  have hexpint : ∫ ω, ⟪η ω, CanonicalWienerSpace.B b ω - CanonicalWienerSpace.B c ω⟫ ∂P =
      ∑ i, ∫ ω, Rd.coord i (η ω) *
        Rd.coord i (CanonicalWienerSpace.B b ω - CanonicalWienerSpace.B c ω) ∂P := by
    rw [hexp]
    exact integral_finsetSum _ fun i _ => hinti i
  rw [hexpint]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hf : Measurable[IsItoIntegral.naturalSigma d T c]
      (fun ω => Rd.coord i (η ω)) := (measurable_coord i).comp hη
  have hind := indepFun_naturalSigma_increment x (ha.trans hac) hcb hb hf (measurable_coord i)
  rw [hind.integral_fun_mul_eq_mul_integral (hηi i).aestronglyMeasurable
      (hDi i).aestronglyMeasurable, hmean i, mul_zero]

/-- **Subgoal** (L2.M, helper): `𝓕_u ≤ 𝓕_v` for `u ≤ v`. -/
theorem naturalSigma_mono {u v : ℝ} (huv : u ≤ v) :
    IsItoIntegral.naturalSigma d T u ≤ IsItoIntegral.naturalSigma d T v := by
  unfold IsItoIntegral.naturalSigma
  have hg : Measurable (fun (f : {w : Icc (0 : ℝ) T // (w : ℝ) ≤ v} → Rd d)
      (w : {w : Icc (0 : ℝ) T // (w : ℝ) ≤ u}) => f ⟨w.1, w.2.trans huv⟩) :=
    measurable_pi_iff.2 fun w => measurable_pi_apply _
  have h : (fun (ω : CanonicalWienerSpace d T) (w : {w : Icc (0 : ℝ) T // (w : ℝ) ≤ u}) => ω w) =
      (fun (f : {w : Icc (0 : ℝ) T // (w : ℝ) ≤ v} → Rd d)
        (w : {w : Icc (0 : ℝ) T // (w : ℝ) ≤ u}) => f ⟨w.1, w.2.trans huv⟩) ∘
      (fun (ω : CanonicalWienerSpace d T) (w : {w : Icc (0 : ℝ) T // (w : ℝ) ≤ v}) => ω w) := rfl
  rw [h, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hg.comap_le

/-- **Subgoal** (L2.M, helper): `𝓕_u` is contained in the Borel `σ`-algebra of `Ω`. -/
theorem naturalSigma_le (u : ℝ) :
    IsItoIntegral.naturalSigma d T u ≤
      (inferInstance : MeasurableSpace (CanonicalWienerSpace d T)) := by
  have hpm : Measurable (fun (ω : CanonicalWienerSpace d T)
      (v : {v : Icc (0 : ℝ) T // (v : ℝ) ≤ u}) => ω v) :=
    measurable_pi_iff.2 fun v => ContinuousMap.measurable_eval v.1
  exact hpm.comap_le

/-- **Subgoal** (L2.M, helper): `B(t)` is `𝓕_u`-measurable for `t ∈ [0, T]`, `t ≤ u`. -/
theorem measurable_B_naturalSigma {t u : ℝ} (ht : t ∈ Icc 0 T) (htu : t ≤ u) :
    Measurable[IsItoIntegral.naturalSigma d T u] (CanonicalWienerSpace.B (d := d) (T := T) t) := by
  have h : CanonicalWienerSpace.B (d := d) (T := T) t = fun ω =>
      (fun (ω : CanonicalWienerSpace d T) (v : {v : Icc (0 : ℝ) T // (v : ℝ) ≤ u}) => ω v) ω
        ⟨⟨t, ht⟩, htu⟩ := by
    funext ω
    simp [CanonicalWienerSpace.B, ht]
  rw [h]
  exact (measurable_pi_apply (⟨⟨t, ht⟩, htu⟩ : {v : Icc (0 : ℝ) T // (v : ℝ) ≤ u})).comp
    (comap_measurable (fun (ω : CanonicalWienerSpace d T)
      (v : {v : Icc (0 : ℝ) T // (v : ℝ) ≤ u}) => ω v))

/-- **Subgoal** (L2.M, helper): if `f = g + h` with `g` `𝓕`-measurable and integrable, `h`
integrable with `∫_A h = 0` for all `A ∈ 𝓕`, then `E[f | 𝓕] = g` a.e. -/
theorem ae_eq_condExp_of_add {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hm : m ≤ m₀) {f g h : Ω → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hh : Integrable h μ) (hfgh : f = g + h)
    (hgm : StronglyMeasurable[m] g) (hh0 : ∀ A, MeasurableSet[m] A → ∫ ω in A, h ω ∂μ = 0) :
    g =ᵐ[μ] μ[f | m] :=
  ae_eq_condExp_of_forall_setIntegral_eq hm hf (fun _ _ _ => hg.integrableOn)
    (fun A hA _ => by
      rw [hfgh]
      simp only [Pi.add_apply]
      rw [integral_add hg.integrableOn hh.integrableOn, hh0 A hA, add_zero])
    hgm.aestronglyMeasurable

/-- **Subgoal** (L2.M, helper): the conditional expectation of one increment term:
`E[⟨ξ, B(b) - B(a)⟩ | 𝓕_r] = ⟨ξ, B(b ∧ r) - B(a ∧ r)⟩` for `ξ` `𝓕_a`-measurable in `L²`. -/
theorem condExp_inner_increment (x : Rd d) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    {ξ : CanonicalWienerSpace d T → Rd d} (hξ : Measurable[IsItoIntegral.naturalSigma d T a] ξ)
    (hξ2 : MemLp ξ 2 (CanonicalWienerSpace.P (T := T) x)) {r : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T) :
    (CanonicalWienerSpace.P (T := T) x)[fun ω =>
        ⟪ξ ω, CanonicalWienerSpace.B b ω - CanonicalWienerSpace.B a ω⟫ |
          IsItoIntegral.naturalSigma d T r] =ᵐ[CanonicalWienerSpace.P (T := T) x]
      fun ω => ⟪ξ ω, CanonicalWienerSpace.B (min b r) ω -
        CanonicalWienerSpace.B (min a r) ω⟫ := by
  set P := CanonicalWienerSpace.P (T := T) x
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  have hf : Integrable (fun ω => ⟪ξ ω, CanonicalWienerSpace.B b ω - CanonicalWienerSpace.B a ω⟫) P :=
    (memLp_inner_increment x ha hab hb hξ hξ2).integrable (by norm_num)
  have hm := naturalSigma_le (d := d) (T := T) r
  have hbT : ∀ t, 0 ≤ t → t ≤ T → t ∈ Icc (0 : ℝ) T := fun t h1 h2 => ⟨h1, h2⟩
  rcases le_total b r with hbr | hrb
  · -- the term is already `𝓕_r`-measurable
    rw [min_eq_left hbr, min_eq_left (hab.trans hbr)]
    have hmeas : StronglyMeasurable[IsItoIntegral.naturalSigma d T r]
        (fun ω => ⟪ξ ω, CanonicalWienerSpace.B b ω - CanonicalWienerSpace.B a ω⟫) := by
      refine Measurable.stronglyMeasurable ?_
      have hξr : Measurable[IsItoIntegral.naturalSigma d T r] ξ :=
        hξ.mono (naturalSigma_mono (hab.trans hbr |>.trans' le_rfl)) le_rfl
      exact (hξr.inner ((measurable_B_naturalSigma (hbT b (ha.trans hab) hb) hbr).sub
        (measurable_B_naturalSigma (hbT a ha (hab.trans hb)) (hab.trans hbr))))
    exact (condExp_of_stronglyMeasurable hm hmeas hf).eventuallyEq
  · rcases le_total r a with hra | har
    · -- the term is orthogonal to `𝓕_r`
      rw [min_eq_right hrb, min_eq_right hra]
      have hg : (fun ω : CanonicalWienerSpace d T =>
          ⟪ξ ω, CanonicalWienerSpace.B r ω - CanonicalWienerSpace.B r ω⟫) = 0 := by
        funext ω; simp
      rw [hg]
      refine (ae_eq_condExp_of_add hm hf (integrable_zero _ _ _) hf (by simp)
        stronglyMeasurable_zero fun A hA => ?_).symm
      exact setIntegral_inner_increment_eq_zero x ha le_rfl hab hb hξ hξ2
        (naturalSigma_mono hra _ hA)
    · -- `a ≤ r ≤ b`: split at `r`
      rw [min_eq_right hrb, min_eq_left har]
      have hrT' : r ∈ Icc (0 : ℝ) T := hbT r hr hrT
      have hξr : Measurable[IsItoIntegral.naturalSigma d T r] ξ :=
        hξ.mono (naturalSigma_mono har) le_rfl
      have hg2 := memLp_inner_increment x ha har hrT hξ hξ2
      have hh2 := memLp_inner_increment x hr hrb hb hξr hξ2
      refine (ae_eq_condExp_of_add hm hf (hg2.integrable (by norm_num))
        (hh2.integrable (by norm_num)) ?_ ?_ fun A hA => ?_).symm
      · funext ω
        simp only [Pi.add_apply]
        rw [← inner_add_right]
        congr 1
        abel
      · refine Measurable.stronglyMeasurable ?_
        exact hξr.inner ((measurable_B_naturalSigma hrT' le_rfl).sub
          (measurable_B_naturalSigma (hbT a ha (har.trans hrT)) har))
      · exact setIntegral_inner_increment_eq_zero x hr le_rfl hrb hb hξr hξ2 hA

/-- **Subgoal** (L2.M, conditional expectation of an elementary integral): for `0 ≤ r ≤ T`,
`E[∫_0^{s_k} H dB | 𝓕_r] = ∫_0^{s_k ∧ r} H dB` for an elementary predictable `H`. -/
theorem condExp_elementaryIntegral (x : Rd d) {k : ℕ} {s : Fin (k + 1) → ℝ} (hs : Monotone s)
    (hs0 : s 0 = 0) (hsT : s (Fin.last k) ≤ T) {ξ : Fin k → CanonicalWienerSpace d T → Rd d}
    (hξ : ∀ j, Measurable[IsItoIntegral.naturalSigma d T (s j.castSucc)] (ξ j))
    (hξ2 : ∀ j, MemLp (ξ j) 2 (CanonicalWienerSpace.P (T := T) x)) {r : ℝ} (hr : 0 ≤ r)
    (hrT : r ≤ T) :
    (CanonicalWienerSpace.P (T := T) x)[IsItoIntegral.elementaryIntegral s ξ |
        IsItoIntegral.naturalSigma d T r] =ᵐ[CanonicalWienerSpace.P (T := T) x]
      IsItoIntegral.elementaryIntegral (fun j => min (s j) r) ξ := by
  set P := CanonicalWienerSpace.P (T := T) x
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  have hj0 : ∀ j : Fin k, 0 ≤ s j.castSucc := fun j => hs0 ▸ hs (Fin.zero_le _)
  have hjj : ∀ j : Fin k, s j.castSucc ≤ s j.succ := fun j => hs (Fin.castSucc_le_succ j)
  have hjT : ∀ j : Fin k, s j.succ ≤ T := fun j => (hs (Fin.le_last _)).trans hsT
  have hint : ∀ j : Fin k, Integrable (fun ω => ⟪ξ j ω, CanonicalWienerSpace.B (s j.succ) ω -
      CanonicalWienerSpace.B (s j.castSucc) ω⟫) P := fun j =>
    (memLp_inner_increment x (hj0 j) (hjj j) (hjT j) (hξ j) (hξ2 j)).integrable (by norm_num)
  have hsum := condExp_finsetSum (μ := P) (s := Finset.univ) (f := fun (j : Fin k) ω => ⟪ξ j ω, CanonicalWienerSpace.B (s j.succ) ω -
      CanonicalWienerSpace.B (s j.castSucc) ω⟫) (fun j _ => hint j)
    (IsItoIntegral.naturalSigma d T r)
  have hterm : ∀ᵐ ω ∂P, ∀ j : Fin k, (P[fun ω => ⟪ξ j ω, CanonicalWienerSpace.B (s j.succ) ω -
      CanonicalWienerSpace.B (s j.castSucc) ω⟫ | IsItoIntegral.naturalSigma d T r]) ω =
      ⟪ξ j ω, CanonicalWienerSpace.B (min (s j.succ) r) ω -
        CanonicalWienerSpace.B (min (s j.castSucc) r) ω⟫ :=
    ae_all_iff.2 fun j => condExp_inner_increment x (hj0 j) (hjj j) (hjT j) (hξ j) (hξ2 j) hr hrT
  filter_upwards [hsum, hterm] with ω h1 h2
  have e : IsItoIntegral.elementaryIntegral s ξ = ∑ j : Fin k, fun ω =>
      ⟪ξ j ω, CanonicalWienerSpace.B (s j.succ) ω - CanonicalWienerSpace.B (s j.castSucc) ω⟫ := by
    funext ω; simp [IsItoIntegral.elementaryIntegral, CanonicalWienerSpace.path]
  rw [e, h1]
  simp only [Finset.sum_apply]
  simp only [IsItoIntegral.elementaryIntegral, CanonicalWienerSpace.path]
  exact Finset.sum_congr rfl fun j _ => h2 j

/-- **Subgoal** (L2.M, common refinement): the difference of two elementary integrands on grids
of `[0, t]` is an elementary integrand on the merged grid, and the elementary integrals
subtract. -/
theorem exists_elementary_sub (x : Rd d) {t : ℝ} {k k' : ℕ} {s : Fin (k + 1) → ℝ}
    {s' : Fin (k' + 1) → ℝ} (hs : Monotone s) (hs0 : s 0 = 0) (hst : s (Fin.last k) = t)
    (hs' : Monotone s') (hs0' : s' 0 = 0) (hst' : s' (Fin.last k') = t)
    {ξ : Fin k → CanonicalWienerSpace d T → Rd d} {ξ' : Fin k' → CanonicalWienerSpace d T → Rd d}
    (hξ : ∀ j, Measurable[IsItoIntegral.naturalSigma d T (s j.castSucc)] (ξ j))
    (hξ' : ∀ j, Measurable[IsItoIntegral.naturalSigma d T (s' j.castSucc)] (ξ' j))
    (hξ2 : ∀ j, MemLp (ξ j) 2 (CanonicalWienerSpace.P (T := T) x))
    (hξ2' : ∀ j, MemLp (ξ' j) 2 (CanonicalWienerSpace.P (T := T) x)) :
    ∃ (k'' : ℕ) (s'' : Fin (k'' + 1) → ℝ) (ξ'' : Fin k'' → CanonicalWienerSpace d T → Rd d),
      Monotone s'' ∧ s'' 0 = 0 ∧ s'' (Fin.last k'') = t ∧
      (∀ j, Measurable[IsItoIntegral.naturalSigma d T (s'' j.castSucc)] (ξ'' j)) ∧
      (∀ j, MemLp (ξ'' j) 2 (CanonicalWienerSpace.P (T := T) x)) ∧
      (∀ ω, IsItoIntegral.elementaryIntegral s'' ξ'' ω =
        IsItoIntegral.elementaryIntegral s ξ ω - IsItoIntegral.elementaryIntegral s' ξ' ω) ∧
      ∀ u ω, IsItoIntegral.elementaryValue s'' ξ'' u ω =
        IsItoIntegral.elementaryValue s ξ u ω - IsItoIntegral.elementaryValue s' ξ' u ω := by
  sorry

/-- **Subgoal** (L2.M, the elementary isometry in `∫⁻` form on `(0, s_k]`). -/
theorem lintegral_elementaryIntegral_sq (x : Rd d) {k : ℕ} {s : Fin (k + 1) → ℝ}
    (hs : Monotone s) (hs0 : s 0 = 0) (hsT : s (Fin.last k) ≤ T)
    {ξ : Fin k → CanonicalWienerSpace d T → Rd d}
    (hξ : ∀ j, Measurable[IsItoIntegral.naturalSigma d T (s j.castSucc)] (ξ j))
    (hξ2 : ∀ j, MemLp (ξ j) 2 (CanonicalWienerSpace.P (T := T) x)) :
    ∫⁻ ω, ‖IsItoIntegral.elementaryIntegral s ξ ω‖ₑ ^ 2 ∂CanonicalWienerSpace.P (T := T) x =
      ∫⁻ ω, (∫⁻ u in Ioc 0 (s (Fin.last k)), ‖IsItoIntegral.elementaryValue s ξ u ω‖ₑ ^ 2)
        ∂CanonicalWienerSpace.P (T := T) x := by
  set P := CanonicalWienerSpace.P (T := T) x
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  have h0 : 0 ≤ s (Fin.last k) := hs0 ▸ hs (Fin.zero_le _)
  have hjj : ∀ j : Fin k, s j.castSucc ≤ s j.succ := fun j => hs (Fin.castSucc_le_succ j)
  have hj0 : ∀ j : Fin k, 0 ≤ s j.castSucc := fun j => hs0 ▸ hs (Fin.zero_le _)
  have hjl : ∀ j : Fin k, s j.succ ≤ s (Fin.last k) := fun j => hs (Fin.le_last _)
  have hsqe : ∀ (r : ℝ), ‖r‖ₑ ^ 2 = ENNReal.ofReal (r ^ 2) := fun r => by
    rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hsqn : ∀ (v : Rd d), ‖v‖ₑ ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := fun v => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  -- LHS = ofReal (E I^2)
  have hI2 : Integrable (fun ω => IsItoIntegral.elementaryIntegral s ξ ω ^ 2) P := by
    -- each increment inner product is in L2, product of L2 is integrable; finite sum
    set X : Fin k → CanonicalWienerSpace d T → ℝ := fun j ω =>
      ⟪ξ j ω, CanonicalWienerSpace.B (s j.succ) ω -
        CanonicalWienerSpace.B (s j.castSucc) ω⟫
    have hjT : ∀ j : Fin k, s j.succ ≤ T := fun j => (hjl j).trans hsT
    have hX2 : ∀ j, MemLp (X j) 2 P := fun j =>
      memLp_inner_increment x (hj0 j) (hjj j) (hjT j) (hξ j) (hξ2 j)
    have hI : (fun ω => IsItoIntegral.elementaryIntegral s ξ ω ^ 2) =
        fun ω => (∑ j, X j ω) ^ 2 := rfl
    rw [hI]
    simp_rw [sq, Finset.sum_mul_sum]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
      (hX2 j).integrable_mul (hX2 l)
  have hL : ∫⁻ ω, ‖IsItoIntegral.elementaryIntegral s ξ ω‖ₑ ^ 2 ∂P =
      ENNReal.ofReal (∫ ω, IsItoIntegral.elementaryIntegral s ξ ω ^ 2 ∂P) := by
    simp_rw [hsqe]
    exact (ofReal_integral_eq_lintegral_ofReal hI2
      (Eventually.of_forall fun _ => sq_nonneg _)).symm
  -- expand the time lintegral for each ω
  have htime : ∀ ω, ∫⁻ u in Ioc 0 (s (Fin.last k)),
      ‖IsItoIntegral.elementaryValue s ξ u ω‖ₑ ^ 2 =
      ∑ j : Fin k, ENNReal.ofReal (s j.succ - s j.castSucc) * ‖ξ j ω‖ₑ ^ 2 := by
    intro ω
    have hms : ∀ j : Fin k, MeasurableSet (Ioc (s j.castSucc) (s j.succ)) :=
      fun _ => measurableSet_Ioc
    have h1 : (fun u => ‖IsItoIntegral.elementaryValue s ξ u ω‖ₑ ^ 2) =
        fun u => ENNReal.ofReal (‖IsItoIntegral.elementaryValue s ξ u ω‖ ^ 2) :=
      funext fun u => hsqn _
    rw [h1]
    have h2 : (fun u => ENNReal.ofReal (‖IsItoIntegral.elementaryValue s ξ u ω‖ ^ 2)) =
        fun u => ENNReal.ofReal (∑ j : Fin k,
          (Ioc (s j.castSucc) (s j.succ)).indicator (fun _ => ‖ξ j ω‖ ^ 2) u) :=
      funext fun u => by rw [norm_sq_elementaryValue hs]
    rw [h2]
    have h3 : (fun u => ENNReal.ofReal (∑ j : Fin k,
          (Ioc (s j.castSucc) (s j.succ)).indicator (fun _ => ‖ξ j ω‖ ^ 2) u)) =
        fun u => ∑ j : Fin k, (Ioc (s j.castSucc) (s j.succ)).indicator
          (fun _ => ENNReal.ofReal (‖ξ j ω‖ ^ 2)) u := by
      funext u
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ =>
        indicator_nonneg (fun _ _ => sq_nonneg _) _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hu : u ∈ Ioc (s j.castSucc) (s j.succ) <;> simp [hu]
    rw [h3, lintegral_finsetSum _ fun j _ =>
      (measurable_const (a := ENNReal.ofReal (‖ξ j ω‖ ^ 2))).indicator (hms j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_indicator (hms j), Measure.restrict_restrict (hms j),
      Ioc_inter_Ioc, max_eq_left (hj0 j), min_eq_left (hjl j), setLIntegral_const,
      Real.volume_Ioc, hsqn, mul_comm]
  -- assemble
  have hR : ∫⁻ ω, (∫⁻ u in Ioc 0 (s (Fin.last k)),
        ‖IsItoIntegral.elementaryValue s ξ u ω‖ₑ ^ 2) ∂P =
      ∑ j : Fin k, ENNReal.ofReal (s j.succ - s j.castSucc) *
        ∫⁻ ω, ‖ξ j ω‖ₑ ^ 2 ∂P := by
    simp_rw [htime]
    rw [lintegral_finsetSum' _ fun j _ =>
      (AEMeasurable.const_mul ((hξ2 j).aestronglyMeasurable.aemeasurable.enorm.pow_const 2) _)]
    exact Finset.sum_congr rfl fun j _ =>
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  -- connect to the Bochner isometry
  have hBoch : ∫ ω, IsItoIntegral.elementaryIntegral s ξ ω ^ 2 ∂P =
      ∑ j : Fin k, (s j.succ - s j.castSucc) * ∫ ω, ‖ξ j ω‖ ^ 2 ∂P :=
    integral_sq_elementaryIntegral x hs hs0 hsT hξ hξ2
  have hξint : ∀ j, Integrable (fun ω => ‖ξ j ω‖ ^ 2) P := fun j => (hξ2 j).norm.integrable_sq
  have hξnn : ∀ j, 0 ≤ᵐ[P] fun ω => ‖ξ j ω‖ ^ 2 := fun j =>
    Eventually.of_forall fun _ => sq_nonneg _
  have hconv : ENNReal.ofReal (∑ j : Fin k, (s j.succ - s j.castSucc) * ∫ ω, ‖ξ j ω‖ ^ 2 ∂P) =
      ∑ j : Fin k, ENNReal.ofReal (s j.succ - s j.castSucc) * ∫⁻ ω, ‖ξ j ω‖ₑ ^ 2 ∂P := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (sub_nonneg.2 (hjj j))
      (integral_nonneg fun _ => sq_nonneg _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_mul (sub_nonneg.2 (hjj j))]
    congr 1
    trans ∫⁻ ω, ENNReal.ofReal (‖ξ j ω‖ ^ 2) ∂P
    · exact ofReal_integral_eq_lintegral_ofReal (hξint j) (hξnn j)
    · exact lintegral_congr fun ω => (hsqn (ξ j ω)).symm
  rw [hL, hBoch, hconv, hR]


/-- **Subgoal** (L2.M, uniqueness): the `L²` stochastic integral at a time `t ∈ [0, T]` is unique
up to `ℙ_x`-null sets. -/
theorem isL2ItoIntegral_unique (x : Rd d) {H : ℝ → CanonicalWienerSpace d T → Rd d} {t : ℝ}
    (ht : t ∈ Icc 0 T) {I I' : CanonicalWienerSpace d T → ℝ} (hI : IsL2ItoIntegral x H t I)
    (hI' : IsL2ItoIntegral x H t I') : I =ᵐ[CanonicalWienerSpace.P (T := T) x] I' := by
  sorry

/-- **Subgoal** (L2.M, the isometry for the `L²` integral): `E I(t)² = E ∫_0^t |H(s)|² ds`. -/
theorem lintegral_sq_isL2ItoIntegral (x : Rd d) {H : ℝ → CanonicalWienerSpace d T → Rd d}
    {t : ℝ} (ht : t ∈ Icc 0 T) {I : CanonicalWienerSpace d T → ℝ}
    (hI : IsL2ItoIntegral x H t I) :
    ∫⁻ ω, ‖I ω‖ₑ ^ 2 ∂CanonicalWienerSpace.P (T := T) x =
      ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖H u ω‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x := by
  sorry

/-- **Subgoal** (L2.M, martingale property): for `0 ≤ t' ≤ t ≤ T`, `E[I(t) | 𝓕_{t'}] = I(t')`. -/
theorem condExp_isL2ItoIntegral (x : Rd d) {H : ℝ → CanonicalWienerSpace d T → Rd d}
    {t t' : ℝ} (ht' : 0 ≤ t') (htt : t' ≤ t) (ht : t ≤ T) {I I' : CanonicalWienerSpace d T → ℝ}
    (hI : IsL2ItoIntegral x H t I) (hI' : IsL2ItoIntegral x H t' I') :
    (CanonicalWienerSpace.P (T := T) x)[I | IsItoIntegral.naturalSigma d T t'] =ᵐ[
      CanonicalWienerSpace.P (T := T) x] I' := by
  sorry

/-- **Subgoal** (L2.BDG, finite time sets): Doob's `L²` inequality along times
`0 ≤ r_0 ≤ ⋯ ≤ r_N ≤ T`: `E max_j |I(r_j)|² ≤ 4 E |I(r_N)|²`. -/
theorem lintegral_sup_sq_finite_le (x : Rd d) {H : ℝ → CanonicalWienerSpace d T → Rd d}
    {I : ℝ → CanonicalWienerSpace d T → ℝ}
    (hI : ∀ t ∈ Icc 0 T, IsL2ItoIntegral x H t (I t)) {N : ℕ} {r : Fin (N + 1) → ℝ}
    (hr : Monotone r) (hr0 : 0 ≤ r 0) (hrT : r (Fin.last N) ≤ T) :
    ∫⁻ ω, (⨆ j, ‖I (r j) ω‖ₑ) ^ 2 ∂CanonicalWienerSpace.P (T := T) x ≤
      4 * ∫⁻ ω, ‖I (r (Fin.last N)) ω‖ₑ ^ 2 ∂CanonicalWienerSpace.P (T := T) x := by
  sorry

/-- **Subgoal** (L2.BDG, `p = 2`): for an `L²` integral process with continuous paths on
`[0, T]`, `E sup_{t ≤ T} |I(t)|² ≤ 4 E ∫_0^T |H(s)|² ds` (finite dyadic time sets increase to a
dense set; continuity and monotone convergence). -/
theorem lintegral_sup_sq_le (x : Rd d) {H : ℝ → CanonicalWienerSpace d T → Rd d}
    {I : ℝ → CanonicalWienerSpace d T → ℝ}
    (hI : ∀ t ∈ Icc 0 T, IsL2ItoIntegral x H t (I t))
    (hc : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ContinuousOn (fun t => I t ω) (Icc 0 T)) :
    ∫⁻ ω, (⨆ t ∈ Icc 0 T, ‖I t ω‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x ≤
      4 * ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖H u ω‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x := by
  sorry

/-- **Subgoal** (L2.E, density for bounded integrands continuous in time): a bounded adapted
`H` with continuous paths is the `L²(dℙ ⊗ ds)` limit on `(0, t]` of the elementary integrands
`H(η_n(s))` along dyadic grids. -/
theorem exists_elementary_approx_of_continuous (x : Rd d) {t : ℝ} (ht : t ∈ Icc 0 T)
    {H : ℝ → CanonicalWienerSpace d T → Rd d} (hH : IsProgressive H) {C : ℝ}
    (hC : ∀ u ω, ‖H u ω‖ ≤ C) (hcont : ∀ ω, Continuous fun u => H u ω) :
    ∃ (k : ℕ → ℕ) (s : ∀ n, Fin (k n + 1) → ℝ)
      (ξ : ∀ n, Fin (k n) → CanonicalWienerSpace d T → Rd d),
      (∀ n, Monotone (s n) ∧ s n 0 = 0 ∧ s n (Fin.last (k n)) = t) ∧
      (∀ n j, Measurable[IsItoIntegral.naturalSigma d T (s n j.castSucc)] (ξ n j)) ∧
      (∀ n j, MemLp (ξ n j) 2 (CanonicalWienerSpace.P (T := T) x)) ∧
      Tendsto (fun n => ∫⁻ ω, (∫⁻ u in Ioc 0 t,
          ‖IsItoIntegral.elementaryValue (s n) (ξ n) u ω - H u ω‖ₑ ^ 2)
          ∂CanonicalWienerSpace.P (T := T) x) atTop (𝓝 0) := by
  sorry

/-- **Subgoal** (L2.E, bounded progressive ⇒ continuous in time): a bounded progressive `H` is
the `L²(dℙ ⊗ ds)` limit on `(0, t]` of the bounded progressive processes with continuous paths
`H_n(u) = n ∫_{(u - 1/n) ∨ 0}^u H(v) dv`. -/
theorem exists_continuous_approx_of_bounded (x : Rd d) {t : ℝ} (ht : t ∈ Icc 0 T)
    {H : ℝ → CanonicalWienerSpace d T → Rd d} (hH : IsProgressive H) {C : ℝ}
    (hC : ∀ u ω, ‖H u ω‖ ≤ C) :
    ∃ Hn : ℕ → ℝ → CanonicalWienerSpace d T → Rd d, (∀ n, IsProgressive (Hn n)) ∧
      (∀ n u ω, ‖Hn n u ω‖ ≤ C) ∧ (∀ n ω, Continuous fun u => Hn n u ω) ∧
      Tendsto (fun n => ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖Hn n u ω - H u ω‖ₑ ^ 2)
        ∂CanonicalWienerSpace.P (T := T) x) atTop (𝓝 0) := by
  sorry

/-- **Subgoal** (L2.E, truncation): a progressive `H` with `E ∫_0^t |H|² < ∞` is the
`L²(dℙ ⊗ ds)` limit on `(0, t]` of its bounded truncations. -/
theorem exists_bounded_approx (x : Rd d) {t : ℝ} {H : ℝ → CanonicalWienerSpace d T → Rd d}
    (hH : IsProgressive H)
    (hE : ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖H u ω‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x < ∞) :
    ∃ Hn : ℕ → ℝ → CanonicalWienerSpace d T → Rd d, (∀ n, IsProgressive (Hn n)) ∧
      (∀ n, ∃ C, ∀ u ω, ‖Hn n u ω‖ ≤ C) ∧
      Tendsto (fun n => ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖Hn n u ω - H u ω‖ₑ ^ 2)
        ∂CanonicalWienerSpace.P (T := T) x) atTop (𝓝 0) := by
  sorry

/-- **Subgoal** (L2.E, density): elementary predictable integrands are dense in the progressive
`L²(dℙ ⊗ ds)` on `(0, t]`. -/
theorem exists_elementary_approx (x : Rd d) {t : ℝ} (ht : t ∈ Icc 0 T)
    {H : ℝ → CanonicalWienerSpace d T → Rd d} (hH : IsProgressive H)
    (hE : ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖H u ω‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x < ∞) :
    ∃ (k : ℕ → ℕ) (s : ∀ n, Fin (k n + 1) → ℝ)
      (ξ : ∀ n, Fin (k n) → CanonicalWienerSpace d T → Rd d),
      (∀ n, Monotone (s n) ∧ s n 0 = 0 ∧ s n (Fin.last (k n)) = t) ∧
      (∀ n j, Measurable[IsItoIntegral.naturalSigma d T (s n j.castSucc)] (ξ n j)) ∧
      (∀ n j, MemLp (ξ n j) 2 (CanonicalWienerSpace.P (T := T) x)) ∧
      Tendsto (fun n => ∫⁻ ω, (∫⁻ u in Ioc 0 t,
          ‖IsItoIntegral.elementaryValue (s n) (ξ n) u ω - H u ω‖ₑ ^ 2)
          ∂CanonicalWienerSpace.P (T := T) x) atTop (𝓝 0) := by
  sorry

/-- **Subgoal** (L2.E, existence at a fixed time): the elementary integrals of an approximating
sequence are Cauchy in `L²(ℙ_x)` by the isometry; their limit is the `L²` integral. -/
theorem exists_isL2ItoIntegral (x : Rd d) {t : ℝ} (ht : t ∈ Icc 0 T)
    {H : ℝ → CanonicalWienerSpace d T → Rd d} (hH : IsProgressive H)
    (hE : ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖H u ω‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x < ∞) :
    ∃ I : CanonicalWienerSpace d T → ℝ, IsL2ItoIntegral x H t I := by
  sorry

/-- **Subgoal** (L2.E, continuous version): the `L²` integral process has a version with
continuous paths on `[0, T]` (elementary integral processes are continuous; Doob's `L²`
inequality and Borel–Cantelli along a fast subsequence give uniform convergence). -/
theorem exists_continuous_isL2ItoIntegral (x : Rd d) {H : ℝ → CanonicalWienerSpace d T → Rd d}
    (hH : IsProgressive H)
    (hE : ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖H u ω‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x < ∞) :
    ∃ J : ℝ → CanonicalWienerSpace d T → ℝ,
      (∀ t ∈ Icc 0 T, IsL2ItoIntegral x H t (J t)) ∧
      ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ContinuousOn (fun t => J t ω) (Icc 0 T) := by
  sorry

end itoL2

end WeakPathwiseIto
