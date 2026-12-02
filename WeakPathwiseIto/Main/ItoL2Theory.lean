/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Main.Proposition53Steps
public import WeakPathwiseIto.Main.IsL2ItoIntegral
public import WeakPathwiseIto.Main.DoobL2
public import WeakPathwiseIto.Main.Theorem52PathSteps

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
  have hf : Integrable
      (fun ω => ⟪ξ ω, CanonicalWienerSpace.B b ω - CanonicalWienerSpace.B a ω⟫) P :=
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
  have hsum := condExp_finsetSum (μ := P) (s := Finset.univ)
    (f := fun (j : Fin k) ω => ⟪ξ j ω, CanonicalWienerSpace.B (s j.succ) ω -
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

/-- **Subgoal** (L2.M, common refinement, step 1: the merged grid): two grids of `[0, t]` have a
common refinement containing all of their points. -/
theorem exists_merge_grid {t : ℝ} {k k' : ℕ} {s : Fin (k + 1) → ℝ} {s' : Fin (k' + 1) → ℝ}
    (hs : Monotone s) (hs0 : s 0 = 0) (hst : s (Fin.last k) = t)
    (hs' : Monotone s') (hs0' : s' 0 = 0) (hst' : s' (Fin.last k') = t) :
    ∃ (k'' : ℕ) (s'' : Fin (k'' + 1) → ℝ), Monotone s'' ∧ s'' 0 = 0 ∧ s'' (Fin.last k'') = t ∧
      (∀ j, ∃ i, s'' i = s j) ∧ ∀ j, ∃ i, s'' i = s' j := by
  classical
  set S : Finset ℝ := Finset.univ.image s ∪ Finset.univ.image s' with hS
  have h0 : (0 : ℝ) ∈ S := Finset.mem_union_left _ (Finset.mem_image.2 ⟨0, Finset.mem_univ _, hs0⟩)
  have hmem : ∀ j, s j ∈ S := fun j =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hmem' : ∀ j, s' j ∈ S := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hbd : ∀ y ∈ S, 0 ≤ y ∧ y ≤ t := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h <;> obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    · exact ⟨hs0 ▸ hs (Fin.zero_le j), hst ▸ hs (Fin.le_last j)⟩
    · exact ⟨hs0' ▸ hs' (Fin.zero_le j), hst' ▸ hs' (Fin.le_last j)⟩
  have hne : S.Nonempty := ⟨0, h0⟩
  have hcard : S.card = (S.card - 1) + 1 := (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 hne)).symm
  set e := S.orderEmbOfFin hcard
  have hrange : Set.range e = S := Finset.range_orderEmbOfFin S hcard
  have hin : ∀ y ∈ S, ∃ i, e i = y := fun y hy => by
    have : y ∈ Set.range e := by rw [hrange]; exact hy
    exact this
  have ht : t ∈ S := hst ▸ hmem _
  refine ⟨S.card - 1, e, e.monotone, ?_, ?_, fun j => hin _ (hmem j), fun j => hin _ (hmem' j)⟩
  · rw [show (0 : Fin (S.card - 1 + 1)) = ⟨0, Nat.succ_pos _⟩ from rfl,
      Finset.orderEmbOfFin_zero hcard (Nat.succ_pos _)]
    exact le_antisymm (Finset.min'_le _ _ h0) ((hbd _ (Finset.min'_mem _ _)).1)
  · have := Finset.orderEmbOfFin_last hcard (Nat.succ_pos (S.card - 1))
    simp only [Nat.add_sub_cancel] at this
    rw [show Fin.last (S.card - 1) = ⟨S.card - 1, Nat.lt_succ_self _⟩ from rfl, this]
    exact le_antisymm (hbd _ (Finset.max'_mem _ _)).2 (Finset.le_max' _ _ ht)

/-- **Subgoal** (L2.M, common refinement, step 2a: telescoping
`∑_i (f(i+1) - f(i)) = f(n) - f(0)` over `Fin n`). -/
theorem sum_succ_sub_castSucc {M : Type*} [AddCommGroup M] {n : ℕ} (f : Fin (n + 1) → M) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have := ih (fun i => f i.castSucc)
    simp only [Fin.succ_castSucc]
    rw [this, Fin.succ_last]
    simp only [Fin.castSucc_zero]
    abel

/-- **Subgoal** (L2.M, common refinement, step 2b: for a monotone grid `p`, the
indicators of the cells `(p_i, p_{i+1}]` add up to the indicator of `(p_0, p_n]`). -/
theorem sum_indicator_Ioc_telescope {M : Type*} [AddCommMonoid M] {n : ℕ} {p : Fin (n + 1) → ℝ}
    (hp : Monotone p)
    (v : M) (u : ℝ) :
    ∑ i : Fin n, (Ioc (p i.castSucc) (p i.succ)).indicator (fun _ => v) u =
      (Ioc (p 0) (p (Fin.last n))).indicator (fun _ => v) u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have := ih (p := fun i => p i.castSucc) (fun a b h => hp (Fin.castSucc_le_castSucc_iff.2 h))
    simp only [Fin.succ_castSucc]
    simp only [Fin.castSucc_zero] at this
    rw [this, Fin.succ_last]
    have h1 : p 0 ≤ p (Fin.last n).castSucc := hp (Fin.zero_le _)
    have h2 : p (Fin.last n).castSucc ≤ p (Fin.last (n + 1)) := hp (Fin.le_last _)
    rw [← Ioc_union_Ioc_eq_Ioc h1 h2, indicator_union_of_disjoint (Ioc_disjoint_Ioc_of_le le_rfl)]

/-- **Subgoal** (L2.M, common refinement, step 2c: if neither `a` nor `b` lies strictly
inside `(x, y)`, then `[x, y] ⊂ [a, b]` or the clamp `max a (min · b)` takes the same value at
`x` and `y`). -/
theorem clamp_eq_or {a b x y : ℝ} (hab : a ≤ b) (ha : ¬(x < a ∧ a < y))
    (hb : ¬(x < b ∧ b < y)) :
    (a ≤ x ∧ y ≤ b) ∨ max a (min x b) = max a (min y b) := by
  by_cases h1 : a ≤ x <;> by_cases h2 : y ≤ b
  · exact Or.inl ⟨h1, h2⟩
  · right; push Not at h2
    have : b ≤ x := by by_contra h; push Not at h; exact hb ⟨h, h2⟩
    rw [min_eq_right this, min_eq_right h2.le]
  · right; push Not at h1
    have : y ≤ a := by by_contra h; push Not at h; exact ha ⟨h1, h⟩
    rw [max_eq_left (min_le_left _ _ |>.trans (h1.le)), max_eq_left (min_le_left _ _ |>.trans this)]
  · right; push Not at h1 h2
    exact absurd ⟨h1, lt_of_le_of_lt hab h2⟩ ha

/-- **Subgoal** (L2.M, common refinement, step 2d: no point of `s` lies strictly inside a
cell of a refinement `s` that contains every point of `s`). -/
theorem notMem_between_refinement {k k'' : ℕ} {s : Fin (k + 1) → ℝ} {s'' : Fin (k'' + 1) → ℝ}
    (hs'' : Monotone s'')
    (hsub : ∀ j, ∃ i, s'' i = s j) (j : Fin (k + 1)) (i : Fin k'') :
    ¬(s'' i.castSucc < s j ∧ s j < s'' i.succ) := by
  rintro ⟨h1, h2⟩
  obtain ⟨m, hm⟩ := hsub j
  rw [← hm] at h1 h2
  have a : i.castSucc < m := lt_of_not_ge fun h => absurd (hs'' h) (not_le.2 h1)
  have b : m < i.succ := lt_of_not_ge fun h => absurd (hs'' h) (not_le.2 h2)
  rw [Fin.lt_def] at a b; simp at a b; omega

/-- **Subgoal** (L2.M, common refinement, step 2: refining the grid): an adapted elementary
integrand on `s` is an adapted elementary integrand on any finer grid `s''` of `[0, t]`, with the
same values and the same elementary integral (on a cell `(s''_i, s''_{i+1}] ⊂ (s_j, s_{j+1}]` take
`ξ''_i = ξ_j`, which is `𝓕_{s_j} ⊂ 𝓕_{s''_i}`-measurable; telescoping of increments). -/
theorem exists_refine_elementary (x : Rd d) {t : ℝ} {k k'' : ℕ} {s : Fin (k + 1) → ℝ}
    {s'' : Fin (k'' + 1) → ℝ} (hs : Monotone s) (hs0 : s 0 = 0) (hst : s (Fin.last k) = t)
    (hs'' : Monotone s'') (hs0'' : s'' 0 = 0) (hst'' : s'' (Fin.last k'') = t)
    (hsub : ∀ j, ∃ i, s'' i = s j) {ξ : Fin k → CanonicalWienerSpace d T → Rd d}
    (hξ : ∀ j, Measurable[IsItoIntegral.naturalSigma d T (s j.castSucc)] (ξ j))
    (hξ2 : ∀ j, MemLp (ξ j) 2 (CanonicalWienerSpace.P (T := T) x)) :
    ∃ ξ'' : Fin k'' → CanonicalWienerSpace d T → Rd d,
      (∀ i, Measurable[IsItoIntegral.naturalSigma d T (s'' i.castSucc)] (ξ'' i)) ∧
      (∀ i, MemLp (ξ'' i) 2 (CanonicalWienerSpace.P (T := T) x)) ∧
      (∀ ω, IsItoIntegral.elementaryIntegral s'' ξ'' ω = IsItoIntegral.elementaryIntegral s ξ ω) ∧
      ∀ u ω, IsItoIntegral.elementaryValue s'' ξ'' u ω = IsItoIntegral.elementaryValue s ξ u ω := by
  classical
  -- `C j i`: the `i`-th cell of `s''` lies in the `j`-th cell of `s`
  let C : Fin k → Fin k'' → Prop := fun j i =>
    s j.castSucc ≤ s'' i.castSucc ∧ s'' i.succ ≤ s j.succ
  let c : Fin k → ℝ → ℝ := fun j y => max (s j.castSucc) (min y (s j.succ))
  have hab : ∀ j : Fin k, s j.castSucc ≤ s j.succ := fun j => hs (Fin.castSucc_le_succ j)
  have hcmono : ∀ j, Monotone (c j) := fun j a b h => max_le_max le_rfl (min_le_min h le_rfl)
  have hkey : ∀ j i, C j i ∨ c j (s'' i.castSucc) = c j (s'' i.succ) := fun j i =>
    clamp_eq_or (hab j) (notMem_between_refinement hs'' hsub j.castSucc i)
      (notMem_between_refinement hs'' hsub j.succ i)
  have hcC : ∀ j i, C j i → c j (s'' i.castSucc) = s'' i.castSucc ∧ c j (s'' i.succ) = s'' i.succ :=
    fun j i h => by
      have hle : s'' i.castSucc ≤ s'' i.succ := hs'' (Fin.castSucc_le_succ i)
      exact ⟨by simp only [c]; rw [min_eq_left (hle.trans h.2), max_eq_right h.1],
        by simp only [c]; rw [min_eq_left h.2, max_eq_right (h.1.trans hle)]⟩
  have hc0 : ∀ j, c j (s'' 0) = s j.castSucc := fun j => by
    have h0 : 0 ≤ s j.castSucc := hs0 ▸ hs (Fin.zero_le _)
    simp only [c, hs0'']; rw [min_eq_left (h0.trans (hab j)), max_eq_left h0]
  have hcl : ∀ j, c j (s'' (Fin.last k'')) = s j.succ := fun j => by
    have h1 : s j.succ ≤ t := hst ▸ hs (Fin.le_last _)
    simp only [c, hst'']; rw [min_eq_right h1, max_eq_right (hab j)]
  refine ⟨fun i ω => ∑ j, if C j i then ξ j ω else 0, fun i => ?_, fun i => ?_,
    fun ω => ?_, fun u ω => ?_⟩
  · refine Finset.measurable_sum _ fun j _ => ?_
    by_cases h : C j i
    · simp only [h, ite_true]
      exact (hξ j).mono (naturalSigma_mono (d := d) (T := T) h.1) le_rfl
    · simp only [h, ite_false]; exact measurable_const
  · refine memLp_finsetSum _ fun j _ => ?_
    by_cases h : C j i
    · simp only [h, ite_true]; exact hξ2 j
    · simp only [h, ite_false]; exact MeasureTheory.MemLp.zero
  · simp only [IsItoIntegral.elementaryIntegral]
    have hinc : ∀ j, CanonicalWienerSpace.path ω (s j.succ) -
        CanonicalWienerSpace.path ω (s j.castSucc) = ∑ i, (if C j i then
          CanonicalWienerSpace.path ω (s'' i.succ) - CanonicalWienerSpace.path ω (s'' i.castSucc)
          else 0) := fun j => by
      conv_lhs => rw [← hcl j, ← hc0 j]
      rw [← sum_succ_sub_castSucc (fun i => CanonicalWienerSpace.path ω (c j (s'' i)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : C j i
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), (hcC j i h).1, (hcC j i h).2]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h), (hkey j i).resolve_left h, sub_self]
    simp_rw [hinc, inner_sum, sum_inner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  · simp only [IsItoIntegral.elementaryValue]
    have hval : ∀ j, (Ioc (s j.castSucc) (s j.succ)).indicator (fun _ => ξ j ω) u =
        ∑ i, if C j i then (Ioc (s'' i.castSucc) (s'' i.succ)).indicator (fun _ => ξ j ω) u
          else 0 := fun j => by
      conv_lhs => rw [← hcl j, ← hc0 j]
      rw [← sum_indicator_Ioc_telescope (p := fun i => c j (s'' i)) ((hcmono j).comp hs'')]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : C j i
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), (hcC j i h).1, (hcC j i h).2]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h), (hkey j i).resolve_left h, Ioc_self,
          indicator_empty]
    simp_rw [hval]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hu : u ∈ Ioc (s'' i.castSucc) (s'' i.succ)
    · simp only [indicator_of_mem hu]
    · simp [indicator_of_notMem hu]

/-- **Subgoal** (L2.M, common refinement, step 3: linearity on a common grid). -/
theorem elementary_sub_same_grid (x : Rd d) {k : ℕ} {s : Fin (k + 1) → ℝ}
    {ξ ξ' : Fin k → CanonicalWienerSpace d T → Rd d}
    (hξ : ∀ j, Measurable[IsItoIntegral.naturalSigma d T (s j.castSucc)] (ξ j))
    (hξ' : ∀ j, Measurable[IsItoIntegral.naturalSigma d T (s j.castSucc)] (ξ' j))
    (hξ2 : ∀ j, MemLp (ξ j) 2 (CanonicalWienerSpace.P (T := T) x))
    (hξ2' : ∀ j, MemLp (ξ' j) 2 (CanonicalWienerSpace.P (T := T) x)) :
    (∀ j, Measurable[IsItoIntegral.naturalSigma d T (s j.castSucc)] (ξ j - ξ' j)) ∧
      (∀ j, MemLp (ξ j - ξ' j) 2 (CanonicalWienerSpace.P (T := T) x)) ∧
      (∀ ω, IsItoIntegral.elementaryIntegral s (ξ - ξ') ω =
        IsItoIntegral.elementaryIntegral s ξ ω - IsItoIntegral.elementaryIntegral s ξ' ω) ∧
      ∀ u ω, IsItoIntegral.elementaryValue s (ξ - ξ') u ω =
        IsItoIntegral.elementaryValue s ξ u ω - IsItoIntegral.elementaryValue s ξ' u ω := by
  refine ⟨fun j => (hξ j).sub (hξ' j), fun j => (hξ2 j).sub (hξ2' j), fun ω => ?_, fun u ω => ?_⟩
  · simp only [IsItoIntegral.elementaryIntegral, Pi.sub_apply, inner_sub_left,
      Finset.sum_sub_distrib]
  · simp only [IsItoIntegral.elementaryValue, Pi.sub_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : u ∈ Ioc (s j.castSucc) (s j.succ) <;> simp [h]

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
  obtain ⟨k'', s'', hm, h0, hl, hsub, hsub'⟩ := exists_merge_grid hs hs0 hst hs' hs0' hst'
  obtain ⟨η, hη, hη2, hηI, hηV⟩ :=
    exists_refine_elementary x hs hs0 hst hm h0 hl hsub hξ hξ2
  obtain ⟨η', hη', hη2', hηI', hηV'⟩ :=
    exists_refine_elementary x hs' hs0' hst' hm h0 hl hsub' hξ' hξ2'
  obtain ⟨hm1, hm2, hm3, hm4⟩ := elementary_sub_same_grid x hη hη' hη2 hη2'
  exact ⟨k'', s'', η - η', hm, h0, hl, hm1, hm2, fun ω => by rw [hm3, hηI, hηI'],
    fun u ω => by rw [hm4, hηV, hηV']⟩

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


/-- **Subgoal** (L2.M, the `L²` norm squared): `‖f‖_2² = ∫ |f|²`.

The hypothesis `hf : AEStronglyMeasurable f μ` is part of the paper's setting: the `L²` Itô
theory is only ever applied to random variables, namely elementary integrals of
"a predictable step process" (paper, proof of Proposition 5.3: "Since the integrand is a
predictable step process") and the stochastic integrals of the Borel integrand
`∇F(B(s))` ("Choose a finite-valued Borel representative of ∇F"; "Therefore the stopped
stochastic integral ... is well defined"). Correspondingly `IsL2ItoIntegral` requires
`MemLp I 2` and measurable `ξ`. Without it the statement is false, since Mathlib sets
`eLpNorm f 2 μ = ∞` for non-a.e.-strongly-measurable `f`. -/
theorem eLpNorm_two_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  exact hf

/-- **Subgoal** (L2.M, uniqueness of `L²` limits): `X_n → I`, `Y_n → I'` in `L²` and
`X_n - Y_n → 0` in `L²` give `I = I'` a.e. -/
theorem ae_eq_of_tendsto_eLpNorm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {I I' : Ω → ℝ} (_hX : ∀ n, AEStronglyMeasurable (X n) μ)
    (_hY : ∀ n, AEStronglyMeasurable (Y n) μ) (_hI : AEStronglyMeasurable I μ)
    (_hI' : AEStronglyMeasurable I' μ)
    (hXI : Tendsto (fun n => eLpNorm (X n - I) 2 μ) atTop (𝓝 0))
    (hYI : Tendsto (fun n => eLpNorm (Y n - I') 2 μ) atTop (𝓝 0))
    (hXY : Tendsto (fun n => eLpNorm (X n - Y n) 2 μ) atTop (𝓝 0)) : I =ᵐ[μ] I' := by
  have hsum : Tendsto (fun n => eLpNorm (X n - Y n) 2 μ + eLpNorm (Y n - I') 2 μ +
      eLpNorm (X n - I) 2 μ) atTop (𝓝 0) := by
    simpa using (hXY.add hYI).add hXI
  have hb : ∀ n, eLpNorm (I - I') 2 μ ≤ eLpNorm (X n - Y n) 2 μ + eLpNorm (Y n - I') 2 μ +
      eLpNorm (X n - I) 2 μ := fun n => by
    calc eLpNorm (I - I') 2 μ = eLpNorm ((X n - Y n + (Y n - I')) - (X n - I)) 2 μ := by
          congr 1; abel
      _ ≤ eLpNorm (X n - Y n + (Y n - I')) 2 μ + eLpNorm (X n - I) 2 μ :=
          eLpNorm_sub_le one_le_two
      _ ≤ _ := add_le_add_left (eLpNorm_add_le one_le_two) _
  have h0 : eLpNorm (I - I') 2 μ = 0 := le_antisymm (ge_of_tendsto' hsum hb) bot_le
  filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).1 h0] with ω hω
  exact sub_eq_zero.1 hω

/-- **Subgoal** (L2.M helper: `(x + y)² ≤ 2x² + 2y²` in `ℝ≥0∞`). -/
theorem ennreal_add_sq_le (x y : ℝ≥0∞) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · simp
  rcases eq_or_ne y ⊤ with rfl | hy
  · simp
  lift x to NNReal using hx
  lift y to NNReal using hy
  have h : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
    rw [← mul_add]; exact add_sq_le
  exact_mod_cast h

/-- **Subgoal** (L2.M, triangle inequality in `L²(dℙ ⊗ ds)`, squared form):
`∫∫ |f - h|² ≤ 2 ∫∫ |f - g|² + 2 ∫∫ |g - h|²`. -/
theorem lintegral_sub_sq_le_two_mul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ν : Measure ℝ) {f g h : ℝ → Ω → Rd d}
    (hfg : AEMeasurable (fun ω => ∫⁻ u, ‖f u ω - g u ω‖ₑ ^ 2 ∂ν) μ)
    (hfg' : ∀ ω, AEMeasurable (fun u => ‖f u ω - g u ω‖ₑ ^ 2) ν) :
    ∫⁻ ω, (∫⁻ u, ‖f u ω - h u ω‖ₑ ^ 2 ∂ν) ∂μ ≤
      2 * ∫⁻ ω, (∫⁻ u, ‖f u ω - g u ω‖ₑ ^ 2 ∂ν) ∂μ +
        2 * ∫⁻ ω, (∫⁻ u, ‖g u ω - h u ω‖ₑ ^ 2 ∂ν) ∂μ := by
  have hpt : ∀ u ω, ‖f u ω - h u ω‖ₑ ^ 2 ≤
      2 * ‖f u ω - g u ω‖ₑ ^ 2 + 2 * ‖g u ω - h u ω‖ₑ ^ 2 := by
    intro u ω
    calc ‖f u ω - h u ω‖ₑ ^ 2 ≤ (‖f u ω - g u ω‖ₑ + ‖g u ω - h u ω‖ₑ) ^ 2 := by
          gcongr
          rw [show f u ω - h u ω = (f u ω - g u ω) + (g u ω - h u ω) by abel]
          exact enorm_add_le _ _
      _ ≤ _ := ennreal_add_sq_le _ _
  calc ∫⁻ ω, (∫⁻ u, ‖f u ω - h u ω‖ₑ ^ 2 ∂ν) ∂μ
      ≤ ∫⁻ ω, (2 * ∫⁻ u, ‖f u ω - g u ω‖ₑ ^ 2 ∂ν + 2 * ∫⁻ u, ‖g u ω - h u ω‖ₑ ^ 2 ∂ν) ∂μ := by
        refine lintegral_mono fun ω => ?_
        calc ∫⁻ u, ‖f u ω - h u ω‖ₑ ^ 2 ∂ν
            ≤ ∫⁻ u, (2 * ‖f u ω - g u ω‖ₑ ^ 2 + 2 * ‖g u ω - h u ω‖ₑ ^ 2) ∂ν :=
              lintegral_mono fun u => hpt u ω
          _ = _ := by
              rw [lintegral_add_left' ((hfg' ω).const_mul 2), lintegral_const_mul' _ _ (by simp),
                lintegral_const_mul' _ _ (by simp)]
    _ = _ := by
        rw [lintegral_add_left' (hfg.const_mul 2), lintegral_const_mul' _ _ (by simp),
          lintegral_const_mul' _ _ (by simp)]

/-- **Subgoal** (L2.M, elementary integrands are progressive). -/
theorem isProgressive_elementaryValue {k : ℕ} {s : Fin (k + 1) → ℝ}
    {ξ : Fin k → CanonicalWienerSpace d T → Rd d}
    (hξ : ∀ j, Measurable[IsItoIntegral.naturalSigma d T (s j.castSucc)] (ξ j)) :
    IsProgressive (IsItoIntegral.elementaryValue s ξ) := by
  intro r hr
  let _ : MeasurableSpace (Icc (0 : ℝ) r × CanonicalWienerSpace d T) :=
    MeasurableSpace.prod inferInstance (IsItoIntegral.naturalSigma d T r)
  unfold IsItoIntegral.elementaryValue
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  by_cases hj : s j.castSucc ≤ r
  · have hs : MeasurableSet {p : Icc (0 : ℝ) r × CanonicalWienerSpace d T |
        (p.1 : ℝ) ∈ Ioc (s j.castSucc) (s j.succ)} :=
      measurableSet_Ioc.preimage (measurable_subtype_coe.comp measurable_fst)
    have hξr : Measurable fun p : Icc (0 : ℝ) r × CanonicalWienerSpace d T => ξ j p.2 :=
      ((hξ j).mono (naturalSigma_mono hj) le_rfl).comp measurable_snd
    have heq : (fun p : Icc (0 : ℝ) r × CanonicalWienerSpace d T =>
        (Ioc (s j.castSucc) (s j.succ)).indicator (fun _ => ξ j p.2) (p.1 : ℝ)) =
        fun p => if (p.1 : ℝ) ∈ Ioc (s j.castSucc) (s j.succ) then ξ j p.2 else 0 := by
      funext p; simp only [indicator]
    rw [heq]
    exact Measurable.ite hs hξr measurable_const
  · have heq : (fun p : Icc (0 : ℝ) r × CanonicalWienerSpace d T =>
        (Ioc (s j.castSucc) (s j.succ)).indicator (fun _ => ξ j p.2) (p.1 : ℝ)) = fun _ => 0 := by
      funext p
      refine indicator_of_notMem (fun hp => ?_) _
      exact hj (le_of_lt (lt_of_lt_of_le hp.1 p.1.2.2))
    rw [heq]
    exact measurable_const

/-- **Subgoal** (L2.M, measurability of the integrand errors): for progressive `H`, `H'`,
`u ↦ |H(u) - H'(u)|²` is measurable on `(0, t]` for each path and `ω ↦ ∫_0^t |H - H'|²` is
measurable. -/
theorem aemeasurable_lintegral_sub_of_isProgressive (x : Rd d) (t : ℝ)
    {H H' : ℝ → CanonicalWienerSpace d T → Rd d} (hH : IsProgressive H)
    (hH' : IsProgressive H') :
    AEMeasurable (fun ω => ∫⁻ u in Ioc 0 t, ‖H u ω - H' u ω‖ₑ ^ 2)
        (CanonicalWienerSpace.P (T := T) x) ∧
      ∀ ω, AEMeasurable (fun u => ‖H u ω - H' u ω‖ₑ ^ 2) (volume.restrict (Ioc 0 t)) := by
  rcases le_or_gt t 0 with ht | ht
  · simp [Ioc_eq_empty_of_le ht]
  have hmle := naturalSigma_le (d := d) (T := T) t
  have hm : ∀ K : ℝ → CanonicalWienerSpace d T → Rd d, IsProgressive K →
      Measurable (fun q : CanonicalWienerSpace d T × ℝ => K (projIcc 0 t ht.le q.2) q.1) := by
    intro K hK
    have hKt := hK t ht.le
    let _ : MeasurableSpace (Icc (0:ℝ) t × CanonicalWienerSpace d T) :=
      MeasurableSpace.prod inferInstance (IsItoIntegral.naturalSigma d T t)
    exact hKt.comp (f := fun q : CanonicalWienerSpace d T × ℝ => (projIcc 0 t ht.le q.2, q.1))
      (((continuous_projIcc (h := ht.le)).measurable.comp measurable_snd).prodMk
        ((measurable_id.mono le_rfl hmle).comp measurable_fst))
  have hG : Measurable (fun q : CanonicalWienerSpace d T × ℝ =>
      ‖H (projIcc 0 t ht.le q.2) q.1 - H' (projIcc 0 t ht.le q.2) q.1‖ₑ ^ 2) :=
    (((hm H hH).sub (hm H' hH')).enorm).pow_const 2
  have hpr : ∀ u ∈ Ioc 0 t, ((projIcc 0 t ht.le u : Icc (0:ℝ) t) : ℝ) = u := fun u hu =>
    congrArg Subtype.val (projIcc_of_mem ht.le (Ioc_subset_Icc_self hu))
  refine ⟨(hG.lintegral_prod_right' (ν := volume.restrict (Ioc 0 t))).aemeasurable.congr
    (Eventually.of_forall fun ω => ?_), fun ω => ?_⟩
  · exact setLIntegral_congr_fun measurableSet_Ioc fun u hu => by simp only [hpr u hu]
  · refine (hG.comp (measurable_prodMk_left (x := ω))).aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simp only [Function.comp, hpr u hu]

/-- **Subgoal** (L2.M, joint measurability of a progressive process on `Ω × (0, t]`). -/
theorem aemeasurable_uncurry_of_isProgressive (x : Rd d) (t : ℝ)
    {H : ℝ → CanonicalWienerSpace d T → Rd d} (hH : IsProgressive H) :
    AEMeasurable (Function.uncurry fun ω u => H u ω)
      ((CanonicalWienerSpace.P (T := T) x).prod (volume.restrict (Ioc 0 t))) := by
  rcases le_or_gt t 0 with ht | ht
  · simp [Ioc_eq_empty_of_le ht]
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  have hmle := naturalSigma_le (d := d) (T := T) t
  have hm : Measurable
      (fun q : CanonicalWienerSpace d T × ℝ => H (projIcc 0 t ht.le q.2) q.1) := by
    have hKt := hH t ht.le
    let _ : MeasurableSpace (Icc (0:ℝ) t × CanonicalWienerSpace d T) :=
      MeasurableSpace.prod inferInstance (IsItoIntegral.naturalSigma d T t)
    exact hKt.comp (f := fun q : CanonicalWienerSpace d T × ℝ => (projIcc 0 t ht.le q.2, q.1))
      (((continuous_projIcc (h := ht.le)).measurable.comp measurable_snd).prodMk
        ((measurable_id.mono le_rfl hmle).comp measurable_fst))
  have hEq : (CanonicalWienerSpace.P (T := T) x).prod (volume.restrict (Ioc 0 t)) =
      ((CanonicalWienerSpace.P (T := T) x).prod volume).restrict (univ ×ˢ Ioc 0 t) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hEq]
  refine hm.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioc)] with q hq
  have hpr : ((projIcc 0 t ht.le q.2 : Icc (0:ℝ) t) : ℝ) = q.2 :=
    congrArg Subtype.val (projIcc_of_mem ht.le (Ioc_subset_Icc_self hq.2))
  simp [Function.uncurry, hpr]

/-- **Subgoal** (L2.M, elementary integrals are `L²`). -/
theorem memLp_elementaryIntegral (x : Rd d) {k : ℕ} {s : Fin (k + 1) → ℝ} (hs : Monotone s)
    (hs0 : s 0 = 0) (hsT : s (Fin.last k) ≤ T) {ξ : Fin k → CanonicalWienerSpace d T → Rd d}
    (hξ : ∀ j, Measurable[IsItoIntegral.naturalSigma d T (s j.castSucc)] (ξ j))
    (hξ2 : ∀ j, MemLp (ξ j) 2 (CanonicalWienerSpace.P (T := T) x)) :
    MemLp (IsItoIntegral.elementaryIntegral s ξ) 2 (CanonicalWienerSpace.P (T := T) x) := by
  have := @memLp_inner_increment
  have h : IsItoIntegral.elementaryIntegral s ξ = fun ω => ∑ j : Fin k,
      ⟪ξ j ω, CanonicalWienerSpace.B (s j.succ) ω - CanonicalWienerSpace.B (s j.castSucc) ω⟫ := rfl
  rw [h]
  refine memLp_finsetSum _ fun j _ => ?_
  have h0 : 0 ≤ s j.castSucc := hs0 ▸ hs (Fin.zero_le _)
  exact memLp_inner_increment x h0 (hs (Fin.castSucc_le_succ j))
    ((hs (Fin.le_last _)).trans hsT) (hξ j) (hξ2 j)

/-- **Subgoal** (L2.E, the canonical process is adapted): `B(u)` is `𝓕_t`-measurable for
`0 ≤ u ≤ t` (it is `0` for `u > T`); extends `measurable_B_naturalSigma` past `T`. -/
theorem measurable_path_naturalSigma {u t : ℝ} (hu0 : 0 ≤ u) (hut : u ≤ t) :
    Measurable[IsItoIntegral.naturalSigma d T t]
      (fun ω : CanonicalWienerSpace d T => CanonicalWienerSpace.path ω u) := by
  by_cases huT : u ≤ T
  · exact measurable_B_naturalSigma ⟨hu0, huT⟩ hut
  · have : (fun ω : CanonicalWienerSpace d T => CanonicalWienerSpace.path ω u) = fun _ => 0 := by
      funext ω
      simp [CanonicalWienerSpace.path, CanonicalWienerSpace.B, huT]
    rw [this]
    exact measurable_const

/-- **Subgoal** (L2.M, elementary integrals on a grid of `[0, t]` are `𝓕_t`-measurable). -/
theorem measurable_elementaryIntegral_naturalSigma {k : ℕ} {s : Fin (k + 1) → ℝ}
    (hs : Monotone s) (hs0 : s 0 = 0) {t : ℝ} (hst : s (Fin.last k) ≤ t) (_htT : t ≤ T)
    {ξ : Fin k → CanonicalWienerSpace d T → Rd d}
    (hξ : ∀ j, Measurable[IsItoIntegral.naturalSigma d T (s j.castSucc)] (ξ j)) :
    Measurable[IsItoIntegral.naturalSigma d T t] (IsItoIntegral.elementaryIntegral s ξ) := by
  have hnn : ∀ j, 0 ≤ s j := fun j => hs0 ▸ hs (Fin.zero_le _)
  have hlt : ∀ j, s j ≤ t := fun j => (hs (Fin.le_last _)).trans hst
  unfold IsItoIntegral.elementaryIntegral
  refine Finset.measurable_sum _ fun j _ => ?_
  exact ((hξ j).mono (naturalSigma_mono (hlt _)) le_rfl).inner
    ((measurable_path_naturalSigma (hnn _) (hlt _)).sub
      (measurable_path_naturalSigma (hnn _) (hlt _)))

/-- **Subgoal** (L2.M, the isometry for differences): for two adapted elementary integrands on
grids of `[0, t]`, `E |I_n - I'_n|² = E ∫_0^t |H_n - H'_n|²` (common refinement and the
elementary isometry). -/
theorem lintegral_elementaryIntegral_sub_sq (x : Rd d) {t : ℝ} (ht : t ∈ Icc 0 T) {k k' : ℕ}
    {s : Fin (k + 1) → ℝ} {s' : Fin (k' + 1) → ℝ} (hs : Monotone s) (hs0 : s 0 = 0)
    (hst : s (Fin.last k) = t) (hs' : Monotone s') (hs0' : s' 0 = 0)
    (hst' : s' (Fin.last k') = t) {ξ : Fin k → CanonicalWienerSpace d T → Rd d}
    {ξ' : Fin k' → CanonicalWienerSpace d T → Rd d}
    (hξ : ∀ j, Measurable[IsItoIntegral.naturalSigma d T (s j.castSucc)] (ξ j))
    (hξ' : ∀ j, Measurable[IsItoIntegral.naturalSigma d T (s' j.castSucc)] (ξ' j))
    (hξ2 : ∀ j, MemLp (ξ j) 2 (CanonicalWienerSpace.P (T := T) x))
    (hξ2' : ∀ j, MemLp (ξ' j) 2 (CanonicalWienerSpace.P (T := T) x)) :
    ∫⁻ ω, ‖IsItoIntegral.elementaryIntegral s ξ ω - IsItoIntegral.elementaryIntegral s' ξ' ω‖ₑ ^ 2
        ∂CanonicalWienerSpace.P (T := T) x =
      ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖IsItoIntegral.elementaryValue s ξ u ω -
        IsItoIntegral.elementaryValue s' ξ' u ω‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x := by
  obtain ⟨k'', s'', ξ'', hm, h0, hl, hmξ, hmξ2, hI, hV⟩ :=
    exists_elementary_sub x hs hs0 hst hs' hs0' hst' hξ hξ' hξ2 hξ2'
  have h := lintegral_elementaryIntegral_sq x hm h0 (by rw [hl]; exact ht.2) hmξ hmξ2
  rw [hl] at h
  simp_rw [hI, hV] at h
  exact h

/-- **Subgoal** (L2.M, second moments converge along `L²` limits). -/
theorem tendsto_lintegral_sq_of_eLpNorm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {I : Ω → ℝ} (hX : ∀ n, AEStronglyMeasurable (X n) μ) (hI : MemLp I 2 μ)
    (h : Tendsto (fun n => eLpNorm (X n - I) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ ω, ‖X n ω‖ₑ ^ 2 ∂μ) atTop (𝓝 (∫⁻ ω, ‖I ω‖ₑ ^ 2 ∂μ)) := by
  have hIm := hI.aestronglyMeasurable
  have hc : eLpNorm I 2 μ ≠ ∞ := hI.eLpNorm_ne_top
  have hup : ∀ n, eLpNorm (X n) 2 μ ≤ eLpNorm (X n - I) 2 μ + eLpNorm I 2 μ := fun n => by
    calc eLpNorm (X n) 2 μ = eLpNorm (X n - I + I) 2 μ := by rw [sub_add_cancel]
      _ ≤ _ := eLpNorm_add_le one_le_two
  have hlo : ∀ n, eLpNorm I 2 μ - eLpNorm (X n - I) 2 μ ≤ eLpNorm (X n) 2 μ := fun n => by
    rw [tsub_le_iff_right]
    calc eLpNorm I 2 μ = eLpNorm (I - X n + X n) 2 μ := by rw [sub_add_cancel]
      _ ≤ eLpNorm (I - X n) 2 μ + eLpNorm (X n) 2 μ :=
          eLpNorm_add_le one_le_two
      _ = _ := by rw [eLpNorm_sub_comm, add_comm]
  have hN : Tendsto (fun n => eLpNorm (X n) 2 μ) atTop (𝓝 (eLpNorm I 2 μ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_ hlo hup
    · simpa using ENNReal.Tendsto.sub tendsto_const_nhds h (Or.inl hc)
    · simpa using h.add (tendsto_const_nhds (x := eLpNorm I 2 μ))
  have e : ∀ n, ∫⁻ ω, ‖X n ω‖ₑ ^ 2 ∂μ = eLpNorm (X n) 2 μ ^ 2 := fun n =>
    (eLpNorm_two_sq μ _ (hX n)).symm
  simp only [e]
  rw [← eLpNorm_two_sq μ I hIm]
  exact ((ENNReal.continuous_pow 2).tendsto _).comp hN

/-- **Subgoal** (L2.M, energies converge): `E∫|H_n - H|² → 0` and `E∫|H|² < ∞` give
`E∫|H_n|² → E∫|H|²` (Minkowski in `L²(dℙ ⊗ ds)` via Tonelli). -/
theorem tendsto_lintegral_energy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ν : Measure ℝ) [SFinite μ] [SFinite ν] {f : ℕ → ℝ → Ω → Rd d} {h : ℝ → Ω → Rd d}
    (hf : ∀ n, AEMeasurable (Function.uncurry fun ω u => f n u ω) (μ.prod ν))
    (hh : AEMeasurable (Function.uncurry fun ω u => h u ω) (μ.prod ν))
    (hE : ∫⁻ ω, (∫⁻ u, ‖h u ω‖ₑ ^ 2 ∂ν) ∂μ < ∞)
    (hlim : Tendsto (fun n => ∫⁻ ω, (∫⁻ u, ‖f n u ω - h u ω‖ₑ ^ 2 ∂ν) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ ω, (∫⁻ u, ‖f n u ω‖ₑ ^ 2 ∂ν) ∂μ) atTop
      (𝓝 (∫⁻ ω, (∫⁻ u, ‖h u ω‖ₑ ^ 2 ∂ν) ∂μ)) := by
  set X : ℕ → Ω × ℝ → Rd d := fun n => Function.uncurry fun ω u => f n u ω with hX
  set I : Ω × ℝ → Rd d := Function.uncurry fun ω u => h u ω with hI
  have esq : ∀ g : Ω × ℝ → Rd d, AEStronglyMeasurable g (μ.prod ν) →
      eLpNorm g 2 (μ.prod ν) ^ 2 = ∫⁻ p, ‖g p‖ₑ ^ 2 ∂(μ.prod ν) := fun g hg => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
    exact hg
  have eX : ∀ n, ∫⁻ ω, (∫⁻ u, ‖f n u ω‖ₑ ^ 2 ∂ν) ∂μ = eLpNorm (X n) 2 (μ.prod ν) ^ 2 := by
    intro n
    rw [esq _ (hf n).aestronglyMeasurable, lintegral_prod _ ((hf n).enorm.pow_const 2)]
    rfl
  have eI : ∫⁻ ω, (∫⁻ u, ‖h u ω‖ₑ ^ 2 ∂ν) ∂μ = eLpNorm I 2 (μ.prod ν) ^ 2 := by
    rw [esq _ hh.aestronglyMeasurable, lintegral_prod _ (hh.enorm.pow_const 2)]
    rfl
  have eD : ∀ n, ∫⁻ ω, (∫⁻ u, ‖f n u ω - h u ω‖ₑ ^ 2 ∂ν) ∂μ =
      eLpNorm (X n - I) 2 (μ.prod ν) ^ 2 := by
    intro n
    rw [esq _ ((hf n).sub hh).aestronglyMeasurable,
      lintegral_prod _ (((hf n).sub hh).enorm.pow_const 2)]
    rfl
  simp only [eX, eD] at hlim ⊢
  rw [eI] at hE ⊢
  have hc : eLpNorm I 2 (μ.prod ν) ≠ ∞ := fun h' => hE.ne (by rw [h']; simp)
  have h0 := ((ENNReal.continuous_rpow_const (y := ((2 : ℕ) : ℝ)⁻¹)).tendsto 0).comp hlim
  simp only [Function.comp_def, ENNReal.pow_rpow_inv_natCast two_ne_zero] at h0
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h0
  have hup : ∀ n, eLpNorm (X n) 2 (μ.prod ν) ≤
      eLpNorm (X n - I) 2 (μ.prod ν) + eLpNorm I 2 (μ.prod ν) := fun n => by
    calc eLpNorm (X n) 2 (μ.prod ν) = eLpNorm (X n - I + I) 2 (μ.prod ν) := by
          rw [sub_add_cancel]
      _ ≤ _ := eLpNorm_add_le one_le_two
  have hlo : ∀ n, eLpNorm I 2 (μ.prod ν) - eLpNorm (X n - I) 2 (μ.prod ν) ≤
      eLpNorm (X n) 2 (μ.prod ν) := fun n => by
    rw [tsub_le_iff_right]
    calc eLpNorm I 2 (μ.prod ν) = eLpNorm (I - X n + X n) 2 (μ.prod ν) := by
          rw [sub_add_cancel]
      _ ≤ eLpNorm (I - X n) 2 (μ.prod ν) + eLpNorm (X n) 2 (μ.prod ν) :=
          eLpNorm_add_le one_le_two
      _ = _ := by rw [eLpNorm_sub_comm, add_comm]
  have hN : Tendsto (fun n => eLpNorm (X n) 2 (μ.prod ν)) atTop
      (𝓝 (eLpNorm I 2 (μ.prod ν))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_ hlo hup
    · simpa using ENNReal.Tendsto.sub tendsto_const_nhds h0 (Or.inl hc)
    · simpa using h0.add (tendsto_const_nhds (x := eLpNorm I 2 (μ.prod ν)))
  exact ((ENNReal.continuous_pow 2).tendsto _).comp hN

/-- **Subgoal** (L2.M, truncating an elementary integrand at `r`): on the grid `s ∧ r`, with
`ξ'_j = ξ_j` if `s_j < r` and `0` otherwise, the integrand is adapted, equals `H 1_{u ≤ r}`, and
has elementary integral `∫_0^{s ∧ r} H dB`. -/
theorem exists_truncated_elementary (x : Rd d) {t r : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) {k : ℕ}
    {s : Fin (k + 1) → ℝ} (hs : Monotone s) (hs0 : s 0 = 0) (hst : s (Fin.last k) = t)
    {ξ : Fin k → CanonicalWienerSpace d T → Rd d}
    (hξ : ∀ j, Measurable[IsItoIntegral.naturalSigma d T (s j.castSucc)] (ξ j))
    (hξ2 : ∀ j, MemLp (ξ j) 2 (CanonicalWienerSpace.P (T := T) x)) :
    ∃ ξ' : Fin k → CanonicalWienerSpace d T → Rd d,
      Monotone (fun j => min (s j) r) ∧ min (s 0) r = 0 ∧ min (s (Fin.last k)) r = r ∧
      (∀ j, Measurable[IsItoIntegral.naturalSigma d T (min (s j.castSucc) r)] (ξ' j)) ∧
      (∀ j, MemLp (ξ' j) 2 (CanonicalWienerSpace.P (T := T) x)) ∧
      (∀ ω, IsItoIntegral.elementaryIntegral (fun j => min (s j) r) ξ' ω =
        IsItoIntegral.elementaryIntegral (fun j => min (s j) r) ξ ω) ∧
      ∀ u ω, IsItoIntegral.elementaryValue (fun j => min (s j) r) ξ' u ω =
        if u ≤ r then IsItoIntegral.elementaryValue s ξ u ω else 0 := by
  classical
  refine ⟨fun j => if s j.castSucc < r then ξ j else 0,
    fun a b hab => min_le_min_right r (hs hab), by simp [hs0, hr], by simp [hst, hrt],
    ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases h : s j.castSucc < r
    · simp only [h, ite_true]; rw [min_eq_left h.le]; exact hξ j
    · simp only [h, ite_false]; exact measurable_const
  · intro j
    by_cases h : s j.castSucc < r
    · simp only [h, ite_true]; exact hξ2 j
    · simp only [h, ite_false]; exact MemLp.zero
  · intro ω
    unfold IsItoIntegral.elementaryIntegral
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : s j.castSucc < r
    · simp [h]
    · have h1 : min (s j.castSucc) r = r := min_eq_right (not_lt.1 h)
      have h2 : min (s j.succ) r = r :=
        min_eq_right ((not_lt.1 h).trans (hs (Fin.castSucc_le_succ j)))
      simp [h1, h2]
  · intro u ω
    unfold IsItoIntegral.elementaryValue
    split_ifs with hu
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : s j.castSucc < r
      · simp only [h, ite_true]
        rw [min_eq_left h.le]
        by_cases hm : u ∈ Ioc (s j.castSucc) (s j.succ)
        · have hm' : u ∈ Ioc (s j.castSucc) (min (s j.succ) r) := ⟨hm.1, le_min hm.2 hu⟩
          rw [indicator_of_mem hm, indicator_of_mem hm']
        · have hm' : u ∉ Ioc (s j.castSucc) (min (s j.succ) r) :=
            fun h' => hm ⟨h'.1, h'.2.trans (min_le_left _ _)⟩
          rw [indicator_of_notMem hm, indicator_of_notMem hm']
      · have h1 : min (s j.castSucc) r = r := min_eq_right (not_lt.1 h)
        have h2 : min (s j.succ) r = r :=
          min_eq_right ((not_lt.1 h).trans (hs (Fin.castSucc_le_succ j)))
        have hm : u ∉ Ioc (s j.castSucc) (s j.succ) := fun h' => h (h'.1.trans_le hu)
        simp only [h, ite_false]
        rw [h1, h2, indicator_of_notMem hm]
        simp
    · refine (Finset.sum_eq_zero fun j _ => ?_)
      exact indicator_of_notMem (fun h' : u ∈ Ioc _ _ => hu (h'.2.trans (min_le_right _ _))) _

/-- **Subgoal** (L2.M, conditional expectation is continuous on `L²`). -/
theorem tendsto_eLpNorm_condExp {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (_hm : m ≤ m₀) {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} (hX : ∀ n, MemLp (X n) 2 μ)
    (hY : MemLp Y 2 μ) (h : Tendsto (fun n => eLpNorm (X n - Y) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (μ[X n | m] - μ[Y | m]) 2 μ) atTop (𝓝 0) := by
  have hle : ∀ n, eLpNorm (μ[X n | m] - μ[Y | m]) 2 μ ≤ eLpNorm (X n - Y) 2 μ := fun n => by
    rw [← eLpNorm_congr_ae (condExp_sub ((hX n).integrable one_le_two)
      (hY.integrable one_le_two) m)]
    exact eLpNorm_condExp_le_eLpNorm _ one_le_two
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) hle

/-- **Subgoal** (L2.M, `I(t)` is a.e. `𝓕_t`-measurable): `E[I(t) | 𝓕_t] = I(t)` (it is the
`L²` limit of `𝓕_t`-measurable elementary integrals). -/
theorem condExp_self_isL2ItoIntegral (x : Rd d) {H : ℝ → CanonicalWienerSpace d T → Rd d}
    {t : ℝ} (ht : t ∈ Icc 0 T) {I : CanonicalWienerSpace d T → ℝ}
    (hI : IsL2ItoIntegral x H t I) :
    (CanonicalWienerSpace.P (T := T) x)[I | IsItoIntegral.naturalSigma d T t] =ᵐ[
      CanonicalWienerSpace.P (T := T) x] I := by
  set P := CanonicalWienerSpace.P (T := T) x
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  obtain ⟨-, hI2, -, k, s, ξ, hs, hξ, -, -, hconv⟩ := hI
  set E := fun n => IsItoIntegral.elementaryIntegral (s n) (ξ n)
  have hEm : ∀ n, Measurable[IsItoIntegral.naturalSigma d T t] (E n) := fun n =>
    measurable_elementaryIntegral_naturalSigma (hs n).1 (hs n).2.1 (hs n).2.2.le ht.2 (hξ n)
  obtain ⟨φ, -, hφ⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hconv).exists_seq_tendsto_ae
  set g := fun ω => liminf (fun i => E (φ i) ω) atTop
  have hgm : Measurable[IsItoIntegral.naturalSigma d T t] g :=
    Measurable.liminf (mδ := IsItoIntegral.naturalSigma d T t) fun i => hEm (φ i)
  have hae : I =ᵐ[P] g := by
    filter_upwards [hφ] with ω hω
    exact hω.liminf_eq.symm
  have hm := naturalSigma_le (d := d) (T := T) t
  have hIm : AEStronglyMeasurable[IsItoIntegral.naturalSigma d T t] I P :=
    ⟨g, hgm.stronglyMeasurable, hae⟩
  exact condExp_of_aestronglyMeasurable' hm hIm (hI2.integrable (by norm_num))

/-- **Subgoal** (L2.M, uniqueness): the `L²` stochastic integral at a time `t ∈ [0, T]` is unique
up to `ℙ_x`-null sets. -/
theorem isL2ItoIntegral_unique (x : Rd d) {H : ℝ → CanonicalWienerSpace d T → Rd d} {t : ℝ}
    (ht : t ∈ Icc 0 T) {I I' : CanonicalWienerSpace d T → ℝ} (hI : IsL2ItoIntegral x H t I)
    (hI' : IsL2ItoIntegral x H t I') : I =ᵐ[CanonicalWienerSpace.P (T := T) x] I' := by
  obtain ⟨hH, hI2, -, k, s, ξ, hs, hξ, hξ2, hE, hL⟩ := hI
  obtain ⟨-, hI2', -, k', s', ξ', hs', hξ', hξ2', hE', hL'⟩ := hI'
  have hX : ∀ n, AEStronglyMeasurable (IsItoIntegral.elementaryIntegral (s n) (ξ n))
      (CanonicalWienerSpace.P (T := T) x) := fun n =>
    (memLp_elementaryIntegral x (hs n).1 (hs n).2.1 (by rw [(hs n).2.2]; exact ht.2) (hξ n)
      (hξ2 n)).aestronglyMeasurable
  have hY : ∀ n, AEStronglyMeasurable (IsItoIntegral.elementaryIntegral (s' n) (ξ' n))
      (CanonicalWienerSpace.P (T := T) x) := fun n =>
    (memLp_elementaryIntegral x (hs' n).1 (hs' n).2.1 (by rw [(hs' n).2.2]; exact ht.2)
      (hξ' n) (hξ2' n)).aestronglyMeasurable
  have hE'' : Tendsto (fun n => ∫⁻ ω, (∫⁻ u in Ioc 0 t,
      ‖H u ω - IsItoIntegral.elementaryValue (s' n) (ξ' n) u ω‖ₑ ^ 2)
      ∂CanonicalWienerSpace.P (T := T) x) atTop (𝓝 0) := by
    simpa only [enorm_sub_rev] using hE'
  have hbd : ∀ n, eLpNorm (IsItoIntegral.elementaryIntegral (s n) (ξ n) -
      IsItoIntegral.elementaryIntegral (s' n) (ξ' n)) 2 (CanonicalWienerSpace.P (T := T) x) ^ 2
      ≤ 2 * ∫⁻ ω, (∫⁻ u in Ioc 0 t,
          ‖IsItoIntegral.elementaryValue (s n) (ξ n) u ω - H u ω‖ₑ ^ 2)
          ∂CanonicalWienerSpace.P (T := T) x +
        2 * ∫⁻ ω, (∫⁻ u in Ioc 0 t,
          ‖H u ω - IsItoIntegral.elementaryValue (s' n) (ξ' n) u ω‖ₑ ^ 2)
          ∂CanonicalWienerSpace.P (T := T) x := by
    intro n
    rw [eLpNorm_two_sq _ _ ((hX n).sub (hY n))]
    simp only [Pi.sub_apply]
    rw [lintegral_elementaryIntegral_sub_sq x ht (hs n).1 (hs n).2.1 (hs n).2.2 (hs' n).1
      (hs' n).2.1 (hs' n).2.2 (hξ n) (hξ' n) (hξ2 n) (hξ2' n)]
    have hm := aemeasurable_lintegral_sub_of_isProgressive x t
      (isProgressive_elementaryValue (hξ n)) hH
    exact lintegral_sub_sq_le_two_mul _ _ hm.1 hm.2
  have hsq : Tendsto (fun n => eLpNorm (IsItoIntegral.elementaryIntegral (s n) (ξ n) -
      IsItoIntegral.elementaryIntegral (s' n) (ξ' n)) 2 (CanonicalWienerSpace.P (T := T) x) ^ 2)
      atTop (𝓝 0) := by
    have hu := (ENNReal.Tendsto.const_mul hE (a := 2) (Or.inr ENNReal.ofNat_ne_top)).add
      (ENNReal.Tendsto.const_mul hE'' (a := 2) (Or.inr ENNReal.ofNat_ne_top))
    simp only [mul_zero, add_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => zero_le) hbd
  have hXY := ((ENNReal.continuous_rpow_const (y := ((2 : ℕ) : ℝ)⁻¹)).tendsto 0).comp hsq
  simp only [Function.comp_def, ENNReal.pow_rpow_inv_natCast two_ne_zero] at hXY
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hXY
  exact ae_eq_of_tendsto_eLpNorm hX hY hI2.aestronglyMeasurable hI2'.aestronglyMeasurable
    hL hL' hXY

/-- **Subgoal** (L2.M, the isometry for the `L²` integral): `E I(t)² = E ∫_0^t |H(s)|² ds`. -/
theorem lintegral_sq_isL2ItoIntegral (x : Rd d) {H : ℝ → CanonicalWienerSpace d T → Rd d}
    {t : ℝ} (ht : t ∈ Icc 0 T) {I : CanonicalWienerSpace d T → ℝ}
    (hI : IsL2ItoIntegral x H t I) :
    ∫⁻ ω, ‖I ω‖ₑ ^ 2 ∂CanonicalWienerSpace.P (T := T) x =
      ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖H u ω‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x := by
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  obtain ⟨hH, hI2, hfin, k, s, ξ, hs, hξ, hξ2, hE, hL⟩ := hI
  have hsT : ∀ n, s n (Fin.last (k n)) ≤ T := fun n => by rw [(hs n).2.2]; exact ht.2
  have hX : ∀ n, AEStronglyMeasurable (IsItoIntegral.elementaryIntegral (s n) (ξ n))
      (CanonicalWienerSpace.P (T := T) x) := fun n =>
    (memLp_elementaryIntegral x (hs n).1 (hs n).2.1 (hsT n) (hξ n) (hξ2 n)).aestronglyMeasurable
  have hA := tendsto_lintegral_sq_of_eLpNorm hX hI2 hL
  have hB := tendsto_lintegral_energy (CanonicalWienerSpace.P (T := T) x)
    (volume.restrict (Ioc 0 t))
    (fun n => aemeasurable_uncurry_of_isProgressive x t (isProgressive_elementaryValue (hξ n)))
    (aemeasurable_uncurry_of_isProgressive x t hH) hfin hE
  have heq : ∀ n, ∫⁻ ω, ‖IsItoIntegral.elementaryIntegral (s n) (ξ n) ω‖ₑ ^ 2
      ∂CanonicalWienerSpace.P (T := T) x = ∫⁻ ω, (∫⁻ u in Ioc 0 t,
        ‖IsItoIntegral.elementaryValue (s n) (ξ n) u ω‖ₑ ^ 2)
        ∂CanonicalWienerSpace.P (T := T) x := fun n => by
    rw [lintegral_elementaryIntegral_sq x (hs n).1 (hs n).2.1 (hsT n) (hξ n) (hξ2 n),
      (hs n).2.2]
  exact tendsto_nhds_unique hA (hB.congr fun n => (heq n).symm)

/-- **Subgoal** (L2.M, martingale property): for `0 ≤ t' ≤ t ≤ T`, `E[I(t) | 𝓕_{t'}] = I(t')`. -/
theorem condExp_isL2ItoIntegral (x : Rd d) {H : ℝ → CanonicalWienerSpace d T → Rd d}
    {t t' : ℝ} (ht' : 0 ≤ t') (htt : t' ≤ t) (ht : t ≤ T) {I I' : CanonicalWienerSpace d T → ℝ}
    (hI : IsL2ItoIntegral x H t I) (hI' : IsL2ItoIntegral x H t' I') :
    (CanonicalWienerSpace.P (T := T) x)[I | IsItoIntegral.naturalSigma d T t'] =ᵐ[
      CanonicalWienerSpace.P (T := T) x] I' := by
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  obtain ⟨hH, hI2, -, k, s, ξ, hs, hξ, hξ2, hE, hL⟩ := hI
  have hfin' := hI'.2.2.1
  choose ξ' hmono h0 hlast hmeas hmem hInt hV using fun n =>
    exists_truncated_elementary x ht' htt (hs n).1 (hs n).2.1 (hs n).2.2 (hξ n) (hξ2 n)
  have hX : ∀ n, MemLp (IsItoIntegral.elementaryIntegral (s n) (ξ n)) 2
      (CanonicalWienerSpace.P (T := T) x) := fun n =>
    memLp_elementaryIntegral x (hs n).1 (hs n).2.1 (by rw [(hs n).2.2]; exact ht) (hξ n)
      (hξ2 n)
  have hc := tendsto_eLpNorm_condExp (naturalSigma_le (d := d) (T := T) t') hX hI2 hL
  have hEn : Tendsto (fun n => ∫⁻ ω, (∫⁻ u in Ioc 0 t',
      ‖IsItoIntegral.elementaryValue (fun j => min (s n j) t') (ξ' n) u ω - H u ω‖ₑ ^ 2)
      ∂CanonicalWienerSpace.P (T := T) x) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE (fun n => zero_le)
      fun n => lintegral_mono fun ω => ?_
    rw [setLIntegral_congr_fun measurableSet_Ioc (fun u hu => by
      rw [hV n u ω, ite_eq_left_iff.2 (fun h => absurd hu.2 h)])]
    exact lintegral_mono_set (Ioc_subset_Ioc_right htt)
  have hLn : Tendsto (fun n => eLpNorm (IsItoIntegral.elementaryIntegral
      (fun j => min (s n j) t') (ξ' n) - (CanonicalWienerSpace.P (T := T) x)[I |
        IsItoIntegral.naturalSigma d T t']) 2 (CanonicalWienerSpace.P (T := T) x))
      atTop (𝓝 0) := by
    refine hc.congr fun n => eLpNorm_congr_ae (EventuallyEq.sub ?_ EventuallyEq.rfl)
    rw [funext (hInt n)]
    exact condExp_elementaryIntegral x (hs n).1 (hs n).2.1 (by rw [(hs n).2.2]; exact ht)
      (hξ n) (hξ2 n) ht' (htt.trans ht)
  have hC : IsL2ItoIntegral x H t' ((CanonicalWienerSpace.P (T := T) x)[I |
      IsItoIntegral.naturalSigma d T t']) :=
    ⟨hH, hI2.condExp (by norm_num), hfin', k, fun n j => min (s n j) t', ξ',
      fun n => ⟨hmono n, h0 n, hlast n⟩, hmeas, hmem, hEn, hLn⟩
  exact isL2ItoIntegral_unique x ⟨ht', htt.trans ht⟩ hC hI'

/-- **Subgoal** (L2.BDG, the sampled process is a discrete martingale): along
`0 ≤ r_0 ≤ ⋯ ≤ r_N ≤ T`, `M_j := E[I(r_N) | 𝓕_{r_{j ∧ N}}]` is a martingale for the
filtration `(𝓕_{r_{j ∧ N}})_j`, `M_j ∈ L²`, and `M_j = I(r_j)` a.s. for `j ≤ N`. -/
theorem exists_martingale_sample (x : Rd d) {H : ℝ → CanonicalWienerSpace d T → Rd d}
    {I : ℝ → CanonicalWienerSpace d T → ℝ}
    (hI : ∀ t ∈ Icc 0 T, IsL2ItoIntegral x H t (I t)) {N : ℕ} {r : Fin (N + 1) → ℝ}
    (hr : Monotone r) (hr0 : 0 ≤ r 0) (hrT : r (Fin.last N) ≤ T) :
    ∃ (𝓕 : Filtration ℕ (inferInstance : MeasurableSpace (CanonicalWienerSpace d T)))
      (M : ℕ → CanonicalWienerSpace d T → ℝ),
      Martingale M 𝓕 (CanonicalWienerSpace.P (T := T) x) ∧
      (∀ j, MemLp (M j) 2 (CanonicalWienerSpace.P (T := T) x)) ∧
      ∀ j : Fin (N + 1), M (j : ℕ) =ᵐ[CanonicalWienerSpace.P (T := T) x] I (r j) := by
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  set ρ : ℕ → ℝ := fun j => r ⟨min j N, Nat.lt_succ_of_le (min_le_right _ _)⟩ with hρ
  have hρm : Monotone ρ := fun i j hij => hr (by
    simp only [Fin.mk_le_mk]; exact min_le_min_right _ hij)
  have hr0' : ∀ j, 0 ≤ r j := fun j => hr0.trans (hr (Fin.zero_le j))
  have hrl : ∀ j, r j ≤ r (Fin.last N) := fun j => hr (Fin.le_last j)
  let 𝓕 : Filtration ℕ (inferInstance : MeasurableSpace (CanonicalWienerSpace d T)) :=
    { seq := fun j => IsItoIntegral.naturalSigma d T (ρ j)
      mono' := fun i j hij => naturalSigma_mono (hρm hij)
      le' := fun j => naturalSigma_le (ρ j) }
  have hL := hI _ ⟨hr0' _, hrT⟩
  refine ⟨𝓕, fun j => (CanonicalWienerSpace.P (T := T) x)[I (r (Fin.last N)) | 𝓕 j],
    martingale_condExp _ _ _, fun j => hL.2.1.condExp (by norm_num), fun j => ?_⟩
  have hj : ρ (j : ℕ) = r j := by
    simp only [hρ, min_eq_left (Nat.le_of_lt_succ j.2)]
  show (CanonicalWienerSpace.P (T := T) x)[I (r (Fin.last N)) |
    IsItoIntegral.naturalSigma d T (ρ j)] =ᵐ[_] _
  rw [hj]
  exact condExp_isL2ItoIntegral x (hr0' j) (hrl j) hrT hL (hI _ ⟨hr0' j, (hrl j).trans hrT⟩)

/-- **Subgoal** (L2.BDG, finite time sets): Doob's `L²` inequality along times
`0 ≤ r_0 ≤ ⋯ ≤ r_N ≤ T`: `E max_j |I(r_j)|² ≤ 4 E |I(r_N)|²`. -/
theorem lintegral_sup_sq_finite_le (x : Rd d) {H : ℝ → CanonicalWienerSpace d T → Rd d}
    {I : ℝ → CanonicalWienerSpace d T → ℝ}
    (hI : ∀ t ∈ Icc 0 T, IsL2ItoIntegral x H t (I t)) {N : ℕ} {r : Fin (N + 1) → ℝ}
    (hr : Monotone r) (hr0 : 0 ≤ r 0) (hrT : r (Fin.last N) ≤ T) :
    ∫⁻ ω, (⨆ j, ‖I (r j) ω‖ₑ) ^ 2 ∂CanonicalWienerSpace.P (T := T) x ≤
      4 * ∫⁻ ω, ‖I (r (Fin.last N)) ω‖ₑ ^ 2 ∂CanonicalWienerSpace.P (T := T) x := by
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  obtain ⟨𝓕, M, hM, hM2, hMI⟩ := exists_martingale_sample x hI hr hr0 hrT
  have hall : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
      ∀ j : Fin (N + 1), M (j : ℕ) ω = I (r j) ω := ae_all_iff.2 hMI
  have hD := DoobL2.lintegral_sup_sq_le hM hM2 N
  calc ∫⁻ ω, (⨆ j, ‖I (r j) ω‖ₑ) ^ 2 ∂CanonicalWienerSpace.P (T := T) x
      = ∫⁻ ω, (⨆ k ∈ Finset.range (N + 1), ‖M k ω‖ₑ) ^ 2
          ∂CanonicalWienerSpace.P (T := T) x := by
        refine lintegral_congr_ae (hall.mono fun ω hω => ?_)
        dsimp only
        congr 1
        refine le_antisymm (iSup_le fun j => ?_) (iSup₂_le fun k hk => ?_)
        · rw [← hω j]
          exact le_iSup₂_of_le (f := fun k (_ : k ∈ Finset.range (N + 1)) => ‖M k ω‖ₑ)
            (j : ℕ) (Finset.mem_range.2 j.2) le_rfl
        · have hk' : k < N + 1 := Finset.mem_range.1 hk
          refine le_iSup_of_le (⟨k, hk'⟩ : Fin (N + 1)) ?_
          rw [← hω ⟨k, hk'⟩]
    _ ≤ 4 * ∫⁻ ω, ‖M N ω‖ₑ ^ 2 ∂CanonicalWienerSpace.P (T := T) x := hD
    _ = 4 * ∫⁻ ω, ‖I (r (Fin.last N)) ω‖ₑ ^ 2 ∂CanonicalWienerSpace.P (T := T) x := by
        congr 1
        refine lintegral_congr_ae (hall.mono fun ω hω => ?_)
        dsimp only
        rw [← hω (Fin.last N), Fin.val_last]

/-- **Subgoal** (L2.BDG, the supremum over `[0, T]` along dyadic times): for `f` continuous on
`[0, T]`, `T ≥ 0`, `sup_{t ∈ [0, T]} |f t|² = sup_n max_{j ≤ 2^n} |f (j T / 2^n)|²`. -/
theorem iSup_Icc_eq_iSup_dyadic {f : ℝ → ℝ} (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T)) :
    (⨆ t ∈ Icc 0 T, ‖f t‖ₑ ^ 2) =
      ⨆ n : ℕ, ⨆ j : Fin (2 ^ n + 1), ‖f (((j : ℕ) : ℝ) * T / 2 ^ n)‖ₑ ^ 2 := by
  refine le_antisymm (iSup₂_le fun t ht => ?_) (iSup_le fun n => iSup_le fun j => ?_)
  · rcases hT.eq_or_lt with rfl | hT0
    · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      refine le_iSup_of_le 0 (le_iSup_of_le ⟨0, by positivity⟩ (le_of_eq ?_))
      simp
    set k : ℕ → ℕ := fun n => ⌊t * 2 ^ n / T⌋₊ with hk
    set s : ℕ → ℝ := fun n => ((k n : ℕ) : ℝ) * T / 2 ^ n with hs
    have hkle : ∀ n, (k n : ℝ) ≤ t * 2 ^ n / T := fun n =>
      Nat.floor_le (by have := ht.1; positivity)
    have hklt : ∀ n, t * 2 ^ n / T < k n + 1 := fun n => Nat.lt_floor_add_one _
    have hkn : ∀ n, k n < 2 ^ n + 1 := by
      intro n
      have h1 : t * 2 ^ n / T ≤ 2 ^ n := by
        rw [div_le_iff₀ hT0]
        nlinarith [ht.2, pow_pos (two_pos : (0 : ℝ) < 2) n]
      have h2 : (k n : ℝ) ≤ 2 ^ n := (hkle n).trans h1
      exact_mod_cast Nat.lt_succ_of_le (by exact_mod_cast h2)
    have hsup : ∀ n, s n ≤ t := fun n => by
      have := hkle n
      simp only [hs]
      rw [le_div_iff₀ hT0] at this
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hslo : ∀ n, t - T / 2 ^ n ≤ s n := fun n => by
      have := hklt n
      rw [div_lt_iff₀ hT0] at this
      simp only [hs]
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
      nlinarith
    have hmem : ∀ n, s n ∈ Icc 0 T := fun n => ⟨by positivity, (hsup n).trans ht.2⟩
    have hT2 : Tendsto (fun n : ℕ => T / 2 ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul T |>.congr fun n => by rw [div_pow, one_pow]; ring
    have hst : Tendsto s atTop (𝓝 t) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hslo hsup
      simpa using tendsto_const_nhds.sub hT2
    have hlim : Tendsto (fun n => ‖f (s n)‖ₑ ^ 2) atTop (𝓝 (‖f t‖ₑ ^ 2)) := by
      have hc := (hf t ht).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hst,
        Eventually.of_forall hmem⟩)
      exact ((ENNReal.continuous_pow 2).tendsto _).comp (continuous_enorm.tendsto _ |>.comp hc)
    refine le_of_tendsto' hlim fun n => ?_
    exact le_iSup_of_le n (le_iSup_of_le ⟨k n, hkn n⟩ le_rfl)
  · have hj : ((j : ℕ) : ℝ) ≤ 2 ^ n := by
      have := Nat.lt_succ_iff.mp j.2
      exact_mod_cast this
    refine le_iSup₂_of_le (((j : ℕ) : ℝ) * T / 2 ^ n) ⟨by positivity, ?_⟩ le_rfl
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- **Subgoal** (L2.BDG, the dyadic maxima increase with `n`; the grids are nested). -/
theorem monotone_iSup_dyadic (f : ℝ → ℝ) :
    Monotone fun n : ℕ => ⨆ j : Fin (2 ^ n + 1), ‖f (((j : ℕ) : ℝ) * T / 2 ^ n)‖ₑ ^ 2 := by
  refine monotone_nat_of_le_succ fun n => iSup_le fun j => ?_
  have hj : 2 * (j : ℕ) < 2 ^ (n + 1) + 1 := by
    have := Nat.lt_succ_iff.mp j.2
    rw [pow_succ]; omega
  refine le_iSup_of_le ⟨2 * (j : ℕ), hj⟩ (le_of_eq ?_)
  congr 3
  push_cast
  rw [pow_succ]
  field_simp

/-- **Subgoal** (L2.BDG, `(max_j a_j)² = max_j a_j²`). -/
theorem iSup_sq_eq {N : ℕ} (a : Fin (N + 1) → ℝ≥0∞) : (⨆ j, a j) ^ 2 = ⨆ j, a j ^ 2 := by
  exact Monotone.map_iSup_of_continuousAt (f := fun y : ℝ≥0∞ => y ^ 2)
    (ENNReal.continuous_pow 2).continuousAt (fun _ _ h => pow_le_pow_left' h 2) (by simp)

/-- **Subgoal** (L2.BDG, `p = 2`): for an `L²` integral process with continuous paths on
`[0, T]`, `E sup_{t ≤ T} |I(t)|² ≤ 4 E ∫_0^T |H(s)|² ds` (finite dyadic time sets increase to a
dense set; continuity and monotone convergence). -/
theorem lintegral_sup_sq_le (x : Rd d) {H : ℝ → CanonicalWienerSpace d T → Rd d}
    {I : ℝ → CanonicalWienerSpace d T → ℝ}
    (hI : ∀ t ∈ Icc 0 T, IsL2ItoIntegral x H t (I t))
    (hc : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ContinuousOn (fun t => I t ω) (Icc 0 T)) :
    ∫⁻ ω, (⨆ t ∈ Icc 0 T, ‖I t ω‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x ≤
      4 * ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖H u ω‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x := by
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  rcases lt_or_ge T 0 with hT | hT
  · have h0 : ∀ ω : CanonicalWienerSpace d T, (⨆ t ∈ Icc 0 T, ‖I t ω‖ₑ ^ 2) = 0 := fun ω => by
      rw [Icc_eq_empty (not_le.2 hT)]; simp
    simp only [h0, lintegral_zero]
    exact bot_le
  set r : ∀ n : ℕ, Fin (2 ^ n + 1) → ℝ := fun n j => ((j : ℕ) : ℝ) * T / 2 ^ n with hr
  have hrm : ∀ n, Monotone (r n) := fun n i j hij => by
    simp only [hr]; gcongr; exact_mod_cast hij
  have hr0 : ∀ n, 0 ≤ r n 0 := fun n => by simp [hr]
  have hrl : ∀ n, r n (Fin.last (2 ^ n)) = T := fun n => by
    simp only [hr, Fin.val_last]; push_cast; field_simp
  have hrI : ∀ n j, r n j ∈ Icc 0 T := fun n j =>
    ⟨(hr0 n).trans (hrm n (Fin.zero_le j)), (hrm n (Fin.le_last j)).trans (hrl n).le⟩
  set g : ℕ → CanonicalWienerSpace d T → ℝ≥0∞ := fun n ω =>
    ⨆ j : Fin (2 ^ n + 1), ‖I (r n j) ω‖ₑ ^ 2 with hg
  have hgm : ∀ n, AEMeasurable (g n) (CanonicalWienerSpace.P (T := T) x) := fun n =>
    AEMeasurable.iSup fun j =>
      ((hI _ (hrI n j)).2.1.aestronglyMeasurable.aemeasurable.enorm).pow_const _
  have hmono : ∀ ω, Monotone fun n => g n ω := fun ω =>
    monotone_iSup_dyadic (T := T) (fun t => I t ω)
  have hn : ∀ n, ∫⁻ ω, g n ω ∂CanonicalWienerSpace.P (T := T) x ≤
      4 * ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖H u ω‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x := by
    intro n
    have h1 := lintegral_sup_sq_finite_le x hI (hrm n) (hr0 n) (hrl n).le
    rw [hrl n, lintegral_sq_isL2ItoIntegral x ⟨hT, le_rfl⟩ (hI T ⟨hT, le_rfl⟩)] at h1
    refine le_trans (le_of_eq ?_) h1
    refine lintegral_congr fun ω => ?_
    simp only [hg]
    rw [iSup_sq_eq]
  calc ∫⁻ ω, (⨆ t ∈ Icc 0 T, ‖I t ω‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x
      = ∫⁻ ω, ⨆ n, g n ω ∂CanonicalWienerSpace.P (T := T) x := by
        refine lintegral_congr_ae (hc.mono fun ω hω => ?_)
        exact iSup_Icc_eq_iSup_dyadic hT hω
    _ = ⨆ n, ∫⁻ ω, g n ω ∂CanonicalWienerSpace.P (T := T) x :=
        lintegral_iSup' hgm (Eventually.of_forall hmono)
    _ ≤ _ := iSup_le hn

/-- **Subgoal** (L2.E, the `n`-th dyadic grid of `[0, t]`, `s_j = j t / 2^n`). -/
def dyadicGrid (t : ℝ) (n : ℕ) (j : Fin (2 ^ n + 1)) : ℝ := ((j : ℕ) : ℝ) * t / 2 ^ n

/-- **Subgoal** (L2.E, the dyadic grid is a grid of `[0, t]`). -/
theorem dyadicGrid_props {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    Monotone (dyadicGrid t n) ∧ dyadicGrid t n 0 = 0 ∧
      dyadicGrid t n (Fin.last (2 ^ n)) = t := by
  refine ⟨fun i j hij => ?_, by simp [itoL2.dyadicGrid], ?_⟩
  · unfold itoL2.dyadicGrid
    gcongr
    exact_mod_cast hij
  · simp [itoL2.dyadicGrid]

/-- **Subgoal** (L2.E, a progressive process at a fixed time `r ≥ 0` is `𝓕_r`-measurable). -/
theorem measurable_sample {H : ℝ → CanonicalWienerSpace d T → Rd d} (hH : IsProgressive H)
    {r : ℝ} (hr : 0 ≤ r) : Measurable[IsItoIntegral.naturalSigma d T r] (H r) := by
  exact (hH r hr).comp (measurable_prodMk_left (mβ := IsItoIntegral.naturalSigma d T r)
    (x := (⟨r, hr, le_rfl⟩ : Icc (0 : ℝ) r)))

/-- **Subgoal** (L2.E, bounded measurable random vectors are `L²`). -/
theorem memLp_two_of_bounded (x : Rd d) {ξ : CanonicalWienerSpace d T → Rd d}
    (hξ : Measurable ξ) {C : ℝ} (hC : ∀ ω, ‖ξ ω‖ ≤ C) :
    MemLp ξ 2 (CanonicalWienerSpace.P (T := T) x) := by
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  exact MemLp.of_bound hξ.aestronglyMeasurable C (ae_of_all _ hC)

/-- **Subgoal** (L2.E, left-endpoint sampling of a continuous path converges): for `H(·, ω)`
continuous and `u ∈ (0, t]`, `H(η_n(u)) → H(u)` along the dyadic grids of `[0, t]`. -/
theorem tendsto_elementaryValue_dyadic {t : ℝ} (_ht : 0 ≤ t)
    {H : ℝ → CanonicalWienerSpace d T → Rd d} (ω : CanonicalWienerSpace d T)
    (hc : Continuous fun u => H u ω) {u : ℝ} (hu : u ∈ Ioc 0 t) :
    Tendsto (fun n => IsItoIntegral.elementaryValue (dyadicGrid t n)
      (fun j ω' => H (dyadicGrid t n j.castSucc) ω') u ω) atTop (𝓝 (H u ω)) := by
  have ht0 : 0 < t := hu.1.trans_le hu.2
  have hcpos : ∀ n : ℕ, 0 < t / 2 ^ n := fun n => by positivity
  have hs : ∀ n (i : Fin (2 ^ n + 1)), dyadicGrid t n i = (i : ℕ) * (t / 2 ^ n) :=
    fun n i => by simp only [dyadicGrid]; ring
  have hex : ∀ n : ℕ, ∃ j : Fin (2 ^ n), IsItoIntegral.elementaryValue (dyadicGrid t n)
      (fun j ω' => H (dyadicGrid t n j.castSucc) ω') u ω = H (dyadicGrid t n j.castSucc) ω ∧
      u - t / 2 ^ n ≤ dyadicGrid t n j.castSucc ∧ dyadicGrid t n j.castSucc ≤ u := by
    intro n
    set c := t / 2 ^ n with hc_def
    have hc0 := hcpos n
    set k := ⌈u / c⌉₊ with hk
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (by
      rw [hk, Ne, Nat.ceil_eq_zero, not_le]; exact div_pos hu.1 hc0)
    have hk2 : k ≤ 2 ^ n := Nat.ceil_le.2 (by
      rw [div_le_iff₀ hc0, Nat.cast_pow, Nat.cast_two,
        mul_div_cancel₀ _ (by positivity)]; exact hu.2)
    have hlt : ((k - 1 : ℕ) : ℝ) < u / c := by
      rw [Nat.cast_sub hk1, Nat.cast_one, sub_lt_iff_lt_add]
      exact Nat.ceil_lt_add_one (div_pos hu.1 hc0).le
    have hle : u / c ≤ k := Nat.le_ceil _
    let j : Fin (2 ^ n) := ⟨k - 1, by omega⟩
    have hjs : ((j.succ : ℕ) : ℝ) = k := by
      simp only [Fin.val_succ, j]; rw [Nat.sub_add_cancel hk1]
    have hjc : ((j.castSucc : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) := rfl
    have hmem : u ∈ Ioc (dyadicGrid t n j.castSucc) (dyadicGrid t n j.succ) := by
      rw [hs, hs, hjs, hjc]
      exact ⟨(lt_div_iff₀ hc0).1 hlt, (div_le_iff₀ hc0).1 hle⟩
    refine ⟨j, ?_, ?_, hmem.1.le⟩
    · unfold IsItoIntegral.elementaryValue
      rw [Finset.sum_eq_single j (fun i _ hij => ?_) (by simp)]
      · exact indicator_of_mem hmem _
      · apply indicator_of_notMem
        intro hi
        rw [hs, hs] at hi
        rw [hs, hs] at hmem
        have h1 : ((i.castSucc : ℕ) : ℝ) < (j.succ : ℕ) :=
          (mul_lt_mul_iff_of_pos_right hc0).1 (hi.1.trans_le hmem.2)
        have h2 : ((j.castSucc : ℕ) : ℝ) < (i.succ : ℕ) :=
          (mul_lt_mul_iff_of_pos_right hc0).1 (hmem.1.trans_le hi.2)
        simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2
        have h1' : (i : ℕ) < (j : ℕ) + 1 := by exact_mod_cast h1
        have h2' : (j : ℕ) < (i : ℕ) + 1 := by exact_mod_cast h2
        exact hij (Fin.ext (by omega))
    · rw [hs, hjc, Nat.cast_sub hk1, Nat.cast_one, sub_mul, one_mul]
      have := (div_le_iff₀ hc0).1 hle
      linarith
  choose j hj using hex
  have hlim : Tendsto (fun n : ℕ => u - t / 2 ^ n) atTop (𝓝 u) := by
    have h0 : Tendsto (fun n : ℕ => t / 2 ^ n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))).const_mul t
    simpa using tendsto_const_nhds.sub h0
  have ha : Tendsto (fun n => dyadicGrid t n (j n).castSucc) atTop (𝓝 u) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
      (fun n => (hj n).2.1) (fun n => (hj n).2.2)
  simp_rw [fun n => (hj n).1]
  exact (hc.tendsto u).comp ha

/-- **Subgoal** (L2.E, dominated convergence in `L²(dℙ ⊗ ds)`): uniformly bounded progressive
integrands converging `ds`-a.e. on `(0, t]` along every path converge in `L²(dℙ ⊗ ds)`. -/
theorem tendsto_lintegral_of_bounded (x : Rd d) (t : ℝ)
    {f : ℕ → ℝ → CanonicalWienerSpace d T → Rd d} {h : ℝ → CanonicalWienerSpace d T → Rd d}
    {C : ℝ} (hf : ∀ n, IsProgressive (f n)) (hh : IsProgressive h)
    (hfC : ∀ n u ω, ‖f n u ω‖ ≤ C) (hhC : ∀ u ω, ‖h u ω‖ ≤ C)
    (hlim : ∀ ω, ∀ᵐ u ∂(volume.restrict (Ioc 0 t)),
      Tendsto (fun n => f n u ω) atTop (𝓝 (h u ω))) :
    Tendsto (fun n => ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖f n u ω - h u ω‖ₑ ^ 2)
      ∂CanonicalWienerSpace.P (T := T) x) atTop (𝓝 0) := by
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  set B : ℝ≥0∞ := (ENNReal.ofReal C + ENNReal.ofReal C) ^ 2
  have hBt : B ≠ ∞ := by simp [B]
  have hpt : ∀ n u ω, ‖f n u ω - h u ω‖ₑ ^ 2 ≤ B := fun n u ω => by
    have h1 : ‖f n u ω‖ₑ ≤ ENNReal.ofReal C := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hfC n u ω)
    have h2 : ‖h u ω‖ₑ ≤ ENNReal.ofReal C := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hhC u ω)
    exact pow_le_pow_left' ((enorm_sub_le).trans (add_le_add h1 h2)) 2
  have hin : ∀ ω, Tendsto (fun n => ∫⁻ u in Ioc 0 t, ‖f n u ω - h u ω‖ₑ ^ 2) atTop (𝓝 0) := by
    intro ω
    have := tendsto_lintegral_of_dominated_convergence' (μ := volume.restrict (Ioc 0 t))
      (F := fun n u => ‖f n u ω - h u ω‖ₑ ^ 2) (f := fun _ => 0) (fun _ => B)
      (fun n => (aemeasurable_lintegral_sub_of_isProgressive x t (hf n) hh).2 ω)
      (fun n => ae_of_all _ fun u => hpt n u ω)
      (by simpa using ENNReal.mul_ne_top hBt ENNReal.ofReal_ne_top) ((hlim ω).mono fun u hu => by
        have h0 : Tendsto (fun n => f n u ω - h u ω) atTop (𝓝 0) := by
          simpa using hu.sub_const (h u ω)
        simpa using (ENNReal.Tendsto.pow (n := 2) (continuous_enorm.tendsto 0 |>.comp h0)))
    simpa using this
  have := tendsto_lintegral_of_dominated_convergence' (μ := CanonicalWienerSpace.P (T := T) x)
    (F := fun n ω => ∫⁻ u in Ioc 0 t, ‖f n u ω - h u ω‖ₑ ^ 2) (f := fun _ => 0)
    (fun _ => B * volume (Ioc 0 t))
    (fun n => (aemeasurable_lintegral_sub_of_isProgressive x t (hf n) hh).1)
    (fun n => ae_of_all _ fun ω => by
      calc ∫⁻ u in Ioc 0 t, ‖f n u ω - h u ω‖ₑ ^ 2 ≤ ∫⁻ _ in Ioc 0 t, B :=
            lintegral_mono fun u => hpt n u ω
        _ = B * volume (Ioc 0 t) := by simp)
    (by simp [ENNReal.mul_eq_top, hBt])
    (ae_of_all _ hin)
  simpa using this

/-- **Subgoal** (L2.E, the moving average `H_n(u) = n ∫_{(u - 1/n) ∨ 0}^u H(v) dv`). -/
def movingAverage (H : ℝ → CanonicalWienerSpace d T → Rd d) (n : ℕ) (u : ℝ)
    (ω : CanonicalWienerSpace d T) : Rd d :=
  (n : ℝ) • ∫ v in Ioc (max (u - 1 / n) 0) u, H v ω

/-- **Subgoal** (L2.E, the moving average of a bounded progressive process is progressive). -/
theorem isProgressive_movingAverage {H : ℝ → CanonicalWienerSpace d T → Rd d}
    (hH : IsProgressive H) {C : ℝ} (_hC : ∀ u ω, ‖H u ω‖ ≤ C) (n : ℕ) :
    IsProgressive (movingAverage H n) := by
  intro r hr
  let _ : MeasurableSpace (Icc (0:ℝ) r × CanonicalWienerSpace d T) :=
    MeasurableSpace.prod inferInstance (IsItoIntegral.naturalSigma d T r)
  have hHr := hH r hr
  -- `g v ω = H (projIcc v) ω`, jointly measurable in `(ω, v)` for the natural σ-algebra
  have hg : Measurable (fun q : (Icc (0:ℝ) r × CanonicalWienerSpace d T) × ℝ =>
      H (projIcc 0 r hr q.2) q.1.2) :=
    hHr.comp (f := fun q : (Icc (0:ℝ) r × CanonicalWienerSpace d T) × ℝ =>
      (projIcc 0 r hr q.2, q.1.2))
      (((continuous_projIcc (h := hr)).measurable.comp measurable_snd).prodMk
        (measurable_snd.comp measurable_fst))
  have hS : MeasurableSet {q : (Icc (0:ℝ) r × CanonicalWienerSpace d T) × ℝ |
      max ((q.1.1 : ℝ) - 1 / n) 0 < q.2 ∧ q.2 ≤ q.1.1} := by
    have h1 : Measurable fun q : (Icc (0:ℝ) r × CanonicalWienerSpace d T) × ℝ => (q.1.1 : ℝ) :=
      measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)
    exact (measurableSet_lt ((h1.sub_const _).max measurable_const) measurable_snd).inter
      (measurableSet_le measurable_snd h1)
  have hF := ((hg.indicator hS).stronglyMeasurable).integral_prod_right' (ν := volume)
  convert hF.measurable.const_smul (n : ℝ) using 1
  funext p
  simp only [movingAverage, Pi.smul_apply]
  congr 1
  rw [← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  beta_reduce
  by_cases hv : v ∈ Ioc (max ((p.1 : ℝ) - 1 / n) 0) p.1
  · have hvI : v ∈ Icc 0 r := ⟨(le_max_right _ _).trans hv.1.le, hv.2.trans p.1.2.2⟩
    rw [indicator_of_mem hv,
      indicator_of_mem (s := {q : (Icc (0:ℝ) r × CanonicalWienerSpace d T) × ℝ |
      max ((q.1.1 : ℝ) - 1 / n) 0 < q.2 ∧ q.2 ≤ q.1.1}) (show (p, v) ∈ _ from hv)]
    simp [projIcc_of_mem hr hvI]
  · rw [indicator_of_notMem hv,
      indicator_of_notMem (s := {q : (Icc (0:ℝ) r × CanonicalWienerSpace d T) × ℝ |
      max ((q.1.1 : ℝ) - 1 / n) 0 < q.2 ∧ q.2 ≤ q.1.1}) (show (p, v) ∉ _ from hv)]

/-- **Subgoal** (L2.E, the moving average keeps the bound `C`). -/
theorem norm_movingAverage_le {H : ℝ → CanonicalWienerSpace d T → Rd d} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u ω, ‖H u ω‖ ≤ C) (n : ℕ) (u : ℝ) (ω : CanonicalWienerSpace d T) :
    ‖movingAverage H n u ω‖ ≤ C := by
  unfold movingAverage
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hC0
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [norm_smul, Real.norm_natCast]
  have hI := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := Ioc (max (u - 1 / n) 0) u) (f := fun v => H v ω) (C := C) measure_Ioc_lt_top
    (fun v _ => hC v ω)
  have hlen : volume.real (Ioc (max (u - 1 / (n:ℝ)) 0) u) ≤ 1 / n := by
    rw [Real.volume_real_Ioc]
    refine max_le (by linarith [le_max_left (u - 1 / (n:ℝ)) 0]) (by positivity)
  calc (n:ℝ) * ‖∫ v in Ioc (max (u - 1 / n) 0) u, H v ω‖ ≤ n * (C * (1 / n)) := by
        gcongr; exact hI.trans (mul_le_mul_of_nonneg_left hlen hC0)
    _ = C := by field_simp

/-- **Subgoal** (L2.E, the moving average has continuous paths). -/
theorem continuous_movingAverage {H : ℝ → CanonicalWienerSpace d T → Rd d}
    (hH : IsProgressive H) {C : ℝ} (hC : ∀ u ω, ‖H u ω‖ ≤ C) (n : ℕ)
    (ω : CanonicalWienerSpace d T) : Continuous fun u => movingAverage H n u ω := by
  rw [continuous_iff_continuousAt]
  intro u₀
  set R : ℝ := |u₀| + 2 with hRdef
  have hR : 0 < R := by positivity
  set k : ℝ → Rd d := fun v => H (projIcc 0 R hR.le v) ω with hkdef
  have hk : Measurable k := by
    have hHR := hH R hR.le
    let _ : MeasurableSpace (Icc (0:ℝ) R × CanonicalWienerSpace d T) :=
      MeasurableSpace.prod inferInstance (IsItoIntegral.naturalSigma d T R)
    exact hHR.comp (f := fun v : ℝ => (projIcc 0 R hR.le v, ω))
      ((continuous_projIcc (h := hR.le)).measurable.prodMk measurable_const)
  have hkC : ∀ v, ‖k v‖ ≤ C := fun v => hC _ _
  have hkI : ∀ a b, IntervalIntegrable k volume a b := by
    intro a b
    refine (Measure.integrableOn_of_bounded (M := C) ?_ hk.aestronglyMeasurable
      (Eventually.of_forall hkC)).intervalIntegrable
    simp
  set a : ℝ → ℝ := fun u => max (u - 1 / n) 0 with hadef
  set G : ℝ → Rd d := fun u => (n : ℝ) • ∫ v in a u..max u 0, k v with hGdef
  have hG : Continuous G := by
    have hprim := intervalIntegral.continuous_primitive hkI 0
    have : G = fun u => (n : ℝ) • ((∫ v in (0 : ℝ)..max u 0, k v) - ∫ v in (0 : ℝ)..a u, k v) := by
      funext u
      simp only [hGdef]
      rw [intervalIntegral.integral_interval_sub_left (hkI _ _) (hkI _ _)]
    rw [this]
    exact (continuous_const (y := (n : ℝ))).smul
      ((hprim.comp (continuous_id.max continuous_const)).sub
      (hprim.comp ((continuous_id.sub continuous_const).max continuous_const)))
  refine hG.continuousAt.congr ?_
  have hnb : ∀ᶠ u in 𝓝 u₀, u < |u₀| + 1 := by
    have : u₀ < |u₀| + 1 := by linarith [le_abs_self u₀]
    exact eventually_lt_nhds this
  filter_upwards [hnb] with u hu
  simp only [hGdef, movingAverage]
  congr 1
  have hau : a u ≤ max u 0 := max_le_max (by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (0:ℝ) ≤ 1 / n := by positivity
      linarith) le_rfl
  rw [intervalIntegral.integral_of_le hau]
  rcases le_or_gt u 0 with hu0 | hu0
  · have h1 : Ioc (max (u - 1 / n) 0) u = ∅ := Ioc_eq_empty (by
      push Not; exact hu0.trans (le_max_right _ _))
    have h2 : max u 0 = 0 := max_eq_right hu0
    have h3 : a u = 0 := max_eq_right (by
      have : (0:ℝ) ≤ 1 / n := by positivity
      linarith)
    rw [h1, h2, h3]; simp
  · rw [max_eq_left hu0.le]
    refine (setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_)
    have hvI : v ∈ Icc 0 R := ⟨(le_max_right _ _).trans hv.1.le, by
      have := hv.2; linarith⟩
    simp [hkdef, projIcc_of_mem hR.le hvI]

/-- **Subgoal** (L2.E, Lebesgue differentiation: `H_n(u) → H(u)` for a.e. `u ∈ (0, t]`). -/
theorem tendsto_movingAverage {H : ℝ → CanonicalWienerSpace d T → Rd d}
    (hH : IsProgressive H) {C : ℝ} (hC : ∀ u ω, ‖H u ω‖ ≤ C) (t : ℝ)
    (ω : CanonicalWienerSpace d T) :
    ∀ᵐ u ∂(volume.restrict (Ioc 0 t)),
      Tendsto (fun n => movingAverage H n u ω) atTop (𝓝 (H u ω)) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [Ioc_eq_empty (not_lt.2 ht), Measure.restrict_empty]
    simp
  -- `f v = H (projIcc v) ω` is measurable and bounded, hence locally integrable
  set f : ℝ → Rd d := fun v => H (projIcc 0 t ht.le v) ω with hfdef
  have hf : Measurable f := by
    have hHt := hH t ht.le
    let _ : MeasurableSpace (Icc (0:ℝ) t × CanonicalWienerSpace d T) :=
      MeasurableSpace.prod inferInstance (IsItoIntegral.naturalSigma d T t)
    exact hHt.comp (f := fun v => (projIcc 0 t ht.le v, ω))
      ((continuous_projIcc (h := ht.le)).measurable.prodMk measurable_const)
  have hfI : LocallyIntegrable f volume := by
    intro x
    refine ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
    refine Measure.integrableOn_of_bounded (M := C) measure_Icc_lt_top.ne
      hf.aestronglyMeasurable ?_
    exact ae_of_all _ fun v => hC _ _
  have hL := IsUnifLocDoublingMeasure.ae_tendsto_average (μ := volume) hfI 1
  filter_upwards [ae_restrict_of_ae hL, ae_restrict_mem measurableSet_Ioc] with u hu hut
  have hfu : f u = H u ω := by
    simp [hfdef, projIcc_of_mem ht.le (Ioc_subset_Icc_self hut)]
  rw [← hfu]
  have hδ : Tendsto (fun n : ℕ => 1 / (2 * (n : ℝ))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ))
      refine this.congr fun n => ?_
      rw [div_div]
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have : (0 : ℝ) < n := by exact_mod_cast hn
      simp only [mem_Ioi]; positivity
  have key := hu (fun n : ℕ => u - 1 / (2 * (n : ℝ))) (fun n : ℕ => 1 / (2 * (n : ℝ))) hδ
    (Eventually.of_forall fun n => by
      have h0 : (0 : ℝ) ≤ 1 / (2 * (n : ℝ)) := by positivity
      rw [Real.closedBall_eq_Icc]; constructor <;> linarith)
  refine key.congr' ?_
  have hu0 : 0 < u := hut.1
  filter_upwards [eventually_gt_atTop ⌈1 / u⌉₊] with n hn
  have hn' : 1 / u < n := (Nat.le_ceil _).trans_lt (by exact_mod_cast hn)
  have hnpos : (0 : ℝ) < n := (by positivity : (0:ℝ) < 1 / u).trans hn'
  have hlt : 1 / (n : ℝ) < u := by
    rw [div_lt_iff₀ hnpos]; rw [div_lt_iff₀ hu0] at hn'; linarith
  have hball : Metric.closedBall (u - 1 / (2 * (n : ℝ))) (1 / (2 * (n : ℝ))) =
      Icc (u - 1 / n) u := by
    rw [Real.closedBall_eq_Icc]; congr 1 <;> field_simp <;> ring
  rw [hball, setAverage_eq, Real.volume_real_Icc, integral_Icc_eq_integral_Ioc]
  simp only [movingAverage]
  rw [max_eq_left (by linarith : (0:ℝ) ≤ u - 1 / n)]
  have hlen : max (u - (u - 1 / (n : ℝ))) 0 = 1 / n := by
    rw [sub_sub_cancel]; exact max_eq_left (by positivity)
  rw [hlen, one_div, inv_inv]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
  have hvI : v ∈ Icc 0 t := ⟨by rw [one_div] at hlt; linarith [hv.1], hv.2.trans hut.2⟩
  simp [hfdef, projIcc_of_mem ht.le hvI]

/-- **Subgoal** (L2.E, the truncation `H_n = H 1_{|H| ≤ n}`). -/
def truncate (H : ℝ → CanonicalWienerSpace d T → Rd d) (n : ℕ) (u : ℝ)
    (ω : CanonicalWienerSpace d T) : Rd d :=
  if ‖H u ω‖ ≤ n then H u ω else 0

/-- **Subgoal** (L2.E, truncations of a progressive process are progressive). -/
theorem isProgressive_truncate {H : ℝ → CanonicalWienerSpace d T → Rd d}
    (hH : IsProgressive H) (n : ℕ) : IsProgressive (truncate H n) := by
  intro r hr
  let _ : MeasurableSpace (Icc (0 : ℝ) r × CanonicalWienerSpace d T) :=
    MeasurableSpace.prod inferInstance (IsItoIntegral.naturalSigma d T r)
  have h := hH r hr
  exact Measurable.ite (measurableSet_le h.norm measurable_const) h measurable_const

/-- **Subgoal** (L2.E, the truncation is bounded by `n`). -/
theorem norm_truncate_le (H : ℝ → CanonicalWienerSpace d T → Rd d) (n : ℕ) (u : ℝ)
    (ω : CanonicalWienerSpace d T) : ‖truncate H n u ω‖ ≤ n := by
  unfold truncate
  split_ifs with h
  · exact h
  · simp

/-- **Subgoal** (L2.E, truncations converge in `L²(dℙ ⊗ ds)` (dominated convergence by
`|H|²`)). -/
theorem tendsto_lintegral_truncate (x : Rd d) {t : ℝ} {H : ℝ → CanonicalWienerSpace d T → Rd d}
    (hH : IsProgressive H)
    (hE : ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖H u ω‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x < ∞) :
    Tendsto (fun n => ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖truncate H n u ω - H u ω‖ₑ ^ 2)
      ∂CanonicalWienerSpace.P (T := T) x) atTop (𝓝 0) := by
  have := @aemeasurable_lintegral_sub_of_isProgressive
  have := @isProgressive_truncate
  set P := CanonicalWienerSpace.P (T := T) x
  have hmeas : ∀ n : ℕ, _ := fun n =>
    aemeasurable_lintegral_sub_of_isProgressive x t (isProgressive_truncate hH n) hH
  have h0 : IsProgressive (fun (_ : ℝ) (_ : CanonicalWienerSpace d T) => (0 : Rd d)) :=
    fun r _ => measurable_const
  have hbm := aemeasurable_lintegral_sub_of_isProgressive x t hH h0
  simp only [sub_zero] at hbm
  have hle : ∀ n u ω, ‖truncate H n u ω - H u ω‖ₑ ^ 2 ≤ ‖H u ω‖ₑ ^ 2 := by
    intro n u ω
    unfold truncate
    split_ifs
    · simp
    · simp
  have hlim : ∀ u ω, Tendsto (fun n : ℕ => ‖truncate H n u ω - H u ω‖ₑ ^ 2) atTop (𝓝 0) := by
    intro u ω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖H u ω‖⌉₊] with n hn
    have : ‖H u ω‖ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    simp [truncate, this]
  have key := tendsto_lintegral_of_dominated_convergence'
    (fun ω => ∫⁻ u in Ioc 0 t, ‖H u ω‖ₑ ^ 2) (fun n => (hmeas n).1)
    (fun n => Eventually.of_forall fun ω => lintegral_mono fun u => hle n u ω) hE.ne
    (f := fun _ => 0) ?_
  · simpa using key
  filter_upwards [ae_lt_top' hbm.1 hE.ne] with ω hω
  have k2 := tendsto_lintegral_of_dominated_convergence'
    (fun u => ‖H u ω‖ₑ ^ 2) (fun n => (hmeas n).2 ω)
    (fun n => Eventually.of_forall fun u => hle n u ω) hω.ne (f := fun _ => 0)
    (Eventually.of_forall fun u => hlim u ω)
  simpa using k2

/-- **Subgoal** (L2.E, completeness of `L²`): an `L²`-Cauchy sequence has an `L²` limit. -/
theorem exists_eLpNorm_tendsto_of_cauchy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ n, MemLp (X n) 2 μ)
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ n ≥ N, ∀ m ≥ N, eLpNorm (X n - X m) 2 μ < ε) :
    ∃ I : Ω → ℝ, MemLp I 2 μ ∧ Tendsto (fun n => eLpNorm (X n - I) 2 μ) atTop (𝓝 0) := by
  set F : ℕ → Lp ℝ 2 μ := fun n => (hX n).toLp (X n) with hF
  have hd : ∀ n m, dist (F n) (F m) = (eLpNorm (X n - X m) 2 μ).toReal := by
    intro n m
    rw [Lp.dist_def]
    congr 1
    exact eLpNorm_congr_ae ((hX n).coeFn_toLp.sub (hX m).coeFn_toLp)
  have hcs : CauchySeq F := by
    refine Metric.cauchySeq_iff'.2 fun e he => ?_
    obtain ⟨N, hN⟩ := hc (ENNReal.ofReal e) (ENNReal.ofReal_pos.2 he)
    refine ⟨N, fun n hn => ?_⟩
    rw [hd]
    exact ENNReal.toReal_lt_of_lt_ofReal (hN n hn N le_rfl)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨L, Lp.memLp L, ?_⟩
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' F L).1 hL).congr fun n => ?_
  exact eLpNorm_congr_ae ((hX n).coeFn_toLp.sub EventuallyEq.rfl)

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
  have ht0 : 0 ≤ t := ht.1
  have hC0 : 0 ≤ C := by
    obtain ⟨ω⟩ := (inferInstance : Nonempty (CanonicalWienerSpace d T))
    exact (norm_nonneg _).trans (hC 0 ω)
  have hg0 : ∀ n (i : Fin (2 ^ n + 1)), 0 ≤ dyadicGrid t n i := fun n i => by
    unfold dyadicGrid; positivity
  have hξm : ∀ n (j : Fin (2 ^ n)),
      Measurable[IsItoIntegral.naturalSigma d T (dyadicGrid t n j.castSucc)]
        (H (dyadicGrid t n j.castSucc)) := fun n j => measurable_sample hH (hg0 n _)
  -- the elementary integrands are bounded by `C`
  have hbd : ∀ n u ω, ‖IsItoIntegral.elementaryValue (dyadicGrid t n)
      (fun j ω' => H (dyadicGrid t n j.castSucc) ω') u ω‖ ≤ C := by
    intro n u ω
    have hs := (dyadicGrid_props ht0 n).1
    unfold IsItoIntegral.elementaryValue
    by_cases h : ∃ j : Fin (2 ^ n), u ∈ Ioc (dyadicGrid t n j.castSucc) (dyadicGrid t n j.succ)
    · obtain ⟨j, hj⟩ := h
      have hoff : ∀ l : Fin (2 ^ n), l ≠ j →
          u ∉ Ioc (dyadicGrid t n l.castSucc) (dyadicGrid t n l.succ) := fun l hl hu =>
        Set.disjoint_left.1 (disjoint_Ioc_grid hs hl) hu hj
      rw [Finset.sum_eq_single j (fun l _ hl => indicator_of_notMem (hoff l hl) _)
        (by simp), indicator_of_mem hj]
      exact hC _ _
    · push Not at h
      simp [indicator_of_notMem (h _), hC0]
  refine ⟨fun n => 2 ^ n, fun n => dyadicGrid t n,
    fun n j => H (dyadicGrid t n j.castSucc), fun n => dyadicGrid_props ht0 n, hξm,
    fun n j => memLp_two_of_bounded x ((hξm n j).mono (naturalSigma_le _) le_rfl)
      (hC _), ?_⟩
  refine tendsto_lintegral_of_bounded x t
    (fun n => isProgressive_elementaryValue (hξm n)) hH hbd hC (fun ω => ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact tendsto_elementaryValue_dyadic ht0 ω (hcont ω) hu

/-- **Subgoal** (L2.E, bounded progressive ⇒ continuous in time): a bounded progressive `H` is
the `L²(dℙ ⊗ ds)` limit on `(0, t]` of the bounded progressive processes with continuous paths
`H_n(u) = n ∫_{(u - 1/n) ∨ 0}^u H(v) dv`. -/
theorem exists_continuous_approx_of_bounded (x : Rd d) {t : ℝ} (_ht : t ∈ Icc 0 T)
    {H : ℝ → CanonicalWienerSpace d T → Rd d} (hH : IsProgressive H) {C : ℝ}
    (hC : ∀ u ω, ‖H u ω‖ ≤ C) :
    ∃ Hn : ℕ → ℝ → CanonicalWienerSpace d T → Rd d, (∀ n, IsProgressive (Hn n)) ∧
      (∀ n u ω, ‖Hn n u ω‖ ≤ C) ∧ (∀ n ω, Continuous fun u => Hn n u ω) ∧
      Tendsto (fun n => ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖Hn n u ω - H u ω‖ₑ ^ 2)
        ∂CanonicalWienerSpace.P (T := T) x) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := by
    obtain ⟨ω⟩ := (inferInstance : Nonempty (CanonicalWienerSpace d T))
    exact (norm_nonneg _).trans (hC 0 ω)
  refine ⟨movingAverage H, fun n => isProgressive_movingAverage hH hC n,
    norm_movingAverage_le hC0 hC, fun n ω => continuous_movingAverage hH hC n ω, ?_⟩
  exact tendsto_lintegral_of_bounded x t (fun n => isProgressive_movingAverage hH hC n) hH
    (norm_movingAverage_le hC0 hC) hC (fun ω => tendsto_movingAverage hH hC t ω)

/-- **Subgoal** (L2.E, truncation): a progressive `H` with `E ∫_0^t |H|² < ∞` is the
`L²(dℙ ⊗ ds)` limit on `(0, t]` of its bounded truncations. -/
theorem exists_bounded_approx (x : Rd d) {t : ℝ} {H : ℝ → CanonicalWienerSpace d T → Rd d}
    (hH : IsProgressive H)
    (hE : ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖H u ω‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x < ∞) :
    ∃ Hn : ℕ → ℝ → CanonicalWienerSpace d T → Rd d, (∀ n, IsProgressive (Hn n)) ∧
      (∀ n, ∃ C, ∀ u ω, ‖Hn n u ω‖ ≤ C) ∧
      Tendsto (fun n => ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖Hn n u ω - H u ω‖ₑ ^ 2)
        ∂CanonicalWienerSpace.P (T := T) x) atTop (𝓝 0) := by
  exact ⟨truncate H, isProgressive_truncate hH, fun n => ⟨n, norm_truncate_le H n⟩,
    tendsto_lintegral_truncate x hH hE⟩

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
  set Dist : (ℝ → CanonicalWienerSpace d T → Rd d) → (ℝ → CanonicalWienerSpace d T → Rd d) →
      ℝ≥0∞ := fun A B => ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖A u ω - B u ω‖ₑ ^ 2)
        ∂CanonicalWienerSpace.P (T := T) x with hDist
  -- squared triangle inequality for progressive processes
  have htri : ∀ A B B' : ℝ → CanonicalWienerSpace d T → Rd d, IsProgressive A →
      IsProgressive B → Dist A B' ≤ 2 * Dist A B + 2 * Dist B B' := by
    intro A B B' hA hB
    have hm := aemeasurable_lintegral_sub_of_isProgressive x t hA hB
    exact lintegral_sub_sq_le_two_mul _ _ hm.1 hm.2
  have hev : ∀ (F : ℕ → ℝ≥0∞) (ε : ℝ≥0∞), Tendsto F atTop (𝓝 0) → 0 < ε → ∃ m, F m ≤ ε :=
    fun F ε hF hε => ((hF.eventually (gt_mem_nhds hε)).exists).imp fun _ h => h.le
  have hex : ∀ n : ℕ, ∃ (k : ℕ) (s : Fin (k + 1) → ℝ)
      (ξ : Fin k → CanonicalWienerSpace d T → Rd d),
      (Monotone s ∧ s 0 = 0 ∧ s (Fin.last k) = t) ∧
      (∀ j, Measurable[IsItoIntegral.naturalSigma d T (s j.castSucc)] (ξ j)) ∧
      (∀ j, MemLp (ξ j) 2 (CanonicalWienerSpace.P (T := T) x)) ∧
      Dist (IsItoIntegral.elementaryValue s ξ) H ≤ 10 * (n : ℝ≥0∞)⁻¹ := by
    intro n
    have hε : 0 < (n : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
    obtain ⟨Hb, hHb, hCb, hLb⟩ := exists_bounded_approx x hH hE
    obtain ⟨m, hm⟩ := hev _ _ hLb hε
    obtain ⟨Cm, hCm⟩ := hCb m
    obtain ⟨Hc, hHc, hCc, hcc, hLc⟩ := exists_continuous_approx_of_bounded x ht (hHb m) hCm
    obtain ⟨j, hj⟩ := hev _ _ hLc hε
    obtain ⟨k, s, ξ, hs, hξ, hL2, hLe⟩ :=
      exists_elementary_approx_of_continuous x ht (hHc j) (hCc j) (hcc j)
    obtain ⟨i, hi⟩ := hev _ _ hLe hε
    refine ⟨k i, s i, ξ i, hs i, hξ i, hL2 i, ?_⟩
    have h1 := htri (IsItoIntegral.elementaryValue (s i) (ξ i)) (Hc j) H
      (isProgressive_elementaryValue (hξ i)) (hHc j)
    have h2 := htri (Hc j) (Hb m) H (hHc j) (hHb m)
    calc Dist (IsItoIntegral.elementaryValue (s i) (ξ i)) H
        ≤ 2 * Dist (IsItoIntegral.elementaryValue (s i) (ξ i)) (Hc j) +
            2 * (2 * Dist (Hc j) (Hb m) + 2 * Dist (Hb m) H) := by
          refine h1.trans ?_; gcongr
      _ ≤ 2 * (n : ℝ≥0∞)⁻¹ + 2 * (2 * (n : ℝ≥0∞)⁻¹ + 2 * (n : ℝ≥0∞)⁻¹) := by
          gcongr
      _ = 10 * (n : ℝ≥0∞)⁻¹ := by ring
  choose k s ξ hs hξ hL2 hD using hex
  refine ⟨k, s, ξ, hs, hξ, hL2, ?_⟩
  have h10 : Tendsto (fun n : ℕ => 10 * (n : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr (by norm_num : (10 : ℝ≥0∞) ≠ ∞))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h10
    (fun _ => bot_le) hD

/-- **Subgoal** (L2.E, existence at a fixed time): the elementary integrals of an approximating
sequence are Cauchy in `L²(ℙ_x)` by the isometry; their limit is the `L²` integral. -/
theorem exists_isL2ItoIntegral (x : Rd d) {t : ℝ} (ht : t ∈ Icc 0 T)
    {H : ℝ → CanonicalWienerSpace d T → Rd d} (hH : IsProgressive H)
    (hE : ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖H u ω‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x < ∞) :
    ∃ I : CanonicalWienerSpace d T → ℝ, IsL2ItoIntegral x H t I := by
  obtain ⟨k, s, ξ, hs, hξ, hξ2, hL⟩ := exists_elementary_approx x ht hH hE
  set P := CanonicalWienerSpace.P (T := T) x with hPdef
  set X : ℕ → CanonicalWienerSpace d T → ℝ := fun n =>
    IsItoIntegral.elementaryIntegral (s n) (ξ n) with hXdef
  set V : ℕ → ℝ → CanonicalWienerSpace d T → Rd d := fun n =>
    IsItoIntegral.elementaryValue (s n) (ξ n) with hVdef
  set D : ℕ → ℝ≥0∞ := fun n => ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖V n u ω - H u ω‖ₑ ^ 2) ∂P with hDdef
  have hX : ∀ n, MemLp (X n) 2 P := fun n =>
    memLp_elementaryIntegral x (hs n).1 (hs n).2.1 ((hs n).2.2.le.trans ht.2) (hξ n) (hξ2 n)
  have hV : ∀ n, IsProgressive (V n) := fun n => isProgressive_elementaryValue (hξ n)
  -- `‖X_n - X_m‖₂² ≤ 2 D_n + 2 D_m` by the isometry and the squared triangle inequality
  have hsq : ∀ n m, eLpNorm (X n - X m) 2 P ^ 2 ≤ 2 * D n + 2 * D m := by
    intro n m
    rw [eLpNorm_two_sq P _ ((hX n).sub (hX m)).aestronglyMeasurable]
    simp only [Pi.sub_apply, hXdef]
    rw [lintegral_elementaryIntegral_sub_sq x ht (hs n).1 (hs n).2.1 (hs n).2.2 (hs m).1
      (hs m).2.1 (hs m).2.2 (hξ n) (hξ m) (hξ2 n) (hξ2 m)]
    have hm := aemeasurable_lintegral_sub_of_isProgressive x t (hV n) hH
    have h := lintegral_sub_sq_le_two_mul P (volume.restrict (Ioc 0 t))
      (f := V n) (g := H) (h := V m) hm.1 hm.2
    refine h.trans (le_of_eq ?_)
    congr 2
    refine lintegral_congr fun ω => lintegral_congr fun u => ?_
    rw [enorm_sub_rev]
  have hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ n ≥ N, ∀ m ≥ N, eLpNorm (X n - X m) 2 P < ε := by
    intro ε hε
    set η : ℝ≥0∞ := min ε 1 with hηdef
    have hη0 : 0 < η := lt_min hε one_pos
    have hη1 : η ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    set c : ℝ≥0∞ := η ^ 2 * 4⁻¹ with hcdef
    have hc0 : 0 < c := ENNReal.mul_pos (pow_ne_zero 2 hη0.ne') (by simp)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hL.eventually (gt_mem_nhds hc0))
    refine ⟨N, fun n hn m hm => ?_⟩
    have h4 : 2 * c + 2 * c = η ^ 2 := by
      rw [show 2 * c + 2 * c = c * 4 by ring, hcdef, mul_assoc,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
    have hlt : eLpNorm (X n - X m) 2 P ^ 2 < η ^ 2 := by
      refine (hsq n m).trans_lt ?_
      rw [← h4]
      exact ENNReal.add_lt_add (by gcongr; exacts [by norm_num, hN n hn])
        (by gcongr; exacts [by norm_num, hN m hm])
    refine lt_of_lt_of_le ?_ (min_le_left ε 1)
    by_contra hge
    push Not at hge
    exact absurd hlt (not_lt.2 (pow_le_pow_left₀ bot_le hge 2))
  obtain ⟨I, hI, hlim⟩ := exists_eLpNorm_tendsto_of_cauchy hX hc
  exact ⟨I, hH, hI, hE, k, s, ξ, hs, hξ, hξ2, hL, hlim⟩

/-- **Subgoal** (L2.E, elementary integral processes `t ↦ ∫_0^{s ∧ t} H dB` have continuous
paths on `[0, T]`). -/
theorem continuousOn_elementaryIntegral_min {k : ℕ} {s : Fin (k + 1) → ℝ}
    {ξ : Fin k → CanonicalWienerSpace d T → Rd d} (ω : CanonicalWienerSpace d T) :
    ContinuousOn (fun t => IsItoIntegral.elementaryIntegral (fun j => min (s j) t) ξ ω)
      (Icc 0 T) := by
  have hp := theorem_5_2.continuousOn_path ω
  have hmin : ∀ c : ℝ, ContinuousOn (fun t => CanonicalWienerSpace.path ω (min c t)) (Icc 0 T) := by
    intro c
    by_cases hc : c < 0
    · exact (continuousOn_const (c := CanonicalWienerSpace.path ω c)).congr fun t ht => by
        simp only [min_eq_left (hc.le.trans ht.1)]
    · replace hc := not_lt.1 hc
      exact hp.comp (continuous_const.min continuous_id).continuousOn fun t ht =>
        ⟨le_min hc ht.1, (min_le_right _ _).trans ht.2⟩
  unfold IsItoIntegral.elementaryIntegral
  exact continuousOn_finsetSum _ fun j _ => continuousOn_const.inner ((hmin _).sub (hmin _))

/-- **Subgoal** (L2.E, an adapted elementary integrand is `L²`-integrable at every time, with
integral `∫_0^{s ∧ t} H dB`). -/
theorem isL2ItoIntegral_elementary (x : Rd d) {t : ℝ} (ht : t ∈ Icc 0 T) {k : ℕ}
    {s : Fin (k + 1) → ℝ} (hs : Monotone s) (hs0 : s 0 = 0) (hts : t ≤ s (Fin.last k))
    (_hsT : s (Fin.last k) ≤ T) {ξ : Fin k → CanonicalWienerSpace d T → Rd d}
    (hξ : ∀ j, Measurable[IsItoIntegral.naturalSigma d T (s j.castSucc)] (ξ j))
    (hξ2 : ∀ j, MemLp (ξ j) 2 (CanonicalWienerSpace.P (T := T) x)) :
    IsL2ItoIntegral x (IsItoIntegral.elementaryValue s ξ) t
      (IsItoIntegral.elementaryIntegral (fun j => min (s j) t) ξ) := by
  obtain ⟨ξ', hm, hm0, hml, hmξ, hmξ2, hI, hV⟩ :=
    exists_truncated_elementary x (t := s (Fin.last k)) ht.1 hts hs hs0 rfl hξ hξ2
  set P := CanonicalWienerSpace.P (T := T) x
  have hT' : min (s (Fin.last k)) t ≤ T := (min_le_right _ _).trans ht.2
  have hmem := memLp_elementaryIntegral x hm hm0 hT' hmξ hmξ2
  have hIeq : IsItoIntegral.elementaryIntegral (fun j => min (s j) t) ξ' =
      IsItoIntegral.elementaryIntegral (fun j => min (s j) t) ξ := funext hI
  have hVeq : ∀ u ∈ Ioc 0 t, ∀ ω, IsItoIntegral.elementaryValue (fun j => min (s j) t) ξ' u ω =
      IsItoIntegral.elementaryValue s ξ u ω := fun u hu ω => by
    rw [hV]; simp [hu.2]
  have hiso := lintegral_elementaryIntegral_sq x hm hm0 hT' hmξ hmξ2
  rw [hml] at hiso
  have hcongr : ∀ ω, ∫⁻ u in Ioc 0 t,
      ‖IsItoIntegral.elementaryValue (fun j => min (s j) t) ξ' u ω‖ₑ ^ 2 =
      ∫⁻ u in Ioc 0 t, ‖IsItoIntegral.elementaryValue s ξ u ω‖ₑ ^ 2 := fun ω =>
    setLIntegral_congr_fun measurableSet_Ioc fun u hu => by rw [hVeq u hu ω]
  simp_rw [hcongr] at hiso
  have hfin : ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖IsItoIntegral.elementaryValue s ξ u ω‖ₑ ^ 2) ∂P < ∞ := by
    rw [← hiso, ← eLpNorm_two_sq P _ hmem.aestronglyMeasurable]
    exact ENNReal.pow_lt_top (MemLp.eLpNorm_lt_top hmem)
  have hzero : ∀ ω, ∫⁻ u in Ioc 0 t,
      ‖IsItoIntegral.elementaryValue (fun j => min (s j) t) ξ' u ω -
        IsItoIntegral.elementaryValue s ξ u ω‖ₑ ^ 2 = 0 := fun ω => by
    rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ => 0)
      fun u hu => by simp [hVeq u hu ω]]
    simp
  refine ⟨isProgressive_elementaryValue hξ, hIeq ▸ hmem, hfin, fun _ => k,
    fun _ => fun j => min (s j) t, fun _ => ξ', fun _ => ⟨hm, hm0, hml⟩, fun _ => hmξ,
    fun _ => hmξ2, ?_, ?_⟩
  · simp only [hzero, lintegral_zero]
    exact tendsto_const_nhds
  · simp only [hIeq, sub_self, eLpNorm_zero]
    exact tendsto_const_nhds

/-- **Subgoal** (L2.E, Doob for elementary processes): for an adapted elementary `H` on a grid
of `[0, T]`, `E sup_{t ≤ T} |∫_0^t H dB|² ≤ 4 E ∫_0^T |H|²`. -/
theorem lintegral_sup_elementary_le (x : Rd d) {k : ℕ} {s : Fin (k + 1) → ℝ}
    (hs : Monotone s) (hs0 : s 0 = 0) (hsT : s (Fin.last k) = T)
    {ξ : Fin k → CanonicalWienerSpace d T → Rd d}
    (hξ : ∀ j, Measurable[IsItoIntegral.naturalSigma d T (s j.castSucc)] (ξ j))
    (hξ2 : ∀ j, MemLp (ξ j) 2 (CanonicalWienerSpace.P (T := T) x)) :
    ∫⁻ ω, (⨆ t ∈ Icc 0 T, ‖IsItoIntegral.elementaryIntegral (fun j => min (s j) t) ξ ω‖ₑ ^ 2)
        ∂CanonicalWienerSpace.P (T := T) x ≤
      4 * ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖IsItoIntegral.elementaryValue s ξ u ω‖ₑ ^ 2)
        ∂CanonicalWienerSpace.P (T := T) x := by
  exact lintegral_sup_sq_le x (H := IsItoIntegral.elementaryValue s ξ)
      (I := fun t => IsItoIntegral.elementaryIntegral (fun j => min (s j) t) ξ)
      (fun _ ht => isL2ItoIntegral_elementary x ht hs hs0 (hsT ▸ ht.2) hsT.le hξ hξ2)
      (Eventually.of_forall fun ω => continuousOn_elementaryIntegral_min ω)

/-- **Subgoal** (L2.E, Borel–Cantelli along a fast subsequence): if
`E sup_{t ≤ T} |X_{k+1}(t) - X_k(t)|² ≤ 8^{-k}`, then almost surely `X_k` converges uniformly
on `[0, T]` (Chebyshev: `ℙ(sup |X_{k+1} - X_k| > 2^{-k}) ≤ 2^{-k}`). -/
theorem exists_tendstoUniformlyOn_of_fast {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → ℝ → Ω → ℝ}
    (hm : ∀ k, AEMeasurable (fun ω => ⨆ t ∈ Icc 0 T, ‖X (k + 1) t ω - X k t ω‖ₑ ^ 2) μ)
    (h : ∀ k, ∫⁻ ω, (⨆ t ∈ Icc 0 T, ‖X (k + 1) t ω - X k t ω‖ₑ ^ 2) ∂μ ≤ 8⁻¹ ^ k) :
    ∃ Y : ℝ → Ω → ℝ, ∀ᵐ ω ∂μ,
      TendstoUniformlyOn (fun k t => X k t ω) (fun t => Y t ω) atTop (Icc 0 T) := by
  set Z : ℕ → Ω → ℝ≥0∞ := fun k ω => ⨆ t ∈ Icc 0 T, ‖X (k + 1) t ω - X k t ω‖ₑ ^ 2 with hZ
  set S : ℕ → Set Ω := fun k => {ω | (4 : ℝ≥0∞)⁻¹ ^ k ≤ Z k ω} with hS
  have h84 : (8 : ℝ≥0∞)⁻¹ * 4 = 2⁻¹ := by
    rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by simp), mul_one]
  -- Chebyshev
  have hSle : ∀ k, μ (S k) ≤ 2⁻¹ ^ k := by
    intro k
    calc μ (S k) ≤ (∫⁻ ω, Z k ω ∂μ) / (4 : ℝ≥0∞)⁻¹ ^ k :=
          meas_ge_le_lintegral_div (hm k) (by simp) (by simp)
      _ ≤ 8⁻¹ ^ k / (4 : ℝ≥0∞)⁻¹ ^ k := by gcongr; exact h k
      _ = 2⁻¹ ^ k := by
          rw [div_eq_mul_inv]
          simp only [← ENNReal.inv_pow, inv_inv]
          rw [ENNReal.inv_pow, ENNReal.inv_pow, ← mul_pow, h84]
  have hsum : ∑' k, μ (S k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hSle)
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  -- the pathwise bound on the increments
  have hinc : ∀ ω k, ω ∉ S k → ∀ t ∈ Icc 0 T,
      |X (k + 1) t ω - X k t ω| ≤ (1 / 2 : ℝ) ^ k := by
    intro ω k hω t ht
    have hlt : ‖X (k + 1) t ω - X k t ω‖ₑ ^ 2 < (4 : ℝ≥0∞)⁻¹ ^ k :=
      lt_of_le_of_lt (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 T) =>
        ‖X (k + 1) t ω - X k t ω‖ₑ ^ 2) t ht) (not_le.1 hω)
    have h4 : (4 : ℝ≥0∞)⁻¹ ^ k = ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ 2) := by
      rw [← pow_mul, mul_comm, pow_mul, ENNReal.ofReal_pow (by norm_num)]
      congr 1
      rw [show ((1 / 2 : ℝ) ^ 2) = (4 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    rw [h4, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
      ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hlt
    by_contra hc
    exact absurd hlt (not_lt.2 (pow_le_pow_left₀ (by positivity) (not_le.1 hc).le 2))
  refine ⟨fun t ω => limUnder atTop fun k => X k t ω, ?_⟩
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨K, hK⟩ := eventually_atTop.1 hω
  have hu : ∀ t ∈ Icc 0 T, ∀ n, dist (X (n + K) t ω) (X (n + 1 + K) t ω) ≤ 2 / 2 / 2 ^ n := by
    intro t ht n
    rw [Real.dist_eq, abs_sub_comm, show n + 1 + K = n + K + 1 by omega]
    refine (hinc ω (n + K) (hK _ (by omega)) t ht).trans ?_
    rw [show (2 : ℝ) / 2 / 2 ^ n = (1 / 2) ^ n by rw [div_self two_ne_zero, one_div_pow]]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hlim : ∀ t ∈ Icc 0 T, Tendsto (fun n => X (n + K) t ω) atTop
      (𝓝 (limUnder atTop fun k => X k t ω)) := by
    intro t ht
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (hu t ht))
    have ha' : Tendsto (fun k => X k t ω) atTop (𝓝 a) := (tendsto_add_atTop_iff_nat K).1 ha
    rw [ha'.limUnder_eq]
    exact ha
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine eventually_atTop.2 ⟨m + K, fun n hn t ht => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + K := ⟨n - K, by omega⟩
  have h1 := dist_le_of_le_geometric_two_of_tendsto (hu t ht) (hlim t ht) j
  rw [dist_comm] at h1
  calc dist (limUnder atTop fun k => X k t ω) (X (j + K) t ω) ≤ 2 / 2 ^ j := h1
    _ = 2 * (1 / 2) ^ j := by rw [one_div_pow, mul_one_div]
    _ ≤ 2 * (1 / 2) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
          (by norm_num)
    _ < 2 * (ε / 2) := by gcongr
    _ = ε := by ring

/-- **Subgoal** (L2.E, almost sure and `L²` limits agree (a subsequence converges a.s.)). -/
theorem ae_eq_of_tendsto_ae_of_eLpNorm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {Y I : Ω → ℝ} (_hX : ∀ n, AEStronglyMeasurable (X n) μ)
    (_hI : AEStronglyMeasurable I μ)
    (hae : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)))
    (hL2 : Tendsto (fun n => eLpNorm (X n - I) 2 μ) atTop (𝓝 0)) : Y =ᵐ[μ] I := by
  have hm : TendstoInMeasure μ X atTop I :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hL2
  obtain ⟨ns, hns, hns'⟩ := hm.exists_seq_tendsto_ae
  filter_upwards [hae, hns'] with ω h1 h2
  exact tendsto_nhds_unique (h1.comp hns.tendsto_atTop) h2

/-- **Subgoal** (L2.E, `IsL2ItoIntegral` only depends on the a.e. class of the integral). -/
theorem isL2ItoIntegral_congr_ae (x : Rd d) {H : ℝ → CanonicalWienerSpace d T → Rd d} {t : ℝ}
    {I I' : CanonicalWienerSpace d T → ℝ} (hI : IsL2ItoIntegral x H t I)
    (h : I' =ᵐ[CanonicalWienerSpace.P (T := T) x] I) : IsL2ItoIntegral x H t I' := by
  obtain ⟨hP, hm, hfin, k, s, ξ, hs, hξ, hξm, hconv, hI⟩ := hI
  refine ⟨hP, hm.ae_eq h.symm, hfin, k, s, ξ, hs, hξ, hξm, hconv, ?_⟩
  refine hI.congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [h] with ω hω
  simp only [Pi.sub_apply, hω]

/-- **Subgoal** (L2.Ea, linearity of the `L²` integral): `∫_0^t H dB = I` and
`∫_0^t H' dB = I'` give `∫_0^t (H - H') dB = I - I'` (merged-grid approximants). -/
theorem isL2ItoIntegral_sub (x : Rd d) {H H' : ℝ → CanonicalWienerSpace d T → Rd d} {t : ℝ}
    {I I' : CanonicalWienerSpace d T → ℝ} (hI : IsL2ItoIntegral x H t I)
    (hI' : IsL2ItoIntegral x H' t I') :
    IsL2ItoIntegral x (fun u ω => H u ω - H' u ω) t (I - I') := by
  set P := CanonicalWienerSpace.P (T := T) x with hPdef
  obtain ⟨hH, hI2, hE, k, s, ξ, hs, hξ, hξ2, hD, hL⟩ := hI
  obtain ⟨hH', hI2', hE', k', s', ξ', hs', hξ', hξ2', hD', hL'⟩ := hI'
  choose k'' s'' ξ'' hm h0 hl hξ'' hξ2'' hInt hVal using fun n =>
    exists_elementary_sub x (hs n).1 (hs n).2.1 (hs n).2.2 (hs' n).1 (hs' n).2.1 (hs' n).2.2
      (hξ n) (hξ' n) (hξ2 n) (hξ2' n)
  have hHH : IsProgressive (fun u ω => H u ω - H' u ω) := fun r hr => (hH r hr).sub (hH' r hr)
  have h0p : IsProgressive (fun (_ : ℝ) (_ : CanonicalWienerSpace d T) => (0 : Rd d)) :=
    fun _ _ => measurable_const
  -- squared triangle inequality in `L²(dℙ ⊗ ds)` on `(0, t]`
  have htri : ∀ {f g h : ℝ → CanonicalWienerSpace d T → Rd d}, IsProgressive f →
      IsProgressive g →
      ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖f u ω - h u ω‖ₑ ^ 2) ∂P ≤
        2 * ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖f u ω - g u ω‖ₑ ^ 2) ∂P +
          2 * ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖g u ω - h u ω‖ₑ ^ 2) ∂P := by
    intro f g h hf hg
    have hm := aemeasurable_lintegral_sub_of_isProgressive x t hf hg
    exact lintegral_sub_sq_le_two_mul P (volume.restrict (Ioc 0 t)) hm.1 hm.2
  refine ⟨hHH, hI2.sub hI2', ?_, k'', s'', ξ'', fun n => ⟨hm n, h0 n, hl n⟩, hξ'', hξ2'', ?_, ?_⟩
  · -- finite energy
    refine lt_of_le_of_lt (htri (g := fun _ _ => 0) hH h0p) ?_
    have f1 : ∀ ω, (∫⁻ u in Ioc 0 t, ‖H u ω - 0‖ₑ ^ 2) = ∫⁻ u in Ioc 0 t, ‖H u ω‖ₑ ^ 2 :=
      fun ω => by simp
    have f2 : ∀ ω, (∫⁻ u in Ioc 0 t, ‖(0 : Rd d) - H' u ω‖ₑ ^ 2) =
        ∫⁻ u in Ioc 0 t, ‖H' u ω‖ₑ ^ 2 := fun ω => by simp
    simp only [f1, f2]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) hE,
      ENNReal.mul_lt_top (by simp) hE'⟩
  · -- the integrands converge
    have hb : ∀ n, ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖IsItoIntegral.elementaryValue (s'' n) (ξ'' n) u ω -
        (H u ω - H' u ω)‖ₑ ^ 2) ∂P ≤
        2 * ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖IsItoIntegral.elementaryValue (s n) (ξ n) u ω -
          H u ω‖ₑ ^ 2) ∂P +
        2 * ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖IsItoIntegral.elementaryValue (s' n) (ξ' n) u ω -
          H' u ω‖ₑ ^ 2) ∂P := by
      intro n
      have h := htri (f := IsItoIntegral.elementaryValue (s'' n) (ξ'' n))
        (g := fun u ω => H u ω - IsItoIntegral.elementaryValue (s' n) (ξ' n) u ω)
        (h := fun u ω => H u ω - H' u ω) (isProgressive_elementaryValue (hξ'' n))
        (fun r hr => (hH r hr).sub (isProgressive_elementaryValue (hξ' n) r hr))
      refine h.trans (le_of_eq ?_)
      congr 2
      · refine lintegral_congr fun ω => lintegral_congr fun u => ?_
        rw [hVal n u ω]; congr 2; abel
      · refine lintegral_congr fun ω => lintegral_congr fun u => ?_
        rw [enorm_sub_rev]; congr 2; abel
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => bot_le) hb
    simpa using (ENNReal.Tendsto.const_mul hD (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))).add
      (ENNReal.Tendsto.const_mul hD' (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)))
  · -- the integrals converge
    have hb : ∀ n, eLpNorm (IsItoIntegral.elementaryIntegral (s'' n) (ξ'' n) - (I - I')) 2 P ≤
        eLpNorm (IsItoIntegral.elementaryIntegral (s n) (ξ n) - I) 2 P +
          eLpNorm (IsItoIntegral.elementaryIntegral (s' n) (ξ' n) - I') 2 P := by
      intro n
      have he : IsItoIntegral.elementaryIntegral (s'' n) (ξ'' n) - (I - I') =
          (IsItoIntegral.elementaryIntegral (s n) (ξ n) - I) -
            (IsItoIntegral.elementaryIntegral (s' n) (ξ' n) - I') := by
        funext ω; simp only [Pi.sub_apply, hInt n ω]; ring
      rw [he]
      exact eLpNorm_sub_le one_le_two
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => bot_le) hb
    simpa using hL.add hL'


/-- **Subgoal** (L2.Eb, Doob for differences of elementary processes): for two adapted
elementary integrands on grids of `[0, T]`, `E sup_t |X_t - X'_t|² ≤ 4 E∫_0^T |V - V'|²`. -/
theorem lintegral_sup_elementary_sub_le (x : Rd d) {k k' : ℕ} {s : Fin (k + 1) → ℝ}
    {s' : Fin (k' + 1) → ℝ}
    (hs : Monotone s) (hs0 : s 0 = 0) (hsT : s (Fin.last k) = T) (hs' : Monotone s')
    (hs0' : s' 0 = 0) (hsT' : s' (Fin.last k') = T)
    {ξ : Fin k → CanonicalWienerSpace d T → Rd d} {ξ' : Fin k' → CanonicalWienerSpace d T → Rd d}
    (hξ : ∀ j, Measurable[IsItoIntegral.naturalSigma d T (s j.castSucc)] (ξ j))
    (hξ' : ∀ j, Measurable[IsItoIntegral.naturalSigma d T (s' j.castSucc)] (ξ' j))
    (hξ2 : ∀ j, MemLp (ξ j) 2 (CanonicalWienerSpace.P (T := T) x))
    (hξ2' : ∀ j, MemLp (ξ' j) 2 (CanonicalWienerSpace.P (T := T) x)) :
    ∫⁻ ω, (⨆ t ∈ Icc 0 T, ‖IsItoIntegral.elementaryIntegral (fun j => min (s j) t) ξ ω -
        IsItoIntegral.elementaryIntegral (fun j => min (s' j) t) ξ' ω‖ₑ ^ 2)
        ∂CanonicalWienerSpace.P (T := T) x ≤
      4 * ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖IsItoIntegral.elementaryValue s ξ u ω -
        IsItoIntegral.elementaryValue s' ξ' u ω‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x := by
  have hI : ∀ t ∈ Icc 0 T, IsL2ItoIntegral x
      (fun u ω => IsItoIntegral.elementaryValue s ξ u ω - IsItoIntegral.elementaryValue s' ξ' u ω)
      t (IsItoIntegral.elementaryIntegral (fun j => min (s j) t) ξ -
        IsItoIntegral.elementaryIntegral (fun j => min (s' j) t) ξ') := fun t ht =>
    isL2ItoIntegral_sub x
      (isL2ItoIntegral_elementary x ht hs hs0 (hsT ▸ ht.2) hsT.le hξ hξ2)
      (isL2ItoIntegral_elementary x ht hs' hs0' (hsT' ▸ ht.2) hsT'.le hξ' hξ2')
  have hc : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ContinuousOn
      (fun t => (IsItoIntegral.elementaryIntegral (fun j => min (s j) t) ξ -
        IsItoIntegral.elementaryIntegral (fun j => min (s' j) t) ξ') ω) (Icc 0 T) :=
    Eventually.of_forall fun ω =>
      (continuousOn_elementaryIntegral_min ω).sub (continuousOn_elementaryIntegral_min ω)
  exact lintegral_sup_sq_le x hI hc


/-- **Subgoal** (L2.E, continuous version): the `L²` integral process has a version with
continuous paths on `[0, T]` (elementary integral processes are continuous; Doob's `L²`
inequality and Borel–Cantelli along a fast subsequence give uniform convergence). -/
theorem exists_continuous_isL2ItoIntegral (x : Rd d) {H : ℝ → CanonicalWienerSpace d T → Rd d}
    (hH : IsProgressive H)
    (hE : ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖H u ω‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x < ∞) :
    ∃ J : ℝ → CanonicalWienerSpace d T → ℝ,
      (∀ t ∈ Icc 0 T, IsL2ItoIntegral x H t (J t)) ∧
      ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ContinuousOn (fun t => J t ω) (Icc 0 T) := by
  set P := CanonicalWienerSpace.P (T := T) x with hPdef
  rcases lt_or_ge T 0 with hT | hT
  · refine ⟨fun _ _ => 0, fun t ht => absurd (ht.1.trans ht.2) (not_le.2 hT), ?_⟩
    exact Eventually.of_forall fun ω => continuousOn_const
  obtain ⟨k, s, ξ, hs, hξ, hξ2, hL⟩ := exists_elementary_approx x ⟨hT, le_rfl⟩ hH hE
  set V : ℕ → ℝ → CanonicalWienerSpace d T → Rd d := fun n =>
    IsItoIntegral.elementaryValue (s n) (ξ n) with hVdef
  set D : ℕ → ℝ≥0∞ := fun n => ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖V n u ω - H u ω‖ₑ ^ 2) ∂P with hDdef
  -- a fast subsequence: `D (φ k) ≤ 8⁻¹ ^ k / 16`
  have hc : ∀ m : ℕ, (0 : ℝ≥0∞) < 8⁻¹ ^ m / 16 := fun m =>
    ENNReal.div_pos (pow_ne_zero _ (by simp)) (by simp)
  obtain ⟨φ, hφ, hφD⟩ := Filter.extraction_forall_of_eventually
    (P := fun m n => D n ≤ 8⁻¹ ^ m / 16) fun m =>
      (hL.eventually (gt_mem_nhds (hc m))).mono fun n hn => hn.le
  set X : ℕ → ℝ → CanonicalWienerSpace d T → ℝ := fun m t =>
    IsItoIntegral.elementaryIntegral (fun j => min (s (φ m) j) t) (ξ (φ m)) with hXdef
  have hXI : ∀ m, ∀ t ∈ Icc 0 T, IsL2ItoIntegral x (V (φ m)) t (X m t) := fun m t ht =>
    isL2ItoIntegral_elementary x ht (hs _).1 (hs _).2.1 ((hs _).2.2 ▸ ht.2) (hs _).2.2.le
      (hξ _) (hξ2 _)
  -- Doob's inequality on consecutive differences
  have hbd : ∀ m, ∫⁻ ω, (⨆ t ∈ Icc 0 T, ‖X (m + 1) t ω - X m t ω‖ₑ ^ 2) ∂P ≤ 8⁻¹ ^ m := by
    intro m
    refine (lintegral_sup_elementary_sub_le x (hs _).1 (hs _).2.1 (hs _).2.2 (hs _).1 (hs _).2.1
      (hs _).2.2 (hξ _) (hξ _) (hξ2 _) (hξ2 _)).trans ?_
    have hm := aemeasurable_lintegral_sub_of_isProgressive x T
      (isProgressive_elementaryValue (hξ (φ (m + 1)))) hH
    have h := lintegral_sub_sq_le_two_mul P (volume.restrict (Ioc 0 T))
      (f := V (φ (m + 1))) (g := H) (h := V (φ m)) hm.1 hm.2
    have e : ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖H u ω - V (φ m) u ω‖ₑ ^ 2) ∂P = D (φ m) := by
      refine lintegral_congr fun ω => lintegral_congr fun u => ?_
      rw [enorm_sub_rev]
    rw [e] at h
    have h1 : D (φ (m + 1)) ≤ 8⁻¹ ^ m / 16 := (hφD (m + 1)).trans
      (ENNReal.div_le_div_right (pow_le_pow_right_of_le_one' (a := (8⁻¹ : ℝ≥0∞))
        (ENNReal.inv_le_one.2 (by norm_num)) (Nat.le_succ m)) 16)
    calc 4 * ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖V (φ (m + 1)) u ω - V (φ m) u ω‖ₑ ^ 2) ∂P
        ≤ 4 * (2 * D (φ (m + 1)) + 2 * D (φ m)) := by gcongr
      _ ≤ 4 * (2 * (8⁻¹ ^ m / 16) + 2 * (8⁻¹ ^ m / 16)) := by gcongr; exact hφD m
      _ = 8⁻¹ ^ m := by
        rw [show (4 : ℝ≥0∞) * (2 * (8⁻¹ ^ m / 16) + 2 * (8⁻¹ ^ m / 16)) =
          16 * (8⁻¹ ^ m / 16) by ring]
        exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  -- measurability of the suprema (continuous paths: dyadic times suffice)
  have hdy : ∀ (n : ℕ) (j : Fin (2 ^ n + 1)), ((j : ℕ) : ℝ) * T / 2 ^ n ∈ Icc 0 T := by
    intro n j
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have hj : ((j : ℕ) : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_succ_iff.1 j.2
    nlinarith
  have hmeas : ∀ m, AEMeasurable (fun ω => ⨆ t ∈ Icc 0 T, ‖X (m + 1) t ω - X m t ω‖ₑ ^ 2) P := by
    intro m
    have he : (fun ω => ⨆ t ∈ Icc 0 T, ‖X (m + 1) t ω - X m t ω‖ₑ ^ 2) = fun ω =>
        ⨆ n : ℕ, ⨆ j : Fin (2 ^ n + 1), ‖X (m + 1) (((j : ℕ) : ℝ) * T / 2 ^ n) ω -
          X m (((j : ℕ) : ℝ) * T / 2 ^ n) ω‖ₑ ^ 2 := by
      funext ω
      exact iSup_Icc_eq_iSup_dyadic (f := fun t => X (m + 1) t ω - X m t ω) hT
        ((continuousOn_elementaryIntegral_min ω).sub (continuousOn_elementaryIntegral_min ω))
    rw [he]
    refine AEMeasurable.iSup fun n => AEMeasurable.iSup fun j => ?_
    exact ((((hXI (m + 1) _ (hdy n j)).2.1.sub (hXI m _ (hdy n j)).2.1).aestronglyMeasurable
      ).aemeasurable.enorm).pow_const 2
  obtain ⟨Y, hY⟩ := exists_tendstoUniformlyOn_of_fast hmeas hbd
  refine ⟨Y, fun t ht => ?_, ?_⟩
  · -- identify the limit at time `t` with the `L²` integral
    have hEt : ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖H u ω‖ₑ ^ 2) ∂P < ∞ :=
      lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono_set (Ioc_subset_Ioc_right ht.2)) hE
    obtain ⟨I, hI⟩ := exists_isL2ItoIntegral x ht hH hEt
    have hsq : ∀ m, eLpNorm (X m t - I) 2 P ^ 2 ≤ D (φ m) := by
      intro m
      rw [eLpNorm_two_sq P _ ((hXI m t ht).2.1.sub hI.2.1).aestronglyMeasurable,
        lintegral_sq_isL2ItoIntegral x ht (isL2ItoIntegral_sub x (hXI m t ht) hI)]
      exact lintegral_mono fun ω => lintegral_mono_set (Ioc_subset_Ioc_right ht.2)
    have hD0 : Tendsto (fun m => D (φ m)) atTop (𝓝 0) := hL.comp hφ.tendsto_atTop
    have h2 : Tendsto (fun m => eLpNorm (X m t - I) 2 P ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD0 (fun m => bot_le) hsq
    have h1 : Tendsto (fun m => eLpNorm (X m t - I) 2 P) atTop (𝓝 0) := by
      have := ((ENNReal.continuous_rpow_const (y := ((2 : ℕ) : ℝ)⁻¹)).tendsto 0).comp h2
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at this
      exact this.congr fun m => ENNReal.pow_rpow_inv_natCast two_ne_zero _
    have hae : ∀ᵐ ω ∂P, Tendsto (fun m => X m t ω) atTop (𝓝 (Y t ω)) := by
      filter_upwards [hY] with ω hω
      exact hω.tendsto_at ht
    exact isL2ItoIntegral_congr_ae x hI (ae_eq_of_tendsto_ae_of_eLpNorm
      (fun m => (hXI m t ht).2.1.aestronglyMeasurable) hI.2.1.aestronglyMeasurable hae h1)
  · filter_upwards [hY] with ω hω
    exact hω.continuousOn (Frequently.of_forall fun m => continuousOn_elementaryIntegral_min ω)

end itoL2

end WeakPathwiseIto
