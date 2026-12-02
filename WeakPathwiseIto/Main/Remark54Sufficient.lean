/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Sobolev.WeakDerivativeBasic
public import WeakPathwiseIto.Sobolev.MemWLoc
public import WeakPathwiseIto.Sobolev.MemW
public import WeakPathwiseIto.Sobolev.MemW2PlusS
public import WeakPathwiseIto.Sobolev.IsWeakGradient
public import WeakPathwiseIto.Main.Remark54DimOne
public import WeakPathwiseIto.Occupation.PathwiseSobolevSpace
public import WeakPathwiseIto.Sobolev.Theorem21First
public import WeakPathwiseIto.Main.Theorem52Mollify

/-! # Remark 5.4, sufficient Sobolev embedding condition: subgoal decomposition

Paper (Remark 5.4): "A sufficient Sobolev embedding condition is `1 + s > d (1/p - 1/2)` for some
`s ∈ (0, 1)` such that `F ∈ W^{2+s,p}(ℝ^d)`. In particular, the implication holds automatically
when `p ≥ 2`."

Route (`F ∈ W^{2+s,p}`, so `∂_i F ∈ W^{1,p}` and `∂_j ∂_i F ∈ W^{s,p}`):
* S1 `p ≥ 2`: Hölder on compact sets.
* S4 fractional Sobolev embedding `W^{s,p} ⊂ L^{dp/(d - sp)}` (Di Nezza–Palatucci–Valdinoci,
  *Hitchhiker's guide*, Lemmas 5.3, 6.1–6.3, Theorem 6.5).
* S5 Gagliardo–Nirenberg–Sobolev `W^{1,r}_loc ⊂ L^{dr/(d - r)}_loc` (Mathlib's GNS inequality
  for `C¹_c`, mollification, cutoff).
* S6 exponent bookkeeping for `1 < p < 2`, `d ≥ 2`: case (a) `1/p - 1/2 ≤ 1/d` (GNS once);
  case (b) `1/p - 1/2 > 1/d` (fractional embedding then GNS with `r = dp/(d - sp)`);
  `d = 1` (absolutely continuous representative); `d = 0` (trivial).
* S7–S8 `∇F ∈ L²_loc` and `F ∈ L²_loc`; S2 assembly into `W^{1,2}_loc`.

Proof status of each step is tracked on the holes board (`scripts/build_holes.py`). -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace remark_5_4

namespace sufficient

/-! ### S1. Local `L^q` bookkeeping and the case `p ≥ 2` -/

/-- **Subgoal** (Remark 5.4 sufficient, S1.1: `L^q` implies `L^q` on every set). -/
theorem memLp_restrict_of_memLp {d : ℕ} {q : ℝ≥0∞} {f : Rd d → ℝ} (hf : MemLp f q)
    (K : Set (Rd d)) : MemLp f q (volume.restrict K) := by
  exact hf.restrict K

/-- **Subgoal** (Remark 5.4 sufficient, S1.2: Hölder on a compact set: `L^r(K) ⊂ L^q(K)` for
`q ≤ r`). -/
theorem memLp_restrict_mono_exponent {d : ℕ} {q r : ℝ≥0∞} (hqr : q ≤ r) {K : Set (Rd d)}
    (hK : IsCompact K) {f : Rd d → ℝ} (hf : MemLp f r (volume.restrict K)) :
    MemLp f q (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact hf.mono_exponent hqr

/-- **Subgoal** (Remark 5.4 sufficient, S1.3: `L^p` with `p ≥ 1` is locally integrable). -/
theorem locallyIntegrable_of_memLp {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Rd d → ℝ}
    (hf : MemLp f p) : LocallyIntegrable f := by
  exact hf.locallyIntegrable hp

/-- **Subgoal** (Remark 5.4 sufficient, S1.4: `W^{2,p} ⊂ W^{1,p}`). -/
theorem memW_one_of_memW_two {d : ℕ} {p : ℝ≥0∞} {F : Rd d → ℝ} (hF : MemW 2 p F) :
    MemW 1 p F := by
  exact ⟨hF.1, fun α hα => hF.2 α (hα.trans (by norm_num))⟩

/-- **Subgoal** (Remark 5.4 sufficient, S2.1: the multi-indices of order `≤ 1` are `0` and the
`e_i`). -/
theorem multiIndex_cases {d : ℕ} (α : Fin d → ℕ) (h : IsWeakDerivative.order α ≤ 1) :
    α = 0 ∨ ∃ i, α = Pi.single i 1 :=
  IsWeakDerivative.multiIndex_cases α h

/-- **Subgoal** (Remark 5.4 sufficient, S1.5: the case `p ≥ 2`: `W^{1,p} ⊂ W^{1,2}_loc` by
Hölder on compact sets). -/
theorem memWLoc_of_two_le {d : ℕ} {p : ℝ} (hp : 2 ≤ p) {F : Rd d → ℝ}
    (hF : MemW 1 (ENNReal.ofReal p) F) : MemWLoc 1 2 F := by
  have := @memLp_restrict_of_memLp
  have := @memLp_restrict_mono_exponent
  have := @multiIndex_cases
  have h2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]; exact ENNReal.ofReal_le_ofReal hp
  refine ⟨fun K hK => memLp_restrict_mono_exponent h2 hK (memLp_restrict_of_memLp hF.1 K),
    fun α hα => ?_⟩
  obtain ⟨g, hg, hgp⟩ := hF.2 α hα
  exact ⟨g, hg, fun K hK => memLp_restrict_mono_exponent h2 hK (memLp_restrict_of_memLp hgp K)⟩

/-! ### S2. Assembly of `W^{1,2}_loc` from `F, ∇F ∈ L²_loc` -/

/-- **Subgoal** (Remark 5.4 sufficient, S2.2: `F ∈ L²_loc` with a weak gradient in `L²_loc` is in
`W^{1,2}_loc`). -/
theorem memWLoc_of_grad {d : ℕ} {F : Rd d → ℝ} {G : Rd d → Rd d}
    (hF : ∀ K : Set (Rd d), IsCompact K → MemLp F 2 (volume.restrict K))
    (hG : IsWeakGradient F G)
    (hG2 : ∀ i, ∀ K : Set (Rd d), IsCompact K →
      MemLp (fun x => Rd.coord i (G x)) 2 (volume.restrict K)) :
    MemWLoc 1 2 F := by
  have hli : LocallyIntegrable F := (locallyIntegrable_iff).2 fun K hK => by
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    exact (hF K hK).integrable one_le_two
  refine ⟨hF, fun α hα => ?_⟩
  rcases multiIndex_cases α hα with rfl | ⟨i, rfl⟩
  · exact ⟨F, dim_one.isWeakDerivative_zero_self hli, hF⟩
  · exact ⟨_, hG i, hG2 i⟩

/-! ### S3. Gradient and Hessian of `F ∈ W^{2+s,p}` -/

/-- **Subgoal** (Remark 5.4 sufficient, S3.1: `F ∈ W^{1,p}` has a weak gradient with `L^p`
components). -/
theorem exists_weakGradient {d : ℕ} {p : ℝ≥0∞} {F : Rd d → ℝ} (hF : MemW 1 p F) :
    ∃ G : Rd d → Rd d, IsWeakGradient F G ∧ ∀ i, MemLp (fun x => Rd.coord i (G x)) p := by
  have h1 : ∀ i : Fin d, ∃ g : Rd d → ℝ, IsWeakDerivative (Pi.single i 1) F g ∧ MemLp g p :=
    fun i => hF.2 _ (by simp [IsWeakDerivative.order, Pi.single_apply])
  choose g hg using h1
  have hc : ∀ x i, Rd.coord i (∑ j, g j x • Rd.basisVec j) = g i x := fun x i => by
    simp [Rd.coord, Rd.basisVec, EuclideanSpace.inner_single_right, Pi.single_apply]
  refine ⟨fun x => ∑ j, g j x • Rd.basisVec j, fun i => ?_, fun i => ?_⟩
  · simp only [hc]; exact (hg i).1
  · simp only [hc]; exact (hg i).2

/-- **Subgoal** (Remark 5.4 sufficient, S3.2: the Hessian entries are the weak derivatives of the
gradient components, `∂_j (∂_i F) = (∇²F)_{ij}`). -/
theorem isWeakDerivative_gradient_coord {d : ℕ} {F : Rd d → ℝ} {G : Rd d → Rd d}
    {H : Rd d → (Rd d →L[ℝ] Rd d)} (hG : IsWeakGradient F G) (hH : IsWeakHessian F H)
    (i j : Fin d) :
    IsWeakDerivative (Pi.single j 1) (fun x => Rd.coord i (G x))
      (fun x => Rd.coord i (H x (Rd.basisVec j))) := by
  have := @exists_weakGradient
  refine ⟨(hG i).2.1, (hH i j).2.1, fun φ hφ hφc => ?_⟩
  set ψ : Rd d → ℝ := fun y => fderiv ℝ φ y (Rd.basisVec j) with hψdef
  have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ :=
    (hφ.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
  have hψc : HasCompactSupport ψ := hφc.fderiv_apply (𝕜 := ℝ) _
  have h1 := (hG i).2.2 ψ hψ hψc
  have h2 := (hH i j).2.2 φ hφ hφc
  have e1 : ∀ x, IsWeakDerivative.testDeriv (Pi.single i 1) ψ x =
      IsWeakDerivative.testDeriv (Pi.single i 1 + Pi.single j 1) φ x := fun x => by
    rw [theorem_2_1_first.testDeriv_single,
      PathwiseSobolevSpace.testDeriv_single_add_single hφ]
  have e2 : ∀ x, IsWeakDerivative.testDeriv (Pi.single j 1) φ x = ψ x := fun x =>
    theorem_2_1_first.testDeriv_single φ j x
  have o1 : IsWeakDerivative.order (Pi.single i 1 : Fin d → ℕ) = 1 := by
    simp [IsWeakDerivative.order]
  have o2 : IsWeakDerivative.order (Pi.single i 1 + Pi.single j 1 : Fin d → ℕ) = 2 := by
    simp [IsWeakDerivative.order, Finset.sum_add_distrib]
  have o3 : IsWeakDerivative.order (Pi.single j 1 : Fin d → ℕ) = 1 := by
    simp [IsWeakDerivative.order]
  simp only [e1, o1] at h1
  simp only [o2] at h2
  simp only [e2, o3]
  rw [h1] at h2
  linarith

/-- **Subgoal** (Remark 5.4 sufficient, S3.3: the weak Hessian of `F ∈ W^{2,p}` has `L^p`
entries). -/
theorem memLp_hessian_coord {d : ℕ} {p : ℝ≥0∞} {F : Rd d → ℝ} (hF : MemW 2 p F)
    {H : Rd d → (Rd d →L[ℝ] Rd d)} (hH : IsWeakHessian F H) (i j : Fin d) :
    MemLp (fun x => Rd.coord i (H x (Rd.basisVec j))) p := by
  have hord : IsWeakDerivative.order (Pi.single i 1 + Pi.single j 1 : Fin d → ℕ) ≤ 2 := by
    simp [IsWeakDerivative.order, Finset.sum_add_distrib]
  obtain ⟨g, hg, hgp⟩ := hF.2 _ hord
  exact hgp.ae_eq (IsWeakDerivative.ae_unique hg (hH i j))

/-- **Subgoal** (Remark 5.4 sufficient, S3.4: each Hessian entry has Gagliardo seminorm at most
that of `∇²F`, `|(A)_{ij}| ≤ ‖A‖`). -/
theorem gagliardo_hessian_coord_le {d : ℕ} {s p : ℝ} (hp : 0 < p)
    (H : Rd d → (Rd d →L[ℝ] Rd d)) (i j : Fin d) :
    (∫⁻ x, ∫⁻ y, ‖Rd.coord i (H x (Rd.basisVec j)) - Rd.coord i (H y (Rd.basisVec j))‖ₑ ^ p /
        edist x y ^ (s * p + d)) ≤
      ∫⁻ x, ∫⁻ y, ‖H x - H y‖ₑ ^ p / edist x y ^ (s * p + d) := by
  have hb : ∀ k : Fin d, ‖Rd.basisVec k‖ = 1 := fun k => by simp [Rd.basisVec]
  refine lintegral_mono fun x => lintegral_mono fun y => ?_
  gcongr
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsub : Rd.coord i (H x (Rd.basisVec j)) - Rd.coord i (H y (Rd.basisVec j)) =
      ⟪(H x - H y) (Rd.basisVec j), Rd.basisVec i⟫ := by
    simp [Rd.coord, inner_sub_left]
  rw [hsub]
  calc ‖⟪(H x - H y) (Rd.basisVec j), Rd.basisVec i⟫‖
      ≤ ‖(H x - H y) (Rd.basisVec j)‖ * ‖Rd.basisVec i‖ := norm_inner_le_norm _ _
    _ ≤ ‖H x - H y‖ * ‖Rd.basisVec j‖ * ‖Rd.basisVec i‖ := by
        gcongr; exact (H x - H y).le_opNorm _
    _ = ‖H x - H y‖ := by rw [hb, hb]; ring

/-! ### S4. Fractional Sobolev embedding (DNPV, Section 6) -/

/-- **Subgoal** (Remark 5.4 sufficient, S4.1a, DNPV Lemma 6.1 rearrangement): if `|E| ≤ |B(x,ρ)|`
then `∫_{B(x,ρ)ᶜ} |x - y|^{-a} dy ≤ ∫_{Eᶜ} |x - y|^{-a} dy`, `a ≥ 0`. -/
theorem lintegral_compl_ball_le_compl {d : ℕ} {a : ℝ} (ha : 0 ≤ a) (x : Rd d)
    {E : Set (Rd d)} (hE : MeasurableSet E) {ρ : ℝ}
    (hρ : volume E ≤ volume (Metric.ball x ρ)) :
    ∫⁻ y in (Metric.ball x ρ)ᶜ, 1 / edist x y ^ a ≤ ∫⁻ y in Eᶜ, 1 / edist x y ^ a := by
  have hB : MeasurableSet (Metric.ball x ρ) := Metric.isOpen_ball.measurableSet
  have hk : Measurable fun y : Rd d => 1 / edist x y ^ a := by fun_prop
  have hin : ∀ y ∈ Metric.ball x ρ, 1 / ENNReal.ofReal ρ ^ a ≤ 1 / edist x y ^ a := by
    intro y hy
    have : edist x y ≤ ENNReal.ofReal ρ := by
      rw [edist_dist, dist_comm]; exact ENNReal.ofReal_le_ofReal (Metric.mem_ball.1 hy).le
    exact ENNReal.div_le_div_left (ENNReal.rpow_le_rpow this ha) 1
  have hout : ∀ y ∈ (Metric.ball x ρ)ᶜ, 1 / edist x y ^ a ≤ 1 / ENNReal.ofReal ρ ^ a := by
    intro y hy
    have : ENNReal.ofReal ρ ≤ edist x y := by
      rw [edist_dist, dist_comm]
      exact ENNReal.ofReal_le_ofReal (not_lt.1 (by simpa [Metric.mem_ball] using hy))
    exact ENNReal.div_le_div_left (ENNReal.rpow_le_rpow this ha) 1
  have hfin : volume (E ∩ Metric.ball x ρ) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have hmeas : volume (E \ Metric.ball x ρ) ≤ volume (Metric.ball x ρ \ E) := by
    have h1 := measure_inter_add_sdiff (μ := volume) E hB
    have h2 := measure_inter_add_sdiff (μ := volume) (Metric.ball x ρ) hE
    rw [inter_comm] at h2
    have : volume (E ∩ Metric.ball x ρ) + volume (E \ Metric.ball x ρ) ≤
        volume (E ∩ Metric.ball x ρ) + volume (Metric.ball x ρ \ E) := by
      rw [h1, h2]; exact hρ
    exact (ENNReal.add_le_add_iff_left hfin).1 this
  have s1 := lintegral_inter_add_sdiff (μ := volume) (fun y => 1 / edist x y ^ a)
    (Metric.ball x ρ)ᶜ hE
  have s2 := lintegral_inter_add_sdiff (μ := volume) (fun y => 1 / edist x y ^ a) Eᶜ hB
  rw [← s1, ← s2]
  have e1 : (Metric.ball x ρ)ᶜ ∩ E = E \ Metric.ball x ρ := by ext; simp [and_comm]
  have e2 : (Metric.ball x ρ)ᶜ \ E = Eᶜ \ Metric.ball x ρ := by ext; simp [and_comm]
  have e3 : Eᶜ ∩ Metric.ball x ρ = Metric.ball x ρ \ E := by ext; simp [and_comm]
  rw [e1, e2, e3]
  refine add_le_add ?_ le_rfl
  calc ∫⁻ y in E \ Metric.ball x ρ, 1 / edist x y ^ a
      ≤ ∫⁻ y in E \ Metric.ball x ρ, 1 / ENNReal.ofReal ρ ^ a :=
        setLIntegral_mono measurable_const (fun y hy => hout y hy.2)
    _ = 1 / ENNReal.ofReal ρ ^ a * volume (E \ Metric.ball x ρ) := setLIntegral_const _ _
    _ ≤ 1 / ENNReal.ofReal ρ ^ a * volume (Metric.ball x ρ \ E) := by gcongr
    _ = ∫⁻ y in Metric.ball x ρ \ E, 1 / ENNReal.ofReal ρ ^ a := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y in Metric.ball x ρ \ E, 1 / edist x y ^ a :=
        setLIntegral_mono hk (fun y hy => hin y hy.1)

/-- **Subgoal** (Remark 5.4 sufficient, S4.1b, annulus bound): `(2ρ)^{-a} |B(x,ρ)| ≤ ∫_{B(x,ρ)ᶜ} |x
- y|^{-a} dy` (integrate over `B(x,2ρ) \ B(x,ρ)`, `|B(x,2ρ)| ≥ 2 |B(x,ρ)|`). -/
theorem lintegral_compl_ball_ge {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : 0 ≤ a) (x : Rd d) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ENNReal.ofReal ((2 * ρ) ^ (-a)) * volume (Metric.ball x ρ) ≤
      ∫⁻ y in (Metric.ball x ρ)ᶜ, 1 / edist x y ^ a := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hk : Measurable fun y : Rd d => 1 / edist x y ^ a := by fun_prop
  have hρ2 : 0 < 2 * ρ := by positivity
  have hvol : volume (Metric.ball x ρ) ≤ volume (Metric.ball x (2 * ρ) \ Metric.ball x ρ) := by
    rw [measure_sdiff (Metric.ball_subset_ball (by linarith))
      Metric.isOpen_ball.measurableSet.nullMeasurableSet measure_ball_lt_top.ne,
      Measure.addHaar_ball_of_pos _ x hρ2, Measure.addHaar_ball_of_pos _ x hρ,
      finrank_euclideanSpace, Fintype.card_fin]
    refine ENNReal.le_sub_of_add_le_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      measure_ball_lt_top.ne) ?_
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine mul_le_mul_left ?_ _
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_pow]
    have h2 : (2 : ℝ) ≤ 2 ^ d := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
    nlinarith [pow_pos hρ d]
  calc ENNReal.ofReal ((2 * ρ) ^ (-a)) * volume (Metric.ball x ρ)
      ≤ ENNReal.ofReal ((2 * ρ) ^ (-a)) *
          volume (Metric.ball x (2 * ρ) \ Metric.ball x ρ) := by gcongr
    _ = ∫⁻ y in Metric.ball x (2 * ρ) \ Metric.ball x ρ, ENNReal.ofReal ((2 * ρ) ^ (-a)) :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y in Metric.ball x (2 * ρ) \ Metric.ball x ρ, 1 / edist x y ^ a := by
        refine setLIntegral_mono hk fun y hy => ?_
        have hle : edist x y ≤ ENNReal.ofReal (2 * ρ) := by
          rw [edist_dist, dist_comm]; exact ENNReal.ofReal_le_ofReal (Metric.mem_ball.1 hy.1).le
        calc ENNReal.ofReal ((2 * ρ) ^ (-a)) = 1 / ENNReal.ofReal (2 * ρ) ^ a := by
              rw [ENNReal.ofReal_rpow_of_pos hρ2, one_div, ← ENNReal.ofReal_inv_of_pos
                (by positivity), Real.rpow_neg hρ2.le]
          _ ≤ 1 / edist x y ^ a := ENNReal.div_le_div_left (ENNReal.rpow_le_rpow hle ha) 1
    _ ≤ ∫⁻ y in (Metric.ball x ρ)ᶜ, 1 / edist x y ^ a :=
        lintegral_mono_set fun y hy => hy.2

/-- **Subgoal** (Remark 5.4 sufficient, S4.1 = DNPV Lemma 6.1: for `E` of finite measure,
`∫_{Eᶜ} |x - y|^{-(d+sp)} dy ≥ C |E|^{-sp/d}`). -/
theorem lintegral_compl_kernel_ge {d : ℕ} (hd : 0 < d) {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (x : Rd d) (E : Set (Rd d)), MeasurableSet E → volume E < ⊤ →
      (C : ℝ≥0∞) * volume E ^ (-(s * p / d)) ≤
        ∫⁻ y in Eᶜ, 1 / edist x y ^ ((d : ℝ) + s * p) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hsp : 0 < s * p := mul_pos hs.1 (by linarith)
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have ha : 0 ≤ (d : ℝ) + s * p := by positivity
  have hω0 : volume (Metric.ball (0 : Rd d) 1) ≠ 0 :=
    (Metric.measure_ball_pos _ _ one_pos).ne'
  have hωt : volume (Metric.ball (0 : Rd d) 1) ≠ ⊤ := measure_ball_lt_top.ne
  set w := (volume (Metric.ball (0 : Rd d) 1)).toReal with hwdef
  have hw : 0 < w := ENNReal.toReal_pos hω0 hωt
  have hC : 0 < (2 : ℝ) ^ (-((d : ℝ) + s * p)) * w ^ (s * p / d) * w := by positivity
  refine ⟨Real.toNNReal ((2 : ℝ) ^ (-((d : ℝ) + s * p)) * w ^ (s * p / d) * w),
    Real.toNNReal_pos.2 hC, fun x E hE hEt => ?_⟩
  have hballvol : ∀ ρ : ℝ, 0 < ρ → volume (Metric.ball x ρ) = ENNReal.ofReal (ρ ^ d * w) := by
    intro ρ hρ
    rw [Measure.addHaar_ball_of_pos _ x hρ, finrank_euclideanSpace, Fintype.card_fin, hwdef,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hωt]
  have key : ∀ ρ : ℝ, 0 < ρ → volume E ≤ volume (Metric.ball x ρ) →
      ENNReal.ofReal ((2 : ℝ) ^ (-((d : ℝ) + s * p)) * w * ρ ^ (-(s * p))) ≤
        ∫⁻ y in Eᶜ, 1 / edist x y ^ ((d : ℝ) + s * p) := by
    intro ρ hρ hEρ
    have heq : (2 : ℝ) ^ (-((d : ℝ) + s * p)) * w * ρ ^ (-(s * p)) =
        (2 * ρ) ^ (-((d : ℝ) + s * p)) * (ρ ^ d * w) := by
      rw [Real.mul_rpow (by norm_num) hρ.le, Real.rpow_neg hρ.le, Real.rpow_neg hρ.le,
        Real.rpow_add hρ, Real.rpow_natCast]
      field_simp
    calc ENNReal.ofReal ((2 : ℝ) ^ (-((d : ℝ) + s * p)) * w * ρ ^ (-(s * p)))
        = ENNReal.ofReal ((2 * ρ) ^ (-((d : ℝ) + s * p))) * volume (Metric.ball x ρ) := by
          rw [heq, hballvol ρ hρ, ENNReal.ofReal_mul (by positivity)]
      _ ≤ ∫⁻ y in (Metric.ball x ρ)ᶜ, 1 / edist x y ^ ((d : ℝ) + s * p) :=
          lintegral_compl_ball_ge hd ha x hρ
      _ ≤ _ := lintegral_compl_ball_le_compl ha x hE hEρ
  rcases eq_or_ne (volume E) 0 with h0 | h0
  · have hT : ∫⁻ y in Eᶜ, 1 / edist x y ^ ((d : ℝ) + s * p) = ⊤ := by
      have h1 : Tendsto (fun ρ : ℝ => (2 : ℝ) ^ (-((d : ℝ) + s * p)) * w * ρ ^ (-(s * p)))
          (𝓝[>] 0) atTop :=
        (tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hsp)).const_mul_atTop (by positivity)
      have hlim := ENNReal.tendsto_ofReal_atTop.comp h1
      refine top_le_iff.1 (le_of_tendsto hlim ?_)
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      exact key ρ hρ (by rw [h0]; exact zero_le)
    rw [hT]; exact le_top
  · set V := (volume E).toReal with hVdef
    have hV : 0 < V := ENNReal.toReal_pos h0 hEt.ne
    set ρ := (V / w) ^ (1 / (d : ℝ)) with hρdef
    have hρ : 0 < ρ := by positivity
    have hρd : ρ ^ d = V / w := by
      rw [hρdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hd'.ne', Real.rpow_one]
    have hEρ : volume E = volume (Metric.ball x ρ) := by
      rw [hballvol ρ hρ, hρd, div_mul_cancel₀ _ hw.ne', hVdef, ENNReal.ofReal_toReal hEt.ne]
    refine le_trans (le_of_eq ?_) (key ρ hρ hEρ.le)
    rw [← ENNReal.ofReal_toReal hEt.ne, ← hVdef, ENNReal.ofReal_rpow_of_pos hV]
    rw [show ((Real.toNNReal ((2 : ℝ) ^ (-((d : ℝ) + s * p)) * w ^ (s * p / d) * w) : ℝ≥0) : ℝ≥0∞)
        = ENNReal.ofReal ((2 : ℝ) ^ (-((d : ℝ) + s * p)) * w ^ (s * p / d) * w) from rfl,
      ← ENNReal.ofReal_mul hC.le]
    congr 1
    -- ρ^(-sp) = (V/w)^(-sp/d)
    have hρsp : ρ ^ (-(s * p)) = V ^ (-(s * p / d)) * w ^ (s * p / d) := by
      rw [hρdef, ← Real.rpow_mul (by positivity), Real.div_rpow hV.le hw.le,
        show 1 / (d : ℝ) * -(s * p) = -(s * p / d) by ring, Real.rpow_neg hw.le, div_eq_mul_inv,
        inv_inv]
    rw [hρsp]
    ring

/-- **Subgoal** (Remark 5.4 sufficient, S4.2a: pointwise step of DNPV Lemma 6.2: for `y ≤ x`,
`y^γ ≤ λ^γ x^γ + λ^{-θ} y x^{-θ}` (`γ = 1 - θ`; split on `y < λx`)). -/
theorem tsum_le_of_antitone_step {θ γ : ℝ} (hθ : 0 ≤ θ) (hγ : 0 < γ) (hθγ : γ = 1 + -θ)
    {lam x y : ℝ≥0∞} (hl0 : lam ≠ 0) (hyx : y ≤ x) (hx : x ≠ ⊤) :
    y ^ γ ≤ lam ^ γ * x ^ γ + lam ^ (-θ) * (if x = 0 then 0 else y * x ^ (-θ)) := by
  by_cases hx0 : x = 0
  · have : y = 0 := le_antisymm (hx0 ▸ hyx) bot_le
    simp [this, ENNReal.zero_rpow_of_pos hγ]
  simp only [hx0, ↓reduceIte]
  by_cases hy : y < lam * x
  · calc y ^ γ ≤ (lam * x) ^ γ := ENNReal.rpow_le_rpow hy.le hγ.le
      _ = lam ^ γ * x ^ γ := ENNReal.mul_rpow_of_nonneg _ _ hγ.le
      _ ≤ _ := le_self_add
  · push Not at hy
    have hlx : lam * x ≠ 0 := mul_ne_zero hl0 hx0
    have hy0 : y ≠ 0 := fun h => hlx (le_antisymm (h ▸ hy) bot_le)
    have hyt : y ≠ ⊤ := ne_top_of_le_ne_top hx hyx
    have e : y ^ γ = y * y ^ (-θ) := by
      rw [hθγ, ENNReal.rpow_add _ _ hy0 hyt, ENNReal.rpow_one]
    have h2 : y ^ (-θ) ≤ (lam * x) ^ (-θ) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow hy hθ)
    calc y ^ γ = y * y ^ (-θ) := e
      _ ≤ y * (lam * x) ^ (-θ) := by gcongr
      _ = lam ^ (-θ) * (y * x ^ (-θ)) := by
        rw [ENNReal.mul_rpow_of_ne_zero hl0 hx0]; ring
      _ ≤ _ := le_add_self

/-- **Subgoal** (Remark 5.4 sufficient, S4.2b: index shift
`∑_k f_k T^k = T ∑_k f_{k+1} T^k` over `ℤ`). -/
theorem tsum_zpow_shift (f : ℤ → ℝ≥0∞) {t : ℝ≥0∞} (ht0 : t ≠ 0) (htt : t ≠ ⊤) :
    ∑' k : ℤ, f k * t ^ k = t * ∑' k : ℤ, f (k + 1) * t ^ k := by
  rw [← ENNReal.tsum_mul_left, ← (Equiv.addRight (1 : ℤ)).tsum_eq]
  congr 1
  funext k
  simp only [Equiv.coe_addRight]
  rw [ENNReal.zpow_add ht0 htt, zpow_one]
  ring

/-- **Subgoal** (Remark 5.4 sufficient, S4.2c: `∑_k a_k^γ T^k < ∞` for bounded `a`
vanishing for `k ≥ N`, `γ > 0`, `T > 1` (geometric tail)). -/
theorem tsum_rpow_zpow_lt_top {γ : ℝ} (hγ : 0 < γ) {T : ℝ} (hT : 1 < T) (N : ℤ)
    (x : ℤ → ℝ≥0∞) (M : ℝ≥0) (hM : ∀ k, x k ≤ M) (hN : ∀ k, N ≤ k → x k = 0) :
    ∑' k : ℤ, x k ^ γ * ENNReal.ofReal T ^ k < ⊤ := by
  set t := ENNReal.ofReal T
  have ht1 : 1 < t := by simpa [t] using hT
  have ht0 : t ≠ 0 := (zero_lt_one.trans ht1).ne'
  have htt : t ≠ ⊤ := ENNReal.ofReal_ne_top
  set g : ℕ → ℤ := fun m => N - 1 - m
  have hg : Function.Injective g := fun m n h => by simp only [g] at h; omega
  have hsupp : Function.support (fun k : ℤ => x k ^ γ * t ^ k) ⊆ range g := by
    intro k hk
    have hk' : x k ≠ 0 := by
      intro h0; apply hk
      simp [h0, ENNReal.zero_rpow_of_pos hγ]
    have hkN : k < N := by by_contra h; exact hk' (hN k (not_lt.1 h))
    exact ⟨(N - 1 - k).toNat, by simp only [g]; omega⟩
  rw [← hg.tsum_eq hsupp]
  have hb : ∀ m : ℕ, x (g m) ^ γ * t ^ (g m) ≤ ((M : ℝ≥0∞) ^ γ * t ^ (N - 1)) * t⁻¹ ^ m := by
    intro m
    have : t ^ (g m) = t ^ (N - 1) * t⁻¹ ^ m := by
      simp only [g]
      rw [sub_eq_add_neg (N - 1), ENNReal.zpow_add ht0 htt, ENNReal.zpow_neg,
        zpow_natCast, ENNReal.inv_pow]
    rw [this, ← mul_assoc]
    gcongr
    exact hM _
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hb) ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ ?_) ?_
  · exact (ENNReal.rpow_ne_top_of_nonneg hγ.le ENNReal.coe_ne_top).lt_top
  · exact (ENNReal.zpow_lt_top ht0 htt _)
  · rw [ENNReal.inv_lt_top, tsub_pos_iff_lt, ENNReal.inv_lt_one]; exact ht1

/-- **Subgoal** (Remark 5.4 sufficient, S4.2 = DNPV Lemma 6.2: for a bounded nonincreasing
`a_k ≥ 0` vanishing for `k ≥ N`,
`∑_k a_k^{(d-sp)/d} T^k ≤ C ∑_{a_k ≠ 0} a_{k+1} a_k^{-sp/d} T^k`, `C` independent of `N`). -/
theorem tsum_le_of_antitone {d : ℕ} (hd : 0 < d) {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hp : 1 ≤ p) (hsp : s * p < d) {T : ℝ} (hT : 1 < T) :
    ∃ C : ℝ≥0, ∀ (N : ℤ) (a : ℤ → ℝ≥0), Antitone a → (∃ M : ℝ≥0, ∀ k, a k ≤ M) →
      (∀ k, N ≤ k → a k = 0) →
      ∑' k : ℤ, (a k : ℝ≥0∞) ^ (((d : ℝ) - s * p) / d) * ENNReal.ofReal T ^ k ≤
        C * ∑' k : ℤ, (if a k = 0 then 0 else
          (a (k + 1) : ℝ≥0∞) * (a k : ℝ≥0∞) ^ (-(s * p / d)) * ENNReal.ofReal T ^ k) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hθ : 0 ≤ s * p / d := div_nonneg (mul_nonneg hs.1.le (by linarith)) hd'.le
  have hγ : 0 < ((d : ℝ) - s * p) / d := div_pos (by linarith) hd'
  have hθγ : ((d : ℝ) - s * p) / d = 1 + -(s * p / d) := by field_simp; ring
  set γ := ((d : ℝ) - s * p) / d with hγdef
  set θ := s * p / d with hθdef
  set t := ENNReal.ofReal T with htdef
  have ht1 : 1 < t := by simpa [t] using hT
  have ht0 : t ≠ 0 := (zero_lt_one.trans ht1).ne'
  have htt : t ≠ ⊤ := ENNReal.ofReal_ne_top
  set lamR : ℝ := (2 * T) ^ (-1 / γ) with hlamR_def
  have hlamR : 0 < lamR := Real.rpow_pos_of_pos (by linarith) _
  set lam := ENNReal.ofReal lamR with hlam_def
  have hl0 : lam ≠ 0 := (ENNReal.ofReal_pos.2 hlamR).ne'
  have hlg : t * lam ^ γ = 2⁻¹ := by
    rw [hlam_def, ENNReal.ofReal_rpow_of_pos hlamR, hlamR_def, ← Real.rpow_mul (by linarith),
      show -1 / γ * γ = -1 by field_simp, Real.rpow_neg_one, htdef,
      ← ENNReal.ofReal_mul (by linarith), show T * (2 * T)⁻¹ = 2⁻¹ by field_simp,
      ENNReal.ofReal_inv_of_pos two_pos]
    simp
  set K := t * lam ^ (-θ) with hKdef
  have hK : K ≠ ⊤ := by
    refine ENNReal.mul_ne_top htt ?_
    rw [ENNReal.rpow_neg]
    exact ENNReal.inv_ne_top.2 (ENNReal.rpow_pos (pos_iff_ne_zero.2 hl0)
      ENNReal.ofReal_ne_top).ne'
  refine ⟨(2 * K).toNNReal, fun N a ha hM hN => ?_⟩
  obtain ⟨M, hM⟩ := hM
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hK)]
  set R := ∑' k : ℤ, (if a k = 0 then 0 else
    (a (k + 1) : ℝ≥0∞) * (a k : ℝ≥0∞) ^ (-θ) * t ^ k) with hR
  set S := ∑' k : ℤ, (a k : ℝ≥0∞) ^ γ * t ^ k with hSdef
  have hS : S < ⊤ := tsum_rpow_zpow_lt_top hγ hT N (fun k => (a k : ℝ≥0∞)) M
    (fun k => ENNReal.coe_le_coe.2 (hM k)) (fun k hk => by simp [hN k hk])
  have hstep : S ≤ 2⁻¹ * S + K * R := by
    calc S = t * ∑' k : ℤ, (a (k + 1) : ℝ≥0∞) ^ γ * t ^ k :=
          tsum_zpow_shift (fun k => (a k : ℝ≥0∞) ^ γ) ht0 htt
      _ ≤ t * ∑' k : ℤ, (lam ^ γ * ((a k : ℝ≥0∞) ^ γ * t ^ k) + lam ^ (-θ) *
          (if a k = 0 then 0 else (a (k + 1) : ℝ≥0∞) * (a k : ℝ≥0∞) ^ (-θ) * t ^ k)) := by
        gcongr with k
        have h1 := tsum_le_of_antitone_step hθ hγ hθγ hl0 (x := (a k : ℝ≥0∞))
          (y := (a (k + 1) : ℝ≥0∞))
          (ENNReal.coe_le_coe.2 (ha (by omega))) ENNReal.coe_ne_top
        calc (a (k + 1) : ℝ≥0∞) ^ γ * t ^ k ≤ (lam ^ γ * (a k : ℝ≥0∞) ^ γ + lam ^ (-θ) *
              (if (a k : ℝ≥0∞) = 0 then 0 else (a (k + 1) : ℝ≥0∞) * (a k : ℝ≥0∞) ^ (-θ))) *
              t ^ k := by gcongr
          _ = _ := by
            by_cases h0 : a k = 0
            · simp [h0]; ring
            · simp [h0]; ring
      _ = t * lam ^ γ * S + K * R := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, mul_add]; ring
      _ = 2⁻¹ * S + K * R := by rw [hlg]
  have hhalf : 2⁻¹ * S ≠ ⊤ := ENNReal.mul_ne_top (by simp) hS.ne
  have h2 : 2⁻¹ * S ≤ K * R := by
    refine ENNReal.le_of_add_le_add_left hhalf ?_
    rw [← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
      one_mul]
    exact hstep
  calc S = 2 * (2⁻¹ * S) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * (K * R) := by gcongr
    _ = 2 * K * R := by ring

/-- **Subgoal** (Remark 5.4 sufficient, S4.3a, DNPV Lemma 6.3 layer-cake bound): with the
dyadic level sets `A_k = {|f| > 2^k}`, `∫ |f|^q ≤ ∑_k 2^{(k+1)q} |A_k|`. -/
theorem lintegral_rpow_le_tsum_level {d : ℕ} {q : ℝ} (hq : 0 < q) (f : Rd d → ℝ)
    (hf : Measurable f) :
    ∫⁻ x, ‖f x‖ₑ ^ q ≤
      ∑' k : ℤ, ENNReal.ofReal (2 ^ q) ^ (k + 1) * volume {x | (2 : ℝ) ^ k < |f x|} := by
  have hA : ∀ k : ℤ, MeasurableSet {x | (2 : ℝ) ^ k < |f x|} := fun k =>
    measurableSet_lt measurable_const hf.abs
  calc ∫⁻ x, ‖f x‖ₑ ^ q
      ≤ ∫⁻ x, ∑' k : ℤ, {x | (2 : ℝ) ^ k < |f x|}.indicator
          (fun _ => ENNReal.ofReal (2 ^ q) ^ (k + 1)) x := by
        refine lintegral_mono fun x => ?_
        rcases eq_or_ne (f x) 0 with h0 | h0
        · rw [h0, enorm_zero, ENNReal.zero_rpow_of_pos hq]; exact bot_le
        have hpos : 0 < |f x| := abs_pos.2 h0
        set k : ℤ := ⌈Real.logb 2 |f x|⌉ - 1 with hk
        have hlt : (2 : ℝ) ^ k < |f x| := by
          have h1 : (k : ℝ) < Real.logb 2 |f x| := by
            have := Int.ceil_lt_add_one (Real.logb 2 |f x|)
            rw [hk]; push_cast; linarith
          rw [← Real.rpow_intCast]
          exact (Real.lt_logb_iff_rpow_lt (by norm_num) hpos).1 h1
        have hle : |f x| ≤ (2 : ℝ) ^ (k + 1) := by
          have h1 : Real.logb 2 |f x| ≤ ((k + 1 : ℤ) : ℝ) := by
            rw [hk]; push_cast; simpa using Int.le_ceil (Real.logb 2 |f x|)
          rw [← Real.rpow_intCast]
          exact (Real.logb_le_iff_le_rpow (by norm_num) hpos).1 h1
        refine le_trans ?_ (ENNReal.le_tsum k)
        rw [indicator_of_mem (show x ∈ {x | (2 : ℝ) ^ k < |f x|} from hlt),
          Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
        have h2 : ENNReal.ofReal (2 ^ q) ^ (k + 1) = ENNReal.ofReal ((2 ^ q) ^ (k + 1)) := by
          rw [ENNReal.ofReal, ENNReal.ofReal, ← ENNReal.coe_zpow (by positivity),
            Real.toNNReal_zpow (by positivity)]
        rw [h2]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |f x| ^ q ≤ ((2 : ℝ) ^ (k + 1)) ^ q :=
              Real.rpow_le_rpow (abs_nonneg _) hle hq.le
          _ = (2 ^ q) ^ (k + 1) := by
              rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_mul (by norm_num), mul_comm]
    _ = ∑' k : ℤ, ENNReal.ofReal (2 ^ q) ^ (k + 1) * volume {x | (2 : ℝ) ^ k < |f x|} := by
        rw [lintegral_tsum fun k => (measurable_const.indicator (hA k)).aemeasurable]
        exact tsum_congr fun k => by rw [lintegral_indicator_const (hA k)]


/-- **Subgoal** (Remark 5.4 sufficient, S4.3b, concavity in DNPV Lemma 6.3): for
`0 < γ ≤ 1`, `(∑ a_i)^γ ≤ ∑ a_i^γ`. -/
theorem rpow_tsum_le_tsum_rpow {ι : Type*} (a : ι → ℝ≥0∞) {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) :
    (∑' i, a i) ^ γ ≤ ∑' i, a i ^ γ := by
  have hfin : ∀ s : Finset ι, (∑ i ∈ s, a i) ^ γ ≤ ∑ i ∈ s, a i ^ γ := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp [ENNReal.zero_rpow_of_pos h0]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (ENNReal.rpow_add_le_add_rpow _ _ h0.le h1).trans (add_le_add le_rfl ih)
  have hγ : γ * γ⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  rw [← ENNReal.rpow_le_rpow_iff (inv_pos.2 h0), ← ENNReal.rpow_mul, hγ, ENNReal.rpow_one,
    ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  rw [← ENNReal.rpow_le_rpow_iff h0, ← ENNReal.rpow_mul, inv_mul_cancel₀ h0.ne',
    ENNReal.rpow_one]
  exact (hfin s).trans (ENNReal.sum_le_tsum s)


/-- **Subgoal** (Remark 5.4 sufficient, S4.3c, DNPV Lemma 6.3 lower bound): with
`A_k = {|f| > 2^k}`, `D_i = A_i \ A_{i+1}`: `|f(x) - f(y)| ≥ 2^{i-1}` for `x ∈ D_i`,
`y ∉ A_{i-1}`, so by Lemma 6.1
`C ∑_i 2^{(i-1)p} |D_i| |A_{i-1}|^{-sp/d} ≤ ∫∫ |f(x) - f(y)|^p / |x - y|^{d+sp}`. -/
theorem gagliardo_ge_tsum_level {d : ℕ} (hd : 0 < d) {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : Rd d → ℝ, Measurable f →
      (∀ k : ℤ, volume {x | (2 : ℝ) ^ k < |f x|} < ⊤) →
      (C : ℝ≥0∞) * ∑' i : ℤ, ENNReal.ofReal (2 ^ p) ^ (i - 1) *
          volume ({x | (2 : ℝ) ^ i < |f x|} \ {x | (2 : ℝ) ^ (i + 1) < |f x|}) *
          volume {x | (2 : ℝ) ^ (i - 1) < |f x|} ^ (-(s * p / d)) ≤
        ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p / edist x y ^ (s * p + d) := by
  obtain ⟨C, hC0, hC⟩ := lintegral_compl_kernel_ge hd hs hp
  refine ⟨C, hC0, fun f hf hfin => ?_⟩
  have hp0 : 0 < p := by linarith
  set A : ℤ → Set (Rd d) := fun k => {x | (2 : ℝ) ^ k < |f x|} with hAdef
  have hAm : ∀ k, MeasurableSet (A k) := fun k => measurableSet_lt measurable_const hf.abs
  set D : ℤ → Set (Rd d) := fun i => A i \ A (i + 1) with hDdef
  have hDm : ∀ i, MeasurableSet (D i) := fun i => (hAm i).diff (hAm (i + 1))
  have hdisj : Pairwise (Function.onFun Disjoint D) := by
    refine (pairwise_disjoint_on D).2 fun i j hij => Set.disjoint_left.2 fun x hxi hxj => ?_
    have h1 : |f x| ≤ (2 : ℝ) ^ (i + 1) := not_lt.1 hxi.2
    have h2 : (2 : ℝ) ^ j < |f x| := hxj.1
    have h3 : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  set G : Rd d → Rd d → ℝ≥0∞ := fun x y => ‖f x - f y‖ₑ ^ p / edist x y ^ (s * p + d)
    with hGdef
  have hcz : ∀ n : ℤ, ENNReal.ofReal (2 ^ p) ^ n = ENNReal.ofReal (((2 : ℝ) ^ n) ^ p) := by
    intro n
    rw [ENNReal.ofReal, ENNReal.ofReal, ← ENNReal.coe_zpow (by positivity),
      ← Real.toNNReal_zpow (by positivity), ← Real.rpow_intCast, ← Real.rpow_intCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
  have hct : ∀ n : ℤ, ENNReal.ofReal (2 ^ p) ^ n ≠ ⊤ := fun n => by
    rw [hcz]; exact ENNReal.ofReal_ne_top
  have key : ∀ i : ℤ, ∀ x ∈ D i, ENNReal.ofReal (2 ^ p) ^ (i - 1) *
      ((C : ℝ≥0∞) * volume (A (i - 1)) ^ (-(s * p / d))) ≤ ∫⁻ y, G x y := by
    intro i x hx
    have hx1 : (2 : ℝ) ^ i < |f x| := hx.1
    calc ENNReal.ofReal (2 ^ p) ^ (i - 1) * ((C : ℝ≥0∞) * volume (A (i - 1)) ^ (-(s * p / d)))
        ≤ ENNReal.ofReal (2 ^ p) ^ (i - 1) *
            ∫⁻ y in (A (i - 1))ᶜ, 1 / edist x y ^ ((d : ℝ) + s * p) := by
          gcongr; exact hC x _ (hAm _) (hfin _)
      _ = ∫⁻ y in (A (i - 1))ᶜ, ENNReal.ofReal (2 ^ p) ^ (i - 1) *
            (1 / edist x y ^ ((d : ℝ) + s * p)) := (lintegral_const_mul' _ _ (hct _)).symm
      _ ≤ ∫⁻ y in (A (i - 1))ᶜ, G x y := by
          refine setLIntegral_mono' (hAm _).compl fun y hy => ?_
          have hy1 : |f y| ≤ (2 : ℝ) ^ (i - 1) := not_lt.1 hy
          have h2 : (2 : ℝ) ^ i = 2 * 2 ^ (i - 1) := by
            rw [zpow_sub_one₀ two_ne_zero]; ring
          have hge : (2 : ℝ) ^ (i - 1) ≤ |f x - f y| := by
            have := abs_sub_abs_le_abs_sub (f x) (f y)
            linarith
          rw [mul_one_div, hGdef, add_comm ((d : ℝ)) (s * p)]
          refine ENNReal.div_le_div_right ?_ _
          rw [hcz, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hge hp0.le)
      _ ≤ ∫⁻ y, G x y := setLIntegral_le_lintegral _ _
  calc (C : ℝ≥0∞) * ∑' i : ℤ, ENNReal.ofReal (2 ^ p) ^ (i - 1) * volume (D i) *
        volume (A (i - 1)) ^ (-(s * p / d))
      = ∑' i : ℤ, ∫⁻ x in D i, ENNReal.ofReal (2 ^ p) ^ (i - 1) *
          ((C : ℝ≥0∞) * volume (A (i - 1)) ^ (-(s * p / d))) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun i => ?_
        rw [setLIntegral_const]; ring
    _ ≤ ∑' i : ℤ, ∫⁻ x in D i, ∫⁻ y, G x y :=
        ENNReal.tsum_le_tsum fun i => setLIntegral_mono' (hDm i) (key i)
    _ = ∫⁻ x in ⋃ i, D i, ∫⁻ y, G x y := (lintegral_iUnion hDm hdisj _).symm
    _ ≤ ∫⁻ x, ∫⁻ y, G x y := setLIntegral_le_lintegral _ _


/-- **Subgoal** (Remark 5.4 sufficient, S4.3d, DNPV Lemma 6.3 summation by parts): if `a` is
nonincreasing and `a_{k+1} ≤ ∑_{l ≥ k+1} d_l`, then
`∑_{a_k ≠ 0} a_{k+1} a_k^{-θ} T^k ≤ (1 - T⁻¹)⁻¹ ∑_l T^{l-1} d_l a_{l-1}^{-θ}`. -/
theorem tsum_level_shift_le {θ : ℝ} (hθ : 0 ≤ θ) {T : ℝ} (hT : 1 < T) (a : ℤ → ℝ≥0)
    (ha : Antitone a) (dd : ℤ → ℝ≥0∞)
    (hsum : ∀ k, (a (k + 1) : ℝ≥0∞) ≤ ∑' l, if k + 1 ≤ l then dd l else 0) :
    ∑' k : ℤ, (if a k = 0 then 0 else
        (a (k + 1) : ℝ≥0∞) * (a k : ℝ≥0∞) ^ (-θ) * ENNReal.ofReal T ^ k) ≤
      (1 - (ENNReal.ofReal T)⁻¹)⁻¹ *
        ∑' l : ℤ, ENNReal.ofReal T ^ (l - 1) * dd l * (a (l - 1) : ℝ≥0∞) ^ (-θ) := by
  set τ := ENNReal.ofReal T with hτ
  have hτ0 : τ ≠ 0 := by rw [hτ]; exact ENNReal.ofReal_ne_zero_iff.2 (by linarith)
  have hτt : τ ≠ ⊤ := ENNReal.ofReal_ne_top
  set b : ℤ → ℝ≥0∞ := fun k => if a k = 0 then 0 else (a k : ℝ≥0∞) ^ (-θ) * τ ^ k with hb
  -- geometric sum over `k ≤ m`
  have hgeo : ∀ m : ℤ, ∑' k : ℤ, (if k ≤ m then τ ^ k else 0) = τ ^ m * (1 - τ⁻¹)⁻¹ := by
    intro m
    have hinj : Function.Injective fun j : ℕ => m - (j : ℤ) := fun i j h => by
      simp only at h; omega
    rw [← hinj.tsum_eq (f := fun k : ℤ => if k ≤ m then τ ^ k else 0) (fun k hk => by
      have : k ≤ m := by by_contra h; exact hk (by simp only [h, ↓reduceIte])
      exact ⟨(m - k).toNat, by simp only; omega⟩)]
    rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [ite_eq_left (by omega), sub_eq_add_neg, ENNReal.zpow_add hτ0 hτt, ENNReal.zpow_neg,
      zpow_natCast, ENNReal.inv_pow]
  have hb_le : ∀ l k : ℤ, k ≤ l - 1 → b k ≤ (a (l - 1) : ℝ≥0∞) ^ (-θ) * τ ^ k := by
    intro l k hk
    simp only [hb]
    split_ifs with h0
    · exact bot_le
    gcongr ?_ * τ ^ k
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (by exact_mod_cast ha hk) hθ)
  calc ∑' k : ℤ, (if a k = 0 then 0 else
        (a (k + 1) : ℝ≥0∞) * (a k : ℝ≥0∞) ^ (-θ) * τ ^ k)
      ≤ ∑' k : ℤ, ∑' l : ℤ, (if k + 1 ≤ l then dd l * b k else 0) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        have : ∑' l : ℤ, (if k + 1 ≤ l then dd l * b k else 0) =
            (∑' l : ℤ, if k + 1 ≤ l then dd l else 0) * b k := by
          rw [← ENNReal.tsum_mul_right]
          exact tsum_congr fun l => by split_ifs <;> simp
        rw [this]
        simp only [hb]
        split_ifs with h0
        · exact bot_le
        rw [mul_assoc]
        exact mul_le_mul_left (hsum k) _
    _ = ∑' l : ℤ, ∑' k : ℤ, (if k + 1 ≤ l then dd l * b k else 0) := ENNReal.tsum_comm
    _ ≤ ∑' l : ℤ, dd l * ((a (l - 1) : ℝ≥0∞) ^ (-θ) * (τ ^ (l - 1) * (1 - τ⁻¹)⁻¹)) := by
        refine ENNReal.tsum_le_tsum fun l => ?_
        rw [← hgeo, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun k => ?_
        by_cases hk : k + 1 ≤ l
        · rw [ite_eq_left hk, ite_eq_left (by omega)]
          gcongr
          exact hb_le l k (by omega)
        · rw [ite_eq_right hk]; exact bot_le
    _ = (1 - τ⁻¹)⁻¹ * ∑' l : ℤ, τ ^ (l - 1) * dd l * (a (l - 1) : ℝ≥0∞) ^ (-θ) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun l => by ring


/-- **Subgoal** (Remark 5.4 sufficient, S4.3 = DNPV Lemma 6.3: for bounded compactly supported
`f`, `‖f‖_{p*}^p ≤ C ∫∫ |f(x) - f(y)|^p / |x - y|^{d+sp}`, `p* = dp/(d - sp)`). -/
theorem eLpNorm_rpow_le_gagliardo_of_bounded {d : ℕ} (hd : 0 < d) {s p : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hp : 1 ≤ p) (hsp : s * p < d) :
    ∃ C : ℝ≥0, ∀ f : Rd d → ℝ, Measurable f → HasCompactSupport f → (∃ M, ∀ x, |f x| ≤ M) →
      eLpNorm f (ENNReal.ofReal (d * p / (d - s * p))) volume ^ p ≤
        C * ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p / edist x y ^ (s * p + d) := by
  have hp0 : 0 < p := by linarith
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hsp0 : 0 < s * p := mul_pos hs.1 hp0
  set q : ℝ := d * p / (d - s * p) with hqdef
  have hq0 : 0 < q := div_pos (by positivity) (by linarith)
  set γ : ℝ := ((d : ℝ) - s * p) / d with hγdef
  set θ : ℝ := s * p / d with hθdef
  have hγ0 : 0 < γ := div_pos (by linarith) hd'
  have hγ1 : γ ≤ 1 := by rw [hγdef, div_le_one hd']; linarith
  have hθ0 : 0 ≤ θ := by positivity
  have hdsp : (d : ℝ) - s * p ≠ 0 := by linarith
  have hqγ : q * γ = p := by
    rw [hqdef, hγdef]; field_simp; exact div_self (by linarith)
  have hpq : 1 / q * p = γ := by rw [hqdef, hγdef]; field_simp
  set T : ℝ := 2 ^ p with hTdef
  have hT : 1 < T := Real.one_lt_rpow (by norm_num) hp0
  set τ := ENNReal.ofReal T with hτ
  have hτ0 : τ ≠ 0 := by rw [hτ]; exact ENNReal.ofReal_ne_zero_iff.2 (by linarith)
  have hτt : τ ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨C1, hC1pos, hC1⟩ := gagliardo_ge_tsum_level hd hs hp
  obtain ⟨C2, hC2⟩ := tsum_le_of_antitone hd hs hp hsp hT
  have hgt : (1 - τ⁻¹)⁻¹ ≠ ⊤ := by
    rw [ENNReal.inv_ne_top, ne_eq, tsub_eq_zero_iff_le, not_le, ENNReal.inv_lt_one, hτ,
      ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hT
  have hC1t : ((C1 : ℝ≥0∞))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast hC1pos.ne')
  refine ⟨(τ * C2 * (1 - τ⁻¹)⁻¹ * (C1 : ℝ≥0∞)⁻¹).toNNReal, fun f hf hfc hfb => ?_⟩
  rw [ENNReal.coe_toNNReal (by
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hτt ENNReal.coe_ne_top)
      hgt) hC1t)]
  set A : ℤ → Set (Rd d) := fun k => {x | (2 : ℝ) ^ k < |f x|} with hAdef
  have hAm : ∀ k, MeasurableSet (A k) := fun k => measurableSet_lt measurable_const hf.abs
  have hAsupp : ∀ k, A k ⊆ tsupport f := fun k x hx => by
    refine subset_tsupport f ?_
    intro h0
    have hx' : (2 : ℝ) ^ k < |f x| := hx
    rw [h0, abs_zero] at hx'
    exact absurd hx' (not_lt.2 (zpow_pos (by norm_num : (0 : ℝ) < 2) k).le)
  have hsuppt : volume (tsupport f) < ⊤ := hfc.isCompact.measure_lt_top
  have hAfin : ∀ k, volume (A k) < ⊤ := fun k => (measure_mono (hAsupp k)).trans_lt hsuppt
  set a : ℤ → ℝ≥0 := fun k => (volume (A k)).toNNReal with hadef
  have hacoe : ∀ k, (a k : ℝ≥0∞) = volume (A k) := fun k => ENNReal.coe_toNNReal (hAfin k).ne
  have hanti : Antitone a := by
    intro k l hkl
    refine ENNReal.toNNReal_mono (hAfin k).ne (measure_mono fun x hx => ?_)
    have hx' : (2 : ℝ) ^ l < |f x| := hx
    exact lt_of_le_of_lt (zpow_le_zpow_right₀ (by norm_num) hkl) hx'
  obtain ⟨M, hM⟩ := hfb
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 2)
  have hzero : ∀ k : ℤ, (n : ℤ) ≤ k → a k = 0 := by
    intro k hk
    have : A k = ∅ := by
      ext x
      refine ⟨fun hx => ?_, fun h => h.elim⟩
      have hx' : (2 : ℝ) ^ k < |f x| := hx
      have h1 : (2 : ℝ) ^ (n : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) hk
      rw [zpow_natCast] at h1
      linarith [hM x]
    simp [hadef, this]
  have hbdd : ∃ B : ℝ≥0, ∀ k, a k ≤ B :=
    ⟨(volume (tsupport f)).toNNReal, fun k =>
      ENNReal.toNNReal_mono hsuppt.ne (measure_mono (hAsupp k))⟩
  -- level-set covering for S4.3d
  have hsum : ∀ k : ℤ, (a (k + 1) : ℝ≥0∞) ≤ ∑' l : ℤ,
      if k + 1 ≤ l then volume (A l \ A (l + 1)) else 0 := by
    intro k
    rw [hacoe]
    calc volume (A (k + 1))
        ≤ volume (⋃ l : ℤ, if k + 1 ≤ l then A l \ A (l + 1) else ∅) := by
          refine measure_mono fun x hx => ?_
          have hx' : (2 : ℝ) ^ (k + 1) < |f x| := hx
          have hpos : 0 < |f x| := lt_trans (zpow_pos (by norm_num) _) hx'
          set l : ℤ := ⌈Real.logb 2 |f x|⌉ - 1 with hl
          have hlt : (2 : ℝ) ^ l < |f x| := by
            have h1 : (l : ℝ) < Real.logb 2 |f x| := by
              have := Int.ceil_lt_add_one (Real.logb 2 |f x|)
              rw [hl]; push_cast; linarith
            rw [← Real.rpow_intCast]
            exact (Real.lt_logb_iff_rpow_lt (by norm_num) hpos).1 h1
          have hle : |f x| ≤ (2 : ℝ) ^ (l + 1) := by
            have h1 : Real.logb 2 |f x| ≤ ((l + 1 : ℤ) : ℝ) := by
              rw [hl]; push_cast; simpa using Int.le_ceil (Real.logb 2 |f x|)
            rw [← Real.rpow_intCast]
            exact (Real.logb_le_iff_le_rpow (by norm_num) hpos).1 h1
          have hkl : k + 1 ≤ l := by
            by_contra h
            have : (2 : ℝ) ^ (l + 1) ≤ 2 ^ (k + 1) :=
              zpow_le_zpow_right₀ (by norm_num) (by omega)
            linarith
          refine mem_iUnion.2 ⟨l, ?_⟩
          rw [ite_eq_left hkl]
          exact ⟨hlt, not_lt.2 hle⟩
      _ ≤ ∑' l : ℤ, volume (if k + 1 ≤ l then A l \ A (l + 1) else ∅) := measure_iUnion_le _
      _ = ∑' l : ℤ, if k + 1 ≤ l then volume (A l \ A (l + 1)) else 0 :=
          tsum_congr fun l => by split_ifs <;> simp
  have hS3 := tsum_level_shift_le hθ0 hT a hanti (fun l => volume (A l \ A (l + 1))) hsum
  have hS1 := hC1 f hf hAfin
  have hS2 := hC2 n a hanti hbdd hzero
  -- the `L^q` norm through the level sets
  have hcz : ∀ (r : ℝ), 0 < r → ∀ m : ℤ,
      ENNReal.ofReal (2 ^ r) ^ m = ENNReal.ofReal (((2 : ℝ) ^ m) ^ r) := by
    intro r hr m
    rw [ENNReal.ofReal, ENNReal.ofReal, ← ENNReal.coe_zpow (by positivity),
      ← Real.toNNReal_zpow (by positivity), ← Real.rpow_intCast, ← Real.rpow_intCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
  have hterm : ∀ k : ℤ, (ENNReal.ofReal (2 ^ q) ^ (k + 1) * volume (A k)) ^ γ =
      τ * ((a k : ℝ≥0∞) ^ γ * τ ^ k) := by
    intro k
    rw [ENNReal.mul_rpow_of_nonneg _ _ hγ0.le, hcz q hq0, ENNReal.ofReal_rpow_of_nonneg
      (by positivity) hγ0.le, ← Real.rpow_mul (by positivity), hqγ, ← hcz p hp0, hacoe,
      ENNReal.zpow_add hτ0 hτt, zpow_one]
    ring
  have hnorm : eLpNorm f (ENNReal.ofReal q) volume ^ p =
      (∫⁻ x, ‖f x‖ₑ ^ q) ^ γ := by
    rw [eLpNorm_eq_eLpNorm' (by simpa using hq0) ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable, eLpNorm', ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul, hpq]
  have hshift : (∑' l : ℤ, τ ^ (l - 1) * volume (A l \ A (l + 1)) *
      (a (l - 1) : ℝ≥0∞) ^ (-θ)) ≤ (C1 : ℝ≥0∞)⁻¹ *
        ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p / edist x y ^ (s * p + d) := by
    calc (∑' l : ℤ, τ ^ (l - 1) * volume (A l \ A (l + 1)) * (a (l - 1) : ℝ≥0∞) ^ (-θ))
        = (C1 : ℝ≥0∞)⁻¹ * ((C1 : ℝ≥0∞) * ∑' l : ℤ, τ ^ (l - 1) * volume (A l \ A (l + 1)) *
            (a (l - 1) : ℝ≥0∞) ^ (-θ)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hC1pos.ne')
            ENNReal.coe_ne_top, one_mul]
      _ ≤ _ := by
          gcongr
          simpa only [hacoe] using hS1
  calc eLpNorm f (ENNReal.ofReal q) volume ^ p
      = (∫⁻ x, ‖f x‖ₑ ^ q) ^ γ := hnorm
    _ ≤ (∑' k : ℤ, ENNReal.ofReal (2 ^ q) ^ (k + 1) * volume (A k)) ^ γ :=
        ENNReal.rpow_le_rpow (lintegral_rpow_le_tsum_level hq0 f hf) hγ0.le
    _ ≤ ∑' k : ℤ, (ENNReal.ofReal (2 ^ q) ^ (k + 1) * volume (A k)) ^ γ :=
        rpow_tsum_le_tsum_rpow _ hγ0 hγ1
    _ = τ * ∑' k : ℤ, (a k : ℝ≥0∞) ^ γ * τ ^ k := by
        rw [← ENNReal.tsum_mul_left]; exact tsum_congr hterm
    _ ≤ τ * (C2 * ∑' k : ℤ, (if a k = 0 then 0 else
          (a (k + 1) : ℝ≥0∞) * (a k : ℝ≥0∞) ^ (-θ) * τ ^ k)) := by
        gcongr
    _ ≤ τ * (C2 * ((1 - τ⁻¹)⁻¹ * ∑' l : ℤ, τ ^ (l - 1) * volume (A l \ A (l + 1)) *
          (a (l - 1) : ℝ≥0∞) ^ (-θ))) := by
        gcongr
    _ ≤ τ * (C2 * ((1 - τ⁻¹)⁻¹ * ((C1 : ℝ≥0∞)⁻¹ *
          ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p / edist x y ^ (s * p + d)))) := by
        gcongr
    _ = τ * C2 * (1 - τ⁻¹)⁻¹ * (C1 : ℝ≥0∞)⁻¹ *
          ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p / edist x y ^ (s * p + d) := by ring

/-- **Subgoal** (Remark 5.4 sufficient, S4.4: truncation `max (min u M) (-M)` does not increase
the Gagliardo seminorm). -/
theorem gagliardo_clamp_le {d : ℕ} {s p : ℝ} (hp : 0 < p) (u : Rd d → ℝ) (M : ℝ) :
    (∫⁻ x, ∫⁻ y, ‖max (min (u x) M) (-M) - max (min (u y) M) (-M)‖ₑ ^ p /
        edist x y ^ (s * p + d)) ≤
      ∫⁻ x, ∫⁻ y, ‖u x - u y‖ₑ ^ p / edist x y ^ (s * p + d) := by
  refine lintegral_mono fun x => lintegral_mono fun y => ?_
  gcongr
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal ((abs_max_sub_max_le_abs _ _ _).trans
    ((abs_min_sub_min_le_max _ _ _ _).trans (by simp)))

/-- **Subgoal** (Remark 5.4 sufficient, S4.5a, DNPV Lemma 5.3 kernel bound): for `s ∈ (0, 1)`,
`p ≥ 1`, `∫ min(K|z|, 1)^p / |z|^{sp+d} dz < ∞` (`|z|^{p-sp-d}` near `0`, `|z|^{-sp-d}` far). -/
theorem lintegral_cutoff_kernel_lt_top {d : ℕ} {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hp : 1 ≤ p)
    (K : ℝ≥0) :
    ∫⁻ z : Rd d, (min ((K : ℝ≥0∞) * ‖z‖ₑ) 1) ^ p / ‖z‖ₑ ^ (s * p + d) < ∞ := by
  set a := s * p + d with ha
  have hp0 : 0 < p := by linarith
  have hsp : s * p < p := by nlinarith [hs.2]
  have hsp0 : 0 < s * p := mul_pos hs.1 hp0
  have hapos : 0 < a := by have := Nat.cast_nonneg (α := ℝ) d; linarith
  set f1 : Rd d → ℝ≥0∞ := (Metric.ball (0 : Rd d) 1).indicator
    fun z => ENNReal.ofReal ((K : ℝ) ^ p * ‖z‖ ^ (-(a - p))) with hf1
  set f2 : Rd d → ℝ≥0∞ := fun z => ENNReal.ofReal (2 ^ a * (1 + ‖z‖) ^ (-a)) with hf2
  -- near `0` use `ψ` Lipschitz, far away use `|ψ| ≤ 1`
  have hpt : ∀ z : Rd d, (min ((K : ℝ≥0∞) * ‖z‖ₑ) 1) ^ p / ‖z‖ₑ ^ a ≤ f1 z + f2 z := by
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · simp [ENNReal.zero_rpow_of_pos hp0]
    have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
    have he : ‖z‖ₑ = ENNReal.ofReal ‖z‖ := (ofReal_norm z).symm
    by_cases hz1 : ‖z‖ < 1
    · refine le_add_right ?_
      rw [hf1, indicator_of_mem (mem_ball_zero_iff.2 hz1)]
      calc (min ((K : ℝ≥0∞) * ‖z‖ₑ) 1) ^ p / ‖z‖ₑ ^ a
          ≤ ((K : ℝ≥0∞) * ‖z‖ₑ) ^ p / ‖z‖ₑ ^ a := by
            gcongr; exact min_le_left _ _
        _ = ENNReal.ofReal ((K : ℝ) ^ p * ‖z‖ ^ (-(a - p))) := by
            rw [he, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
              ENNReal.ofReal_rpow_of_pos hr, ← ENNReal.ofReal_div_of_pos (by positivity)]
            congr 1
            rw [Real.mul_rpow (by positivity) hr.le, Real.rpow_neg hr.le, Real.rpow_sub hr]
            field_simp
    · refine le_add_left ?_
      push Not at hz1
      calc (min ((K : ℝ≥0∞) * ‖z‖ₑ) 1) ^ p / ‖z‖ₑ ^ a ≤ 1 ^ p / ‖z‖ₑ ^ a := by
            gcongr; exact min_le_right _ _
        _ = ENNReal.ofReal ((‖z‖ ^ a)⁻¹) := by
            rw [ENNReal.one_rpow, he, ENNReal.ofReal_rpow_of_pos hr,
              ENNReal.ofReal_inv_of_pos (by positivity), one_div]
        _ ≤ f2 z := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h : (1 + ‖z‖) ^ a ≤ (2 * ‖z‖) ^ a :=
              Real.rpow_le_rpow (by positivity) (by linarith) hapos.le
            rw [Real.mul_rpow (by norm_num) hr.le] at h
            rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
              le_div_iff₀ (by positivity), inv_mul_eq_div, div_le_iff₀ (by positivity)]
            exact h
  have hm1 : Measurable f1 := Measurable.indicator (by fun_prop) measurableSet_ball
  have hm2 : Measurable f2 := by fun_prop
  have h1 : ∫⁻ z, f1 z < ∞ := by
    rw [hf1, lintegral_indicator measurableSet_ball]
    have hball : IntegrableOn (fun z : Rd d => ‖z‖ ^ (-(a - p))) (Metric.ball 0 1) := by
      rcases Nat.eq_zero_or_pos d with hd | hd
      · subst hd
        have hc : (fun z : Rd 0 => ‖z‖ ^ (-(a - p))) = fun _ => (0 : ℝ) ^ (-(a - p)) := by
          funext z; rw [Subsingleton.elim z 0, norm_zero]
        rw [hc]
        exact integrableOn_const measure_ball_lt_top.ne
      · have hfr : Module.finrank ℝ (Rd d) = d := finrank_euclideanSpace_fin
        refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := a - p)
          (by rw [hfr]; exact hd)
          (by rw [hfr]; linarith) (Eventually.of_forall fun z => ?_)
          ((measurable_norm.pow_const _).aestronglyMeasurable)
        rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact (hball.const_mul ((K : ℝ) ^ p)).lintegral_lt_top
  have h2 : ∫⁻ z, f2 z < ∞ := by
    have hfr : (Module.finrank ℝ (Rd d) : ℝ) < a := by
      rw [finrank_euclideanSpace_fin]; linarith
    have := finite_integral_one_add_norm (μ := (volume : Measure (Rd d))) hfr
    simp only [hf2]
    simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ a)]
    rw [lintegral_const_mul _ (by fun_prop)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top this
  calc _ ≤ ∫⁻ z, (f1 z + f2 z) := lintegral_mono hpt
    _ = (∫⁻ z, f1 z) + ∫⁻ z, f2 z := lintegral_add_left hm1 _
    _ < ∞ := ENNReal.add_lt_top.2 ⟨h1, h2⟩


/-- **Subgoal** (Remark 5.4 sufficient, S4.5 = DNPV Lemma 5.3: multiplication by a Lipschitz
cutoff `0 ≤ ψ ≤ 1` is bounded in `W^{s,p}`). -/
theorem gagliardo_mul_cutoff_le {d : ℕ} {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hp : 1 ≤ p)
    (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (ψ : Rd d → ℝ), LipschitzWith K ψ → (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) →
      ∀ u : Rd d → ℝ, MemLp u (ENNReal.ofReal p) →
        (∫⁻ x, ∫⁻ y, ‖ψ x * u x - ψ y * u y‖ₑ ^ p / edist x y ^ (s * p + d)) ≤
          C * ((∫⁻ x, ∫⁻ y, ‖u x - u y‖ₑ ^ p / edist x y ^ (s * p + d)) +
            eLpNorm u (ENNReal.ofReal p) volume ^ p) := by
  have hp0 : 0 < p := by linarith
  have hfin := lintegral_cutoff_kernel_lt_top (d := d) hs hp K
  set C₀ : ℝ≥0∞ := ∫⁻ z : Rd d, (min ((K : ℝ≥0∞) * ‖z‖ₑ) 1) ^ p / ‖z‖ₑ ^ (s * p + d) with hC₀
  refine ⟨2 ^ (p - 1) * max 1 C₀.toNNReal, fun ψ hψ hψ01 u hu => ?_⟩
  have hC : ((2 ^ (p - 1) * max 1 C₀.toNNReal : ℝ≥0) : ℝ≥0∞) = 2 ^ (p - 1) * max 1 C₀ := by
    rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_ne_zero two_ne_zero, ENNReal.coe_max,
      ENNReal.coe_toNNReal hfin.ne]
    simp
  rw [hC]
  set G := ∫⁻ x, ∫⁻ y, ‖u x - u y‖ₑ ^ p / edist x y ^ (s * p + d) with hG
  set N := eLpNorm u (ENNReal.ofReal p) volume ^ p with hN
  set k : Rd d → Rd d → ℝ≥0∞ := fun x y =>
    (min ((K : ℝ≥0∞) * edist x y) 1) ^ p / edist x y ^ (s * p + d) with hk
  -- `|ψ(x) - ψ(y)| ≤ min(K|x - y|, 1)`
  have hψd : ∀ x y, ‖ψ x - ψ y‖ₑ ≤ min ((K : ℝ≥0∞) * edist x y) 1 := by
    intro x y
    refine le_min ?_ ?_
    · rw [← edist_eq_enorm_sub]; exact hψ.edist_le_mul x y
    · rw [Real.enorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_one.2 (abs_sub_le_iff.2 ⟨?_, ?_⟩) <;>
        linarith [hψ01 x, hψ01 y]
  -- pointwise: `ψ(x)u(x) - ψ(y)u(y) = ψ(y)(u(x) - u(y)) + u(x)(ψ(x) - ψ(y))`
  have hpt : ∀ x y, ‖ψ x * u x - ψ y * u y‖ₑ ^ p / edist x y ^ (s * p + d) ≤
      2 ^ (p - 1) * (‖u x - u y‖ₑ ^ p / edist x y ^ (s * p + d) + ‖u x‖ₑ ^ p * k x y) := by
    intro x y
    have h1 : ‖ψ x * u x - ψ y * u y‖ₑ ≤
        ‖u x - u y‖ₑ + ‖u x‖ₑ * min ((K : ℝ≥0∞) * edist x y) 1 := by
      have he : ψ x * u x - ψ y * u y = ψ y * (u x - u y) + u x * (ψ x - ψ y) := by ring
      rw [he]
      refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [enorm_mul]
        have : ‖ψ y‖ₑ ≤ 1 := by
          rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hψ01 y).1]
          exact ENNReal.ofReal_le_one.2 (hψ01 y).2
        calc ‖ψ y‖ₑ * ‖u x - u y‖ₑ ≤ 1 * ‖u x - u y‖ₑ := by gcongr
          _ = _ := one_mul _
      · rw [enorm_mul]; gcongr; exact hψd x y
    calc ‖ψ x * u x - ψ y * u y‖ₑ ^ p / edist x y ^ (s * p + d)
        ≤ (‖u x - u y‖ₑ + ‖u x‖ₑ * min ((K : ℝ≥0∞) * edist x y) 1) ^ p /
            edist x y ^ (s * p + d) := by gcongr
      _ ≤ 2 ^ (p - 1) * (‖u x - u y‖ₑ ^ p + (‖u x‖ₑ * min ((K : ℝ≥0∞) * edist x y) 1) ^ p) /
            edist x y ^ (s * p + d) := by
          gcongr; exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_div_assoc, ENNReal.add_div,
            mul_div_assoc]
  -- the kernel integrates to `C₀` in `y`, by translation
  have hkx : ∀ x, ∫⁻ y, k x y = C₀ := by
    intro x
    have := lintegral_sub_left_eq_self (μ := (volume : Measure (Rd d)))
      (fun z : Rd d => (min ((K : ℝ≥0∞) * ‖z‖ₑ) 1) ^ p / ‖z‖ₑ ^ (s * p + d)) x
    simpa only [hk, edist_eq_enorm_sub] using this
  have hmu : AEMeasurable (fun x => ‖u x‖ₑ ^ p * C₀) :=
    (hu.aestronglyMeasurable.aemeasurable.enorm.pow_const p).mul_const _
  have hk_meas : ∀ x, Measurable (k x) := fun x => by
    simp only [hk]; fun_prop
  have hNeq : ∫⁻ x, ‖u x‖ₑ ^ p = N := by
    rw [hN, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hp0]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le, one_div, ENNReal.rpow_inv_rpow hp0.ne']
    exact hu.aestronglyMeasurable
  calc (∫⁻ x, ∫⁻ y, ‖ψ x * u x - ψ y * u y‖ₑ ^ p / edist x y ^ (s * p + d))
      ≤ ∫⁻ x, ∫⁻ y, 2 ^ (p - 1) *
          (‖u x - u y‖ₑ ^ p / edist x y ^ (s * p + d) + ‖u x‖ₑ ^ p * k x y) :=
        lintegral_mono fun x => lintegral_mono fun y => hpt x y
    _ = 2 ^ (p - 1) * ∫⁻ x, ((∫⁻ y, ‖u x - u y‖ₑ ^ p / edist x y ^ (s * p + d)) +
          ‖u x‖ₑ ^ p * C₀) := by
        rw [← lintegral_const_mul' _ _ (by simp)]
        refine lintegral_congr fun x => ?_
        rw [lintegral_const_mul' _ _ (by simp), lintegral_add_right' _
          ((hk_meas x).const_mul _).aemeasurable, lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg hp0.le enorm_ne_top), hkx]
    _ = 2 ^ (p - 1) * (G + C₀ * N) := by
        rw [lintegral_add_right' _ hmu, lintegral_mul_const' _ _ hfin.ne, hNeq, mul_comm N]
    _ ≤ 2 ^ (p - 1) * (max 1 C₀ * G + max 1 C₀ * N) := by
        gcongr
        · exact le_mul_of_one_le_left' (le_max_left _ _)
        · exact le_max_right _ _
    _ = 2 ^ (p - 1) * max 1 C₀ * (G + N) := by ring

/-- **Subgoal** (Remark 5.4 sufficient, S4.6: Fatou for `L^q` norms along a.e. convergence). -/
theorem eLpNorm_le_liminf {d : ℕ} {q : ℝ≥0∞} {u : Rd d → ℝ} {v : ℕ → Rd d → ℝ}
    (hv : ∀ n, AEStronglyMeasurable (v n)) (h : ∀ᵐ x, Tendsto (fun n => v n x) atTop (𝓝 (u x))) :
    eLpNorm u q volume ≤ liminf (fun n => eLpNorm (v n) q volume) atTop := by
  exact
  Lp.eLpNorm_lim_le_liminf_eLpNorm hv u (aestronglyMeasurable_of_tendsto_ae atTop hv h) h

/-- **Subgoal** (Remark 5.4 sufficient, S4.7: approximation by bounded compactly supported
functions with controlled Gagliardo seminorm (truncation S4.4 and cutoff S4.5)). -/
theorem exists_bounded_approx {d : ℕ} {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ u : Rd d → ℝ, MemLp u (ENNReal.ofReal p) →
      ∃ v : ℕ → Rd d → ℝ, (∀ n, Measurable (v n) ∧ HasCompactSupport (v n) ∧
          ∃ M, ∀ x, |v n x| ≤ M) ∧
        (∀ᵐ x, Tendsto (fun n => v n x) atTop (𝓝 (u x))) ∧
        ∀ n, (∫⁻ x, ∫⁻ y, ‖v n x - v n y‖ₑ ^ p / edist x y ^ (s * p + d)) ≤
          C * ((∫⁻ x, ∫⁻ y, ‖u x - u y‖ₑ ^ p / edist x y ^ (s * p + d)) +
            eLpNorm u (ENNReal.ofReal p) volume ^ p) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC⟩ := gagliardo_mul_cutoff_le (d := d) hs hp 1
  refine ⟨C, fun u hu => ?_⟩
  -- a measurable representative `u'` of `u`
  set u' := hu.aestronglyMeasurable.mk u with hu'
  have hu'm : Measurable u' := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have huu' : u =ᵐ[volume] u' := hu.aestronglyMeasurable.ae_eq_mk
  have hGag : (∫⁻ x, ∫⁻ y, ‖u' x - u' y‖ₑ ^ p / edist x y ^ (s * p + d)) =
      ∫⁻ x, ∫⁻ y, ‖u x - u y‖ₑ ^ p / edist x y ^ (s * p + d) := by
    refine lintegral_congr_ae (huu'.mono fun x hx => ?_)
    refine lintegral_congr_ae (huu'.mono fun y hy => ?_)
    simp only [hx, hy]
  have hLp : eLpNorm u' (ENNReal.ofReal p) volume = eLpNorm u (ENNReal.ofReal p) volume :=
    eLpNorm_congr_ae huu'.symm
  have hu'L : MemLp u' (ENNReal.ofReal p) := hu.ae_eq huu'
  -- truncation at height `n` and cutoff at radius `n`
  set w : ℕ → Rd d → ℝ := fun n x => max (min (u' x) n) (-n) with hw
  set ψ : ℕ → Rd d → ℝ := fun n x => max 0 (min 1 ((n : ℝ) + 1 - ‖x‖)) with hψ
  have hψL : ∀ n, LipschitzWith 1 (ψ n) := fun n => by
    have h1 : LipschitzWith 1 fun x : Rd d => (n : ℝ) + 1 - ‖x‖ := by
      simpa using (LipschitzWith.const ((n : ℝ) + 1)).sub lipschitzWith_one_norm
    simpa using ((LipschitzWith.const (1 : ℝ)).min h1).const_max 0
  have hψ01 : ∀ n x, 0 ≤ ψ n x ∧ ψ n x ≤ 1 := fun n x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hwle : ∀ n x, |w n x| ≤ |u' x| := fun n x => by
    have h : |max (min (u' x) n) (-n) - max (min (0 : ℝ) n) (-n)| ≤ |u' x - 0| :=
      (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans (by simp))
    have h0 : max (min (0 : ℝ) n) (-n) = 0 := by
      rw [min_eq_left (Nat.cast_nonneg n), max_eq_left (by simp)]
    rw [h0, sub_zero, sub_zero] at h
    exact h
  have hwm : ∀ n, Measurable (w n) := fun n => by simp only [hw]; fun_prop
  have hwL : ∀ n, MemLp (w n) (ENNReal.ofReal p) := fun n =>
    hu'L.mono (hwm n).aestronglyMeasurable (Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using hwle n x)
  refine ⟨fun n x => ψ n x * w n x, fun n => ⟨?_, ?_, ⟨n, fun x => ?_⟩⟩, ?_, fun n => ?_⟩
  · exact (hψL n).continuous.measurable.mul (hwm n)
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Rd d) ((n : ℝ) + 1))
      fun x hx => ?_
    have : (n : ℝ) + 1 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have h0 : ψ n x = 0 := by
      simp only [hψ]
      exact max_eq_left (min_le_of_right_le (by linarith))
    simp [h0]
  · rw [abs_mul, abs_of_nonneg (hψ01 n x).1]
    have hwn : |w n x| ≤ n := by
      simp only [hw]; rw [abs_le]
      exact ⟨le_max_right _ _, max_le (min_le_right _ _) (by
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])⟩
    calc ψ n x * |w n x| ≤ 1 * n := mul_le_mul (hψ01 n x).2 hwn (abs_nonneg _) zero_le_one
      _ = n := one_mul _
  · filter_upwards [huu'] with x hx
    refine tendsto_atTop_of_eventually_const (i₀ := ⌈max ‖x‖ |u x|⌉₊) fun n hn => ?_
    have hn' : max ‖x‖ |u x| ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have h1 : ψ n x = 1 := by
      simp only [hψ]
      rw [min_eq_left (by linarith [le_max_left ‖x‖ |u x|]), max_eq_right zero_le_one]
    have h2 : w n x = u x := by
      simp only [hw]; rw [← hx]
      have := le_max_right ‖x‖ |u x|
      rw [min_eq_left (by linarith [le_abs_self (u x)]),
        max_eq_left (by linarith [neg_abs_le (u x)])]
    simp [h1, h2]
  · calc (∫⁻ x, ∫⁻ y, ‖ψ n x * w n x - ψ n y * w n y‖ₑ ^ p / edist x y ^ (s * p + d))
        ≤ C * ((∫⁻ x, ∫⁻ y, ‖w n x - w n y‖ₑ ^ p / edist x y ^ (s * p + d)) +
            eLpNorm (w n) (ENNReal.ofReal p) volume ^ p) := hC _ (hψL n) (hψ01 n) _ (hwL n)
      _ ≤ C * ((∫⁻ x, ∫⁻ y, ‖u x - u y‖ₑ ^ p / edist x y ^ (s * p + d)) +
            eLpNorm u (ENNReal.ofReal p) volume ^ p) := by
          refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
          · rw [← hGag]; exact gagliardo_clamp_le hp0 u' n
          · rw [← hLp]
            exact ENNReal.rpow_le_rpow (eLpNorm_mono (hwm n).aestronglyMeasurable fun x => by
              simpa [Real.norm_eq_abs] using hwle n x) hp0.le

/-- **Subgoal** (Remark 5.4 sufficient, S4.8 = DNPV Theorem 6.5: fractional Sobolev embedding
`W^{s,p}(ℝ^d) ⊂ L^{dp/(d - sp)}(ℝ^d)` for `sp < d`). -/
theorem memLp_of_gagliardo {d : ℕ} (hd : 0 < d) {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hp : 1 ≤ p) (hsp : s * p < d) {u : Rd d → ℝ} (hu : MemLp u (ENNReal.ofReal p))
    (hgag : (∫⁻ x, ∫⁻ y, ‖u x - u y‖ₑ ^ p / edist x y ^ (s * p + d)) < ⊤) :
    MemLp u (ENNReal.ofReal (d * p / (d - s * p))) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C1, hC1⟩ := eLpNorm_rpow_le_gagliardo_of_bounded hd hs hp hsp
  obtain ⟨C, hC⟩ := exists_bounded_approx (d := d) hs hp
  obtain ⟨v, hv, hlim, hgv⟩ := hC u hu
  set B : ℝ≥0∞ := (C1 : ℝ≥0∞) * (C * ((∫⁻ x, ∫⁻ y, ‖u x - u y‖ₑ ^ p / edist x y ^ (s * p + d)) +
    eLpNorm u (ENNReal.ofReal p) volume ^ p)) with hBdef
  have hB : B < ⊤ := by
    refine ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.add_lt_top.2 ⟨hgag, ENNReal.rpow_lt_top_of_nonneg hp0.le hu.eLpNorm_ne_top⟩))
  have hvn : ∀ n, eLpNorm (v n) (ENNReal.ofReal (d * p / (d - s * p))) volume ≤ B ^ (1 / p) := by
    intro n
    have h1 := (hC1 (v n) (hv n).1 (hv n).2.1 (hv n).2.2).trans
      (mul_le_mul' le_rfl (hgv n))
    have h2 := ENNReal.rpow_le_rpow h1 (by positivity : (0 : ℝ) ≤ 1 / p)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h2
  have hfat := eLpNorm_le_liminf (q := ENNReal.ofReal (d * p / (d - s * p)))
    (fun n => (hv n).1.aestronglyMeasurable) hlim
  refine memLp_iff.2 (hfat.trans_lt ?_)
  exact (liminf_le_of_frequently_le' (Frequently.of_forall hvn)).trans_lt
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hB.ne)

/-! ### S5. Gagliardo–Nirenberg–Sobolev for `W^{1,r}`, local form -/

/-- **Subgoal** (Remark 5.4 sufficient, S5.1: GNS for `C¹_c` (Mathlib's
`eLpNorm_le_eLpNorm_fderiv_of_eq`), `1 ≤ r < d`). -/
theorem eLpNorm_le_fderiv_of_contDiff {d : ℕ} {r : ℝ} (hr : 1 ≤ r) (hrd : r < d) :
    ∃ C : ℝ≥0, ∀ u : Rd d → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      eLpNorm u (ENNReal.ofReal (d * r / (d - r))) volume ≤
        C * eLpNorm (fderiv ℝ u) (ENNReal.ofReal r) volume := by
  have hr0 : 0 < r := by linarith
  have hdr : 0 < (d : ℝ) - r := by linarith
  have hd : 0 < (d : ℝ) := by linarith
  refine ⟨SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Rd d)) r.toNNReal, fun u hu hc => ?_⟩
  have key := eLpNorm_le_eLpNorm_fderiv_of_eq (μ := (volume : Measure (Rd d))) hu hc
    (p := r.toNNReal) (p' := (d * r / (d - r)).toNNReal)
    (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0.le]; exact hr)
    (by rw [finrank_euclideanSpace_fin]; exact_mod_cast hd)
    (by
      rw [finrank_euclideanSpace_fin, Real.coe_toNNReal _ (by positivity),
        NNReal.coe_inv, Real.coe_toNNReal _ hr0.le]
      field_simp)
  simpa [ENNReal.ofReal] using key

/-- **Subgoal** (Remark 5.4 sufficient, S5.2: `‖Du(x)‖ = |∇u(x)|`). -/
theorem norm_fderiv_eq_norm_gradient {d : ℕ} (u : Rd d → ℝ) (x : Rd d) :
    ‖fderiv ℝ u x‖ = ‖gradient u x‖ := by
  rw [gradient]
  exact ((InnerProductSpace.toDual ℝ (Rd d)).symm.norm_map _).symm

/-- **Subgoal** (Remark 5.4 sufficient, S5.3a: the gradient of the mollification is the
mollified weak gradient, `∇(u ⋆ ψ)(x) = ∫ ψ(x - y) G(y) dy`). -/
theorem gradient_mollify_eq {d : ℕ} {u : Rd d → ℝ} {G : Rd d → Rd d}
    (hG : IsWeakGradient u G) (hGl : LocallyIntegrable G) {ψ : Rd d → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ) (x : Rd d) :
    gradient (fun x => ∫ y, u y * ψ (x - y)) x = ∫ y, ψ (x - y) • G y := by
  rw [(theorem_2_1_first.contDiff_convolution hG hψ hψc).2 x]
  have hI : Integrable (fun y => ψ (x - y) • G y) :=
    hGl.integrable_smul_left_of_hasCompactSupport
      (hψ.continuous.comp (continuous_sub_left x)) (hψc.comp_homeomorph (Homeomorph.subLeft x))
  have hexp := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' (∫ y, ψ (x - y) • G y)
  rw [← hexp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb : (EuclideanSpace.basisFun (Fin d) ℝ) i = Rd.basisVec i := by
    simp [Rd.basisVec]
  rw [hb, ← integral_inner hI]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [Rd.coord, inner_smul_right, real_inner_comm]
  ring

/-- **Subgoal** (Remark 5.4 sufficient, S5.3b: the mollification of a compactly
supported locally integrable `u` is smooth and compactly supported). -/
theorem mollify_contDiff_hasCompactSupport {d : ℕ} {u : Rd d → ℝ} (hu : LocallyIntegrable u)
    (hc : HasCompactSupport u) {ψ : Rd d → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ∫ y, u y * ψ (x - y)) ∧
      HasCompactSupport (fun x => ∫ y, u y * ψ (x - y)) := by
  have hF : (fun x => ∫ y, u y * ψ (x - y)) =
      convolution u ψ (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    funext x; simp [convolution_def, smul_eq_mul]
  rw [hF]
  exact ⟨hψc.contDiff_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ) hu hψ,
    hc.convolution _ hψc⟩

/-- **Subgoal** (Remark 5.4 sufficient, S5.3: mollification of a compactly supported `W^{1,r}`
function: smooth compactly supported `u_n → u` in `L^r` and a.e., `∇u_n → G` in `L^r`). -/
theorem exists_smooth_approx {d : ℕ} {r : ℝ} (hr : 1 ≤ r) {u : Rd d → ℝ} {G : Rd d → Rd d}
    (hu : MemLp u (ENNReal.ofReal r)) (hG : IsWeakGradient u G)
    (hG2 : MemLp G (ENNReal.ofReal r)) (hc : HasCompactSupport u) :
    ∃ v : ℕ → Rd d → ℝ, (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (v n) ∧
        HasCompactSupport (v n)) ∧
      Tendsto (fun n => eLpNorm (v n - u) (ENNReal.ofReal r) volume) atTop (𝓝 0) ∧
      (∀ᵐ x, Tendsto (fun n => v n x) atTop (𝓝 (u x))) ∧
      Tendsto (fun n => eLpNorm (fun x => gradient (v n) x - G x) (ENNReal.ofReal r) volume)
        atTop (𝓝 0) := by
  have hr1 : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.2 hr
  obtain ⟨ψ, hψs, hψc, hψ0, hψ1, hψsupp⟩ := theorem_2_1_first.exists_mollifier (d := d)
  set w : ℕ → Rd d → ℝ := fun n x => ∫ y, u y * ψ n (x - y) with hw
  have hwr : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (w n) ∧ HasCompactSupport (w n) :=
    fun n => mollify_contDiff_hasCompactSupport (hu.locallyIntegrable hr1) hc (hψs n) (hψc n)
  have h1 : Tendsto (fun n => eLpNorm (w n - u) (ENNReal.ofReal r) volume) atTop (𝓝 0) := by
    refine (theorem_5_2.tendsto_eLpNorm_mollify_sub hr hu (fun n => (hψs n).continuous) hψ0
      hψ1 hψsupp).congr fun n => ?_
    congr 1; funext x
    simp only [hw, Pi.sub_apply, smul_eq_mul, mul_comm]
  have h2 : Tendsto (fun n => eLpNorm (fun x => gradient (w n) x - G x) (ENNReal.ofReal r)
      volume) atTop (𝓝 0) := by
    refine (theorem_5_2.tendsto_eLpNorm_mollify_sub hr hG2 (fun n => (hψs n).continuous) hψ0
      hψ1 hψsupp).congr fun n => ?_
    congr 1; funext x
    rw [gradient_mollify_eq hG (hG2.locallyIntegrable hr1) (hψs n) (hψc n)]
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (ENNReal.ofReal_ne_zero_iff.2 (by linarith)) h1).exists_seq_tendsto_ae
  exact ⟨fun k => w (ns k), fun k => hwr (ns k), h1.comp hns.tendsto_atTop, hae,
    h2.comp hns.tendsto_atTop⟩

/-- **Subgoal** (Remark 5.4 sufficient, S5.4: GNS for compactly supported `W^{1,r}`,
`1 ≤ r < d`). -/
theorem memLp_of_compact_weakGradient {d : ℕ} {r : ℝ} (hr : 1 ≤ r) (hrd : r < d)
    {u : Rd d → ℝ} {G : Rd d → Rd d} (hu : MemLp u (ENNReal.ofReal r)) (hG : IsWeakGradient u G)
    (hG2 : MemLp G (ENNReal.ofReal r)) (hc : HasCompactSupport u) :
    MemLp u (ENNReal.ofReal (d * r / (d - r))) := by
  have hr1 : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.2 hr
  obtain ⟨C, hC⟩ := eLpNorm_le_fderiv_of_contDiff hr hrd
  obtain ⟨v, hvs, -, hae, hgr⟩ := exists_smooth_approx hr hu hG hG2 hc
  have hgc : ∀ n, Continuous (gradient (v n)) := fun n => by
    have : gradient (v n) =
        fun x => (InnerProductSpace.toDual ℝ (Rd d)).symm (fderiv ℝ (v n) x) := by
      funext x; rfl
    rw [this]
    exact (InnerProductSpace.toDual ℝ (Rd d)).symm.continuous.comp
      ((hvs n).1.continuous_fderiv (by simp))
  have hbd : ∀ n, eLpNorm (v n) (ENNReal.ofReal (d * r / (d - r))) volume ≤
      C * (eLpNorm (fun x => gradient (v n) x - G x) (ENNReal.ofReal r) volume +
        eLpNorm G (ENNReal.ofReal r) volume) := by
    intro n
    refine (hC _ ((hvs n).1.of_le (by exact_mod_cast le_top)) (hvs n).2).trans ?_
    gcongr
    rw [show eLpNorm (fderiv ℝ (v n)) (ENNReal.ofReal r) volume =
        eLpNorm (gradient (v n)) (ENNReal.ofReal r) volume from
      eLpNorm_congr_norm_ae ((hvs n).1.continuous_fderiv (by simp)).aestronglyMeasurable
        (hgc n).aestronglyMeasurable
        (Eventually.of_forall fun x => norm_fderiv_eq_norm_gradient _ x)]
    calc eLpNorm (gradient (v n)) (ENNReal.ofReal r) volume =
        eLpNorm ((fun x => gradient (v n) x - G x) + G) (ENNReal.ofReal r) volume := by
          congr 1; funext x; simp
      _ ≤ _ := eLpNorm_add_le hr1
  have hlim : Tendsto (fun n => (C : ℝ≥0∞) * (eLpNorm (fun x => gradient (v n) x - G x)
      (ENNReal.ofReal r) volume + eLpNorm G (ENNReal.ofReal r) volume)) atTop
      (𝓝 ((C : ℝ≥0∞) * (0 + eLpNorm G (ENNReal.ofReal r) volume))) :=
    ENNReal.Tendsto.const_mul (hgr.add_const _) (Or.inr ENNReal.coe_ne_top)
  have hle := eLpNorm_le_liminf (q := ENNReal.ofReal (d * r / (d - r)))
    (fun n => (hvs n).1.continuous.aestronglyMeasurable) hae
  refine lt_of_le_of_lt (hle.trans
    ((liminf_le_liminf (Eventually.of_forall hbd)).trans_eq hlim.liminf_eq)) ?_
  rw [zero_add]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hG2

/-- **Subgoal** (Remark 5.4 sufficient, S5.5: a smooth cutoff equal to `1` on a compact set). -/
theorem exists_cutoff {d : ℕ} {K : Set (Rd d)} (hK : IsCompact K) :
    ∃ χ : Rd d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ HasCompactSupport χ ∧
      (∀ x ∈ K, χ x = 1) ∧ ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := by
  obtain ⟨f, hf, hr, hs, h1⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) (Metric.isOpen_thickening (δ := 1) (E := K))
    hK.isClosed (Metric.self_subset_thickening one_pos K)
  refine ⟨f, hf, ?_, fun x hx => (h1 x).1 hx, fun x => hr (mem_range_self x)⟩
  rw [HasCompactSupport, tsupport, hs]
  exact hK.isBounded.thickening.isCompact_closure

/-- **Subgoal** (Remark 5.4 sufficient, S5.6: product rule `∇(χ f) = χ ∇f + f ∇χ` for a smooth
compactly supported `χ`). -/
theorem isWeakGradient_mul_cutoff {d : ℕ} {χ : Rd d → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) {f : Rd d → ℝ}
    {G : Rd d → Rd d} (hG : IsWeakGradient f G) :
    IsWeakGradient (fun x => χ x * f x) (fun x => χ x • G x + f x • gradient χ x) := by
  intro i
  have hf : LocallyIntegrable f := (hG i).1
  have hGi : LocallyIntegrable fun x => Rd.coord i (G x) := (hG i).2.1
  have hint : ∀ {u : Rd d → ℝ}, LocallyIntegrable u → ∀ {w : Rd d → ℝ}, Continuous w →
      HasCompactSupport w → Integrable (fun x => u x * w x) := fun {u} hu {w} hw hwc => by
    simpa [mul_comm] using hu.integrable_smul_left_of_hasCompactSupport hw hwc
  have hχcont : Continuous χ := hχ.continuous
  have hdχc : Continuous fun x => fderiv ℝ χ x (Rd.basisVec i) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdχs : HasCompactSupport fun x => fderiv ℝ χ x (Rd.basisVec i) :=
    (hχc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Rd d →L[ℝ] ℝ => L (Rd.basisVec i)) (by simp)
  have hcoord : ∀ x, Rd.coord i (χ x • G x + f x • gradient χ x) =
      χ x * Rd.coord i (G x) + f x * fderiv ℝ χ x (Rd.basisVec i) := by
    intro x
    simp only [Rd.coord, inner_add_left, inner_smul_left, gradient, 
      InnerProductSpace.toDual_symm_apply]
    simp
  have hord : IsWeakDerivative.order (Pi.single i 1 : Fin d → ℕ) = 1 := by
    simp [IsWeakDerivative.order]
  refine ⟨?_, ?_, fun φ hφ hφc => ?_⟩
  · simpa [mul_comm] using (hint hf hχcont hχc).locallyIntegrable
  · simp_rw [hcoord]
    exact ((hint hGi hχcont hχc).locallyIntegrable.add (hint hf hdχc hdχs).locallyIntegrable)
      |>.congr (Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring)
  simp_rw [theorem_2_1_first.testDeriv_single, hcoord, hord]
  set ψ : Rd d → ℝ := fun x => χ x * φ x with hψ
  have hψs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := hχ.mul hφ
  have hψc : HasCompactSupport ψ := hφc.mul_left
  have hw := (hG i).2.2 ψ hψs hψc
  simp_rw [theorem_2_1_first.testDeriv_single, hord] at hw
  have hφc' : Continuous φ := hφ.continuous
  have hdφc : Continuous fun x => fderiv ℝ φ x (Rd.basisVec i) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφs : HasCompactSupport fun x => fderiv ℝ φ x (Rd.basisVec i) :=
    (hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Rd d →L[ℝ] ℝ => L (Rd.basisVec i)) (by simp)
  have hDψ : ∀ x, fderiv ℝ ψ x (Rd.basisVec i) =
      χ x * fderiv ℝ φ x (Rd.basisVec i) + φ x * fderiv ℝ χ x (Rd.basisVec i) := by
    intro x
    have h1 : DifferentiableAt ℝ χ x := hχ.differentiable (by simp) x
    have h2 : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
    rw [show ψ = fun y => χ y * φ y from rfl, fderiv_fun_mul h1 h2]
    simp
  simp_rw [hDψ] at hw
  -- integrability
  have I1 : Integrable fun x => f x * (χ x * fderiv ℝ φ x (Rd.basisVec i)) :=
    hint hf (hχcont.mul hdφc) (hdφs.mul_left)
  have I2 : Integrable fun x => f x * (φ x * fderiv ℝ χ x (Rd.basisVec i)) :=
    hint hf (hφc'.mul hdχc) (hdχs.mul_left)
  have I3 : Integrable fun x => Rd.coord i (G x) * (χ x * φ x) :=
    hint hGi (hχcont.mul hφc') hψc
  have I4 : Integrable fun x => f x * (fderiv ℝ χ x (Rd.basisVec i) * φ x) :=
    hint hf (hdχc.mul hφc') (hφc.mul_left)
  have hL : ∫ x, χ x * f x * fderiv ℝ φ x (Rd.basisVec i) =
      (∫ x, f x * (χ x * fderiv ℝ φ x (Rd.basisVec i) + φ x * fderiv ℝ χ x (Rd.basisVec i))) -
        ∫ x, f x * (φ x * fderiv ℝ χ x (Rd.basisVec i)) := by
    have I12 : Integrable fun x => f x * (χ x * fderiv ℝ φ x (Rd.basisVec i) +
        φ x * fderiv ℝ χ x (Rd.basisVec i)) := by
      refine (I1.add I2).congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply]; ring
    rw [← integral_sub I12 I2]
    congr 1; funext x; ring
  have hR : ∫ x, (χ x * Rd.coord i (G x) + f x * fderiv ℝ χ x (Rd.basisVec i)) * φ x =
      (∫ x, Rd.coord i (G x) * (χ x * φ x)) + ∫ x, f x * (fderiv ℝ χ x (Rd.basisVec i) * φ x) := by
    rw [← integral_add I3 I4]
    congr 1; funext x; ring
  rw [hL, hR, hw]
  have : ∫ x, f x * (φ x * fderiv ℝ χ x (Rd.basisVec i)) =
      ∫ x, f x * (fderiv ℝ χ x (Rd.basisVec i) * φ x) := by
    congr 1; funext x; ring
  rw [this]; ring

/-- **Subgoal** (Remark 5.4 sufficient, S5.7: local GNS: `f, ∇f ∈ L^r_loc`, `1 ≤ r < d`, gives
`f ∈ L^{dr/(d-r)}_loc`). -/
theorem memLp_loc_of_weakGradient {d : ℕ} {r : ℝ} (hr : 1 ≤ r) (hrd : r < d) {f : Rd d → ℝ}
    {G : Rd d → Rd d}
    (hf : ∀ K : Set (Rd d), IsCompact K → MemLp f (ENNReal.ofReal r) (volume.restrict K))
    (hG : IsWeakGradient f G)
    (hG2 : ∀ i, ∀ K : Set (Rd d), IsCompact K →
      MemLp (fun x => Rd.coord i (G x)) (ENNReal.ofReal r) (volume.restrict K)) :
    ∀ K : Set (Rd d), IsCompact K →
      MemLp f (ENNReal.ofReal (d * r / (d - r))) (volume.restrict K) := by
  intro K hK
  obtain ⟨χ, hχ, hχc, hχK, -⟩ := exists_cutoff hK
  set L := tsupport χ with hL
  have hLc : IsCompact L := hχc
  have hLm : NullMeasurableSet L volume := (isClosed_tsupport χ).measurableSet.nullMeasurableSet
  have hχct : Continuous χ := hχ.continuous
  have hχinf : MemLp χ ∞ (volume.restrict L) :=
    (hχct.memLp_top_of_hasCompactSupport hχc _).restrict L
  have hgc : Continuous (gradient χ) := by
    have : gradient χ = fun x => (InnerProductSpace.toDual ℝ (Rd d)).symm (fderiv ℝ χ x) := by
      funext x; rfl
    rw [this]
    exact (InnerProductSpace.toDual ℝ (Rd d)).symm.continuous.comp
      (hχ.continuous_fderiv (by simp))
  have hgsupp : Function.support (gradient χ) ⊆ L := by
    intro x hx
    by_contra hxL
    apply hx
    have h0 : fderiv ℝ χ x = 0 := by
      by_contra h
      exact hxL (tsupport_fderiv_subset ℝ (subset_tsupport _ h))
    simp [gradient, h0]
  have hgc' : HasCompactSupport (gradient χ) :=
    HasCompactSupport.intro hLc fun x hx => by
      by_contra h; exact hx (hgsupp h)
  have hginf : MemLp (gradient χ) ∞ (volume.restrict L) :=
    (hgc.memLp_top_of_hasCompactSupport hgc' _).restrict L
  have hfL := hf L hLc
  have hGL : MemLp G (ENNReal.ofReal r) (volume.restrict L) := by
    refine memLp_piLp_iff.2 fun i => (hG2 i L hLc).ae_eq (Eventually.of_forall fun x => ?_)
    simp [Rd.coord, Rd.basisVec, EuclideanSpace.inner_single_right]
  have hindic : ∀ {E : Type} [NormedAddCommGroup E] (F : Rd d → E),
      Function.support F ⊆ L → MemLp F (ENNReal.ofReal r) (volume.restrict L) →
        MemLp F (ENNReal.ofReal r) volume := by
    intro E _ F hF hFL
    rw [← indicator_eq_self.2 hF]
    exact (memLp_indicator_iff_restrict hLm).2 hFL
  have hu : MemLp (fun x => χ x * f x) (ENNReal.ofReal r) volume := by
    refine hindic _ (fun x hx => subset_tsupport χ (left_ne_zero_of_mul hx)) ?_
    exact hχinf.smul hfL
  have hG' : MemLp (fun x => χ x • G x + f x • gradient χ x) (ENNReal.ofReal r) volume := by
    refine (hindic _ (fun x hx => subset_tsupport χ (left_ne_zero_of_smul hx)) ?_).add
      (hindic _ (fun x hx => hgsupp (right_ne_zero_of_smul hx)) ?_)
    · exact hχinf.smul hGL
    · exact hfL.smul hginf
  have hq := memLp_of_compact_weakGradient hr hrd hu (isWeakGradient_mul_cutoff hχ hχc hG) hG'
    hχc.mul_right
  refine (hq.restrict K).ae_eq ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  simp [hχK x hx]

/-! ### S6. Exponents, and the dimensions `0` and `1` -/

/-- **Subgoal** (Remark 5.4 sufficient, S6.1: case (a) `1/p - 1/2 ≤ 1/d`, `d ≥ 2`, `p < 2`:
`p < d` and `dp/(d - p) ≥ 2`). -/
theorem exponents_case_a {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    (hcase : 1 / p - 1 / 2 ≤ 1 / (d : ℝ)) : p < d ∧ 2 ≤ d * p / (d - p) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpd : p < d := by linarith
  refine ⟨hpd, ?_⟩
  rw [le_div_iff₀ (by linarith)]
  have ha : 1 / p * p = 1 := by field_simp
  have hb : 1 / (d : ℝ) * d = 1 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left hcase (by positivity : (0 : ℝ) ≤ 2 * d * p)]

/-- **Subgoal** (Remark 5.4 sufficient, S6.2: case (b) `1/p - 1/2 > 1/d`: `sp < d`). -/
theorem exponents_case_b_sp {d : ℕ} (hd : 2 ≤ d) {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hp : 1 < p) (hcase : 1 / (d : ℝ) < 1 / p - 1 / 2) : s * p < d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h1 : 1 / (d : ℝ) < 1 / p := by linarith
  have hpd : p < d := (one_div_lt_one_div hd0 (by linarith)).1 h1
  nlinarith [hs.1, hs.2]

/-- **Subgoal** (Remark 5.4 sufficient, S6.3: case (b): `r := dp/(d - sp)` satisfies
`1 ≤ r < d`). -/
theorem exponents_case_b_r {d : ℕ} (hd : 2 ≤ d) {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hp : 1 < p) (hcase : 1 / (d : ℝ) < 1 / p - 1 / 2) :
    1 ≤ d * p / (d - s * p) ∧ d * p / (d - s * p) < d := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hp0 : 0 < p := by linarith
  have ha : 1 / p * p = 1 := by field_simp
  have hb : 1 / (d : ℝ) * d = 1 := by field_simp
  -- `p (d + 2) < 2 d`
  have key : p * (d + 2) < 2 * d := by
    nlinarith [mul_lt_mul_of_pos_left hcase (by positivity : (0 : ℝ) < 2 * d * p)]
  have hsp : s * p < p := by nlinarith [hs.2]
  have hpos : 0 < (d : ℝ) - s * p := by nlinarith [hs.1, hs.2]
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith [hs.1]
  · rw [div_lt_iff₀ hpos]; nlinarith [hs.1, hs.2]

/-- **Subgoal** (Remark 5.4 sufficient, S6.4: case (b): the condition `d(1/p - 1/2) < 1 + s`
gives `dr/(d - r) ≥ 2` for `r = dp/(d - sp)`). -/
theorem exponents_case_b_two_le {d : ℕ} (hd : 2 ≤ d) {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hp : 1 < p) (hcase : 1 / (d : ℝ) < 1 / p - 1 / 2)
    (hcond : (d : ℝ) * (1 / p - 1 / 2) < 1 + s) :
    2 ≤ d * (d * p / (d - s * p)) / (d - d * p / (d - s * p)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp0 : 0 < p := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  -- `1/p > 1/2 + 1/d` gives `2 d < p (2 + d)`... rather `d > (1 + s) p`
  have h1 : (d : ℝ) * 2 > p * (d + 2) := by
    have := hcase
    rw [div_sub_div _ _ hp0.ne' two_ne_zero, div_lt_div_iff₀ hd0 (by positivity)] at this
    nlinarith
  have hE : 0 < (d : ℝ) - (1 + s) * p := by nlinarith [hs.1, hs.2]
  have hD : 0 < (d : ℝ) - s * p := by nlinarith [hs.1, hs.2]
  have h2 : 2 * d < p * (2 + 2 * s + d) := by
    have hq : (d : ℝ) / p < 1 + s + d / 2 := by
      have : (d : ℝ) * (1 / p - 1 / 2) = d / p - d / 2 := by ring
      linarith
    rw [div_lt_iff₀ hp0] at hq
    nlinarith
  have hD' : (d : ℝ) - s * p ≠ 0 := hD.ne'
  have hE' : (d : ℝ) - (1 + s) * p ≠ 0 := hE.ne'
  have hr : (d : ℝ) - d * p / (d - s * p) = d * (d - (1 + s) * p) / (d - s * p) := by
    rw [eq_div_iff hD', sub_mul, div_mul_cancel₀ _ hD']; ring
  have heq : (d : ℝ) * (d * p / (d - s * p)) / (d - d * p / (d - s * p)) =
      d * p / (d - (1 + s) * p) := by
    rw [hr, mul_div_assoc', div_div_div_cancel_right₀ hD', mul_comm (d : ℝ) (d * p),
      mul_assoc, mul_div_mul_left _ _ hd0.ne']
    ring
  rw [heq, le_div_iff₀ hE]
  nlinarith

/-- **Subgoal** (Remark 5.4 sufficient, S6.5: case (b): `r = dp/(d - sp) ≤ dp/(d - p)`, so the
gradient, in `L^{dp/(d-p)}_loc`, is in `L^r_loc`). -/
theorem exponents_case_b_le {d : ℕ} (hd : 2 ≤ d) {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hp : 1 < p) (hcase : 1 / (d : ℝ) < 1 / p - 1 / 2) :
    p < d ∧ d * p / (d - s * p) ≤ d * p / (d - p) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h1 : 1 / (d : ℝ) < 1 / p := by linarith
  have hpd : p < d := (one_div_lt_one_div hd0 (by linarith)).1 h1
  refine ⟨hpd, ?_⟩
  apply div_le_div_of_nonneg_left (by positivity) (by linarith)
  nlinarith [hs.1, hs.2]

/-- **Subgoal** (Remark 5.4 sufficient, S6.6: dimension one: a function with a weak derivative
is `L²` on compact sets (continuous representative, D3.11, then D3.8)). -/
theorem memLp_two_loc_dim_one {f g : Rd 1 → ℝ} (hg : IsWeakDerivative (Pi.single 0 1) f g) :
    ∀ K : Set (Rd 1), IsCompact K → MemLp f 2 (volume.restrict K) := by
  intro K hK
  obtain ⟨G, hG, hFG⟩ := remark_5_4.dim_one.exists_continuous_rep_of_isWeakDerivative hg
  exact remark_5_4.dim_one.memLp_restrict_compact_of_ae_eq hG hFG K hK

/-- **Subgoal** (Remark 5.4 sufficient, S6.7: dimension zero: every function on `ℝ⁰` is in
`W^{1,2}_loc`). -/
theorem memWLoc_dim_zero (F : Rd 0 → ℝ) : MemWLoc 1 2 F := by
  have hF : F = fun _ => F 0 := funext fun x => congrArg F (Subsingleton.elim x 0)
  have hli : LocallyIntegrable F := by rw [hF]; exact locallyIntegrable_const _
  have hK : ∀ K : Set (Rd 0), IsCompact K → MemLp F 2 (volume.restrict K) := fun K hK => by
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    rw [hF]; exact memLp_const _
  refine ⟨hK, fun α _ => ⟨F, ⟨hli, hli, fun φ hφ hφc => ?_⟩, hK⟩⟩
  have hα : α = 0 := Subsingleton.elim _ _
  subst hα
  have ht : ∀ x, IsWeakDerivative.testDeriv 0 φ x = φ x := IsWeakDerivative.testDeriv_zero φ
  simp only [ht, IsWeakDerivative.order, Pi.zero_apply, Finset.sum_const_zero, pow_zero, one_mul]

/-! ### S7. `∇F ∈ L²_loc` -/

/-- **Subgoal** (Remark 5.4 sufficient, S7.1: case (a), `d ≥ 2`: `∂_i F ∈ W^{1,p}` lies in
`L^{dp/(d-p)}_loc ⊂ L²_loc`). -/
theorem grad_memLp_two_loc_case_a {d : ℕ} (hd : 2 ≤ d) {s p : ℝ} (_hs : s ∈ Ioo (0 : ℝ) 1)
    (hp : 1 < p) (hp2 : p < 2) (hcase : 1 / p - 1 / 2 ≤ 1 / (d : ℝ)) {F : Rd d → ℝ}
    (hF : MemW2PlusS s p F) {G : Rd d → Rd d} (hG : IsWeakGradient F G) (i : Fin d) :
    ∀ K : Set (Rd d), IsCompact K → MemLp (fun x => Rd.coord i (G x)) 2 (volume.restrict K) := by
  obtain ⟨hW2, H, hH, -⟩ := hF
  obtain ⟨hpd, h2⟩ := exponents_case_a hd hp hp2 hcase
  obtain ⟨G', hG', hG'p⟩ := exists_weakGradient (memW_one_of_memW_two hW2)
  have hfp : MemLp (fun x => Rd.coord i (G x)) (ENNReal.ofReal p) :=
    (hG'p i).ae_eq (IsWeakDerivative.ae_unique (hG' i) (hG i))
  set Gi : Rd d → Rd d := fun x => ∑ j, Rd.coord i (H x (Rd.basisVec j)) • Rd.basisVec j
    with hGi
  have hc : ∀ x j, Rd.coord j (Gi x) = Rd.coord i (H x (Rd.basisVec j)) := fun x j => by
    simp [hGi, Rd.coord, Rd.basisVec, EuclideanSpace.inner_single_right, Pi.single_apply]
  have hGiw : IsWeakGradient (fun x => Rd.coord i (G x)) Gi := fun j => by
    simp only [hc]; exact isWeakDerivative_gradient_coord hG hH i j
  have h := memLp_loc_of_weakGradient hp.le hpd (fun K _ => memLp_restrict_of_memLp hfp K) hGiw
    fun j K _ => by
      simp only [hc]; exact memLp_restrict_of_memLp (memLp_hessian_coord hW2 hH i j) K
  intro K hK
  refine memLp_restrict_mono_exponent ?_ hK (h K hK)
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact ENNReal.ofReal_le_ofReal h2

/-- **Subgoal** (Remark 5.4 sufficient, S7.2: case (b), `d ≥ 2`: `∂_j ∂_i F ∈ W^{s,p} ⊂ L^r`
(S4.8), `∂_i F ∈ L^r_loc`, then GNS (S5.7) gives `∂_i F ∈ L^{dr/(d-r)}_loc ⊂ L²_loc`). -/
theorem grad_memLp_two_loc_case_b {d : ℕ} (hd : 2 ≤ d) {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hp : 1 < p) (hcase : 1 / (d : ℝ) < 1 / p - 1 / 2)
    (hcond : (d : ℝ) * (1 / p - 1 / 2) < 1 + s) {F : Rd d → ℝ}
    (hF : MemW2PlusS s p F) {G : Rd d → Rd d} (hG : IsWeakGradient F G) (i : Fin d) :
    ∀ K : Set (Rd d), IsCompact K → MemLp (fun x => Rd.coord i (G x)) 2 (volume.restrict K) := by
  obtain ⟨hW2, H, hH, hHg⟩ := hF
  have hd0 : 0 < d := by omega
  have hsp := exponents_case_b_sp hd hs hp hcase
  obtain ⟨hr1, hrd⟩ := exponents_case_b_r hd hs hp hcase
  have h2 := exponents_case_b_two_le hd hs hp hcase hcond
  obtain ⟨hpd, hrle⟩ := exponents_case_b_le hd hs hp hcase
  obtain ⟨G', hG', hG'p⟩ := exists_weakGradient (memW_one_of_memW_two hW2)
  have hfp : MemLp (fun x => Rd.coord i (G x)) (ENNReal.ofReal p) :=
    (hG'p i).ae_eq (IsWeakDerivative.ae_unique (hG' i) (hG i))
  -- the gradient `G_i` of `∂_i F`: the `i`-th row of the Hessian
  set Gi : Rd d → Rd d := fun x => ∑ j, Rd.coord i (H x (Rd.basisVec j)) • Rd.basisVec j
    with hGi
  have hc : ∀ x j, Rd.coord j (Gi x) = Rd.coord i (H x (Rd.basisVec j)) := fun x j => by
    simp [hGi, Rd.coord, Rd.basisVec, EuclideanSpace.inner_single_right, Pi.single_apply]
  have hGiw : IsWeakGradient (fun x => Rd.coord i (G x)) Gi := fun j => by
    simp only [hc]; exact isWeakDerivative_gradient_coord hG hH i j
  -- `∂_j ∂_i F ∈ W^{s,p} ⊂ L^r`, `r = dp/(d - sp)` (S4.8)
  have hHr : ∀ j, MemLp (fun x => Rd.coord i (H x (Rd.basisVec j)))
      (ENNReal.ofReal (d * p / (d - s * p))) := fun j =>
    memLp_of_gagliardo hd0 hs hp.le hsp (memLp_hessian_coord hW2 hH i j)
      ((gagliardo_hessian_coord_le (by linarith) H i j).trans_lt hHg)
  -- `∂_i F ∈ W^{1,p}_loc ⊂ L^{dp/(d-p)}_loc ⊂ L^r_loc` (S5.7, S6.5)
  have hfq := memLp_loc_of_weakGradient hp.le hpd (fun K _ => memLp_restrict_of_memLp hfp K)
    hGiw fun j K _ => by
      simp only [hc]; exact memLp_restrict_of_memLp (memLp_hessian_coord hW2 hH i j) K
  have hfr : ∀ K : Set (Rd d), IsCompact K → MemLp (fun x => Rd.coord i (G x))
      (ENNReal.ofReal (d * p / (d - s * p))) (volume.restrict K) := fun K hK =>
    memLp_restrict_mono_exponent (ENNReal.ofReal_le_ofReal hrle) hK (hfq K hK)
  -- GNS with exponent `r` (S5.7, S6.4)
  have h := memLp_loc_of_weakGradient hr1 hrd hfr hGiw fun j K _ => by
    simp only [hc]; exact memLp_restrict_of_memLp (hHr j) K
  intro K hK
  refine memLp_restrict_mono_exponent ?_ hK (h K hK)
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact ENNReal.ofReal_le_ofReal h2

/-- **Subgoal** (Remark 5.4 sufficient, S7.3: `d = 1`: `∂_0 F ∈ W^{1,p}(ℝ)` is `L²_loc`
(S6.6)). -/
theorem grad_memLp_two_loc_dim_one {s p : ℝ} (_hp : 1 < p) {F : Rd 1 → ℝ}
    (hF : MemW2PlusS s p F) {G : Rd 1 → Rd 1} (hG : IsWeakGradient F G) (i : Fin 1) :
    ∀ K : Set (Rd 1), IsCompact K → MemLp (fun x => Rd.coord i (G x)) 2 (volume.restrict K) := by
  obtain ⟨-, H, hH, -⟩ := hF
  exact memLp_two_loc_dim_one (isWeakDerivative_gradient_coord hG hH i 0)

/-- **Subgoal** (Remark 5.4 sufficient, S7.4: `∇F ∈ L²_loc` in every case (S1.5 / S7.1–S7.3)). -/
theorem exists_grad_memLp_two_loc {d : ℕ} {s p : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hp : 1 < p)
    {F : Rd d → ℝ} (hF : MemW2PlusS s p F) (hcond : (d : ℝ) * (1 / p - 1 / 2) < 1 + s) :
    ∃ G : Rd d → Rd d, IsWeakGradient F G ∧ ∀ i, ∀ K : Set (Rd d), IsCompact K →
      MemLp (fun x => Rd.coord i (G x)) 2 (volume.restrict K) := by
  obtain ⟨G, hG, hGp⟩ := exists_weakGradient (memW_one_of_memW_two hF.1)
  refine ⟨G, hG, fun i => ?_⟩
  rcases le_or_gt 2 p with hp2 | hp2
  · -- `p ≥ 2`: Hölder on compact sets
    intro K hK
    refine memLp_restrict_mono_exponent ?_ hK (memLp_restrict_of_memLp (hGp i) K)
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal hp2
  rcases Nat.lt_or_ge d 2 with hd | hd
  · interval_cases d
    · exact i.elim0
    · exact grad_memLp_two_loc_dim_one hp hF hG i
  rcases le_or_gt (1 / p - 1 / 2) (1 / (d : ℝ)) with hcase | hcase
  · exact grad_memLp_two_loc_case_a hd hs hp hp2 hcase hF hG i
  · exact grad_memLp_two_loc_case_b hd hs hp hcase hcond hF hG i

/-! ### S8. `F ∈ L²_loc` -/

/-- **Subgoal** (Remark 5.4 sufficient, S8.1: `d = 1`: `F` with a weak gradient is `L²_loc`). -/
theorem memLp_two_loc_of_grad_dim_one {F : Rd 1 → ℝ} {G : Rd 1 → Rd 1}
    (hG : IsWeakGradient F G) : ∀ K : Set (Rd 1), IsCompact K → MemLp F 2 (volume.restrict K) := by
  exact memLp_two_loc_dim_one (hG 0)

/-- **Subgoal** (Remark 5.4 sufficient, S8.3a: one GNS step (S5.7) with
`r = d/(d - k) ∈ [1, 2]`: `F ∈ L^{d/(d-k)}_loc`, `∇F ∈ L²_loc` give `F ∈ L^{d/(d-k-1)}_loc`). -/
theorem memLp_loc_step {d k : ℕ} (hk : k + 2 ≤ d) (hk2 : 2 * k ≤ d) {F : Rd d → ℝ}
    {G : Rd d → Rd d} (hG : IsWeakGradient F G)
    (hG2 : ∀ i, ∀ K : Set (Rd d), IsCompact K →
      MemLp (fun x => Rd.coord i (G x)) 2 (volume.restrict K))
    (hF : ∀ K : Set (Rd d), IsCompact K →
      MemLp F (ENNReal.ofReal (d / (d - k))) (volume.restrict K)) :
    ∀ K : Set (Rd d), IsCompact K →
      MemLp F (ENNReal.ofReal (d / (d - (k + 1)))) (volume.restrict K) := by
  have hkR : (k : ℝ) + 2 ≤ d := by exact_mod_cast hk
  have hk2R : 2 * (k : ℝ) ≤ d := by exact_mod_cast hk2
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hdk : (0 : ℝ) < d - k := by linarith
  have hdk1 : (0 : ℝ) < d - (k + 1) := by linarith
  set r : ℝ := d / (d - k) with hr_def
  have hr1 : 1 ≤ r := by rw [hr_def, le_div_iff₀ hdk]; linarith
  have hrd : r < d := by rw [hr_def, div_lt_iff₀ hdk]; nlinarith
  have hr2 : r ≤ 2 := by rw [hr_def, div_le_iff₀ hdk]; linarith
  have h := memLp_loc_of_weakGradient hr1 hrd hF hG fun i K hK =>
    memLp_restrict_mono_exponent ((ENNReal.ofReal_le_ofReal hr2).trans_eq (by norm_num)) hK
      (hG2 i K hK)
  have heq : (d : ℝ) * r / (d - r) = d / (d - (k + 1)) := by
    rw [div_eq_div_iff (sub_ne_zero.2 hrd.ne') hdk1.ne', hr_def]
    field_simp
    ring
  rw [heq] at h
  exact h

/-- **Subgoal** (Remark 5.4 sufficient, S8.3b: iterating S8.3a from `F ∈ L¹_loc`:
`F ∈ L^{d/(d-k)}_loc` for `2k ≤ d + 1`). -/
theorem memLp_loc_iterate {d : ℕ} (hd : 2 ≤ d) {F : Rd d → ℝ} {G : Rd d → Rd d}
    (hG : IsWeakGradient F G)
    (hG2 : ∀ i, ∀ K : Set (Rd d), IsCompact K →
      MemLp (fun x => Rd.coord i (G x)) 2 (volume.restrict K)) :
    ∀ k : ℕ, 2 * k ≤ d + 1 → ∀ K : Set (Rd d), IsCompact K →
      MemLp F (ENNReal.ofReal (d / (d - k))) (volume.restrict K) := by
  intro k
  induction k with
  | zero =>
    intro _ K hK
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hli : LocallyIntegrable F := (hG ⟨0, by omega⟩).1
    simp only [Nat.cast_zero, sub_zero, div_self hd0, ENNReal.ofReal_one]
    exact memLp_one_iff_integrable.2 (hli.integrableOn_isCompact hK)
  | succ k ih =>
    intro hk K hK
    have := memLp_loc_step (k := k) (by omega) (by omega) hG hG2 (ih (by omega)) K hK
    simpa [Nat.cast_add, Nat.cast_one] using this

/-- **Subgoal** (Remark 5.4 sufficient, S8.2: `d = 2`: GNS with `r = 1`, `W^{1,1}_loc ⊂ L²_loc`
(one step of S8.3b)). -/
theorem memLp_two_loc_of_grad_dim_two {F : Rd 2 → ℝ} {G : Rd 2 → Rd 2}
    (hG : IsWeakGradient F G)
    (hG2 : ∀ i, ∀ K : Set (Rd 2), IsCompact K →
      MemLp (fun x => Rd.coord i (G x)) 2 (volume.restrict K)) :
    ∀ K : Set (Rd 2), IsCompact K → MemLp F 2 (volume.restrict K) := by
  intro K hK
  have h := memLp_loc_iterate le_rfl hG hG2 1 (by norm_num) K hK
  norm_num at h
  exact h

/-- **Subgoal** (Remark 5.4 sufficient, S8.3: `d ≥ 3`: bootstrap GNS from `L¹_loc` (S8.3b) up to
`L^{d/(d-k)}_loc ⊂ L²_loc` with `k = ⌈d/2⌉`). -/
theorem memLp_two_loc_of_grad_three_le {d : ℕ} (hd : 3 ≤ d) {F : Rd d → ℝ} {G : Rd d → Rd d}
    (hG : IsWeakGradient F G)
    (hG2 : ∀ i, ∀ K : Set (Rd d), IsCompact K →
      MemLp (fun x => Rd.coord i (G x)) 2 (volume.restrict K)) :
    ∀ K : Set (Rd d), IsCompact K → MemLp F 2 (volume.restrict K) := by
  intro K hK
  have h := memLp_loc_iterate (by omega) hG hG2 ((d + 1) / 2) (by omega) K hK
  refine memLp_restrict_mono_exponent ?_ hK h
  have hk : (d : ℝ) ≤ 2 * (((d + 1) / 2 : ℕ) : ℝ) := by
    have : d ≤ 2 * ((d + 1) / 2) := by omega
    exact_mod_cast this
  have hk' : (((d + 1) / 2 : ℕ) : ℝ) < d := by
    have : (d + 1) / 2 < d := by omega
    exact_mod_cast this
  have hdk : (0 : ℝ) < d - (((d + 1) / 2 : ℕ) : ℝ) := by linarith
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ hdk]; linarith)

/-- **Subgoal** (Remark 5.4 sufficient, S8.4: `F ∈ L¹_loc` with `∇F ∈ L²_loc` is `L²_loc`
(S8.1–S8.3; `d = 0` trivially)). -/
theorem memLp_two_loc_of_grad {d : ℕ} {F : Rd d → ℝ} {G : Rd d → Rd d}
    (hG : IsWeakGradient F G)
    (hG2 : ∀ i, ∀ K : Set (Rd d), IsCompact K →
      MemLp (fun x => Rd.coord i (G x)) 2 (volume.restrict K)) :
    ∀ K : Set (Rd d), IsCompact K → MemLp F 2 (volume.restrict K) := by
  rcases Nat.lt_or_ge d 3 with h3 | h3
  · interval_cases d
    · exact (memWLoc_dim_zero F).1
    · exact memLp_two_loc_of_grad_dim_one hG
    · exact memLp_two_loc_of_grad_dim_two hG hG2
  · exact memLp_two_loc_of_grad_three_le h3 hG hG2

end sufficient

end remark_5_4

end WeakPathwiseIto
