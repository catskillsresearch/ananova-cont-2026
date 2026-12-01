/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import BrownianMotion.Choquet.Capacity
public import BrownianMotion.Choquet.AnalyticSetPolish
public import WeakPathwiseIto.Bessel.BesselCapacity
public import WeakPathwiseIto.Bessel.NonnegPotentialBasic
public import WeakPathwiseIto.Bessel.Theorem29Steps
public import WeakPathwiseIto.Bessel.HittingSteps

/-!
# Capacitability of the Bessel capacity `B_{1,2}` ([AH96, Thm 2.3.11])

Step P1 of the polar-implies-null chain (`IsBrownianPolar.isNull_of_isBrownianPolar`): a Borel
set of positive `(1,2)`-capacity contains a compact set of positive capacity.

Route: `B_{1,2}` is a Choquet capacity for the paving of compact sets (P1.1: continuity along
decreasing compacts, from outer regularity on compacts; P1.2: continuity along increasing
sequences, from the uniform convexity of `L²`). Choquet capacitability (the theorem) is reused from
the vendored `BrownianMotion.Choquet.Capacity` (`MeasureTheory.IsPavingAnalytic.isCapacitable`,
R. Degenne, pruned copy of RemyDegenne/brownian-motion `497e5e2`, see `PROVENANCE.md`), applied on
the compact Polish space `closedBall 0 R`, where closed sets are compact (P1.3–P1.5). The
Chebyshev-type capacity bound is reused from `theorem_2_9.besselCapacity_superlevel_le`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace besselCapacity

variable {d : ℕ}

/-! ### P1.1: continuity along decreasing sequences of compact sets -/

/-- **Subgoal** (P1.2a; unfolding the infimum): `B_{1,2}(S) < c` gives an admissible
measurable `h ≥ 0` with `g_1 ⋆ h ≥ 1` on `S` and `‖h‖₂² < c`. -/
theorem exists_admissible_lt {S : Set (Rd d)} {c : ℝ≥0∞} (hc : besselCapacity d 1 2 S < c) :
    ∃ h : Rd d → ℝ, Measurable h ∧ 0 ≤ h ∧ (∀ x ∈ S, 1 ≤ BesselSpace.nonnegPotential d 1 h x) ∧
      eLpNorm h 2 volume ^ (2 : ℝ) < c := by
  simp only [besselCapacity, iInf_lt_iff, ENNReal.toReal_ofNat] at hc
  obtain ⟨h, hm, h0, ha, hlt⟩ := hc
  exact ⟨h, hm, h0, ha, hlt⟩

/-- **Subgoal** (P1.1a; outer regularity, [AH96, Prop 2.3.5]): if `B_{1,2}(K) < c`, some open
`U ⊇ K` has `B_{1,2}(U) < c` (compactness of `K` is not needed). Sketch: pick an
admissible `h` with `‖h‖₂² < c`, then `s > 1` with `s² ‖h‖₂² < c`; `U = {g_1 ⋆ h > 1/s}` is open
(lower semicontinuity) and contains `K`, and `s h` is admissible for `U`
(`nonnegPotential_const_mul`). -/
theorem exists_isOpen_lt_of_isCompact {K : Set (Rd d)} {c : ℝ≥0∞}
    (hc : besselCapacity d 1 2 K < c) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ besselCapacity d 1 2 U < c := by
  obtain ⟨h, hm, h0, ha, hlt⟩ := exists_admissible_lt hc
  set a := eLpNorm h 2 volume ^ (2 : ℝ) with ha_def
  have hat : a ≠ ⊤ := (hlt.trans_le le_top).ne
  -- scaling factor `r⁻¹` with `r < 1` close to `1`
  have hcont : Tendsto (fun r : ℝ => ENNReal.ofReal r⁻¹ ^ (2 : ℝ) * a) (𝓝 1)
      (𝓝 (ENNReal.ofReal (1 : ℝ)⁻¹ ^ (2 : ℝ) * a)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inr hat)
    exact ((ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal).tendsto _).comp
      (tendsto_inv₀ one_ne_zero)
  simp only [inv_one, ENNReal.ofReal_one, ENNReal.one_rpow, one_mul] at hcont
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), ENNReal.ofReal r⁻¹ ^ (2 : ℝ) * a < c ∧ r ∈ Ioo 0 1 :=
    ((hcont.eventually (gt_mem_nhds hlt)).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1))
  obtain ⟨r, hr, hr0, hr1⟩ := hev.exists
  have hr0' : 0 ≤ r⁻¹ := inv_nonneg.2 hr0.le
  refine ⟨{x | ENNReal.ofReal r < BesselSpace.nonnegPotential d 1 h x},
    (lowerSemicontinuous_nonnegPotential one_pos hm h0).isOpen_preimage _,
    fun x hx => (ENNReal.ofReal_lt_one.2 hr1).trans_le (ha x hx), lt_of_le_of_lt ?_ hr⟩
  -- `r⁻¹ h` is admissible for the superlevel set
  refine iInf_le_of_le (fun y => r⁻¹ * h y) (iInf_le_of_le (measurable_const.mul hm)
    (iInf_le_of_le (fun y => mul_nonneg hr0' (h0 y)) (iInf_le_of_le ?_ (le_of_eq ?_))))
  · intro x hx
    rw [BesselSpace.nonnegPotential_const_mul one_ne_zero hr0']
    calc (1 : ℝ≥0∞) = ENNReal.ofReal r⁻¹ * ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_mul hr0', inv_mul_cancel₀ hr0.ne', ENNReal.ofReal_one]
      _ ≤ _ := by show _ ≤ ENNReal.ofReal r⁻¹ * _; gcongr; exact le_of_lt hx
  · have hs : (fun y => r⁻¹ * h y) = r⁻¹ • h := rfl
    rw [hs, eLpNorm_const_smul, ENNReal.toReal_ofNat,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      Real.enorm_of_nonneg hr0']

/-- **Subgoal** (P1.1b; compactness): if decreasing compacts have intersection inside an open
`U`, one of them already lies in `U` (finite intersection property). -/
theorem exists_subset_of_antitone_isCompact {K : ℕ → Set (Rd d)} (hK : Antitone K)
    (hKc : ∀ n, IsCompact (K n)) {U : Set (Rd d)} (hU : IsOpen U) (hKU : ⋂ n, K n ⊆ U) :
    ∃ n, K n ⊆ U := by
  exact exists_subset_nhds_of_isCompact (hK.directed_ge) hKc (hU.mem_nhdsSet.2 hKU)

/-- **Subgoal** (P1.1): `B_{1,2}` is continuous along decreasing sequences of compact sets.
Sketch: `≤` by monotonicity; for `c > B(⋂ K_n)` take `U` from P1.1a and `n` from P1.1b. -/
theorem iInter_antitone_isCompact {K : ℕ → Set (Rd d)} (hK : Antitone K)
    (hKc : ∀ n, IsCompact (K n)) :
    besselCapacity d 1 2 (⋂ n, K n) = ⨅ n, besselCapacity d 1 2 (K n) := by
  refine le_antisymm (le_iInf fun n => mono (iInter_subset _ n)) ?_
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨U, hU, hKU, hUc⟩ := exists_isOpen_lt_of_isCompact hc
  obtain ⟨n, hn⟩ := exists_subset_of_antitone_isCompact hK hKc hU hKU
  exact (iInf_le _ n).trans_lt ((mono hn).trans_lt hUc)

/-! ### P1.2: continuity along increasing sequences ([AH96, Prop 2.3.12]) -/

/-- **Subgoal** (P1.2b; potentials are additive): `g_1 ⋆ (h₁ + h₂) = g_1 ⋆ h₁ + g_1 ⋆ h₂` for
measurable `h₁, h₂ ≥ 0` (`lintegral_add_left`, `ofReal_add`). -/
theorem nonnegPotential_add {h₁ h₂ : Rd d → ℝ} (hm₁ : Measurable h₁)
    (h0₁ : 0 ≤ h₁) (h0₂ : 0 ≤ h₂) (x : Rd d) :
    BesselSpace.nonnegPotential d 1 (fun y => h₁ y + h₂ y) x =
      BesselSpace.nonnegPotential d 1 h₁ x + BesselSpace.nonnegPotential d 1 h₂ x := by
  simp only [BesselSpace.nonnegPotential, one_ne_zero, ite_false]
  have hg : Measurable fun y : Rd d => ENNReal.ofReal (besselKernel d 1 (x - y)) :=
    (lowerSemicontinuous_besselKernel (d := d) one_pos).measurable.comp
      (measurable_const.sub measurable_id)
  rw [← lintegral_add_left (f := fun y => ENNReal.ofReal (besselKernel d 1 (x - y)) *
    ENNReal.ofReal (h₁ y)) (hg.mul (ENNReal.measurable_ofReal.comp hm₁))]
  refine lintegral_congr fun y => ?_
  rw [ENNReal.ofReal_add (h0₁ y) (h0₂ y), mul_add]

/-- **Subgoal** (P1.2c; midpoints stay admissible): if `h₁` is admissible for `S₁` and `h₂` for
`S₂ ⊇ S₁`, then `(h₁ + h₂)/2` is admissible for `S₁`, so `B(S₁) ≤ ‖(h₁ + h₂)/2‖₂²`
(P1.2b, `nonnegPotential_const_mul`). -/
theorem le_midpoint {S₁ S₂ : Set (Rd d)} (hS : S₁ ⊆ S₂) {h₁ h₂ : Rd d → ℝ}
    (hm₁ : Measurable h₁) (hm₂ : Measurable h₂) (h0₁ : 0 ≤ h₁) (h0₂ : 0 ≤ h₂)
    (ha₁ : ∀ x ∈ S₁, 1 ≤ BesselSpace.nonnegPotential d 1 h₁ x)
    (ha₂ : ∀ x ∈ S₂, 1 ≤ BesselSpace.nonnegPotential d 1 h₂ x) :
    besselCapacity d 1 2 S₁ ≤ eLpNorm (fun y => (h₁ y + h₂ y) / 2) 2 volume ^ (2 : ℝ) := by
  have hk : (fun y => (h₁ y + h₂ y) / 2) = fun y => (1 / 2 : ℝ) * (h₁ y + h₂ y) := by
    funext y; ring
  refine iInf_le_of_le (fun y => (h₁ y + h₂ y) / 2) (iInf_le_of_le
    ((hm₁.add hm₂).div_const 2) (iInf_le_of_le
    (fun y => div_nonneg (add_nonneg (h0₁ y) (h0₂ y)) zero_le_two) (iInf_le_of_le ?_ le_rfl)))
  intro x hx
  rw [hk, BesselSpace.nonnegPotential_const_mul one_ne_zero (by norm_num)]
  simp only
  rw [nonnegPotential_add hm₁ h0₁ h0₂]
  calc (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) * (1 + 1) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one zero_le_one,
          ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
    _ ≤ _ := by gcongr; exacts [ha₁ x hx, ha₂ x (hS hx)]

/-- **Subgoal** (P1.2d; parallelogram law in `L²`):
`‖(f - g)/2‖² = (‖f‖² + ‖g‖²)/2 - ‖(f + g)/2‖²`, as real integrals of squares. -/
theorem integral_sq_half_sub {f g : Rd d → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x, ((f x - g x) / 2) ^ 2 =
      ((∫ x, f x ^ 2) + ∫ x, g x ^ 2) / 2 - ∫ x, ((f x + g x) / 2) ^ 2 := by
  have h1 := hf.integrable_sq
  have h2 := hg.integrable_sq
  have h3 : Integrable (fun x => ((f x + g x) / 2) ^ 2) volume :=
    (MemLp.integrable_sq (MemLp.const_mul (MemLp.add hf hg) 2⁻¹)).congr
      (Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring)
  rw [← integral_add h1 h2, ← integral_div]
  rw [← integral_sub (f := fun a => (f a ^ 2 + g a ^ 2) / 2) ((h1.add h2).div_const 2) h3]
  congr 1 with x
  ring

/-- **Subgoal** (P1.2e0; `L²` norm as a real integral): for `f ∈ L²`,
`‖f‖₂² = ∫ f²` (`brownianHitting.eLpNorm_two_sq`, `lintegral_enorm_sq_eq_ofReal`). -/
theorem eLpNorm_rpow_two_eq_ofReal_integral {f : Rd d → ℝ} (hf : MemLp f 2 volume) :
    eLpNorm f 2 volume ^ (2 : ℝ) = ENNReal.ofReal (∫ x, f x ^ 2) := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
    brownianHitting.eLpNorm_two_sq hf.aestronglyMeasurable,
    brownianHitting.lintegral_enorm_sq_eq_ofReal hf]
  simp only [Real.norm_eq_abs, sq_abs]

/-- **Subgoal** (P1.2e1; the uniform-convexity estimate): for `n ≤ m`, near-optimal admissible
`h_n, h_m` satisfy `∫ ((h_n - h_m)/2)² ≤ (B(A_m) - B(A_n))/2 + 1/(n+1)`. Sketch: P1.2c gives
`B(A_n) ≤ ∫ ((h_n + h_m)/2)²`; P1.2d gives `∫ ((h_n - h_m)/2)² = (∫ h_n² + ∫ h_m²)/2 -
∫ ((h_n + h_m)/2)²`; and `∫ h_k² ≤ B(A_k) + 1/(k+1)` (P1.2e0), with `1/(m+1) ≤ 1/(n+1)`. -/
theorem integral_sq_half_sub_le {A : ℕ → Set (Rd d)} (hA : Monotone A) {h : ℕ → Rd d → ℝ}
    (hm : ∀ n, Measurable (h n)) (h0 : ∀ n, 0 ≤ h n)
    (ha : ∀ n, ∀ x ∈ A n, 1 ≤ BesselSpace.nonnegPotential d 1 (h n) x)
    (hL2 : ∀ n, MemLp (h n) 2 volume) (hfin : ∀ n, besselCapacity d 1 2 (A n) ≠ ⊤)
    (hle : ∀ n, eLpNorm (h n) 2 volume ^ (2 : ℝ) ≤
      besselCapacity d 1 2 (A n) + ((n : ℝ≥0∞) + 1)⁻¹) {n m : ℕ} (hnm : n ≤ m) :
    ∫ x, ((h n x - h m x) / 2) ^ 2 ≤
      ((besselCapacity d 1 2 (A m)).toReal - (besselCapacity d 1 2 (A n)).toReal) / 2 +
        1 / ((n : ℝ) + 1) := by
  -- `∫ h_k² ≤ B(A_k) + 1/(k+1)`
  have hk : ∀ k : ℕ,
      ∫ x, h k x ^ 2 ≤ (besselCapacity d 1 2 (A k)).toReal + 1 / ((k : ℝ) + 1) := by
    intro k
    have hne : besselCapacity d 1 2 (A k) + ((k : ℝ≥0∞) + 1)⁻¹ ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨hfin k, ENNReal.inv_ne_top.2 (by positivity)⟩
    have := ENNReal.toReal_mono hne (hle k)
    rw [eLpNorm_rpow_two_eq_ofReal_integral (hL2 k),
      ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg _),
      ENNReal.toReal_add (hfin k) (ENNReal.inv_ne_top.2 (by positivity)),
      ENNReal.toReal_inv] at this
    have hk1 : ((k : ℝ≥0∞) + 1).toReal = (k : ℝ) + 1 := by
      rw [ENNReal.toReal_add (by simp) (by simp)]; simp
    rw [hk1] at this
    simpa [one_div] using this
  -- `B(A_n) ≤ ∫ ((h_n + h_m)/2)²` (P1.2c)
  have hmid : (besselCapacity d 1 2 (A n)).toReal ≤ ∫ x, ((h n x + h m x) / 2) ^ 2 := by
    have hL : MemLp (fun y => (h n y + h m y) / 2) 2 volume := by
      have := MemLp.const_mul (MemLp.add (hL2 n) (hL2 m)) 2⁻¹
      convert this using 1
      funext y; simp only [Pi.add_apply]; ring
    have := le_midpoint (hA hnm) (hm n) (hm m) (h0 n) (h0 m) (ha n) (ha m)
    rw [eLpNorm_rpow_two_eq_ofReal_integral hL] at this
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top this
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg _)] at this
  have hpar := integral_sq_half_sub (hL2 n) (hL2 m)
  have hnm' : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
  linarith [hk n, hk m]

/-- **Subgoal** (P1.2e2; `L²` distance of the classes): for `f, g ∈ L²`,
`dist (f, g)² = 4 ∫ ((f - g)/2)²` in `Lp ℝ 2` (`Lp.dist_def`, `toLp_sub`, P1.2e0). -/
theorem dist_toLp_sq {f g : Rd d → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    dist (hf.toLp f) (hg.toLp g) ^ 2 = 4 * ∫ x, ((f x - g x) / 2) ^ 2 := by
  have hfg : MemLp (f - g) 2 volume := MemLp.sub hf hg
  rw [dist_eq_norm, ← MemLp.toLp_sub hf hg, Lp.norm_toLp,
    ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, Nat.cast_ofNat,
    eLpNorm_rpow_two_eq_ofReal_integral hfg,
    ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg _), ← integral_const_mul]
  congr 1 with x
  simp only [Pi.sub_apply]
  ring

/-- **Subgoal** (P1.2e3; a Cauchy criterion): if `b` is monotone and bounded above and
`dist (F n, F m)² ≤ 2 (b m - b n) + 4/(n+1)` for `n ≤ m`, then `F` is Cauchy. Sketch: `b`
converges, so `b m - b n → 0` uniformly in `m ≥ n` (`Metric.cauchySeq_iff'`). -/
theorem cauchySeq_of_sq_dist_le {E : Type*} [PseudoMetricSpace E] {F : ℕ → E} {b : ℕ → ℝ}
    (hb : Monotone b) (hbd : BddAbove (range b))
    (hF : ∀ n m, n ≤ m → dist (F n) (F m) ^ 2 ≤ 2 * (b m - b n) + 4 / ((n : ℝ) + 1)) :
    CauchySeq F := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  set S := ⨆ n, b n with hS
  have hbS : ∀ n, b n ≤ S := fun n => le_ciSup hbd n
  have hlim : Tendsto b atTop (𝓝 S) := tendsto_atTop_ciSup hb hbd
  have h4 : Tendsto (fun n : ℕ => 4 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4
    rw [mul_zero] at this
    exact this.congr fun n => by ring
  have hε2 : 0 < ε ^ 2 / 4 := by positivity
  obtain ⟨N, hN1, hN2⟩ := ((hlim.eventually (lt_mem_nhds (by linarith : S - ε ^ 2 / 4 < S))).and
    (h4.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε ^ 2 / 2)))).exists
  refine ⟨N, fun n hn => ?_⟩
  have hsq : dist (F n) (F N) ^ 2 < ε ^ 2 := by
    rw [dist_comm]
    calc dist (F N) (F n) ^ 2 ≤ 2 * (b n - b N) + 4 / ((N : ℝ) + 1) := hF N n hn
      _ < ε ^ 2 := by linarith [hbS n]
  exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 hsq

/-- **Subgoal** (P1.2e; near-optimal admissible functions are Cauchy): for increasing `A_n` with
`B(A_n) ≤ L < ∞`, admissible `h_n` with `‖h_n‖₂² ≤ B(A_n) + 1/(n+1)` form a Cauchy sequence in
`L²`. Sketch: for `n ≤ m`, P1.2c and P1.2d give
`‖(h_n - h_m)/2‖² ≤ (B(A_n) + B(A_m))/2 + 1/(n+1) - B(A_n)`, which tends to `0` because `B(A_n)`
increases to a finite limit. -/
theorem cauchySeq_admissible {A : ℕ → Set (Rd d)} (hA : Monotone A) {L : ℝ≥0∞} (hL : L ≠ ⊤)
    (hAL : ∀ n, besselCapacity d 1 2 (A n) ≤ L) {h : ℕ → Rd d → ℝ}
    (hm : ∀ n, Measurable (h n)) (h0 : ∀ n, 0 ≤ h n)
    (ha : ∀ n, ∀ x ∈ A n, 1 ≤ BesselSpace.nonnegPotential d 1 (h n) x)
    (hle : ∀ n, eLpNorm (h n) 2 volume ^ (2 : ℝ) ≤
      besselCapacity d 1 2 (A n) + ((n : ℝ≥0∞) + 1)⁻¹) :
    ∃ hL2 : ∀ n, MemLp (h n) 2 volume, CauchySeq fun n => (hL2 n).toLp (h n) := by
  have hfin : ∀ n, besselCapacity d 1 2 (A n) ≠ ⊤ := fun n => ne_top_of_le_ne_top hL (hAL n)
  have hL2 : ∀ n, MemLp (h n) 2 volume := by
    intro n
    rw [memLp_iff, lt_top_iff_ne_top]
    intro htop
    have hne : besselCapacity d 1 2 (A n) + ((n : ℝ≥0∞) + 1)⁻¹ ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨hfin n, ENNReal.inv_ne_top.2 (by positivity)⟩
    have := hle n
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at this
    exact hne (top_le_iff.1 this)
  refine ⟨hL2, cauchySeq_of_sq_dist_le (b := fun n => (besselCapacity d 1 2 (A n)).toReal)
    (fun n m hnm => ENNReal.toReal_mono (hfin m) (mono (hA hnm)))
    ⟨L.toReal, ?_⟩ fun n m hnm => ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ENNReal.toReal_mono hL (hAL n)
  · rw [dist_toLp_sq]
    have := integral_sq_half_sub_le hA hm h0 ha hL2 hfin hle hnm
    have h4 : 4 / ((n : ℝ) + 1) = 4 * (1 / ((n : ℝ) + 1)) := by ring
    linarith

/-- **Subgoal** (P1.2f; completeness of `L²` with a nonnegative Borel limit): an `L²`-Cauchy
sequence of nonnegative functions converges in `L²` to a measurable `h ≥ 0` (`Lp` is complete;
take a Borel version of the limit and its positive part, which is a.e. equal). -/
theorem exists_tendsto_of_cauchySeq {h : ℕ → Rd d → ℝ} (h0 : ∀ n, 0 ≤ h n)
    (hL2 : ∀ n, MemLp (h n) 2 volume) (hc : CauchySeq fun n => (hL2 n).toLp (h n)) :
    ∃ g : Rd d → ℝ, Measurable g ∧ 0 ≤ g ∧ MemLp g 2 volume ∧
      Tendsto (fun n => eLpNorm (h n - g) 2 volume) atTop (𝓝 0) := by
  -- the `L²` limit `F` and a Borel version `g₀` of it
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hc
  have hFm := Lp.aestronglyMeasurable F
  set g₀ : Rd d → ℝ := hFm.mk F with hg₀
  have hg₀m : Measurable g₀ := hFm.stronglyMeasurable_mk.measurable
  have hlim₀ : Tendsto (fun n => eLpNorm (h n - g₀) 2 volume) atTop (𝓝 0) := by
    have := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ F).1 hF
    refine this.congr fun n => eLpNorm_congr_ae ?_
    exact ((hL2 n).coeFn_toLp).sub hFm.ae_eq_mk
  -- its positive part is closer to every `h_n ≥ 0`
  refine ⟨fun x => max (g₀ x) 0, hg₀m.max measurable_const, fun x => le_max_right _ _, ?_, ?_⟩
  · rw [memLp_iff]
    calc eLpNorm (fun x => max (g₀ x) 0) 2 volume ≤ eLpNorm g₀ 2 volume :=
          eLpNorm_mono (hg₀m.max measurable_const).aestronglyMeasurable fun x => by
            simp only [Real.norm_eq_abs]
            rcases le_total (g₀ x) 0 with hx | hx
            · simp [max_eq_right hx]
            · simp [max_eq_left hx]
      _ = eLpNorm F 2 volume := eLpNorm_congr_ae hFm.ae_eq_mk.symm
      _ < ⊤ := Lp.eLpNorm_lt_top F
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim₀
      (fun _ => zero_le) fun n => eLpNorm_mono
        ((hL2 n).aestronglyMeasurable.sub (hg₀m.max measurable_const).aestronglyMeasurable)
        fun x => ?_
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    have := h0 n x
    rcases le_total (g₀ x) 0 with hx | hx
    · rw [max_eq_right hx, sub_zero, abs_of_nonneg this]
      exact (le_abs_self _).trans' (by linarith)
    · rw [max_eq_left hx]

/-- **Subgoal** (P1.2g; fast subsequence): `L²` convergence gives a strictly increasing
subsequence with `‖h_{n_j} - g‖₂ ≤ (1/4)^j`. -/
theorem exists_fast_subseq {h : ℕ → Rd d → ℝ} {g : Rd d → ℝ}
    (hlim : Tendsto (fun n => eLpNorm (h n - g) 2 volume) atTop (𝓝 0)) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ j, eLpNorm (h (n j) - g) 2 volume ≤ (1 / 4 : ℝ≥0∞) ^ j := by
  have hev : ∀ j : ℕ, ∀ᶠ k in atTop, eLpNorm (h k - g) 2 volume ≤ (1 / 4 : ℝ≥0∞) ^ j :=
    fun j => (ENNReal.tendsto_nhds_zero.1 hlim) _
      (ENNReal.pow_pos (by norm_num : (0 : ℝ≥0∞) < 1 / 4) j)
  exact Filter.extraction_forall_of_eventually hev

/-- **Subgoal** (P1.2h; the limit's norm): if `‖h_n‖₂² ≤ b_n` and `h_n → g` in `L²`, then
`‖g‖₂² ≤ liminf b_n`; stated with an eventual bound `b_n ≤ L + 1/(n+1)`
(continuity of the `L²` norm). -/
theorem eLpNorm_sq_le_of_tendsto {h : ℕ → Rd d → ℝ} {g : Rd d → ℝ}
    (hlim : Tendsto (fun n => eLpNorm (h n - g) 2 volume) atTop (𝓝 0)) {L : ℝ≥0∞}
    (hle : ∀ n, eLpNorm (h n) 2 volume ^ (2 : ℝ) ≤ L + ((n : ℝ≥0∞) + 1)⁻¹) :
    eLpNorm g 2 volume ^ (2 : ℝ) ≤ L := by
  -- `‖g‖ ≤ ‖h_n‖ + ‖h_n - g‖ ≤ (L + 1/(n+1))^{1/2} + ‖h_n - g‖ → L^{1/2}`
  have hb : ∀ n : ℕ, eLpNorm g 2 volume ≤
      (L + ((n : ℝ≥0∞) + 1)⁻¹) ^ (1 / 2 : ℝ) + eLpNorm (h n - g) 2 volume := by
    intro n
    have hgn : g = h n - (h n - g) := by funext x; simp
    calc eLpNorm g 2 volume = eLpNorm (h n - (h n - g)) 2 volume := by rw [← hgn]
      _ ≤ eLpNorm (h n) 2 volume + eLpNorm (h n - g) 2 volume :=
          eLpNorm_sub_le one_le_two
      _ ≤ _ := by
          gcongr
          calc eLpNorm (h n) 2 volume = (eLpNorm (h n) 2 volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
                rw [← ENNReal.rpow_mul]; norm_num
            _ ≤ _ := ENNReal.rpow_le_rpow (hle n) (by norm_num)
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using this
  have hT : Tendsto (fun n : ℕ => (L + ((n : ℝ≥0∞) + 1)⁻¹) ^ (1 / 2 : ℝ) +
      eLpNorm (h n - g) 2 volume) atTop (𝓝 (L ^ (1 / 2 : ℝ) + 0)) := by
    refine Tendsto.add ?_ hlim
    have h1 : Tendsto (fun n : ℕ => L + ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 (L + 0)) :=
      tendsto_const_nhds.add hinv
    rw [add_zero] at h1
    exact (ENNReal.continuous_rpow_const.tendsto L).comp h1
  have hgL : eLpNorm g 2 volume ≤ L ^ (1 / 2 : ℝ) := by
    rw [← add_zero (L ^ (1 / 2 : ℝ))]
    exact ge_of_tendsto' hT hb
  calc eLpNorm g 2 volume ^ (2 : ℝ) ≤ (L ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow hgL (by norm_num)
    _ = L := by rw [← ENNReal.rpow_mul]; norm_num

/-- **Subgoal** (P1.2i; potentials are subadditive under perturbation):
`g_1 ⋆ h' ≤ g_1 ⋆ h + g_1 ⋆ |h' - h|` pointwise, for measurable `h, h'` (`ofReal` is
subadditive, then `lintegral_add_right`). -/
theorem nonnegPotential_le_add_abs_sub {h h' : Rd d → ℝ} (hm : Measurable h) (x : Rd d) :
    BesselSpace.nonnegPotential d 1 h' x ≤
      BesselSpace.nonnegPotential d 1 h x +
        BesselSpace.nonnegPotential d 1 (fun y => |h' y - h y|) x := by
  simp only [BesselSpace.nonnegPotential, one_ne_zero, ite_false]
  have hg : Measurable fun y : Rd d => ENNReal.ofReal (besselKernel d 1 (x - y)) :=
    (lowerSemicontinuous_besselKernel (d := d) one_pos).measurable.comp
      (measurable_const.sub measurable_id)
  rw [← lintegral_add_left (f := fun y => ENNReal.ofReal (besselKernel d 1 (x - y)) *
    ENNReal.ofReal (h y)) (hg.mul (ENNReal.measurable_ofReal.comp hm))]
  refine lintegral_mono fun y => ?_
  rw [← mul_add]
  gcongr
  calc ENNReal.ofReal (h' y) ≤ ENNReal.ofReal (h y + |h' y - h y|) :=
        ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (h' y - h y)])
    _ ≤ _ := ENNReal.ofReal_add_le

/-- **Subgoal** (P1.2j; exceptional sets have small capacity): if `‖u_j‖₂ ≤ (1/4)^j`, the sets
`E_j = {g_1 ⋆ |u_j| > (1/2)^j}` satisfy `B(⋃_{j ≥ J} E_j) ≤ ∑_j 4^{-(j+J)}` (countable
subadditivity `iUnion_le` and the Chebyshev bound `theorem_2_9.besselCapacity_superlevel_le`:
`B(E_j) ≤ 4^j ‖u_j‖₂² ≤ 4^{-j}`). -/
theorem besselCapacity_iUnion_exceptional_le {u : ℕ → Rd d → ℝ} (hm : ∀ j, Measurable (u j))
    (hu : ∀ j, eLpNorm (u j) 2 volume ≤ (1 / 4 : ℝ≥0∞) ^ j) (J : ℕ) :
    besselCapacity d 1 2 (⋃ j, {x | ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + J)) <
      BesselSpace.nonnegPotential d 1 (fun y => |u (j + J) y|) x}) ≤
      ∑' j, (1 / 4 : ℝ≥0∞) ^ (j + J) := by
  refine (iUnion_le 1 2 _).trans (ENNReal.tsum_le_tsum fun j => ?_)
  set k := j + J
  have hsl := theorem_2_9.besselCapacity_superlevel_le (d := d) one_ne_zero
    (by norm_num : (1 : ℝ) < 2) (hm k).abs (fun y => abs_nonneg (u k y))
    (by positivity : (0 : ℝ) < (1 / 2) ^ k)
  rw [ENNReal.ofReal_ofNat] at hsl
  refine hsl.trans ?_
  have h4 : ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ (-(2 : ℝ))) = 4 ^ k := by
    rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ← pow_mul, ← inv_pow, show k * 2 = 2 * k by ring, pow_mul]
    norm_num
  have hab : eLpNorm (fun y => |u k y|) 2 volume = eLpNorm (u k) 2 volume := by
    exact eLpNorm_congr_norm_ae (hm k).abs.aestronglyMeasurable (hm k).aestronglyMeasurable
      (Eventually.of_forall fun y => by simp [Real.norm_eq_abs])
  rw [h4, hab]
  calc (4 : ℝ≥0∞) ^ k * eLpNorm (u k) 2 volume ^ (2 : ℝ)
      ≤ 4 ^ k * ((1 / 4 : ℝ≥0∞) ^ k) ^ (2 : ℝ) := by gcongr; exact hu k
    _ = (1 / 4 : ℝ≥0∞) ^ k := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq,
        ← mul_assoc, ← mul_pow]
      rw [show (4 : ℝ≥0∞) * (1 / 4) = 1 by
        rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)], one_pow, one_mul]

/-- **Subgoal** (P1.2k; the limit is admissible off the exceptional set): with `h_{n_j} → g` as
in P1.2g, every `x ∈ ⋃ A_n` outside `⋃_{j ≥ J} E_j` has `g_1 ⋆ g(x) ≥ 1`
(for large `j`, `g_1 ⋆ g(x) ≥ g_1 ⋆ h_{n_j}(x) - (1/2)^j ≥ 1 - (1/2)^j`, P1.2i). -/
theorem one_le_nonnegPotential_off_exceptional {A : ℕ → Set (Rd d)} (hA : Monotone A)
    {h : ℕ → Rd d → ℝ}
    (ha : ∀ n, ∀ x ∈ A n, 1 ≤ BesselSpace.nonnegPotential d 1 (h n) x) {g : Rd d → ℝ}
    (hg : Measurable g) {n : ℕ → ℕ} (hn : StrictMono n) (J : ℕ) {x : Rd d}
    (hx : x ∈ ⋃ k, A k)
    (hxE : x ∉ ⋃ j, {x | ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + J)) <
      BesselSpace.nonnegPotential d 1 (fun y => |h (n (j + J)) y - g y|) x}) :
    1 ≤ BesselSpace.nonnegPotential d 1 g x := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 hx
  simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hxE
  -- for `j ≥ k`: `1 ≤ g_1 ⋆ h_{n(j+J)}(x) ≤ g_1 ⋆ g(x) + (1/2)^(j+J)`
  have hb : ∀ᶠ j in atTop, (1 : ℝ≥0∞) ≤
      BesselSpace.nonnegPotential d 1 g x + ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + J)) := by
    filter_upwards [eventually_ge_atTop k] with j hj
    have hkn : k ≤ n (j + J) := hj.trans ((Nat.le_add_right j J).trans (hn.id_le _))
    calc (1 : ℝ≥0∞) ≤ BesselSpace.nonnegPotential d 1 (h (n (j + J))) x := ha _ x (hA hkn hk)
      _ ≤ _ := nonnegPotential_le_add_abs_sub hg x
      _ ≤ _ := by gcongr; exact hxE j
  have hlim : Tendsto (fun j : ℕ => BesselSpace.nonnegPotential d 1 g x +
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + J))) atTop
      (𝓝 (BesselSpace.nonnegPotential d 1 g x + 0)) := by
    refine tendsto_const_nhds.add ?_
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat J))
  rw [add_zero] at hlim
  exact ge_of_tendsto hlim hb

/-- **Subgoal** (P1.2l; an admissible function bounds the capacity): if `h ≥ 0` is measurable
with `g_1 ⋆ h ≥ 1` on `S`, then `B_{1,2}(S) ≤ ‖h‖₂²` (the infimum in Definition 2.7). -/
theorem le_of_admissible {S : Set (Rd d)} {h : Rd d → ℝ} (hm : Measurable h) (h0 : 0 ≤ h)
    (ha : ∀ x ∈ S, 1 ≤ BesselSpace.nonnegPotential d 1 h x) :
    besselCapacity d 1 2 S ≤ eLpNorm h 2 volume ^ (2 : ℝ) := by
  have := iInf₂_le_of_le (f := fun (h : Rd d → ℝ) (_ : Measurable h) => ⨅ (_ : 0 ≤ h)
    (_ : ∀ x ∈ S, 1 ≤ BesselSpace.nonnegPotential d 1 h x),
    eLpNorm h (2 : ℝ≥0∞) volume ^ (2 : ℝ≥0∞).toReal) h hm (iInf₂_le h0 ha)
  simpa [besselCapacity] using this


/-- **Subgoal** (P1.2m; admissible off an exceptional set): if `g ≥ 0` is measurable with
`g_1 ⋆ g ≥ 1` on `S \ E`, then `B_{1,2}(S) ≤ ‖g‖₂² + B_{1,2}(E)`. Sketch: `S ⊆ (S \ E) ∪ E`,
countable subadditivity `iUnion_le` on the sequence `S \ E, E, ∅, ∅, …`, and P1.2l. -/
theorem le_add_of_admissible_off {S E : Set (Rd d)} {g : Rd d → ℝ} (hg : Measurable g)
    (g0 : 0 ≤ g) (ha : ∀ x ∈ S, x ∉ E → 1 ≤ BesselSpace.nonnegPotential d 1 g x) :
    besselCapacity d 1 2 S ≤ eLpNorm g 2 volume ^ (2 : ℝ) + besselCapacity d 1 2 E := by
  set F : ℕ → Set (Rd d) := fun n => if n = 0 then S \ E else if n = 1 then E else ∅
  have hsub : S ⊆ ⋃ n, F n := fun x hx => by
    by_cases hxE : x ∈ E
    · exact mem_iUnion.2 ⟨1, by simp [F, hxE]⟩
    · exact mem_iUnion.2 ⟨0, by simp [F, hx, hxE]⟩
  refine (mono hsub).trans ((iUnion_le 1 2 F).trans ?_)
  rw [tsum_eq_sum (s := {0, 1}) (fun n hn => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp only [F, hn.1, hn.2, ite_false]; exact isNull_empty_two 1)]
  simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton]
  simp only [F, ite_true, one_ne_zero, ite_false]
  gcongr
  exact le_of_admissible hg g0 fun x hx => ha x hx.1 hx.2


/-- **Subgoal** (P1.2n; near-optimal admissible sequence): if every `B(A_n)` is finite, there are
admissible `h_n` with `‖h_n‖₂² ≤ B(A_n) + 1/(n+1)` (P1.2a for each `n`, then `choose`). -/
theorem exists_admissible_seq {A : ℕ → Set (Rd d)}
    (hfin : ∀ n, besselCapacity d 1 2 (A n) ≠ ⊤) :
    ∃ h : ℕ → Rd d → ℝ, (∀ n, Measurable (h n)) ∧ (∀ n, 0 ≤ h n) ∧
      (∀ n, ∀ x ∈ A n, 1 ≤ BesselSpace.nonnegPotential d 1 (h n) x) ∧
      ∀ n, eLpNorm (h n) 2 volume ^ (2 : ℝ) ≤
        besselCapacity d 1 2 (A n) + ((n : ℝ≥0∞) + 1)⁻¹ := by
  have : ∀ n, ∃ h : Rd d → ℝ, Measurable h ∧ 0 ≤ h ∧
      (∀ x ∈ A n, 1 ≤ BesselSpace.nonnegPotential d 1 h x) ∧
      eLpNorm h 2 volume ^ (2 : ℝ) < besselCapacity d 1 2 (A n) + ((n : ℝ≥0∞) + 1)⁻¹ :=
    fun n => exists_admissible_lt (ENNReal.lt_add_right (hfin n) (by simp))
  choose h hm h0 ha hlt using this
  exact ⟨h, hm, h0, ha, fun n => (hlt n).le⟩


/-- **Subgoal** (P1.2o; geometric tails vanish): `∑_j 4^{-(j+J)} = 4^{-J} · 4/3 → 0`. -/
theorem tendsto_tsum_quarter_pow :
    Tendsto (fun J : ℕ => ∑' j, (1 / 4 : ℝ≥0∞) ^ (j + J)) atTop (𝓝 0) := by
  have h : ∀ J : ℕ, ∑' j, (1 / 4 : ℝ≥0∞) ^ (j + J) = (1 / 4) ^ J * ∑' j, (1 / 4 : ℝ≥0∞) ^ j := by
    intro J; rw [← ENNReal.tsum_mul_left]; congr 1; funext j; rw [pow_add, mul_comm]
  simp_rw [h]
  rw [← zero_mul (∑' j, (1 / 4 : ℝ≥0∞) ^ j)]
  refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
    (Or.inr ?_)
  rw [ENNReal.tsum_geometric]
  refine ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 ?_).ne'
  rw [one_div]; exact ENNReal.inv_lt_one.2 (by norm_num)


/-- **Subgoal** (P1.2): `B_{1,2}` is continuous along increasing sequences of arbitrary sets.
Sketch: `≥` by monotonicity. If `L = sup B(A_n) < ∞`, pick near-optimal `h_n` (P1.2a), which
are Cauchy (P1.2e) with a limit `g` (P1.2f) of norm `‖g‖² ≤ L` (P1.2h); along a fast subsequence
(P1.2g), `g` is admissible off `⋃_{j ≥ J} E_j` (P1.2k), whose capacity is small (P1.2j); by
subadditivity `B(⋃ A_n) ≤ L + ∑_j 4^{-(j+J)}` for every `J`. -/
theorem iUnion_monotone {A : ℕ → Set (Rd d)} (hA : Monotone A) :
    besselCapacity d 1 2 (⋃ n, A n) = ⨆ n, besselCapacity d 1 2 (A n) := by
  refine le_antisymm ?_ (iSup_le fun n => mono (subset_iUnion A n))
  set L := ⨆ n, besselCapacity d 1 2 (A n) with hLdef
  by_cases hL : L = ⊤
  · rw [hL]; exact le_top
  have hAL : ∀ n, besselCapacity d 1 2 (A n) ≤ L := le_iSup (fun n => besselCapacity d 1 2 (A n))
  have hfin : ∀ n, besselCapacity d 1 2 (A n) ≠ ⊤ := fun n => ne_top_of_le_ne_top hL (hAL n)
  -- near-optimal admissible functions, their `L²` limit `g` and a fast subsequence
  obtain ⟨h, hm, h0, ha, hle⟩ := exists_admissible_seq hfin
  obtain ⟨hL2, hc⟩ := cauchySeq_admissible hA hL hAL hm h0 ha hle
  obtain ⟨g, hg, g0, -, hlim⟩ := exists_tendsto_of_cauchySeq h0 hL2 hc
  have hgL : eLpNorm g 2 volume ^ (2 : ℝ) ≤ L :=
    eLpNorm_sq_le_of_tendsto hlim fun n => (hle n).trans (by gcongr; exact hAL n)
  obtain ⟨n, hn, hfast⟩ := exists_fast_subseq hlim
  -- for every `J`, `B(⋃ A) ≤ L + ∑_j 4^{-(j+J)}`
  have hJ : ∀ J : ℕ, besselCapacity d 1 2 (⋃ k, A k) ≤ L + ∑' j, (1 / 4 : ℝ≥0∞) ^ (j + J) := by
    intro J
    refine (le_add_of_admissible_off hg g0 fun x hx hxE =>
      one_le_nonnegPotential_off_exceptional hA ha hg hn J hx hxE).trans ?_
    gcongr
    exact besselCapacity_iUnion_exceptional_le (u := fun j => h (n j) - g)
      (fun j => (hm (n j)).sub hg) hfast J
  have hT := (tendsto_const_nhds (x := L)).add tendsto_tsum_quarter_pow
  rw [add_zero] at hT
  exact ge_of_tendsto' hT hJ


/-! ### P1.3–P1.5: Choquet capacitability in a closed ball -/

/-- **Subgoal** (P1.3a; closed subsets of the ball are compact in `ℝ^d`): the image of a closed
subset of `closedBall 0 R` is closed (the ball is closed) and bounded, hence compact. -/
theorem isCompact_image_ball {R : ℝ} {F : Set (Metric.closedBall (0 : Rd d) R)}
    (hF : IsClosed F) : IsCompact (Subtype.val '' F) :=
  Metric.isCompact_of_isClosed_isBounded
    (Metric.isClosed_closedBall.isClosedMap_subtype_val F hF)
    (Metric.isBounded_closedBall.subset (Subtype.coe_image_subset _ F))

/-- **Subgoal** (P1.3; `B_{1,2}` as a Choquet capacity on `closedBall 0 R` for the paving of
closed sets): `S ↦ B_{1,2}(S)` (on the image in `ℝ^d`) is monotone, continuous along increasing
sequences (P1.2) and along decreasing closed — hence compact — sets (P1.1; the inclusion is
injective, so images commute with intersections). -/
def ballCapacity (R : ℝ) :
    MeasureTheory.Capacity {F : Set (Metric.closedBall (0 : Rd d) R) | IsClosed F} where
  capacityOf S := besselCapacity d 1 2 (Subtype.val '' S)
  mono' S T hST := mono (image_mono hST)
  capacityOf_iUnion f hf := by
    rw [image_iUnion]
    exact iUnion_monotone fun m n hmn => image_mono (hf hmn)
  capacityOf_iInter f hf hp := by
    rw [InjOn.image_iInter_eq Subtype.val_injective.injOn]
    exact iInter_antitone_isCompact (fun m n hmn => image_mono (hf hmn))
      fun n => isCompact_image_ball (hp n)

/-- **Subgoal** (P1.4; Borel sets are analytic for the closed paving of the ball): the trace on
`closedBall 0 R` of a Borel set is `IsPavingAnalytic` for the closed sets (the ball is Polish,
Borel sets are analytic, `AnalyticSet.isPavingAnalytic_isClosed`). -/
theorem isPavingAnalytic_ball {A : Set (Rd d)} (hA : MeasurableSet A) (R : ℝ) :
    IsPavingAnalytic {F : Set (Metric.closedBall (0 : Rd d) R) | IsClosed F}
      (Subtype.val ⁻¹' A) := by
  have : PolishSpace (Metric.closedBall (0 : Rd d) R) :=
    Metric.isClosed_closedBall.polishSpace
  exact (measurable_subtype_coe hA).analyticSet.isPavingAnalytic_isClosed


/-- **Subgoal** (P1.5a): countable intersections of closed sets are closed (members of
`countableInfClosure` of the closed paving). -/
theorem isClosed_of_mem_countableInfClosure {X : Type*} [TopologicalSpace X] {t : Set X}
    (ht : t ∈ countableInfClosure {F : Set X | IsClosed F}) : IsClosed t := by
  rw [mem_countableInfClosure_iff_iInf] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  exact isClosed_iInter hu


/-- **Subgoal** (P1.5; capacitability in a ball): if the trace `A ∩ closedBall 0 R` of a Borel
`A` has positive capacity, `A` contains a compact set of positive capacity. Sketch: Choquet's
theorem (`IsPavingAnalytic.isCapacitable` with P1.3, P1.4) gives a countable intersection `t` of
closed subsets of the ball inside the trace with `B(t) ≥ a > 0`; `t` is closed (P1.5a) in a
compact space, so its image is compact. -/
theorem exists_isCompact_of_ball {A : Set (Rd d)} (hA : MeasurableSet A) (R : ℝ)
    (hpos : besselCapacity d 1 2 (A ∩ Metric.closedBall 0 R) ≠ 0) :
    ∃ K ⊆ A, IsCompact K ∧ besselCapacity d 1 2 K ≠ 0 := by
  set m := ballCapacity (d := d) R
  have hms : m (Subtype.val ⁻¹' A) = besselCapacity d 1 2 (A ∩ Metric.closedBall 0 R) := by
    show besselCapacity d 1 2 (Subtype.val '' (Subtype.val ⁻¹' A)) = _
    rw [Subtype.image_preimage_coe, inter_comm]
  obtain ⟨a, ha0, has⟩ := exists_between (pos_iff_ne_zero.2 (hms ▸ hpos))
  have hcap := (isPavingAnalytic_ball hA R).isCapacitable (m := m)
    (isClosed_empty : IsClosed (∅ : Set (Metric.closedBall (0 : Rd d) R)))
    (fun s hs t ht => IsClosed.inter hs ht) (fun s hs t ht => IsClosed.union hs ht)
  obtain ⟨t, ht, hts, hat⟩ := hcap a has
  refine ⟨Subtype.val '' t, ?_, isCompact_image_ball (isClosed_of_mem_countableInfClosure ht),
    (ha0.trans_le hat).ne'⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hts hy


/-- **Subgoal** (P1.6; reduction to a ball): positive capacity of `A` is already seen on some
`A ∩ closedBall 0 R` (P1.2 with `A_R = A ∩ closedBall 0 R`, whose union is `A`). -/
theorem exists_ball_ne_zero {A : Set (Rd d)} (hpos : besselCapacity d 1 2 A ≠ 0) :
    ∃ R : ℕ, besselCapacity d 1 2 (A ∩ Metric.closedBall 0 R) ≠ 0 := by
  by_contra! h0
  have hU : (⋃ R : ℕ, A ∩ Metric.closedBall 0 R) = A := by
    rw [← inter_iUnion, Metric.iUnion_closedBall_nat, inter_univ]
  have hmono : Monotone fun R : ℕ => A ∩ Metric.closedBall (0 : Rd d) R := fun m n hmn =>
    inter_subset_inter_right _ (Metric.closedBall_subset_closedBall (by exact_mod_cast hmn))
  apply hpos
  rw [← hU, iUnion_monotone hmono]
  simp [h0]


end besselCapacity

end WeakPathwiseIto
