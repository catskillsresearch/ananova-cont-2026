/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Sobolev.PreciseRepresentative
public import WeakPathwiseIto.Sobolev.IsLebesguePoint
public import WeakPathwiseIto.Main.Theorem52
public import WeakPathwiseIto.Main.Proposition53Assembly
public import WeakPathwiseIto.Main.IsLocalItoIntegral
public import WeakPathwiseIto.Main.WeakPathwiseIntegral
public import WeakPathwiseIto.Main.WeakCovariation
public import WeakPathwiseIto.Sobolev.MemWLoc
public import WeakPathwiseIto.Sobolev.IsWeakGradient

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

variable {T : ℝ} {d : ℕ}

/-- **Proposition 5.3** (pathwise Föllmer–Protter formula). Let `π` satisfy Assumptions 1 and 2
and `F ∈ W^{2+,p} ∩ W^{2,1} ∩ W^{1,2}_loc`, `1 < p < ∞`, with weak gradient `∇F`, and `F` equal to
its precise representative `F̃` at every Lebesgue point (as in Theorem 5.2). Then, outside a
polar set `E` of starting points (with the weak Hessian `H` and the deterministic smooth
sequence `F_m` of Theorem 5.2's proof fixed beforehand, as in the paper), the pathwise integral
constructed in Theorem 5.1 agrees
`ℙ_x`-almost surely with the stochastic Itô integral `J(t) = ∫_0^t ∇F(B(s)) dB(s)` (the local Itô
integral, `IsLocalItoIntegral`), and
`ℙ_x(F(B(t)) - F(B(0)) = ∫_0^t ∇F(B(s)) dB(s) + ½ [∇F(B), B]_π(t) for every t ∈ [0, T]) = 1`.
The representative `G` of `∇F` is Borel (`hGm`), as in the paper's proof: "Choose a
finite-valued Borel representative of ∇F." (`Rd d`-valued, so finite-valued). Without it,
`G ∘ B` need not be progressively measurable and the statement is false. -/
theorem proposition_5_3 {π : ℕ → Partition T} (hT : 0 < T)
    (h1 : BalancedPartitions π) (h2 : GeometricMeshDecay π) {p : ℝ} (hp : 1 < p)
    {F : Rd d → ℝ} (hF : MemW2Plus p F) (hF1 : MemW 2 1 F) (hFloc : MemWLoc 1 2 F)
    {G : Rd d → Rd d} (hG : IsWeakGradient F G) (hGm : Measurable G)
    (hFrep : ∀ x, IsLebesguePoint F x → F x = preciseRepresentative F x) :
    ∃ H : Rd d → (Rd d →L[ℝ] Rd d), IsWeakHessian F H ∧ ∃ Fm : ℕ → Rd d → ℝ,
      (∀ m, 1 ≤ m → ContDiffBounded 2 (Fm m) ∧ MemW 2 1 (Fm m)) ∧
      ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x₀ ∉ E,
        ∃ J : ℝ → CanonicalWienerSpace d T → ℝ,
          IsLocalItoIntegral x₀ (fun u ω => G (CanonicalWienerSpace.path ω u)) J ∧
          ∀ᵐ ω ∂(CanonicalWienerSpace.P (T := T) x₀),
            ∃ A : ApproximatingSequence π (CanonicalWienerSpace.path ω) F H, A.seq = Fm ∧
              ∀ t ∈ Icc 0 T, weakPathwiseIntegral A t = J t ω ∧
                F (CanonicalWienerSpace.path ω t) - F (CanonicalWienerSpace.path ω 0) =
                  J t ω + 1 / 2 * weakCovariation A t := by
  exact proposition_5_3.proposition_5_3_proof hT h1 h2 hp hF hF1 hFloc hG hGm hFrep

end WeakPathwiseIto
