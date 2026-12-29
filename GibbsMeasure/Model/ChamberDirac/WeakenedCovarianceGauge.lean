/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.WeakenedHolderGauge

/-!
# The weakened coarse covariance near a locally gauge-trivial connection

FBM1 Proposition 4.3 (eq:weakened-Gamma-bound) at the complex connections of NLM1 §5.3, in three
dimensions, at the one constant set `(ϑ, C, C_V, C_C)` of `WeakenedHolderGaugeBounds`: the
majorant of the weakened coarse covariance `Γ(t) = 𝓑 + a b'² 𝓑 𝒬 S_0^{sy}(t) 𝒬♯ 𝓑`
(`weakenedCovariance`, NLM1's `Γ_k(s'', B)`) at every complex connection `A` within `θ₁` of a real
reference `A₀` whose links are within `θ₀` of the local gauges `dν_k` on the enlarged cubes.

* `WeakenedCovarianceGaugeBounds`: for `|t_□| ≤ r`,
  `|Γ(t)|(y, y') ≤ (2 e^{ϑ R} / b' + 4 |a| e^{2 |q| Λ θ₁} 2⁶ r^{K_c} C ℓ₁ e^{ϑ D / ℓ₁} e^{2 ϑ R})
  e^{-ϑ d_Y(y, y')}`, under the hypotheses of `WeakenedHolderGaugeBounds`; and every entry of
  `Γ(t')` is holomorphic along every holomorphic curve of connections within `θ₁` of `A₀` (the
  line-holomorphy that Osgood's lemma needs).
* `differentiableOn_weakenedCovariance_apply`: the entries of `Γ(t')` are holomorphic along a
  holomorphic curve of connections on which the local operators of `F_0` are uniformly controlled
  (the covariance analogue of `differentiableOn_weakenedDiracPrimitive_apply`).
* `exists_weakenedFamiliesC_covariance_spec_of_gauge`: one constant set satisfying both
  `WeakenedHolderGaugeBounds` and `WeakenedCovarianceGaugeBounds`, so that NLM1's `G₁`, `G₂`, `G₃`,
  `J_k^#` and `W_k^# = H_k^# Γ̃_k` share one obtain. The proof is that of
  `exists_weakenedFamiliesC_holder_spec_of_gauge` (the phases `e^{i q τ A}` of `A` have
  `|ψ|, |ψ⁻¹| ≤ e^{|q| Λ θ₁}`, the coarse phases are `ψ_L = 1`), followed by the covariance
  conclusion of `exists_weakenedFamiliesC_holder_spec`.

## References

* FBM1: *Chamber fermion locality and local integration*, §4.3, Proposition 4.3.
* NLM1: *The exact nonlinear renormalization step for lattice QED in three dimensions*, §5.3
  (`|Γ_k|_{1,∞} ≤ C_w c_γ`, eq:rgnl-W-bound).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix ChamberDirac
open scoped Kronecker NNReal

namespace AffineSignedPerm

universe uQ

/-! ### The weakened coarse covariance along a holomorphic curve of connections -/

section Holomorphic

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (J sc : ℕ) (Γ : Matrix s s ℂ) {κ' : Type*}
  [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (π : B₁ → Bc)
  (a b c : ℝ) {U : Set ℂ}

/-- **The weakened coarse covariance is holomorphic in the connection** (NLM1's
`Γ_k(s'', B + t Z)`): along a holomorphic curve of nowhere vanishing link fields `z(t)` and unit
phases `ψ(t)`, `ψ_L(t)` on the open set `U`, if the right and left local operators of
`F_0(t) = penalizedOperatorC … (blockPenaltyCoeffs a b c 0)` (with the auxiliary operators
`F_y(t) = chartPenalizedOperatorC … (blockPenaltyCoeffs a b c 0)`) are invertible with majorants
of the local pieces and defects at most `C` and `q < 1` uniformly on `U` (the covariance
conclusions of `exists_weakenedFamiliesC_spec` at each `t`), then for every weakening parameter
`t'` every entry of `Γ(t') = 𝓑 + a b² 𝓑 𝒬 S_0^{sy}(t') 𝒬♯ 𝓑` is holomorphic on `U`. -/
theorem differentiableOn_weakenedCovariance_apply (hJw : J = 3 * (sc / (L * ℓ₁)) / 2)
    (hU : IsOpen U)
    {z : ℂ → CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ l, DifferentiableOn ℂ (fun t ↦ z t l) U) (hz0 : ∀ t ∈ U, ∀ l, z t l ≠ 0)
    {ψ : ℂ → (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hψ : ∀ v, DifferentiableOn ℂ (fun t ↦ (ψ t v : ℂ)) U) {ψL : ℂ → B₁ → ℂˣ}
    (hψL : ∀ e, DifferentiableOn ℂ (fun t ↦ (ψL t e : ℂ)) U)
    (hloc : ∀ t ∈ U, ∀ k, IsUnit (perturbedLocalOperator L ℓ₁ J sc
      (chartPenalizedOperatorC (K := K) γ w ρ L ℓ₁ β₁ M J sc Γ π (ψL t) (z t) (ψ t)
        (blockPenaltyCoeffs a b c 0))
      (penalizedOperatorC γ w ρ p β₁ M Γ π (ψL t) (z t) (ψ t) (blockPenaltyCoeffs a b c 0)) k))
    (hlocL : ∀ t ∈ U, ∀ k, IsUnit (perturbedLocalOperatorLeft L ℓ₁ J sc
      (chartPenalizedOperatorC (K := K) γ w ρ L ℓ₁ β₁ M J sc Γ π (ψL t) (z t) (ψ t)
        (blockPenaltyCoeffs a b c 0))
      (penalizedOperatorC γ w ρ p β₁ M Γ π (ψL t) (z t) (ψ t) (blockPenaltyCoeffs a b c 0)) k))
    {ω : (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) →
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) → ℝ≥0}
    (hω0 : ∀ i j, ω i j ≠ 0) (hωm : ∀ i j k, ω i k ≤ ω i j * ω j k) {C q : ℝ≥0}
    (hP : ∀ t ∈ U, weightedRowNorm ω (∑ k, (perturbedParametrixPiece L ℓ₁ J sc
      (chartPenalizedOperatorC (K := K) γ w ρ L ℓ₁ β₁ M J sc Γ π (ψL t) (z t) (ψ t)
        (blockPenaltyCoeffs a b c 0))
      (penalizedOperatorC γ w ρ p β₁ M Γ π (ψL t) (z t) (ψ t) (blockPenaltyCoeffs a b c 0))
        k).map (‖·‖)) ≤ C)
    (hT : ∀ t ∈ U, weightedRowNorm ω (∑ k, (perturbedParametrixDefect L ℓ₁ J sc
      (chartPenalizedOperatorC (K := K) γ w ρ L ℓ₁ β₁ M J sc Γ π (ψL t) (z t) (ψ t)
        (blockPenaltyCoeffs a b c 0))
      (penalizedOperatorC γ w ρ p β₁ M Γ π (ψL t) (z t) (ψ t) (blockPenaltyCoeffs a b c 0))
        k).map (‖·‖)) ≤ q)
    (hPL : ∀ t ∈ U, weightedRowNorm ω (∑ k, (perturbedParametrixPieceLeft L ℓ₁ J sc
      (chartPenalizedOperatorC (K := K) γ w ρ L ℓ₁ β₁ M J sc Γ π (ψL t) (z t) (ψ t)
        (blockPenaltyCoeffs a b c 0))
      (penalizedOperatorC γ w ρ p β₁ M Γ π (ψL t) (z t) (ψ t) (blockPenaltyCoeffs a b c 0))
        k).map (‖·‖)) ≤ C)
    (hTL : ∀ t ∈ U, weightedRowNorm ω (∑ k, (perturbedParametrixDefectLeft L ℓ₁ J sc
      (chartPenalizedOperatorC (K := K) γ w ρ L ℓ₁ β₁ M J sc Γ π (ψL t) (z t) (ψ t)
        (blockPenaltyCoeffs a b c 0))
      (penalizedOperatorC γ w ρ p β₁ M Γ π (ψL t) (z t) (ψ t) (blockPenaltyCoeffs a b c 0))
        k).map (‖·‖)) ≤ q)
    (hq : q < 1) (t' : κ' → ℂ) (x y : B₁ × s) :
    DifferentiableOn ℂ (fun t ↦ weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ X' π (ψL t) a b c
      (z t) (ψ t) t' x y) U := by
  subst hJw
  have hF := fun i j : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
    differentiableOn_penalizedOperatorC_apply γ w ρ p β₁ M Γ π
    (blockPenaltyCoeffs a b c 0) hz hz0 hψ hψL i j
  have hR := fun (k : Fin (n + 1) → ZMod K) i j ↦
    differentiableOn_chartPenalizedOperatorC_apply γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π
    (blockPenaltyCoeffs a b c 0) hz hz0 hψ hψL k i j
  have hS := fun (Z : Finset κ') (i j : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ↦
    differentiableOn_perturbedPolymerKernelSym_apply L ℓ₁ _ sc X' hU hF hR hloc hlocL hω0 hωm hP
      hT hPL hTL hq Z i j
  have hW : ∀ i j : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      DifferentiableOn ℂ (fun t ↦ weakenedSum (perturbedPolymerKernelSym L ℓ₁
        (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC (K := K) γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π (ψL t)
          (z t) (ψ t) (blockPenaltyCoeffs a b c 0))
        (penalizedOperatorC γ w ρ p β₁ M Γ π (ψL t) (z t) (ψ t) (blockPenaltyCoeffs a b c 0)) X')
          t' i j) U := fun i j ↦ by
    simp only [weakenedSum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact DifferentiableOn.fun_sum fun Z _ ↦ (hS Z i j).const_mul _
  have hB := fun i j : B₁ × s ↦ differentiableOn_coarsePenaltyInverse_apply
    ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ)
    (fun i j ↦ differentiableOn_blockMeanUnits_apply (s := s) π hψL i j) b c 0 i j
  have hQ := fun (i : B₁ × s) (j : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ↦
    differentiableOn_blockAverageUnits_apply (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) hψ i j
  have hQ' : ∀ (i : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (j : B₁ × s),
      DifferentiableOn ℂ (fun t ↦ ((((a * b ^ 2 : ℝ) : ℂ)) • blockLiftUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ t)) i j) U :=
    fun i j ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact (differentiableOn_blockLiftUnits_apply (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) hψ i j).const_mul _
  simp only [weakenedCovariance, Matrix.add_apply]
  exact (hB x y).add (Matrix.differentiableOn_mul_apply (Matrix.differentiableOn_mul_apply
    (Matrix.differentiableOn_mul_apply (Matrix.differentiableOn_mul_apply hB hQ) hW) hQ') hB x y)

end Holomorphic

variable {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **FBM1's weakened covariance bound near a locally gauge-trivial connection at the constants
`(ϑ, C, C_V, C_C)`** (three dimensions; the data and smallness conditions of
`WeakenedHolderGaugeBounds`): at every complex connection `A` within `θ₁` of `A₀`, for `|t_□| ≤ r`,
the block majorant of the weakened coarse covariance `Γ(t)` (NLM1's `Γ_k(s'', B)`) is at most
`(2 e^{ϑ R} / b' + 4 |a| e^{2 |q| Λ θ₁} 2⁶ r^{K_c} C ℓ₁ e^{ϑ D / ℓ₁} e^{2 ϑ R}) e^{-ϑ d_Y(y, y')}`,
`R` the diameter of the coarse blocks `π` in `d_Y`; and along every curve `t ↦ A(t)` of such
connections with holomorphic links on an open `U ⊆ ℂ`, every entry of every `Γ(t')` is holomorphic
on `U` (as the Dirac-primitive clause of `WeakenedHolderGaugeBounds`). -/
def WeakenedCovarianceGaugeBounds (B B₁ Bc : Type*) [DecidableEq B] [DecidableEq B₁]
    [Fintype B₁] [DecidableEq Bc] (L : ℕ) [NeZero L] (b κ ϑ C CV CC : ℝ) : Prop :=
      ∀ (N : ℕ) [NeZero N] (p : (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (2 + 1) → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin (2 + 1) → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      blockMean (s := s)
          (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (a b' c' : ℝ), 0 < b' → 0 ≤ c' →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤ b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re) →
      (∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re) →
      (∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re) →
      ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b') → 0 ≤ a * b' → κ / ℓ₁ ≤ a * b' →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (2 + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ π : B₁ → Bc, (∀ ψ : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) → ℂˣ,
        blockLiftUnits (s := s) (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦
          β₁ v.1) ψ * blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin (2 + 1) → ZMod N) ×
            SignedPerm (Fin (2 + 1)) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ) →
      ∀ (q : ℝ) (τ : (CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ) →ₗ[ℂ]
        ((Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) → ℂ))
        (ctr : (Fin (2 + 1) → ZMod N) → Fin (2 + 1) → ZMod N) (Λ : ℝ), 1 ≤ Λ →
      (∀ x x', β x = β x' → ctr x = ctr x') →
      (∀ (f : (Fin (2 + 1) → ZMod N) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
          p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ)) →
      (∀ (A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℝ) v,
        (τ (fun l ↦ (A l : ℂ)) v).im = 0) →
      (∀ (A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ) v (ε : ℝ),
        (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε) →
      ∀ (A₀ : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℝ)
        (ν : (Fin (2 + 1) → ZMod K) → (Fin (2 + 1) → ZMod N) → ℝ) (θ₀ θ₁ : ℝ), 0 ≤ θ₀ →
      (∀ k x μ, (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
        |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀) →
      CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2 →
      2 * |q| * (Λ * θ₁) ≤ 1 →
      ∀ e : ℝ, (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e) → |a * b'| ≤ e →
      2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 *
          (|ρ| + 1)))) + 4 * e * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * ((2 + 1) * L)) * (4 * |q| * (Λ * θ₁)))))) *
        (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (2 + 3) * r ^ Kc * (CC / sc + (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ *
          (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 * (|ρ| + 1)))) +
          4 * e * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * ((2 + 1) * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤
        1 / 2 →
      ∀ (dY : B₁ → B₁ → ℝ) (D : ℝ), (∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D) →
      (∀ x y z, dY x z ≤ dY x y + dY y z) →
      ∀ R : ℝ, (∀ z z', π z = π z' → dY z z' ≤ R) →
      (∀ A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ, (∀ l, ‖A l - A₀ l‖ ≤ θ₁) →
        ∀ t : κ' → ℂ, (∀ i, ‖t i‖ ≤ r) → ∀ y y' : B₁, blockMajorant Prod.fst Prod.fst
          (weakenedCovariance γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π 1 a b' c'
            (expLinkC q A) (expPhaseC q τ A) t) y y' ≤
          (2 / b' * Real.exp (ϑ * R) + |a| * 4 * (Real.exp (|q| * (Λ * θ₁)) *
            Real.exp (|q| * (Λ * θ₁)) * (2 ^ (2 + 4) * r ^ Kc * (C * ℓ₁))) *
            Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (R + R))) * Real.exp (-(ϑ * dY y y'))) ∧
      ∀ (U : Set ℂ), IsOpen U →
      ∀ A : ℂ → CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ,
      (∀ l, DifferentiableOn ℂ (fun t ↦ A t l) U) → (∀ t ∈ U, ∀ l, ‖A t l - A₀ l‖ ≤ θ₁) →
      ∀ (t' : κ' → ℂ) (x y : B₁ × s),
        DifferentiableOn ℂ (fun t ↦ weakenedCovariance γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc
          Γ X' π 1 a b' c' (expLinkC q (A t)) (expPhaseC q τ (A t)) t' x y) U

/-- **FBM1 Propositions 4.1–4.3 near a locally gauge-trivial connection, with the covariance, at
one constant set** (three dimensions): constants `(ϑ, C, C_V, C_C)` at which both
`WeakenedHolderGaugeBounds` (rows of `H(t)`, majorants of `M(Z)`, short-pair Hölder rows of
`H(t)`, holomorphy) and `WeakenedCovarianceGaugeBounds` (majorant of `Γ(t)`) hold, the rate below
any prescribed `ϑ₁ > 0` (as in `exists_holderParametrix_blockedChamberDirac`). -/
theorem exists_weakenedFamiliesC_covariance_spec_of_gauge
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) (ϑ₁ : ℝ) (hϑ₁ : 0 < ϑ₁) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ϑ ≤ ϑ₁ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ Bc : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc],
      WeakenedHolderGaugeBounds.{uQ} γ w ρ B B₁ Bc L b κ α ϑ C CV CC ∧
        WeakenedCovarianceGaugeBounds γ w ρ B B₁ Bc L b κ ϑ C CV CC := by
  obtain ⟨ϑ, hϑ, hϑ₁, C, hC, CV, hCV, CC, hCC, hspec⟩ :=
    exists_weakenedFamiliesC_holder_spec γ w ρ hγ hγγ hw hρ hw0 L hb hκ (s := s) hα0 hα1 ϑ₁ hϑ₁
  refine ⟨ϑ, hϑ, hϑ₁, C, hC, CV, hCV, CC, hCC, fun {B B₁ Bc} _ _ _ _ ↦ ⟨?_, ?_⟩⟩
  · unfold WeakenedHolderGaugeBounds
    refine fun N _ p hp ℓ₁ _ β hβt β₁ hβ₁t
      hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi hci m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ'
        _ _ X' Kc
      hX' r hr π hQPQ q τ ctr Λ hΛ hctr hτd hτr hτb A₀ ν θ₀ θ₁ hθ₀ hA₀ h1 h2 e hey hei hvG hrq dY D
      hd htri R hπ ↦ ?_
    classical
    have hβ := fun x ↦ hβt.exists_photonCube (Nat.pos_of_ne_zero (NeZero.ne (L * ℓ₁))) hp x
    have hnest : ∀ x x', β₁ x = β₁ x' → β x = β x' := fun _ _ h ↦ hβt.nest hβ₁t h
    obtain ⟨hu, hφ₁, hφL⟩ := gaugeReference_spec p hnest sc q τ ctr hctr hτd hτb A₀ ν hA₀
    obtain ⟨hδ0, hδu, hδφ, hδ1⟩ := gaugeReference_distances_le (q := q)
      (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne ℓ₁))) (by linarith : (0 : ℝ) ≤ Λ) hθ₀ CV C
    replace hu := fun k x μ hx ↦ (hu k x μ hx).trans hδu
    replace hφ₁ := fun k ↦ (hφ₁ k).imp fun _ h v hv ↦ (h v hv).trans hδφ
    replace hφL := fun k ↦ (hφL k).imp fun _ h v hv ↦ (h v hv).trans hδφ
    replace h1 := hδ1.trans_le h1
    have hϑℓ : 0 ≤ ϑ / ℓ₁ := by positivity
    have hqθ : ∀ {A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ},
        (∀ l, ‖A l - A₀ l‖ ≤ θ₁) → |q| * θ₁ ≤ 1 / 2 := fun hA ↦ by
      have hθ₁ : 0 ≤ θ₁ := (norm_nonneg _).trans (hA (linkEquiv (0, 0)))
      have : |q| * θ₁ ≤ |q| * (Λ * θ₁) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hθ₁ hΛ) (abs_nonneg q)
      linarith
    have hε : ∀ {A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ},
        (∀ l, ‖A l - A₀ l‖ ≤ θ₁) → 0 ≤ 2 * |q| * θ₁ := fun hA ↦ by
      have hθ₁ : 0 ≤ θ₁ := (norm_nonneg _).trans (hA (linkEquiv (0, 0)))
      positivity
    have hψ : ∀ {A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ},
        (∀ l, ‖A l - A₀ l‖ ≤ θ₁) → ∀ v, ‖(expPhaseC q τ A v : ℂ)‖ ≤ Real.exp (|q| * (Λ * θ₁)) ∧
          ‖(((expPhaseC q τ A v)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (|q| * (Λ * θ₁)) := fun hA ↦
      norm_expPhaseC_le_and_norm_inv_le q τ (fun v ↦ hτr A₀ v) fun v ↦ by
        rw [← Pi.sub_apply, ← map_sub]
        exact hτb _ v θ₁ fun y μ _ ↦ hA _
    -- the family spec at every connection near `A₀`
    have key := fun (A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ)
        (hA : ∀ l, ‖A l - A₀ l‖ ≤ θ₁) ↦
      hspec N p hp ℓ₁ β hβt β₁ hβ₁t 1 hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi
      hci m hm0 hm1 sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr (fun l ↦ Circle.exp (q * A₀ l))
      (fun v ↦ Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re))
      (fun v ↦ Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re))
      (fun k x ↦ Circle.exp (q * ν k x)) (|q| * ((ℓ₁ + Λ) * θ₀) / ℓ₁)
      hδ0 hu hφ₁ hφL h1 PEmpty.{uQ + 1}
      PEmpty.elim PEmpty.elim (fun q ↦ q.elim) PEmpty.elim 0 (fun _ q ↦ q.elim) π 1
      (expLinkC q A) (expPhaseC q τ A) e (2 * |q| * θ₁)
      (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 * (|ρ| + 1))) _ _ (hε hA) (by positivity)
      (fun l ↦ norm_expLinkC_sub_circleExp_le q (hA l) (hqθ hA))
      (fun r σ ↦ sum_norm_bondHopping_apply_le hγ hγγ w ρ r _ σ) le_rfl
      (coe_weightedRowNorm_penaltyPiece_expPhaseC_sub_le hp hβ hnest hΓ hΓΓ π hQPQ q τ hΛ hτr hτb
        hA h2 hϑ.le)
      hey (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hei)
      (fun a' x e' h ↦ (torusSupDist_le_of_penaltyPiece_blockMeanUnits_one_ne_zero hp hβ hnest Γ π
        hQPQ _ a' x e' h))
      hvG hrq _ _ (Real.exp_pos _).le (Real.exp_pos _).le (fun v ↦ (hψ hA v).1)
      (fun v ↦ (hψ hA v).2) dY D hd htri 1 1 zero_le_one zero_le_one (fun _ ↦ by simp)
      (fun _ ↦ by simp) R hπ
    dsimp only at key
    refine ⟨fun A hA ↦ ⟨(key A hA).1, (key A hA).2.2.1, fun Q _ fst snd hshort U θ hU ↦ ?_⟩,
      fun U hU A hAd hAU ↦ ?_⟩
    · -- the short-pair Hölder rows, at the same constants
      have hQ := hspec N p hp ℓ₁ β hβt β₁ hβ₁t 1 hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi
        hfi hci m hm0 hm1 sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr
          (fun l ↦ Circle.exp (q * A₀ l))
        (fun v ↦ Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re))
        (fun v ↦ Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re))
        (fun k x ↦ Circle.exp (q * ν k x)) (|q| * ((ℓ₁ + Λ) * θ₀) / ℓ₁)
        hδ0 hu hφ₁ hφL h1 Q fst snd hshort U
        θ hU π 1 (expLinkC q A) (expPhaseC q τ A) e (2 * |q| * θ₁)
        (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 * (|ρ| + 1))) _ _ (hε hA) (by positivity)
        (fun l ↦ norm_expLinkC_sub_circleExp_le q (hA l) (hqθ hA))
        (fun r σ ↦ sum_norm_bondHopping_apply_le hγ hγγ w ρ r _ σ) le_rfl
        (coe_weightedRowNorm_penaltyPiece_expPhaseC_sub_le hp hβ hnest hΓ hΓΓ π hQPQ q τ hΛ hτr
          hτb hA h2 hϑ.le)
        hey (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hei)
        (fun a' x e' h ↦ (torusSupDist_le_of_penaltyPiece_blockMeanUnits_one_ne_zero hp hβ hnest Γ π
          hQPQ _ a' x e' h))
        hvG hrq _ _ (Real.exp_pos _).le (Real.exp_pos _).le (fun v ↦ (hψ hA v).1)
        (fun v ↦ (hψ hA v).2) dY D hd htri 1 1 zero_le_one zero_le_one (fun _ ↦ by simp)
        (fun _ ↦ by simp) R hπ
      dsimp only at hQ
      exact hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    set ω := expWeight (ϑ / ℓ₁)
      (fun x x' : ((Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1))) × s ↦
        torusDist x.1.1 x'.1.1) with hωdef
    have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
    have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
      expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
    set V := Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 *
      (|ρ| + 1)))) + 4 * e * ((1 + Fintype.card s) / 2 *
        (2 * (Real.exp (ϑ * ((2 + 1) * L)) * (4 * |q| * (Λ * θ₁))))) with hVdef
    have hC0 : (0 : ℝ) ≤ 2 ^ (2 + 3) * (C * ℓ₁) := by positivity
    have hq0 : ∀ t ∈ U, (0 : ℝ) ≤ 2 ^ (2 + 3) * (CC / sc + V) * (C * ℓ₁) := fun t ht ↦
      (NNReal.coe_nonneg _).trans (key (A t) (hAU t ht)).2.2.2.2.2.2.2.1
    rcases U.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
    · exact ⟨fun _ _ _ ↦ differentiableOn_empty, fun _ _ _ ↦ differentiableOn_empty⟩
    have hq1 : 2 ^ (2 + 3) * (CC / sc + V) * (C * ℓ₁) ≤ 1 / 2 :=
      calc 2 ^ (2 + 3) * (CC / sc + V) * (C * ℓ₁)
          ≤ r ^ Kc * (2 ^ (2 + 3) * (CC / sc + V) * (C * ℓ₁)) :=
            le_mul_of_one_le_left (hq0 t₀ ht₀) (one_le_pow₀ hr)
        _ = 2 ^ (2 + 3) * r ^ Kc * (CC / sc + V) * (C * ℓ₁) := by ring
        _ ≤ 1 / 2 := hrq
    have hz := fun l ↦ differentiableOn_expLinkC_apply q hAd l
    have hψU := fun v ↦ differentiableOn_coe_expPhaseC_apply q τ hAd v
    have hψL : ∀ e : B₁, DifferentiableOn ℂ (fun _ : ℂ ↦ (((1 : B₁ → ℂˣ) e : ℂˣ) : ℂ)) U :=
      fun _ ↦ differentiableOn_const _
    have hP := fun t ht ↦
      (Real.le_toNNReal_iff_coe_le hC0).2 (key (A t) (hAU t ht)).2.2.2.2.2.2.1
    have hT := fun t ht ↦
      (Real.le_toNNReal_iff_coe_le (hq0 t₀ ht₀)).2 (key (A t) (hAU t ht)).2.2.2.2.2.2.2.1
    have hq' : (2 ^ (2 + 3) * (CC / sc + V) * (C * ℓ₁)).toNNReal < 1 :=
      Real.toNNReal_lt_one.2 (by linarith)
    refine ⟨fun Z x y ↦ differentiableOn_weakenedDiracPrimitive_apply γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) _ sc Γ X' π a b' rfl hU (z := fun t ↦ expLinkC q (A t))
      (ψ := fun t ↦ expPhaseC q τ (A t)) (ψL := fun _ ↦ 1) hz (fun t _ l ↦ expLinkC_ne_zero q _ l)
      hψU hψL
      (fun t ht ↦ (key (A t) (hAU t ht)).2.2.2.2.1)
      (fun t ht ↦ (key (A t) (hAU t ht)).2.2.2.2.2.1) hω0 hωm hP hT
      (fun t ht ↦ (Real.le_toNNReal_iff_coe_le hC0).2 (key (A t) (hAU t ht)).2.2.2.2.2.2.2.2.1)
      (fun t ht ↦ (Real.le_toNNReal_iff_coe_le (hq0 t₀ ht₀)).2
        (key (A t) (hAU t ht)).2.2.2.2.2.2.2.2.2.1) hq' Z x y,
      fun t' x e' ↦ ?_⟩
    have hF := fun i j ↦ differentiableOn_penalizedOperatorC_apply γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i)
      Γ π (fun _ ↦ ((a * b' : ℝ) : ℂ)) (z := fun t ↦ expLinkC q (A t))
      (ψ := fun t ↦ expPhaseC q τ (A t)) (ψL := fun _ ↦ 1) hz
      (fun t _ l ↦ expLinkC_ne_zero q _ l) hψU hψL i j
    have hR := fun (k : Fin (2 + 1) → ZMod K) i j ↦ differentiableOn_chartPenalizedOperatorC_apply
      γ w ρ L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) (3 * (sc / (L * ℓ₁)) / 2) sc Γ π
          (fun _ ↦ ((a * b' : ℝ) : ℂ))
      (z := fun t ↦ expLinkC q (A t)) (ψ := fun t ↦ expPhaseC q τ (A t)) (ψL := fun _ ↦ 1) hz
      (fun t _ l ↦ expLinkC_ne_zero q _ l) hψU hψL k i j
    have hS := fun (Z : Finset κ') i j ↦ differentiableOn_perturbedPolymerKernel_apply L ℓ₁ _ sc hU
      hF hR (fun t ht ↦ (key (A t) (hAU t ht)).2.2.2.2.1) hω0 hωm hP hT hq' X' Z i j
    have hL := fun i j ↦ differentiableOn_blockLiftUnits_apply (s := s)
      (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦ β₁ v.1) hψU i j
    simp only [weakenedMeanField, weakenedSum, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.sum_apply]
    exact (DifferentiableOn.fun_sum fun j _ ↦ (DifferentiableOn.fun_sum fun Z _ ↦
      (hS Z x j).const_mul _).mul (hL j e')).const_mul _
  · unfold WeakenedCovarianceGaugeBounds
    refine fun N _ p hp ℓ₁ _ β hβt β₁ hβ₁t
      hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi hci m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ'
        _ _ X' Kc
      hX' r hr π hQPQ q τ ctr Λ hΛ hctr hτd hτr hτb A₀ ν θ₀ θ₁ hθ₀ hA₀ h1 h2 e hey hei hvG hrq dY D
      hd htri R hπ ↦ ?_
    classical
    have hβ := fun x ↦ hβt.exists_photonCube (Nat.pos_of_ne_zero (NeZero.ne (L * ℓ₁))) hp x
    have hnest : ∀ x x', β₁ x = β₁ x' → β x = β x' := fun _ _ h ↦ hβt.nest hβ₁t h
    obtain ⟨hu, hφ₁, hφL⟩ := gaugeReference_spec p hnest sc q τ ctr hctr hτd hτb A₀ ν hA₀
    obtain ⟨hδ0, hδu, hδφ, hδ1⟩ := gaugeReference_distances_le (q := q)
      (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne ℓ₁))) (by linarith : (0 : ℝ) ≤ Λ) hθ₀ CV C
    replace hu := fun k x μ hx ↦ (hu k x μ hx).trans hδu
    replace hφ₁ := fun k ↦ (hφ₁ k).imp fun _ h v hv ↦ (h v hv).trans hδφ
    replace hφL := fun k ↦ (hφL k).imp fun _ h v hv ↦ (h v hv).trans hδφ
    replace h1 := hδ1.trans_le h1
    have hϑℓ : 0 ≤ ϑ / ℓ₁ := by positivity
    have hqθ : ∀ {A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ},
        (∀ l, ‖A l - A₀ l‖ ≤ θ₁) → |q| * θ₁ ≤ 1 / 2 := fun hA ↦ by
      have hθ₁ : 0 ≤ θ₁ := (norm_nonneg _).trans (hA (linkEquiv (0, 0)))
      have : |q| * θ₁ ≤ |q| * (Λ * θ₁) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hθ₁ hΛ) (abs_nonneg q)
      linarith
    have hε : ∀ {A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ},
        (∀ l, ‖A l - A₀ l‖ ≤ θ₁) → 0 ≤ 2 * |q| * θ₁ := fun hA ↦ by
      have hθ₁ : 0 ≤ θ₁ := (norm_nonneg _).trans (hA (linkEquiv (0, 0)))
      positivity
    have hψ : ∀ {A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ},
        (∀ l, ‖A l - A₀ l‖ ≤ θ₁) → ∀ v, ‖(expPhaseC q τ A v : ℂ)‖ ≤ Real.exp (|q| * (Λ * θ₁)) ∧
          ‖(((expPhaseC q τ A v)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (|q| * (Λ * θ₁)) := fun hA ↦
      norm_expPhaseC_le_and_norm_inv_le q τ (fun v ↦ hτr A₀ v) fun v ↦ by
        rw [← Pi.sub_apply, ← map_sub]
        exact hτb _ v θ₁ fun y μ _ ↦ hA _
    -- the family spec at every connection near `A₀`
    have key := fun (A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ)
        (hA : ∀ l, ‖A l - A₀ l‖ ≤ θ₁) ↦
      hspec N p hp ℓ₁ β hβt β₁ hβ₁t 1 hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi
      hci m hm0 hm1 sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr (fun l ↦ Circle.exp (q * A₀ l))
      (fun v ↦ Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re))
      (fun v ↦ Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re))
      (fun k x ↦ Circle.exp (q * ν k x)) (|q| * ((ℓ₁ + Λ) * θ₀) / ℓ₁)
      hδ0 hu hφ₁ hφL h1 PEmpty.{uQ + 1}
      PEmpty.elim PEmpty.elim (fun q ↦ q.elim) PEmpty.elim 0 (fun _ q ↦ q.elim) π 1
      (expLinkC q A) (expPhaseC q τ A) e (2 * |q| * θ₁)
      (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 * (|ρ| + 1))) _ _ (hε hA) (by positivity)
      (fun l ↦ norm_expLinkC_sub_circleExp_le q (hA l) (hqθ hA))
      (fun r σ ↦ sum_norm_bondHopping_apply_le hγ hγγ w ρ r _ σ) le_rfl
      (coe_weightedRowNorm_penaltyPiece_expPhaseC_sub_le hp hβ hnest hΓ hΓΓ π hQPQ q τ hΛ hτr hτb
        hA h2 hϑ.le)
      hey (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hei)
      (fun a' x e' h ↦ (torusSupDist_le_of_penaltyPiece_blockMeanUnits_one_ne_zero hp hβ hnest Γ π
        hQPQ _ a' x e' h))
      hvG hrq _ _ (Real.exp_pos _).le (Real.exp_pos _).le (fun v ↦ (hψ hA v).1)
      (fun v ↦ (hψ hA v).2) dY D hd htri 1 1 zero_le_one zero_le_one (fun _ ↦ by simp)
      (fun _ ↦ by simp) R hπ
    dsimp only at key
    refine ⟨fun A hA t ht y y' ↦ le_of_le_of_eq ((key A hA).2.1 t ht y y') (by norm_num),
      fun U hU A hAd hAU t' x y ↦ ?_⟩
    -- the holomorphy along lines, as the Dirac-primitive clause of `WeakenedHolderGaugeBounds`
    set ω := expWeight (ϑ / ℓ₁)
      (fun x x' : ((Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1))) × s ↦
        torusDist x.1.1 x'.1.1) with hωdef
    have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
    have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
      expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
    set V := Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 *
      (|ρ| + 1)))) + 4 * e * ((1 + Fintype.card s) / 2 *
        (2 * (Real.exp (ϑ * ((2 + 1) * L)) * (4 * |q| * (Λ * θ₁))))) with hVdef
    have hC0 : (0 : ℝ) ≤ 2 ^ (2 + 3) * (C * ℓ₁) := by positivity
    have hq0 : ∀ t ∈ U, (0 : ℝ) ≤ 2 ^ (2 + 3) * (CC / sc + V) * (C * ℓ₁) := fun t ht ↦
      (NNReal.coe_nonneg _).trans (key (A t) (hAU t ht)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rcases U.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
    · exact differentiableOn_empty
    have hq1 : 2 ^ (2 + 3) * (CC / sc + V) * (C * ℓ₁) ≤ 1 / 2 :=
      calc 2 ^ (2 + 3) * (CC / sc + V) * (C * ℓ₁)
          ≤ r ^ Kc * (2 ^ (2 + 3) * (CC / sc + V) * (C * ℓ₁)) :=
            le_mul_of_one_le_left (hq0 t₀ ht₀) (one_le_pow₀ hr)
        _ = 2 ^ (2 + 3) * r ^ Kc * (CC / sc + V) * (C * ℓ₁) := by ring
        _ ≤ 1 / 2 := hrq
    have hz := fun l ↦ differentiableOn_expLinkC_apply q hAd l
    have hψU := fun v ↦ differentiableOn_coe_expPhaseC_apply q τ hAd v
    have hψL : ∀ e : B₁, DifferentiableOn ℂ (fun _ : ℂ ↦ (((1 : B₁ → ℂˣ) e : ℂˣ) : ℂ)) U :=
      fun _ ↦ differentiableOn_const _
    have hq' : (2 ^ (2 + 3) * (CC / sc + V) * (C * ℓ₁)).toNNReal < 1 :=
      Real.toNNReal_lt_one.2 (by linarith)
    exact differentiableOn_weakenedCovariance_apply γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) _ sc Γ
      X' π a b' c' rfl hU (z := fun t ↦ expLinkC q (A t)) (ψ := fun t ↦ expPhaseC q τ (A t))
      (ψL := fun _ ↦ 1) hz (fun t _ l ↦ expLinkC_ne_zero q _ l) hψU hψL
      (fun t ht ↦ (key (A t) (hAU t ht)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun t ht ↦ (key (A t) (hAU t ht)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hω0 hωm
      (fun t ht ↦ (Real.le_toNNReal_iff_coe_le hC0).2
        (key (A t) (hAU t ht)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun t ht ↦ (Real.le_toNNReal_iff_coe_le (hq0 t₀ ht₀)).2
        (key (A t) (hAU t ht)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun t ht ↦ (Real.le_toNNReal_iff_coe_le hC0).2
        (key (A t) (hAU t ht)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun t ht ↦ (Real.le_toNNReal_iff_coe_le (hq0 t₀ ht₀)).2
        (key (A t) (hAU t ht)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hq' t' x y

end AffineSignedPerm
