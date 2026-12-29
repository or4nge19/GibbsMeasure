/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FirstShiftContour
public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedSharpRows
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ExtendByZero

/-!
# `G₁`, `G₂` and `G₃` at the weakened families

NLM1 Proposition 5.4 for the shift by NLM1's own `J_k^#` and `J̄_k^#`: on the generators of the
first localization, `T = fromBlocks 0 0 J^# 0` and `T̄ = fromBlocks 0 0 J̄^# 0` with
`J^# = (H^#(s'', B + Z) - H^#(s'', B))ᵀ` (`B = A + 𝒞`, the weakened mean field `H` and its Hölder
rows at phases `U_B`) and `J̄^#` the same for `H̄ = 𝖢⁻¹ H(-B) 𝖢` at phases `U_{-B}`.

* `weightedCoeffNorm_secondFirst_thirdFirst_weakened_le`: at constants with
  `WeakenedHolderGaugeBounds` (the one set of `G₁`, `G₂`, `G₃`), the data and smallness conditions
  of `Extraction.sum_norm_evalMatrix_weakenedMeanField_sub_le` along `t ↦ A + 𝒞 + t Z` at the
  source's coarse phases `e^{iqτ_c B}` (fine phases `e^{iqτ_f B}`, `τ = τ_f + τ_c ∘ β₁`), NLM1's
  substitution condition `32 C_w C_T e^{3ε/2} ≤ 1` with the frame factor `e^{|q| Λ_c θ₁}` in `C_w`
  and the contour data of
  `weightedCoeffNorm_secondFirst_activity_le`, `G₂(X) ≤ 48 e^{1 - 14ε} e^{-κ d(X)}` and
  `G₃ ≤ 64 M³ e^{1 - 15ε}` (`weightedCoeffNorm_thirdFirst_le`). The reference `(A₀, ν_k)` and the
  bound `θ₁` on the contour are those of `IsSplitGaugeRegular.exists_cellReference`.
* `exists_firstFamilies_reference`: that reference at `ℓ₁ = n`, one for all `𝒞 ∈ 𝔛_k` and
  `n |Z| ≤ ½ e^{-ε/2}`, with `θ₀ n ≤ e^{-3/4+ε}` and
  `θ₁ n ≤ e^{-3/4+ε} + e^{-1+2ε} + e^{-3/4+4ε}/4`.
* `weightedCoeffNorm_firstFamilies_weakened_le` (NLM1 Proposition 5.4, the input of
  eq:rgnl-E3-bound):
  `‖G₁ + G₂ + G₃‖ ≤ 2 e^{1/4 - 5ε} e^{-κ d_M(X)}` on the generators of the first localization, with
  `G₁` the local Dirac primitives on the unit labels (`fromBlocks M 0 0 0`), from one constant set
  (`hbd`) and NLM1's charge conditions in place of the transport smallness of `J^#`
  (`transport_hypotheses_le`), at the source's coarse phases (the frame factor `ρ_c` in the
  constants of `G₁` and of the substitution condition).

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex`), §5.2 (eq:rgnl-G1, eq:rgnl-G2, eq:rgnl-G3,
  `H_k^#`, `J_k^#`) and §5.3 (Proposition 5.4).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix Metric ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix ChamberDirac AffineSignedPerm
open scoped Kronecker

namespace AbelianGauge

variable {M : ℕ}

open Extraction

variable {n Nc K sc : ℕ} [NeZero n] [NeZero Nc] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **NLM1's `G₂` and `G₃` for the shift by `J_k^#`, `J̄_k^#`** (Proposition 5.4): at constants
`(ϑ, C, C_V, C_C)` with `WeakenedHolderGaugeBounds`, the data and smallness conditions of the row
bound of `J_k^#` (`Extraction.sum_norm_evalMatrix_weakenedMeanField_sub_le`) along the contour
`t ↦ A + 𝒞 + t Z` — the families `H`, `H̄` at the source's fine and coarse phases
`e^{iqτ_f B}`, `e^{iqτ_c B}` (`U_B`), `τ = τ_f + τ_c ∘ β₁` the transported map, `τ_c` real of
length `Λ_c` — the charge conjugation `𝖢^{±1}` with rows of norm at most one, NLM1's
substitution condition `32 C_w C_T e^{3ε/2} ≤ 1` for
`C_w = e^{|q| Λ_c θ₁} |a b'| e^{|q| Λ θ₁} r^{K_c} (2⁶ + 32 (2 + 4 |q| ℓ₁ (θ₀ + θ₁) + π)) C ℓ₁`
(the frame factor `e^{|q| Λ_c θ₁}` of `R_B = diag(U_B)`; not the printed formula of
eq:rgcov-top-constants, Divergences DEF-CHAMBER-HK-PHASE), and the data of
Proposition 5.1 (`A ∈ R̃_k^-`, `𝒞 ∈ 𝔛_k`, `|Z|_* ≤ ½ e^{-ε/2}`), an activity family `E` analytic
on the connection domain with `‖E‖ ≤ 12 e^{1/4 - 7ε}` has
`‖E(X; A + Z, 𝒞; ψ^# + J^# Ψ) - E(X; A, 𝒞)‖ ≤ 48 e^{1 - 14ε} e^{-κ d(X)}`, and a mass form `y` with
`‖y‖ ≤ 32 M³ e^{1/4 - 8ε}` has `‖y(ψ^# + J^# Ψ) - y‖ ≤ 64 M³ e^{1 - 15ε}`. At `τ_c = 0`,
`Λ_c = 0` the families are at coarse phases `1`. -/
theorem weightedCoeffNorm_secondFirst_thirdFirst_weakened_le {B B₁ Bc : Type*} [DecidableEq B]
    [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] [LinearOrder (FirstLeg (n * Nc) sc s B₁)]
    {L : ℕ} [NeZero L] {b κ α ϑ C CV CC : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hC : 0 ≤ C)
    (hbd : WeakenedHolderGaugeBounds.{0} γ w ρ B B₁ Bc L b κ α ϑ C CV CC)
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * Nc))) :
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod (n * Nc)) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin 3 → ZMod (n * Nc)) → B₁), IsTorusBlocks ℓ₁ β₁ →
      blockMean (s := s) (fun v : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (a b' c' : ℝ), 0 < b' → 0 ≤ c' →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤ b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re) →
      (∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re) →
      (∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re) →
      ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b') → 0 ≤ a * b' → κ / ℓ₁ ≤ a * b' →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      sc * K = n * Nc → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ n * Nc → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin 3 → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ π : B₁ → Bc, (∀ ψ : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂˣ,
        blockLiftUnits (s := s) (fun v : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
          blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (n * Nc)) ×
            SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ) →
      ∀ (q : ℝ) (τ : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
        ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
        (ctr : (Fin 3 → ZMod (n * Nc)) → Fin 3 → ZMod (n * Nc)) (Λ : ℝ), 1 ≤ Λ →
      (∀ x x', β x = β x' → ctr x = ctr x') →
      (∀ (f : (Fin 3 → ZMod (n * Nc)) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
          p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℝ) v,
        (τ (fun l ↦ (A l : ℂ)) v).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) v (ε : ℝ),
        (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε) →
      ∀ (τf : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
        (τc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ)) (Λc : ℝ),
      (∀ A v, τ A v = τf A v + τc A (β₁ v.1)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℝ) j,
        (τc (fun l ↦ (A l : ℂ)) j).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) j (ε : ℝ), (∀ c, ‖A c‖ ≤ ε) →
        ‖τc A j‖ ≤ Λc * ε) →
      ∀ (A₀ : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℝ)
        (ν : (Fin 3 → ZMod K) → (Fin 3 → ZMod (n * Nc)) → ℝ) (θ₀ θ₁ : ℝ), 0 ≤ θ₀ →
      (∀ k x μ, (∃ x', torusDist x x' ≤ 3 * (L * ℓ₁) ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
        |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀) →
      2 * |q| * (Λ * θ₁) ≤ 1 →
      ∀ e₀ : ℝ, (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e₀) → |a * b'| ≤ e₀ →
      CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2 →
      2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 *
          (|ρ| + 1)))) + 4 * e₀ * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ 5 * r ^ Kc * (CC / sc + (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ *
          (Fintype.card s * (|w (Fin.last 3)| / 2 * (|ρ| + 1)))) +
          4 * e₀ * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤ 1 / 2 →
      3 * (|q| * (ℓ₁ * (θ₀ + θ₁))) ≤ 1 → |q| * (3 * sc * θ₁) ≤ 1 →
      ∀ {e ε CT κa R θ : ℝ}, 0 < e → e ≤ 1 → 0 ≤ ε → ε ≤ 1 / 200 → (1 : ℝ) ≤ M →
      88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1 → 0 ≤ CT →
      32 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ Kc *
          ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁)))) * CT *
        e ^ (3 * ε / 2) ≤ 1 → e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1 →
      ∀ {A Cc Z : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ},
      A ∈ splitGaugeDomain n Nc M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
        ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      Cc ∈ differenceDomain n (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) Z →
      (∀ t ∈ ball (0 : ℂ) (contourRadius₁ e ε), ∀ c,
        ‖(A + Cc + t • Z) (LatticeLink.equivCubicalCell.symm c) - A₀ c‖ ≤ θ₁) →
      ∀ s'' : κ' → ℂ, (∀ i, ‖s'' i‖ ≤ r) →
      ∀ V V' : Matrix s s ℂ, (∀ σ, ∑ τ, ‖V σ τ‖ ≤ 1) → (∀ σ, ∑ τ, ‖V' σ τ‖ ≤ 1) →
      ∀ {U : Set ((LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ))},
      connectionDomain (ι := Fin 3) n Nc M R θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) ⊆ U →
      ∀ {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ)},
      IsAnalyticOn U E → ∀ {d : Finset (Fin 3 → ZMod K) → ℝ},
      activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)))
        κa d (connectionDomain (ι := Fin 3) n Nc M R θ (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
          (e ^ (-1 + 3 * ε))) E ≤ ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)) →
      ∀ (X : Finset (Fin 3 → ZMod K))
        (y : ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ)),
      weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2))
        (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) y ≤
          32 * M ^ 3 * e ^ (1 / 4 - 8 * ε) →
      let T : Matrix (FirstLeg (n * Nc) sc s B₁) (FirstLeg (n * Nc) sc s B₁) ℂ := fromBlocks 0 0
        (evalMatrix
          (weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π
            (expPhaseC q τc fun c ↦ (A + Cc + (1 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c))
            a b' (expLinkC q fun c ↦ (A + Cc + (1 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c))
            (expPhaseC q τf fun c ↦ (A + Cc + (1 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c))
            s'')
          (holderQuotient (s := s) (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
            (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
            (fun x ↦ pairTransport q (A + Cc + (1 : ℂ) • Z) x.1.1.1 x.1.2.1)) -
        evalMatrix
          (weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π
            (expPhaseC q τc fun c ↦ (A + Cc + (0 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c))
            a b' (expLinkC q fun c ↦ (A + Cc + (0 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c))
            (expPhaseC q τf fun c ↦ (A + Cc + (0 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c))
            s'')
          (holderQuotient (s := s) (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
            (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
            (fun x ↦ pairTransport q (A + Cc + (0 : ℂ) • Z) x.1.1.1 x.1.2.1)))ᵀ
        0
      let Tb : Matrix (FirstLeg (n * Nc) sc s B₁) (FirstLeg (n * Nc) sc s B₁) ℂ := fromBlocks 0 0
        (evalMatrix
          (barWeakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π
            (expPhaseC q τc fun c ↦ (A + Cc + (1 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c))
            a b' (expLinkC q fun c ↦ (A + Cc + (1 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c))
            (expPhaseC q τf fun c ↦ (A + Cc + (1 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c))
            V V' s'')
          (holderQuotient (s := s) (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
            (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
            (fun x ↦ pairTransport q (-(A + Cc + (1 : ℂ) • Z)) x.1.1.1 x.1.2.1)) -
        evalMatrix
          (barWeakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π
            (expPhaseC q τc fun c ↦ (A + Cc + (0 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c))
            a b' (expLinkC q fun c ↦ (A + Cc + (0 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c))
            (expPhaseC q τf fun c ↦ (A + Cc + (0 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c))
            V V' s'')
          (holderQuotient (s := s) (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
            (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
            (fun x ↦ pairTransport q (-(A + Cc + (0 : ℂ) • Z)) x.1.1.1 x.1.2.1)))ᵀ
        0
      weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2))
          (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ) / 2) (e ^ (-1 / 4 + ε) / 2))
          (map (pairMap (shiftRows activityLegSet T) (shiftRows activityLegSet Tb))
            (E X (A + (1 : ℂ) • Z, Cc)) - E X (A + (0 : ℂ) • Z, Cc)) ≤
        48 * e ^ (1 - 14 * ε) * Real.exp (-κa * d X) ∧
      weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2))
          (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ) / 2) (e ^ (-1 / 4 + ε) / 2))
          (map (pairMap (shiftRows activityLegSet T) (shiftRows activityLegSet Tb)) y - y) ≤
        64 * M ^ 3 * e ^ (1 - 15 * ε) := by
  intro hp ℓ₁ _ β hβt β₁ hβ₁t hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi hci m hm0 hm1
    hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr π hQPQ q τ ctr Λ hΛ hctr hτd hτr hτb τf τc
      Λc hfr hτcr hτcb A₀ ν θ₀ θ₁ hθ₀ hA₀ h2 e₀
    hey hei h1 hvG hrq hqs hql e ε CT κa R θ he he1 hε hε' hM hsmall hCT hsJ hcharge A Cc Z hA hCc
    hZ hBA s'' hs'' V V' hV hV' U hdomU E hE d hnorm X y hy T Tb
  obtain ⟨h88, -, h41, -, -⟩ := contourRadii_le he he1 hε hε' hM hsmall
  have hr₁ : 1 < contourRadius₁ e ε := by linarith
  have hθ₁ : 0 ≤ θ₁ := (norm_nonneg _).trans (hBA 0 (mem_ball_self (one_pos.trans hr₁))
    (linkEquiv (0, 0)))
  have hBd : ∀ l, DifferentiableOn ℂ (fun t : ℂ ↦ (A + Cc + t • Z) l)
      (ball 0 (contourRadius₁ e ε)) := fun l ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((differentiable_const _).add (differentiable_id.mul_const _)).differentiableOn
  obtain ⟨hJ, hJb⟩ := Extraction.sum_norm_evalMatrix_weakenedMeanField_sub_le γ w ρ hα0 hα1 hC hbd
    (n * Nc) p hp ℓ₁ β hβt β₁ hβ₁t hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi hci m hm0
    hm1 sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr π hQPQ q τ ctr Λ hΛ hctr hτd hτr hτb τf τc Λc
      hfr hτcr hτcb A₀ ν θ₀ θ₁ hθ₀ hA₀
    h2 e₀ hey hei h1 hvG hrq hqs hql he hr₁ (fun t ↦ A + Cc + t • Z) hBd hBA s'' hs''
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hθ01 : 0 ≤ θ₀ + θ₁ := add_nonneg hθ₀ hθ₁
  have hX : 0 ≤ 2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi :=
    add_nonneg (add_nonneg zero_le_two (mul_nonneg (by positivity)
      (mul_nonneg (Nat.cast_nonneg _) hθ01))) Real.pi_pos.le
  have hCw : 0 ≤ Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ Kc *
      ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁))) := by
    have := mul_nonneg (zero_le_two.trans (by norm_num : (2 : ℝ) ≤ 2 ^ 6)) hC
    positivity
  have hc : 0 ≤ 16 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) *
      r ^ Kc * ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁)))) *
        e ^ (3 / 4 - 9 * ε / 2) := by
    have := Real.rpow_pos_of_pos he (3 / 4 - 9 * ε / 2)
    positivity
  have hTr : ∀ j, ∑ k, ‖T j k‖ ≤ _ := fun j ↦
    Matrix.sum_norm_fromBlocks_zero_zero_zero_le _ hc hJ j
  have hTbr : ∀ j, ∑ k, ‖Tb j k‖ ≤ _ := fun j ↦
    Matrix.sum_norm_fromBlocks_zero_zero_zero_le _ hc (hJb V V' hV hV') j
  have hcol : ∀ j k, T j k ≠ 0 → k.isLeft := fun _ _ h ↦
    Matrix.isLeft_of_fromBlocks_zero_zero_zero _ h
  have hcolb : ∀ j k, Tb j k ≠ 0 → k.isLeft := fun _ _ h ↦
    Matrix.isLeft_of_fromBlocks_zero_zero_zero _ h
  exact ⟨weightedCoeffNorm_secondFirst_activity_le T Tb he he1 hε hε' hM hsmall hCw hCT hcol hcolb
    hTr hTbr hsJ hcharge hA hCc hZ hdomU hE hnorm X,
    weightedCoeffNorm_thirdFirst_le T Tb he he1 hε hε' hM hsmall hCT hcol hcolb hTr hTbr hsJ y hy⟩

omit [NeZero K] in
/-- **The reference of the first families** (NLM1 §5.1–5.3;
`IsSplitGaugeRegular.exists_cellReference` at `ℓ = 3 L n` and `r = r₁`): for `A ∈ R̃_k^-` with the
`M`-cubes enlarged by `R ≥ (3 s_c / 2 + 3 L n + n + 1) / n` blocks, there are a real cell
connection `A₀`,
local gauges `ν_k` and `θ₀, θ₁` with `|A₀ - dν_k| ≤ θ₀` on the links within `3 L n` of the enlarged
cubes, `θ₀ n ≤ e^{-3/4 + ε}`, `θ₁ n ≤ e^{-3/4 + ε} + e^{-1 + 2ε} + e^{-3/4 + 4ε} / 4` and, for every
`𝒞 ∈ 𝔛_k` and `n |Z| ≤ ½ e^{-ε/2}`, `|A + 𝒞 + t Z - A₀| ≤ θ₁` on the disc `|t| < r₁`: the reference
hypotheses of `weightedCoeffNorm_firstFamilies_weakened_le` at `ℓ₁ = n`, with one reference for all
`𝒞` and `Z`. -/
theorem exists_firstFamilies_reference {L : ℕ} {e ε R θ : ℝ} (he : 0 < e)
    {A : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ}
    (hA : IsSplitGaugeRegular n Nc M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
      ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) A)
    (hM : 0 < M) (hNK : sc * K = n * Nc) (hR : (3 * sc / 2 + 3 * (L * n) + n + 1) / n ≤ R)
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * Nc)))
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) :
    ∃ (A₀ : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℝ)
      (ν : (Fin 3 → ZMod K) → (Fin 3 → ZMod (n * Nc)) → ℝ) (θ₀ θ₁ : ℝ), 0 ≤ θ₀ ∧
      (∀ k x μ, (∃ x', torusDist x x' ≤ 3 * (L * n) ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
        |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀) ∧
      θ₀ * n ≤ e ^ (-3 / 4 + ε) ∧
      θ₁ * n ≤ e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 ∧
      ∀ {Cc Z : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ},
        IsDifferenceBounded n (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) Cc →
        IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) Z →
        ∀ t ∈ ball (0 : ℂ) (contourRadius₁ e ε), ∀ c,
          ‖(A + Cc + t • Z) (LatticeLink.equivCubicalCell.symm c) - A₀ c‖ ≤ θ₁ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  obtain ⟨A₀, ν, hA₀, hnear, -⟩ := hA.exists_cellReference (K := K) (ℓ := 3 * (L * n)) hM
      hNK hR p hp
  refine ⟨A₀, ν, connectionThreshold e ε 1 / n, ((1 - e ^ ε) * connectionThreshold e ε 1 +
    e ^ (-1 + 2 * ε) + contourRadius₁ e ε * (e ^ (-ε / 2) / 2)) / n,
    by unfold connectionThreshold; positivity, hA₀, ?_, ?_, fun {Cc Z} hCc hZ t ht c ↦
      hnear (C := Cc) (Z := Z) (fun l ↦ hCc.1 l.site l.dir)
        (fun l ↦ hZ.1 l.site (Set.mem_univ _) l.dir (Set.mem_univ _)) t _
        (mem_ball_zero_iff.1 ht).le c⟩
  · rw [div_mul_cancel₀ _ hn.ne', connectionThreshold]
    norm_num
  · rw [div_mul_cancel₀ _ hn.ne', connectionThreshold, contourRadius₁]
    have h1 : 0 ≤ e ^ ((-3 : ℝ) / 4 + ε) := (Real.rpow_pos_of_pos he _).le
    have h2 : 0 ≤ e ^ ε := (Real.rpow_pos_of_pos he _).le
    have h3 : 1 / 2 * e ^ (-3 / 4 + 9 * ε / 2) * (e ^ (-ε / 2) / 2) =
        e ^ (-3 / 4 + 4 * ε) / 4 := by
      rw [show (1 : ℝ) / 2 * e ^ (-3 / 4 + 9 * ε / 2) * (e ^ (-ε / 2) / 2) =
        e ^ (-3 / 4 + 9 * ε / 2) * e ^ (-ε / 2) / 4 by ring, ← Real.rpow_add he]
      ring_nf
    rw [h3, Nat.cast_one, one_mul]
    nlinarith only [mul_nonneg h2 h1]

/-- **NLM1's input bound of the first localization at the weakened families** (Proposition 5.4,
`‖∑_{i ≤ 3} Gᵢ(s, X)‖ ≤ 2 e^{1/4 - 5ε} e^{-κ d_M(X)}`): at constants with
`WeakenedHolderGaugeBounds` (the one set of `G₁`, `G₂`, `G₃`), the parametrix cubes being the
`M`-cubes (`X' = cubeNeighbours`) and a weakening radius `r ≥ e^{κ_w}`, `κ_w = κ + κ₀ + 3`: the
data of `Polymer.weightedCoeffNorm_gaussianForm_weakenedDiracPrimitive_sub_le` (`G₁`) and of
`weightedCoeffNorm_secondFirst_thirdFirst_weakened_le` (`G₂`, `G₃`) along `t ↦ A + 𝒞 + t Z`, with
the transport smallness of `J^#` replaced by NLM1's charge conditions `|q| = e`, `s_c ≤ M ℓ₁`,
`Λ ≤ 3 L ℓ₁`, `160 L^{1 + 3ε/2} M e^ε ≤ 1` and the reference bounds `θ₀ ℓ₁ ≤ e^{-3/4 + ε}`,
`θ₁ ℓ₁ ≤ e^{-3/4 + ε} + e^{-1 + 2ε} + e^{-3/4 + 4ε} / 4` (`transport_hypotheses_le`;
`exists_firstFamilies_reference` provides the reference). For every polymer `X`, with
`G₁ = ⟨Ψ̄, M(X)(B + Z) Ψ⟩ - ⟨Ψ̄, M(X)(B) Ψ⟩` on the unit labels (`fromBlocks M 0 0 0`;
`gaussianForm D = -⟨Ψ̄, D Ψ⟩`),
`G₂ = 𝓔^r(X; A + Z, 𝒞; ψ^# + J^# Ψ) - 𝓔^r(X; A, 𝒞)` and `G₃ = y(X; ψ^# + J^# Ψ) - y(X)` for a mass
form `y` of norm at most `32 M³ e^{1/4 - 8ε}` living on single cubes,
`‖G₁ + G₂ + G₃‖ ≤ 2 e^{1/4 - 5ε} e^{-κ d_M(X)}` (`sum_G₁_G₂_G₃_le`). The families `M`, `H`, `H̄` are
at the source's fine and coarse phases `e^{iqτ_f B}`, `e^{iqτ_c B}` (`U_B`), `τ = τ_f + τ_c ∘ β₁`
the transported map, `τ_c` real of length `Λ_c`
(`AffineSignedPerm.coarseTransportMap_frame_conditions` at the source data); the frame factor
`ρ_c = e^{|q| Λ_c θ₁}` enters the constants of `G₁` (`ρ_c²`) and of the substitution condition
(`ρ_c`), not the printed numerals (Divergences DEF-CHAMBER-HK-PHASE). At `τ_c = 0`, `Λ_c = 0`
the families are at coarse phases `1`. -/
theorem weightedCoeffNorm_firstFamilies_weakened_le {B B₁ Bc : Type*} [DecidableEq B]
    [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] [LinearOrder (FirstLeg (n * Nc) sc s B₁)]
    {L : ℕ} [NeZero L] {b κ α ϑ C CV CC : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hC : 0 ≤ C)
    (hbd : WeakenedHolderGaugeBounds.{0} γ w ρ B B₁ Bc L b κ α ϑ C CV CC)
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * Nc))) :
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod (n * Nc)) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin 3 → ZMod (n * Nc)) → B₁), IsTorusBlocks ℓ₁ β₁ →
      blockMean (s := s) (fun v : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (a b' c' : ℝ), 0 < b' → 0 ≤ c' →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤ b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re) →
      (∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re) →
      (∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re) →
      ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b') → 0 ≤ a * b' → κ / ℓ₁ ≤ a * b' →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      sc * K = n * Nc → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ n * Nc → 4 * (L * ℓ₁) < sc →
      ∀ (κd κ₀ : ℝ), 0 ≤ κd → 0 ≤ κ₀ → ∀ r : ℝ, Real.exp (κd + κ₀ + 3) ≤ r →
      ∀ π : B₁ → Bc, (∀ ψ : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂˣ,
        blockLiftUnits (s := s) (fun v : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
          blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (n * Nc)) ×
            SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ) →
      ∀ (q : ℝ) (τ : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
        ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
        (ctr : (Fin 3 → ZMod (n * Nc)) → Fin 3 → ZMod (n * Nc)) (Λ : ℝ), 1 ≤ Λ →
      (∀ x x', β x = β x' → ctr x = ctr x') →
      (∀ (f : (Fin 3 → ZMod (n * Nc)) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
          p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℝ) v,
        (τ (fun l ↦ (A l : ℂ)) v).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) v (ε : ℝ),
        (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε) →
      ∀ (τf : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
        (τc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ)) (Λc : ℝ),
      (∀ A v, τ A v = τf A v + τc A (β₁ v.1)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℝ) j,
        (τc (fun l ↦ (A l : ℂ)) j).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) j (ε : ℝ), (∀ c, ‖A c‖ ≤ ε) →
        ‖τc A j‖ ≤ Λc * ε) →
      ∀ (A₀ : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℝ)
        (ν : (Fin 3 → ZMod K) → (Fin 3 → ZMod (n * Nc)) → ℝ) (θ₀ θ₁ : ℝ), 0 ≤ θ₀ →
      (∀ k x μ, (∃ x', torusDist x x' ≤ 3 * (L * ℓ₁) ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
        |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀) →
      ∀ e₀ : ℝ, (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e₀) → |a * b'| ≤ e₀ →
      CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2 →
      2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 *
          (|ρ| + 1)))) + 4 * e₀ * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ 5 * r ^ 27 * (CC / sc + (Real.exp (ϑ / ℓ₁) *
          (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 * (|ρ| + 1)))) +
          4 * e₀ * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (dY : B₁ → B₁ → ℝ) (D : ℝ), (∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D) →
      (∀ x y z, dY x z ≤ dY x y + dY y z) →
      ∀ Rπ : ℝ, (∀ z z', π z = π z' → dY z z' ≤ Rπ) →
      ∀ cγ : ℝ, (∀ y, ∑ y', Real.exp (-(ϑ * dY y y')) ≤ cγ) →
      ∀ cube : B₁ → Fin 3 → ZMod K, (∀ x, cube (β₁ x) = cubeIndex sc K x) →
      ∀ {e ε CT R θ : ℝ}, 0 < e → e ≤ 1 → 0 ≤ ε → ε ≤ 1 / 200 → (1 : ℝ) ≤ M →
      88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1 → 0 ≤ CT →
      |q| = e → (sc : ℝ) ≤ M * ℓ₁ → Λ ≤ 3 * (L * ℓ₁) →
      160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1 → θ₀ * ℓ₁ ≤ e ^ (-3 / 4 + ε) →
      θ₁ * ℓ₁ ≤ e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 →
      (∀ c, (#(univ.filter fun y ↦ cube y = c) : ℝ) ≤ M ^ 3) → Fintype.card s ≤ 4 →
      16 * (Polymer.sizeConst * cγ * (Real.exp (|q| * (Λc * θ₁)) ^ 2 * (|a| * b' ^ 2 *
          (Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁)) * (2 ^ 6 * r ^ 27 * (C * ℓ₁))) *
          Real.exp (ϑ / ℓ₁ * D)) * (Real.exp (κd + κ₀ + 3))⁻¹)) * CT ^ 2 * M ^ 3 *
        e ^ (ε / 2) ≤ 1 →
      32 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ 27 *
          ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁)))) * CT *
        e ^ (3 * ε / 2) ≤ 1 → e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1 →
      ∀ {A Cc Z : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ},
      A ∈ splitGaugeDomain n Nc M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
        ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      Cc ∈ differenceDomain n (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) Z →
      (∀ t ∈ ball (0 : ℂ) (contourRadius₁ e ε), ∀ c,
        ‖(A + Cc + t • Z) (LatticeLink.equivCubicalCell.symm c) - A₀ c‖ ≤ θ₁) →
      ∀ s'' : (Fin 3 → ZMod K) → ℂ, (∀ i, ‖s'' i‖ ≤ r) →
      ∀ V V' : Matrix s s ℂ, (∀ σ, ∑ τ, ‖V σ τ‖ ≤ 1) → (∀ σ, ∑ τ, ‖V' σ τ‖ ≤ 1) →
      ∀ {U : Set ((LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ))},
      connectionDomain (ι := Fin 3) n Nc M R θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) ⊆ U →
      ∀ {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ)},
      IsAnalyticOn U E →
      activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)))
        κd (Polymer.size K) (connectionDomain (ι := Fin 3) n Nc M R θ (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
          (e ^ (-1 + 3 * ε))) E ≤ ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)) →
      ∀ y : Finset (Fin 3 → ZMod K) → ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ),
      (∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2))
        (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
          32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) →
      (∀ X, y X ≠ 0 → ∃ c, X = {c}) →
      ∀ X : Finset (Fin 3 → ZMod K),
      let M₁ : Matrix (B₁ × s) (B₁ × s) ℂ := weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁
        (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
        (expPhaseC q τc fun c ↦ (A + Cc + (1 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c))
        a b' (expLinkC q fun c ↦ (A + Cc + (1 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τf fun c ↦ (A + Cc + (1 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c)) X
      let M₀ : Matrix (B₁ × s) (B₁ × s) ℂ := weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁
        (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
        (expPhaseC q τc fun c ↦ (A + Cc + (0 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c))
        a b' (expLinkC q fun c ↦ (A + Cc + (0 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τf fun c ↦ (A + Cc + (0 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c)) X
      let T : Matrix (FirstLeg (n * Nc) sc s B₁) (FirstLeg (n * Nc) sc s B₁) ℂ := fromBlocks 0 0
        (evalMatrix
          (weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
            (expPhaseC q τc fun c ↦ (A + Cc + (1 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c))
            a b' (expLinkC q fun c ↦ (A + Cc + (1 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c))
            (expPhaseC q τf fun c ↦ (A + Cc + (1 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c))
            s'')
          (holderQuotient (s := s) (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
            (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
            (fun x ↦ pairTransport q (A + Cc + (1 : ℂ) • Z) x.1.1.1 x.1.2.1)) -
        evalMatrix
          (weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
            (expPhaseC q τc fun c ↦ (A + Cc + (0 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c))
            a b' (expLinkC q fun c ↦ (A + Cc + (0 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c))
            (expPhaseC q τf fun c ↦ (A + Cc + (0 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c))
            s'')
          (holderQuotient (s := s) (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
            (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
            (fun x ↦ pairTransport q (A + Cc + (0 : ℂ) • Z) x.1.1.1 x.1.2.1)))ᵀ
        0
      let Tb : Matrix (FirstLeg (n * Nc) sc s B₁) (FirstLeg (n * Nc) sc s B₁) ℂ := fromBlocks 0 0
        (evalMatrix
          (barWeakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
            (expPhaseC q τc fun c ↦ (A + Cc + (1 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c))
            a b' (expLinkC q fun c ↦ (A + Cc + (1 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c))
            (expPhaseC q τf fun c ↦ (A + Cc + (1 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c))
            V V' s'')
          (holderQuotient (s := s) (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
            (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
            (fun x ↦ pairTransport q (-(A + Cc + (1 : ℂ) • Z)) x.1.1.1 x.1.2.1)) -
        evalMatrix
          (barWeakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
            (expPhaseC q τc fun c ↦ (A + Cc + (0 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c))
            a b' (expLinkC q fun c ↦ (A + Cc + (0 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c))
            (expPhaseC q τf fun c ↦ (A + Cc + (0 : ℂ) • Z) (LatticeLink.equivCubicalCell.symm c))
            V V' s'')
          (holderQuotient (s := s) (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
            (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
            (fun x ↦ pairTransport q (-(A + Cc + (0 : ℂ) • Z)) x.1.1.1 x.1.2.1)))ᵀ
        0
      weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2))
          (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ) / 2) (e ^ (-1 / 4 + ε) / 2))
          (gaussianForm (fromBlocks M₀ 0 0 0 : Matrix (FirstLeg (n * Nc) sc s B₁)
              (FirstLeg (n * Nc) sc s B₁) ℂ) -
            gaussianForm (fromBlocks M₁ 0 0 0 : Matrix (FirstLeg (n * Nc) sc s B₁)
              (FirstLeg (n * Nc) sc s B₁) ℂ) +
            (map (pairMap (shiftRows activityLegSet T) (shiftRows activityLegSet Tb))
              (E X (A + (1 : ℂ) • Z, Cc)) - E X (A + (0 : ℂ) • Z, Cc)) +
            (map (pairMap (shiftRows activityLegSet T) (shiftRows activityLegSet Tb)) (y X) -
              y X)) ≤
        2 * e ^ (1 / 4 - 5 * ε) * Real.exp (-(κd * Polymer.size K X)) := by
  intro hp ℓ₁ _ β hβt β₁ hβ₁t hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi hci m hm0 hm1
    hNK hdvd hodd hN3 hsc κd κ₀ hκd hκ₀ r hrκ π hQPQ q τ ctr Λ hΛ hctr hτd hτr hτb τf τc Λc hfr hτcr
      hτcb A₀ ν θ₀ θ₁ hθ₀ hA₀ e₀ hey
    hei h1 hvG hrq dY D hd htri Rπ hπ cγ hcγ cube hcubeβ e ε CT R θ he he1 hε hε' hM hsmall hCT
    hq hscM hΛL h160 hθ₀ℓ hθ₁ℓ hcard hs4 hG₁ hsJ hcharge A Cc Z hA hCc hZ hBA s'' hs'' V V' hV hV'
    U hdomU E hE hnorm y hy hy1 X M₁ M₀ T Tb
  have hβ := fun x ↦ hβt.exists_photonCube (Nat.pos_of_ne_zero (NeZero.ne (L * ℓ₁))) hp x
  obtain ⟨h88, -, h41, -, -⟩ := contourRadii_le he he1 hε hε' hM hsmall
  have hr₁ : 1 < contourRadius₁ e ε := by linarith only [h88, h41]
  have hθ₁ : 0 ≤ θ₁ := (norm_nonneg _).trans (hBA 0 (mem_ball_self (one_pos.trans hr₁))
    (linkEquiv (0, 0)))
  -- NLM1's charge conditions give the transport smallness of `J^#`
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hea : 0 < e ^ ε := Real.rpow_pos_of_pos he _
  have hLp : (1 : ℝ) ≤ (L : ℝ) ^ (1 + 3 * ε / 2) :=
    Real.one_le_rpow (by exact_mod_cast hL1) (by linarith)
  have hMe0 : 0 ≤ 160 * M * e ^ ε := by
    have := zero_le_one.trans hM
    positivity
  have hMe : 160 * M * e ^ ε ≤ 1 :=
    calc 160 * M * e ^ ε = 1 * (160 * M * e ^ ε) := (one_mul _).symm
      _ ≤ (L : ℝ) ^ (1 + 3 * ε / 2) * (160 * M * e ^ ε) := mul_le_mul_of_nonneg_right hLp hMe0
      _ = 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε := by ring
      _ ≤ 1 := h160
  have hMa : e ^ ε ≤ M * e ^ ε := le_mul_of_one_le_left hea.le hM
  have he4 : e ^ ε ≤ 1 / 4 := by linarith only [hMe, hMa]
  have h3M : 3 * M * e ^ ε ≤ 1 := by linarith only [hMe, hMe0]
  obtain ⟨hqs, hql, h2⟩ := transport_hypotheses_le he hε he4 hM h3M hsmall hL1 h160 hq hθ₀ℓ hθ₁
    hθ₁ℓ hscM hΛL
  -- `G₂` and `G₃`
  have hX' : ∀ k : Fin 3 → ZMod K, #(cubeNeighbours k) ≤ 27 := fun k ↦
    (card_cubeNeighbours_le k).trans (by simp)
  have hr : 1 ≤ r := (Real.one_le_exp (by linarith)).trans hrκ
  obtain ⟨h₂, h₃⟩ := weightedCoeffNorm_secondFirst_thirdFirst_weakened_le γ w ρ hα0 hα1 hC hbd p
    hp ℓ₁ β hβt β₁ hβ₁t hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi hci m hm0 hm1 hNK hdvd hodd
      hN3
    hsc (Fin 3 → ZMod K) cubeNeighbours 27 hX' r hr π hQPQ q τ ctr Λ hΛ hctr hτd hτr hτb τf τc Λc
    hfr hτcr hτcb A₀ ν θ₀ θ₁ hθ₀ hA₀ h2 e₀ hey hei h1 hvG hrq hqs hql he he1 hε hε' hM hsmall hCT
    hsJ hcharge hA hCc hZ hBA s'' hs'' V V' hV hV' hdomU hE hnorm X (y X) (hy X)
  rw [neg_mul] at h₂
  -- `G₁` on the unit labels
  let _ : LinearOrder (B₁ × s) :=
    LinearOrder.lift' (Sum.inl : B₁ × s → FirstLeg (n * Nc) sc s B₁) Sum.inl_injective
  have hA₀β : ∀ k x μ, (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
      |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀ :=
    fun k x μ ⟨x', hx, hx'⟩ ↦ hA₀ k x μ ⟨x', (torusDist_le_of_block_eq hp hβ hx.symm).trans_eq
      (by push_cast; ring), hx'⟩
  have hAd : ∀ c, DifferentiableOn ℂ
      (fun t : ℂ ↦ (A + Cc + t • Z) (LatticeLink.equivCubicalCell.symm c))
      (ball 0 (contourRadius₁ e ε)) := fun c ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((differentiable_const _).add (differentiable_id.mul_const _)).differentiableOn
  have hw₃ : 0 ≤ CT * e ^ (-1 / 4 : ℝ) := mul_nonneg hCT (Real.rpow_pos_of_pos he _).le
  have h21 : (2 + 1 : ℝ) = 3 := by norm_num
  have h₁ := Polymer.weightedCoeffNorm_gaussianForm_weakenedDiracPrimitive_sub_le γ w ρ hC hbd
    (n * Nc) p hp ℓ₁ β hβt β₁ hβ₁t hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi hci m hm0
    hm1 sc K hNK hdvd hodd hN3 hsc π hQPQ q τ ctr Λ hΛ hctr hτd hτr hτb τf τc Λc hfr hτcr hτcb
    A₀ ν θ₀ θ₁ hθ₀ hA₀β h1 h2 κd κ₀ hκd
    hκ₀ r hrκ e₀ hey hei (by rw [h21]; exact hvG) (by rw [h21]; exact hrq) dY D hd
    htri Rπ hπ cγ hcγ cube hcubeβ (wt := fun _ ↦ CT * e ^ (-1 / 4 : ℝ)) (fun _ ↦ hw₃) he he1 hε
    hε' hM hsmall (fun _ ↦ le_rfl) hcard hs4 hG₁ _ hAd hBA X
  have hD (M' : Matrix (B₁ × s) (B₁ × s) ℂ) :
      map (Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap (Sum.inl : B₁ × s → FirstLeg (n * Nc) sc s B₁))) (gaussianForm M') =
        gaussianForm (fromBlocks M' 0 0 0 : Matrix (FirstLeg (n * Nc) sc s B₁)
          (FirstLeg (n * Nc) sc s B₁) ℂ) :=
    map_extendByZero_gaussianForm Sum.inl_injective M' _ (fun a b ↦ fromBlocks_apply₁₁ _ _ _ _ a b)
      fun a' b' h ↦ by
        rcases a' with a' | a' <;> rcases b' with b' | b'
        · exact ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩
        all_goals exact (h rfl).elim
  have hw := legWeight_nonneg (N := n * Nc) (sc := sc) (s := s) (B₁ := B₁) hw₃
    (by positivity : (0 : ℝ) ≤ e ^ (-1 / 4 : ℝ) / 2)
    (by positivity : (0 : ℝ) ≤ e ^ (-1 / 4 + ε) / 2)
  have h₁' : weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2))
      (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ) / 2) (e ^ (-1 / 4 + ε) / 2))
      (gaussianForm (fromBlocks M₀ 0 0 0 : Matrix (FirstLeg (n * Nc) sc s B₁)
          (FirstLeg (n * Nc) sc s B₁) ℂ) -
        gaussianForm (fromBlocks M₁ 0 0 0 : Matrix (FirstLeg (n * Nc) sc s B₁)
          (FirstLeg (n * Nc) sc s B₁) ℂ)) ≤
      e ^ (1 / 4 - 5 * ε) * Real.exp (-(κd * Polymer.size K X)) := by
    rw [← hD, ← hD, ← map_sub]
    refine (weightedCoeffNorm_map_extendByZero_le (lexMap_injective Sum.inl_injective) hw
      (fun _ ↦ le_rfl) _).trans ?_
    rw [← neg_sub, weightedCoeffNorm_neg]
    exact h₁
  -- `G₃` lives on single cubes, where `d_M = 0`
  have h₃' : weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2))
      (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ) / 2) (e ^ (-1 / 4 + ε) / 2))
      (map (pairMap (shiftRows activityLegSet T) (shiftRows activityLegSet Tb)) (y X) - y X) ≤
      64 * M ^ 3 * e ^ (1 - 15 * ε) * Real.exp (-(κd * Polymer.size K X)) := by
    by_cases hyX : y X = 0
    · rw [hyX, map_zero, sub_zero, weightedCoeffNorm_zero]
      have := Real.rpow_pos_of_pos he (1 - 15 * ε)
      positivity
    · obtain ⟨c, hc⟩ := hy1 X hyX
      have hconn : ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
          ((({c} : Finset (Fin 3 → ZMod K))) : Set (Fin 3 → ZMod K))).Connected := by
        rw [Finset.coe_singleton]
        exact SimpleGraph.Connected.of_subsingleton
      have hsz : Polymer.size K X = 0 := by
        refine le_antisymm ?_ (Polymer.size_nonneg _)
        have h := Polymer.size_le_card_sub_one hconn
        rw [card_singleton] at h
        rw [hc]
        simpa using h
      rw [hsz, mul_zero, neg_zero, Real.exp_zero, mul_one]
      exact h₃
  have hsum := sum_G₁_G₂_G₃_le he he1 hε hM hsmall
  have hx : 0 ≤ Real.exp (-(κd * Polymer.size K X)) := (Real.exp_pos _).le
  refine ((weightedCoeffNorm_add_le hw _ _).trans (add_le_add
    (weightedCoeffNorm_add_le hw _ _) le_rfl)).trans ?_
  linarith only [add_le_add (add_le_add h₁' h₂) h₃', mul_le_mul_of_nonneg_right hsum hx]

end AbelianGauge
