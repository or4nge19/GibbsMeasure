/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedFirstShift
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FirstLocalization
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ReflectedInsertion

/-!
# The first families at the weakening parameters

NLM1 §5.2 (eq:rgnl-G1, eq:rgnl-G2, eq:rgnl-G3) as functions of the weakening parameters
`σ = ((s'_M, s'_{LM}), s'')` of the first localization (`Polymer.weakeningCells`: photon
reconstruction cubes, photon square-root cubes, fermion `M`-cubes), for a photon field `Z(s')`
depending on the photon parameters only (the weakened fluctuation field
`weakenedFluctuation … s'_M s'_{LM} *ᵥ ζ`).

The families read the connection `B` through its link field `e^{iqB}`, its fine phases
`ψ = e^{iqτB}` and its coarse phases `ψ_c(B)`, the frame of the coarse mean
`P_L(B) = blockMeanUnits π (ψ_c(B))`. The source data (QED3.tex:7618–7657, `H_k`) are
`τ = τ_k` and `ψ_c(B) = e^{iqτB(z', z)}` (`expPhaseC q (coarseTransportMap …)`); the chamber
chain of `ChamberScaledCorrection` is stated at the transported frame `τ_{k+1}`, `ψ_c = 1`
(rs104 §4.2; Divergences DEF-CHAMBER-HK-PHASE).

* `weakenedSharpShift`, `barWeakenedSharpShift`: the shifts `fromBlocks 0 0 (J^#)ᵀ 0` and
  `fromBlocks 0 0 (J̄^#)ᵀ 0` on the generators of the first localization,
  `J^# = H^#(s'', B') - H^#(s'', B)` with `H^#` the weakened mean field and its Hölder rows at the
  phases `U_{B}` (`U_{-B}` for the barred field).
* `weakenedFirstFamily`: `G₁(σ, X) = ⟨Ψ̄, M(X, B + Z(s')) Ψ⟩ - ⟨Ψ̄, M(X, B) Ψ⟩` on the unit labels,
  `G₂(σ, X) = 𝓔(X; A + Z(s'), 𝒞; ψ^# + J^# Ψ) - 𝓔(X; A, 𝒞)` and
  `G₃(σ, X) = y(X; ψ^# + J^# Ψ) - y(X)`, `B = A + 𝒞`.
* `weightedCoeffNorm_sum_weakenedFirstFamily_le`: on the polydisc `|σ_a| ≤ r`,
  `‖∑ᵢ Gᵢ(σ, X)‖ ≤ 2 e^{1/4 - 5ε} e^{-κ d_M(X)}` (`weightedCoeffNorm_firstFamilies_weakened_le`),
  at the fine and coarse phases `e^{iqτ_f B}`, `e^{iqτ_c B}`.
* `weightedCoeffNorm_weakenedFirstActivity_le` (reduction of eq:rgnl-E3-bound to
  `WeakenedHolderGaugeBounds`, NOT the source statement): the first localization of the
  first families followed by a substitution costing no norm has
  `‖E_{≤3}(Y)‖ ≤ 8 c_X K₀ e^{1/4 - 5ε} e^{-(κ - κ₀ - 1) d(Y)}`
  (`Polymer.weightedCoeffNorm_firstActivity_le`).
* `differentiableOn_repr_weakenedFirstFamily`: the coefficients of `Gᵢ(σ, X)` are holomorphic in
  each parameter on the open polydisc of radius `R' ≤ r` (photon parameters: the families along
  curves, at the charges `±q`; fermion parameters: the weakened mean field is entire in `s''`), via
  `differentiableOn_weakenedSharpShift_apply`, `differentiableOn_barWeakenedSharpShift_apply` and
  `differentiableOn_barWeakenedMeanField_apply` (`H̄ = (1 ⊗ V') H_{-q} (1 ⊗ V)`).

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex`), §5.1–5.3 (eq:rgnl-G1 through eq:rgnl-G3,
  Proposition 5.4).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix Metric ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix ChamberDirac AffineSignedPerm
open scoped Kronecker

namespace AbelianGauge

variable {M : ℕ}

open Extraction

variable {n Nc K K' sc : ℕ} [NeZero n] [NeZero Nc] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {B B₁ Bc : Type*}
  [DecidableEq B] [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * Nc))) (β : (Fin 3 → ZMod (n * Nc)) → B) (L : ℕ)
  [NeZero L] (β₁ : (Fin 3 → ZMod (n * Nc)) → B₁) (m : ℝ)
  (A₀ : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℝ)
  (ν : (Fin 3 → ZMod K) → (Fin 3 → ZMod (n * Nc)) → ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
  (π : B₁ → Bc) (ψc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) → B₁ → ℂˣ)
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **The shift by `J_k^#`** on the generators of the first localization (NLM1 §5.2):
`fromBlocks 0 0 (H^#(s'', B') - H^#(s'', B))ᵀ 0`, with `H^#(s'', B)` the evaluation matrix of the
weakened mean field at the link field of `B` (coarse phases `ψc B`) and its Hölder quotient at the
phases `U_B` and the source's weights `d_X^α`, `d_X = max(|c - c'|_∞, η_k)` (QED3.tex 31a47c5
l.6781, 8563; `η_k = 1/ℓ₁`). -/
def weakenedSharpShift (B' B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ)
    (s'' : (Fin 3 → ZMod K) → ℂ) :
    Matrix (FirstLeg (n * Nc) sc s B₁) (FirstLeg (n * Nc) sc s B₁) ℂ :=
  fromBlocks 0 0
    (evalMatrix
      (weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
        (ψc fun c ↦ B' (LatticeLink.equivCubicalCell.symm c)) a b'
        (expLinkC q fun c ↦ B' (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τ fun c ↦ B' (LatticeLink.equivCubicalCell.symm c)) s'')
      (holderQuotient (s := s) (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
        (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
        (fun x ↦ pairTransport q B' x.1.1.1 x.1.2.1)) -
    evalMatrix
      (weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
        (ψc fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) a b'
        (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τ fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) s'')
      (holderQuotient (s := s) (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
        (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
        (fun x ↦ pairTransport q B x.1.1.1 x.1.2.1)))ᵀ
    0

/-- **The shift by `J̄_k^#`** (NLM1 §5.2): as `weakenedSharpShift` for the barred field
`H̄ = (1 ⊗ V') H(-B) (1 ⊗ V)` (`barWeakenedMeanField`) at the phases `U_{-B}`. -/
def barWeakenedSharpShift (V V' : Matrix s s ℂ)
    (B' B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ) :
    Matrix (FirstLeg (n * Nc) sc s B₁) (FirstLeg (n * Nc) sc s B₁) ℂ :=
  fromBlocks 0 0
    (evalMatrix
      (barWeakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
        (ψc fun c ↦ B' (LatticeLink.equivCubicalCell.symm c)) a b'
        (expLinkC q fun c ↦ B' (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τ fun c ↦ B' (LatticeLink.equivCubicalCell.symm c)) V V' s'')
      (holderQuotient (s := s) (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
        (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
        (fun x ↦ pairTransport q (-B') x.1.1.1 x.1.2.1)) -
    evalMatrix
      (barWeakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
        (ψc fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) a b'
        (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τ fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) V V' s'')
      (holderQuotient (s := s) (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
        (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
        (fun x ↦ pairTransport q (-B) x.1.1.1 x.1.2.1)))ᵀ
    0

/-- **The local Dirac primitive** `M_k(X, B)` of the parametrix `M`-cubes at the link field of
`B` (NLM1 eq:rgnl-G1). -/
def weakenedDiracCell (B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ)
    (X : Finset (Fin 3 → ZMod K)) : Matrix (B₁ × s) (B₁ × s) ℂ :=
  weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
    (ψc fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) a b'
    (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
    (expPhaseC q τ fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) X

/-- **NLM1's first families** `G₁, G₂, G₃` (eq:rgnl-G1, eq:rgnl-G2, eq:rgnl-G3, contour
functionals evaluated: `C_r f = f(1) - f(0)`) at the weakening parameters
`σ = ((s'_M, s'_{LM}), s'')`, for a photon field `Z(s')` of the photon parameters, `B = A + 𝒞`:
`G₁ = ⟨Ψ̄, M(X, B + Z) Ψ⟩ - ⟨Ψ̄, M(X, B) Ψ⟩` on the unit labels (`gaussianForm D = -⟨Ψ̄, D Ψ⟩`),
`G₂ = 𝓔(X; A + Z, 𝒞; ψ^# + J^# Ψ) - 𝓔(X; A, 𝒞)` and `G₃ = y(X; ψ^# + J^# Ψ) - y(X)`, the shift
`ψ^# ↦ ψ^# + J^# Ψ`, `ψ̄^# ↦ ψ̄^# + J̄^# Ψ̄` being `shiftRows` on the activity legs. -/
def weakenedFirstFamily [LinearOrder (FirstLeg (n * Nc) sc s B₁)] (V V' : Matrix s s ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ)
    (A Cc : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ)
    (E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod K) → ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ)) :
    Fin 3 → Finset (Fin 3 → ZMod K) →
      ((((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ) :=
  ![fun X σ ↦ gaussianForm (fromBlocks
        (weakenedDiracCell (sc := sc) γ w ρ p L β₁ m Γ τ π ψc q a b' ℓ₁ (A + Cc) X) 0 0 0 :
          Matrix (FirstLeg (n * Nc) sc s B₁) (FirstLeg (n * Nc) sc s B₁) ℂ) -
      gaussianForm (fromBlocks (weakenedDiracCell (sc := sc) γ w ρ p L β₁ m Γ τ π ψc q a b' ℓ₁
        (A + Cc + Zf fun i ↦ σ (.inl i)) X) 0 0 0 :
          Matrix (FirstLeg (n * Nc) sc s B₁) (FirstLeg (n * Nc) sc s B₁) ℂ),
    fun X σ ↦ map (pairMap (shiftRows activityLegSet
        (weakenedSharpShift γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ (A + Cc + Zf fun i ↦ σ (.inl i))
          (A + Cc) fun c ↦ σ (.inr c)))
        (shiftRows activityLegSet (barWeakenedSharpShift γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁
          V V' (A + Cc + Zf fun i ↦ σ (.inl i)) (A + Cc) fun c ↦ σ (.inr c))))
        (E X (A + Zf fun i ↦ σ (.inl i), Cc)) - E X (A, Cc),
    fun X σ ↦ map (pairMap (shiftRows activityLegSet
        (weakenedSharpShift γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ (A + Cc + Zf fun i ↦ σ (.inl i))
          (A + Cc) fun c ↦ σ (.inr c)))
        (shiftRows activityLegSet (barWeakenedSharpShift γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁
          V V' (A + Cc + Zf fun i ↦ σ (.inl i)) (A + Cc) fun c ↦ σ (.inr c)))) (y X) - y X]

/-- **The input bound of the first localization on the polydisc** (reduction of the step
`‖∑_{i ≤ 3} Gᵢ(s, X)‖ ≤ 2 e^{1/4 - 5ε} e^{-κ d_M(X)}` in the proof of NLM1 Proposition 5.4,
QED3.tex:11847–11880 (prop:rgnl-finite-bounds, QED3.tex:11816), to `WeakenedHolderGaugeBounds`,
NOT the source statement: the source instance is owed, Divergences DEF-CHAMBER-HK-PHASE): at
constants with `WeakenedHolderGaugeBounds`, on the polydisc `|σ_a| ≤ r` (`r ≥ e^{κ_w}`), for a
photon field `Z(s')` that is regular (`|Z(s')|_* ≤ ½ e^{-ε/2}`) on the polydisc and a reference
`A₀` within `θ₁` of `A + 𝒞 + t Z(s')` on the contour `|t| < r₁`, under the hypotheses of
`weightedCoeffNorm_firstFamilies_weakened_le`. The families are at the fine and coarse phases
`e^{iqτ_f B}`, `e^{iqτ_c B}` (`τ = τ_f + τ_c ∘ β₁`, `τ_c` real of length `Λ_c`); the frame factor
`ρ_c = e^{|q| Λ_c θ₁}` enters the constants of `G₁` (`ρ_c²`) and of the substitution condition
(`ρ_c`), not the conclusion. At `τ_c = 0`, `Λ_c = 0` the families are at coarse phases `1`. -/
theorem weightedCoeffNorm_sum_weakenedFirstFamily_le [LinearOrder (FirstLeg (n * Nc) sc s B₁)]
    {L : ℕ} [NeZero L] {b κ ϑ C CV CC : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hC : 0 ≤ C)
    (hbd : WeakenedHolderGaugeBounds.{0} γ w ρ B B₁ Bc L b κ α ϑ C CV CC)
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hβt : IsTorusBlocks (L * ℓ₁) β) (hβ₁t : IsTorusBlocks ℓ₁ β₁)
    (hL₁ : blockMean (s := s) (fun v : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) ↦ β v.1) 1 *
      blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1)
    (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1) {c' : ℝ} (hb' : 0 < b') (hc' : 0 ≤ c')
    (hdy : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
      b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re)
    (hfy : ∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re)
    (hcy : ∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re)
    (hdi : ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b')) (hfi : 0 ≤ a * b')
    (hci : κ / ℓ₁ ≤ a * b') (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / ℓ₁) (hNK : sc * K = n * Nc)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hN3 : 3 * sc + L * ℓ₁ ≤ n * Nc) (hsc : 4 * (L * ℓ₁) < sc) {κd κ₀ r : ℝ} (hκd : 0 ≤ κd)
      (hκ₀ : 0 ≤ κ₀)
    (hrκ : Real.exp (κd + κ₀ + 3) ≤ r)
    (hQPQ : ∀ ψ : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂˣ,
      blockLiftUnits (s := s) (fun v : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (n * Nc)) ×
          SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ)
    {ctr : (Fin 3 → ZMod (n * Nc)) → Fin 3 → ZMod (n * Nc)} {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hctr : ∀ x x', β x = β x' → ctr x = ctr x')
    (hτd : ∀ (f : (Fin 3 → ZMod (n * Nc)) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
      ((f v.1 - f (ctr v.1) : ℝ) : ℂ))
    (hτr : ∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℝ) v,
      (τ (fun l ↦ (A l : ℂ)) v).im = 0)
    (hτb : ∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) v (ε : ℝ),
      (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε)
    (τf : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ))
    (Λc : ℝ)
    (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1))
    (hτcr : ∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℝ) j,
      (τc (fun l ↦ (A l : ℂ)) j).im = 0)
    (hτcb : ∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) j (ε' : ℝ),
      (∀ c, ‖A c‖ ≤ ε') → ‖τc A j‖ ≤ Λc * ε')
    {θ₀ θ₁ : ℝ} (hθ₀ : 0 ≤ θ₀)
    (hA₀ : ∀ k x μ, (∃ x', torusDist x x' ≤ 3 * (L * ℓ₁) ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
      |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀)
    {e₀ : ℝ} (hey : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e₀) (hei : |a * b'| ≤ e₀)
    (h1 : CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2)
    (hvG : 2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 *
        (|ρ| + 1)))) + 4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) * (2 * (C * ℓ₁)) ≤ 1 / 2)
    (hrq : (2 : ℝ) ^ 5 * r ^ 27 * (CC / sc + (Real.exp (ϑ / ℓ₁) *
        (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 * (|ρ| + 1)))) +
        4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤ 1 / 2)
    {dY : B₁ → B₁ → ℝ} {D : ℝ}
    (hd : ∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D)
    (htri : ∀ x y z, dY x z ≤ dY x y + dY y z) {Rπ : ℝ} (hπ : ∀ z z', π z = π z' → dY z z' ≤ Rπ)
    {cγ : ℝ} (hcγ : ∀ y, ∑ y', Real.exp (-(ϑ * dY y y')) ≤ cγ) {cube : B₁ → Fin 3 → ZMod K}
    (hcubeβ : ∀ x, cube (β₁ x) = cubeIndex sc K x) {e ε CT R θ : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200) (hM : (1 : ℝ) ≤ M)
    (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1)
    (hCT : 0 ≤ CT) (hq : |q| = e) (hscM : (sc : ℝ) ≤ M * ℓ₁) (hΛL : Λ ≤ 3 * (L * ℓ₁))
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1) (hθ₀ℓ : θ₀ * ℓ₁ ≤ e ^ (-3 / 4 + ε))
    (hθ₁ℓ : θ₁ * ℓ₁ ≤ e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4)
    (hcard : ∀ c, (#(univ.filter fun y ↦ cube y = c) : ℝ) ≤ M ^ 3) (hs4 : Fintype.card s ≤ 4)
    (hG₁ : 16 * (Polymer.sizeConst * cγ * (Real.exp (|q| * (Λc * θ₁)) ^ 2 * (|a| * b' ^ 2 *
        (Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁)) * (2 ^ 6 * r ^ 27 * (C * ℓ₁))) *
        Real.exp (ϑ / ℓ₁ * D)) * (Real.exp (κd + κ₀ + 3))⁻¹)) * CT ^ 2 * M ^ 3 *
      e ^ (ε / 2) ≤ 1)
    (hsJ : 32 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ 27 *
        ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁)))) * CT *
      e ^ (3 * ε / 2) ≤ 1) (hcharge : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1)
    {A Cc : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ}
    (hA : A ∈ splitGaugeDomain n Nc M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
      ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3))
    (hCc : Cc ∈ differenceDomain n (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
    {Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ}
    (hZ : ∀ σ', (∀ i, ‖σ' i‖ ≤ r) →
      IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (Zf σ'))
    (hBA : ∀ σ', (∀ i, ‖σ' i‖ ≤ r) → ∀ t ∈ ball (0 : ℂ) (contourRadius₁ e ε), ∀ c,
      ‖(A + Cc + t • Zf σ') (LatticeLink.equivCubicalCell.symm c) - A₀ c‖ ≤ θ₁)
    {V V' : Matrix s s ℂ} (hV : ∀ σ, ∑ τ, ‖V σ τ‖ ≤ 1) (hV' : ∀ σ, ∑ τ, ‖V' σ τ‖ ≤ 1)
    {U : Set ((LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ))}
    (hdomU : connectionDomain (ι := Fin 3) n Nc M R θ (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε)) ⊆ U)
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ)}
    (hE : IsAnalyticOn U E)
    (hnorm : activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)))
      κd (Polymer.size K) (connectionDomain (ι := Fin 3) n Nc M R θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) E ≤ ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)))
    {y : Finset (Fin 3 → ZMod K) → ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ)}
    (hy : ∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2))
      (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
        32 * M ^ 3 * e ^ (1 / 4 - 8 * ε))
    (hy1 : ∀ X, y X ≠ 0 → ∃ c, X = {c})
    {σ : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ} (hσ : ∀ i, ‖σ i‖ ≤ r)
    (X : Finset (Fin 3 → ZMod K)) :
    weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2))
        (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ) / 2) (e ^ (-1 / 4 + ε) / 2))
        (∑ i, weakenedFirstFamily γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ V V' Zf A Cc E
          y i X σ) ≤
      2 * e ^ (1 / 4 - 5 * ε) * Real.exp (-(κd * Polymer.size K X)) := by
  have hσ' : ∀ i, ‖σ (.inl i)‖ ≤ r := fun i ↦ hσ _
  have h := weightedCoeffNorm_firstFamilies_weakened_le γ w ρ hα0 hα1 hC hbd p hp ℓ₁ β hβt β₁ hβ₁t
    hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi hci m hm0 hm1 hNK hdvd hodd hN3 hsc κd κ₀ hκd
      hκ₀
    r hrκ π hQPQ q τ ctr Λ hΛ hctr hτd hτr hτb τf τc Λc hfr hτcr hτcb A₀ ν θ₀ θ₁ hθ₀ hA₀ e₀ hey
    hei h1 hvG hrq dY D hd
    htri Rπ hπ cγ hcγ cube hcubeβ he he1 hε hε' hM hsmall hCT hq hscM hΛL h160 hθ₀ℓ hθ₁ℓ hcard hs4
    hG₁ hsJ hcharge hA hCc (hZ _ hσ')
    (hBA _ hσ') (fun c ↦ σ (.inr c)) (fun i ↦ hσ _) V V' hV hV' hdomU hE hnorm y hy hy1 X
  simp only [one_smul, zero_smul, add_zero] at h
  rw [Fin.sum_univ_three]
  exact h

/-- **The entries of the shift by `J^#` along a holomorphic family are holomorphic**: if the
weakened mean fields at `(B' t, s''(t))` and `(B, s''(t))` (coarse phases `ψc B' t`, `ψc B`) and
the transports `U_{B' t}` are holomorphic on `D ⊆ E`, so are the entries of
`weakenedSharpShift (B' t) B (s''(t))`. -/
theorem differentiableOn_weakenedSharpShift_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {D : Set E} {B' : E → LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ}
    (B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) {s'' : E → (Fin 3 → ZMod K) → ℂ}
    (hH' : ∀ x e', DifferentiableOn ℂ (fun t ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
      (ψc fun c ↦ B' t (LatticeLink.equivCubicalCell.symm c)) a b'
      (expLinkC q fun c ↦ B' t (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ B' t (LatticeLink.equivCubicalCell.symm c)) (s'' t) x e') D)
    (hH : ∀ x e', DifferentiableOn ℂ (fun t ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
      (ψc fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) a b'
      (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) (s'' t) x e') D)
    (hpt : ∀ x x', DifferentiableOn ℂ (fun t ↦ pairTransport q (B' t) x x') D)
    (k l : FirstLeg (n * Nc) sc s B₁) :
    DifferentiableOn ℂ (fun t ↦ weakenedSharpShift γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ (B' t) B
      (s'' t) k l) D := by
  rcases k with k | k <;> rcases l with l | l <;>
    simp only [weakenedSharpShift, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, transpose_apply, Matrix.sub_apply]
  · exact differentiableOn_const _
  · exact differentiableOn_const _
  · refine DifferentiableOn.sub ?_ ?_
    · refine differentiableOn_evalMatrix_holderQuotient_apply ?_ ?_ l k
      · exact fun x ↦ hpt _ _
      · exact hH'
    · refine differentiableOn_evalMatrix_holderQuotient_apply ?_ ?_ l k
      · exact fun x ↦ differentiableOn_const _
      · exact hH
  · exact differentiableOn_const _

/-- **The entries of the shift by `J̄^#` along a holomorphic family are holomorphic** (as
`differentiableOn_weakenedSharpShift_apply`, with the barred fields and the transports
`U_{-B' t}`). -/
theorem differentiableOn_barWeakenedSharpShift_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {D : Set E} (V V' : Matrix s s ℂ)
    {B' : E → LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ}
    (B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) {s'' : E → (Fin 3 → ZMod K) → ℂ}
    (hH' : ∀ x e', DifferentiableOn ℂ (fun t ↦ barWeakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
      (ψc fun c ↦ B' t (LatticeLink.equivCubicalCell.symm c)) a b'
      (expLinkC q fun c ↦ B' t (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ B' t (LatticeLink.equivCubicalCell.symm c)) V V' (s'' t) x e') D)
    (hH : ∀ x e', DifferentiableOn ℂ (fun t ↦ barWeakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
      (ψc fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) a b'
      (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) V V' (s'' t) x e') D)
    (hpt : ∀ x x', DifferentiableOn ℂ (fun t ↦ pairTransport q (-B' t) x x') D)
    (k l : FirstLeg (n * Nc) sc s B₁) :
    DifferentiableOn ℂ (fun t ↦ barWeakenedSharpShift γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V'
      (B' t) B (s'' t) k l) D := by
  rcases k with k | k <;> rcases l with l | l <;>
    simp only [barWeakenedSharpShift, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, transpose_apply, Matrix.sub_apply]
  · exact differentiableOn_const _
  · exact differentiableOn_const _
  · refine DifferentiableOn.sub ?_ ?_
    · refine differentiableOn_evalMatrix_holderQuotient_apply ?_ ?_ l k
      · exact fun x ↦ hpt _ _
      · exact hH'
    · refine differentiableOn_evalMatrix_holderQuotient_apply ?_ ?_ l k
      · exact fun x ↦ differentiableOn_const _
      · exact hH
  · exact differentiableOn_const _

/-- **The barred weakened mean field along a family is holomorphic** when the weakened mean field at
the charge `-q` is (`H̄ = (1 ⊗ V') H_{-q} (1 ⊗ V)`, the data of `-B` being those of `B` at the
charge `-q`). -/
theorem differentiableOn_barWeakenedMeanField_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {D : Set E} (V V' : Matrix s s ℂ)
    {Bt : E → CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ} {s'' : E → (Fin 3 → ZMod K) → ℂ}
    (h : ∀ x e', DifferentiableOn ℂ (fun t ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b'
      (expLinkC (-q) (Bt t)) (expPhaseC (-q) τ (Bt t)) (s'' t) x e') D)
    (x : ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3)) × s) (e' : B₁ × s) :
    DifferentiableOn ℂ (fun t ↦ barWeakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ
      cubeNeighbours π 1 a b'
      (expLinkC q (Bt t)) (expPhaseC q τ (Bt t)) V V' (s'' t) x e') D := by
  have hz : ∀ A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ,
      (expLinkC q A)⁻¹ = expLinkC (-q) A := fun A ↦ by
    rw [← expLinkC_neg]
    funext l
    simp only [expLinkC, Pi.neg_apply]
    push_cast
    ring_nf
  have hψ : ∀ A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ,
      (expPhaseC q τ A)⁻¹ = expPhaseC (-q) τ A := fun A ↦ by
    funext v
    ext
    simp only [Pi.inv_apply, Units.val_inv_eq_inv_val, coe_expPhaseC, ← Complex.exp_neg]
    push_cast
    ring_nf
  simp only [barWeakenedMeanField, inv_one, hz, hψ, Matrix.mul_apply]
  exact DifferentiableOn.fun_sum fun k _ ↦ (DifferentiableOn.fun_sum fun k' _ ↦
    DifferentiableOn.const_mul (h k' k) _).mul_const _

/-- **The first families are separately holomorphic in the weakening parameters** (reduction of
the analyticity in NLM1 §5.2, "analytic in the open parameter polydisc" (QED3.tex:11401–11402)
and prop:rgnl-finite-locality (QED3.tex:11581), to `WeakenedHolderGaugeBounds`, NOT the source
statement; the source instance is owed,
Divergences DEF-CHAMBER-HK-PHASE): at constants with `WeakenedHolderGaugeBounds` and the data of
`AffineSignedPerm.exists_weakenedFamiliesC_holder_spec_of_gauge` at the charges `±q` for the
transported map `τ`, for a photon field `Z(s')` holomorphic in the photon parameters and regular on
the polydisc `|s'_a| ≤ r`, a reference `A₀` within `θ₁` of `A + 𝒞 + Z(s')` there, and an activity
`E` analytic on an open set containing the connection domain, the coefficients of every
`Gᵢ(σ, X)` at the fine and coarse phases `e^{iqτ_f B}`, `e^{iqτ_c B}` (`τ = τ_f + τ_c ∘ β₁`) are
holomorphic in each parameter `σ_j` on the open polydisc of radius `R' ≤ r`
(`M = R⁻¹ M̂ R`, `H = Ĥ R` with `R_B = diag(e^{iqτ_c B})` entire in `B`). -/
theorem differentiableOn_repr_weakenedFirstFamily [LinearOrder (FirstLeg (n * Nc) sc s B₁)]
    [NeZero K'] {L : ℕ} [NeZero L] {b κ ϑ C CV CC : ℝ}
    (hbd : WeakenedHolderGaugeBounds.{0} γ w ρ B B₁ Bc L b κ α ϑ C CV CC)
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hβt : IsTorusBlocks (L * ℓ₁) β) (hβ₁t : IsTorusBlocks ℓ₁ β₁)
    (hL₁ : blockMean (s := s) (fun v : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) ↦ β v.1) 1 *
      blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1)
    (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1) {c' : ℝ} (hb' : 0 < b') (hc' : 0 ≤ c')
    (hdy : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
      b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re)
    (hfy : ∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re)
    (hcy : ∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re)
    (hdi : ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b')) (hfi : 0 ≤ a * b')
    (hci : κ / ℓ₁ ≤ a * b') (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / ℓ₁) (hNK : sc * K = n * Nc)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hN3 : 3 * sc + L * ℓ₁ ≤ n * Nc) (hsc : 4 * (L * ℓ₁) < sc) {r : ℝ} (hr : 1 ≤ r)
    (hQPQ : ∀ ψ : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂˣ,
      blockLiftUnits (s := s) (fun v : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (n * Nc)) ×
          SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ)
    {ctr : (Fin 3 → ZMod (n * Nc)) → Fin 3 → ZMod (n * Nc)} {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hctr : ∀ x x', β x = β x' → ctr x = ctr x')
    (hτd : ∀ (f : (Fin 3 → ZMod (n * Nc)) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
      ((f v.1 - f (ctr v.1) : ℝ) : ℂ))
    (hτr : ∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℝ) v,
      (τ (fun l ↦ (A l : ℂ)) v).im = 0)
    (hτb : ∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) v (ε : ℝ),
      (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε)
    (τf : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ))
    (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1))
    {θ₀ θ₁ : ℝ} (hθ₀ : 0 ≤ θ₀)
    (hA₀ : ∀ k x μ, (∃ x', torusDist x x' ≤ 3 * (L * ℓ₁) ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
      |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀)
    {e₀ : ℝ} (hey : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e₀) (hei : |a * b'| ≤ e₀)
    (h1 : CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2) (h2 : 2 * |q| * (Λ * θ₁) ≤ 1)
    (hvG : 2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 *
        (|ρ| + 1)))) + 4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) * (2 * (C * ℓ₁)) ≤ 1 / 2)
    (hrq : (2 : ℝ) ^ 5 * r ^ 27 * (CC / sc + (Real.exp (ϑ / ℓ₁) *
        (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 * (|ρ| + 1)))) +
        4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤ 1 / 2)
    {dY : B₁ → B₁ → ℝ} {D : ℝ}
    (hd : ∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D)
    (htri : ∀ x y z, dY x z ≤ dY x y + dY y z) {Rπ : ℝ} (hπ : ∀ z z', π z = π z' → dY z z' ≤ Rπ)
    {e ε R θ : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hcharge : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1)
    (hr₁ : 1 < contourRadius₁ e ε)
    {A Cc : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ}
    (hA : A ∈ splitGaugeDomain n Nc M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
      ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3))
    (hCc : Cc ∈ differenceDomain n (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
    {Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ}
    (hZf : ∀ l, Differentiable ℂ fun σ' ↦ Zf σ' l)
    (hZ : ∀ σ', (∀ i, ‖σ' i‖ ≤ r) →
      IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (Zf σ'))
    (hBA : ∀ σ', (∀ i, ‖σ' i‖ ≤ r) → ∀ t ∈ ball (0 : ℂ) (contourRadius₁ e ε), ∀ c,
      ‖(A + Cc + t • Zf σ') (LatticeLink.equivCubicalCell.symm c) - A₀ c‖ ≤ θ₁)
    (V V' : Matrix s s ℂ)
    {U : Set ((LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ))}
    (hdomU : connectionDomain (ι := Fin 3) n Nc M R θ (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε)) ⊆ U)
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ)}
    (hE : IsAnalyticOn U E)
    (y : Finset (Fin 3 → ZMod K) → ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ))
    {R' : ℝ} (hR' : R' ≤ r) (i : Fin 3) (X : Finset (Fin 3 → ZMod K))
    (S : Finset (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2))
    {z : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ}
    (hz : z ∈ Set.univ.pi fun _ ↦ ball (0 : ℂ) R')
    (j : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) :
    DifferentiableOn ℂ (fun t ↦
      (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2)).ExteriorAlgebra.repr
      (weakenedFirstFamily γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ V V' Zf A Cc E
        y i X (update z j t)) S) (ball 0 R') := by
  have hβ := fun x ↦ hβt.exists_photonCube (Nat.pos_of_ne_zero (NeZero.ne (L * ℓ₁))) hp x
  classical
  -- the parameter curve `t ↦ update z j t` stays in the polydisc of radius `r`
  have hσt : ∀ t ∈ ball (0 : ℂ) R', ∀ a, ‖update z j t a‖ ≤ r := fun t ht a ↦ by
    rcases eq_or_ne a j with rfl | h
    · rw [update_self]
      exact (mem_ball_zero_iff.1 ht).le.trans hR'
    · rw [update_of_ne h]
      exact (mem_ball_zero_iff.1 (Set.mem_univ_pi.1 hz a)).le.trans hR'
  have hupd : Differentiable ℂ (update z j) := fun t ↦ (hasFDerivAt_update z t).differentiableAt
  have hcoord : ∀ a, Differentiable ℂ fun t ↦ update z j t a := fun a ↦ by
    have h : Differentiable ℂ ((fun f : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕
        (Fin 3 → ZMod K)) → ℂ ↦ f a) ∘ update z j) := (differentiable_apply a).comp hupd
    exact h
  have hph : ∀ t ∈ ball (0 : ℂ) R', ∀ a, ‖update z j t (.inl a)‖ ≤ r := fun t ht a ↦ hσt t ht _
  have hZd : ∀ l, DifferentiableOn ℂ (fun t ↦ Zf (fun a ↦ update z j t (.inl a)) l)
      (ball 0 R') := fun l ↦
    ((hZf l).comp (differentiable_pi.2 fun a ↦ hcoord _)).differentiableOn
  have hsd : Differentiable ℂ fun t (c : Fin 3 → ZMod K) ↦ update z j t (.inr c) :=
    differentiable_pi.2 fun c ↦ hcoord _
  -- the spec at the charges `q` and `-q`
  have hX' : ∀ k : Fin 3 → ZMod K, #(cubeNeighbours k) ≤ 27 := fun k ↦
    (card_cubeNeighbours_le k).trans (by simp)
  have hA₀β : ∀ k x μ, (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
      |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀ :=
    fun k x μ ⟨x', hx, hx'⟩ ↦ hA₀ k x μ ⟨x', (torusDist_le_of_block_eq hp hβ hx.symm).trans_eq
      (by push_cast; ring), hx'⟩
  have h21 : (2 + 1 : ℝ) = 3 := by norm_num
  have hspec := hbd (n * Nc) p hp ℓ₁ β hβt β₁ hβ₁t hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy
    hdi hfi hci m hm0 hm1 sc K hNK hdvd hodd hN3 hsc (Fin 3 → ZMod K) cubeNeighbours 27 hX' r hr π
      hQPQ q τ
    ctr Λ hΛ hctr hτd hτr hτb A₀ ν θ₀ θ₁ hθ₀ hA₀β h1 h2 e₀ hey hei (by rw [h21]; exact hvG)
    (by rw [h21]; exact hrq) dY D hd htri Rπ hπ
  have hspec' := hbd (n * Nc) p hp ℓ₁ β hβt β₁ hβ₁t hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy
    hdi hfi hci m hm0 hm1 sc K hNK hdvd hodd hN3 hsc (Fin 3 → ZMod K) cubeNeighbours 27 hX' r hr π
      hQPQ (-q)
    τ ctr Λ hΛ hctr hτd hτr hτb A₀ ν θ₀ θ₁ hθ₀ hA₀β (by rwa [abs_neg]) (by rwa [abs_neg]) e₀ hey
    hei (by rw [h21, abs_neg]; exact hvG) (by rw [h21, abs_neg]; exact hrq) dY D hd htri Rπ hπ
  -- the curve of connections and its fermion link fields
  have hAd : ∀ c, DifferentiableOn ℂ (fun t ↦ (A + Cc + Zf fun a ↦ update z j t (.inl a))
      (LatticeLink.equivCubicalCell.symm c)) (ball 0 R') := fun c ↦ by
    simp only [Pi.add_apply]
    exact (differentiableOn_const _).fun_add (hZd _)
  have hAU : ∀ t ∈ ball (0 : ℂ) R', ∀ c, ‖(A + Cc + Zf fun a ↦ update z j t (.inl a))
      (LatticeLink.equivCubicalCell.symm c) - A₀ c‖ ≤ θ₁ := fun t ht c ↦ by
    simpa only [one_smul] using
      hBA _ (hph t ht) 1 (mem_ball_zero_iff.2 (by rw [norm_one]; exact hr₁)) c
  have hU := hspec.2 (ball 0 R') isOpen_ball _ hAd hAU
  have hU' := hspec'.2 (ball 0 R') isOpen_ball _ hAd hAU
  have hph0 : ∀ c₀ t (a : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')),
      update z (.inr c₀) t (.inl a) = z (.inl a) := fun _ _ _ ↦ update_of_ne Sum.inl_ne_inr _ _
  have hsf0 : ∀ j' t (c : Fin 3 → ZMod K), update z (.inl j') t (.inr c) = z (.inr c) :=
    fun _ _ _ ↦ update_of_ne Sum.inr_ne_inl _ _
  -- the weakened mean fields along the curve
  have hent : ∀ (ψL : B₁ → ℂˣ) (Bf : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (q' : ℝ)
      (ψ' : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂˣ) x e',
      DifferentiableOn ℂ (fun t ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ
        cubeNeighbours π ψL a b' (expLinkC q' fun c ↦ Bf (LatticeLink.equivCubicalCell.symm c)) ψ'
        (fun c ↦ update z j t (.inr c)) x e') (ball 0 R') := fun ψL Bf q' ψ' x e' ↦ by
    have hd := differentiable_weakenedMeanField_apply (K := K) γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π ψL a b'
      (expLinkC q' fun c ↦ Bf (LatticeLink.equivCubicalCell.symm c)) ψ' x e'
    exact hd.comp_differentiableOn hsd.differentiableOn
  have hHt : ∀ x e', DifferentiableOn ℂ (fun t ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b'
      (expLinkC q fun c ↦ (A + Cc + Zf fun a ↦ update z j t (.inl a))
        (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ (A + Cc + Zf fun a ↦ update z j t (.inl a))
        (LatticeLink.equivCubicalCell.symm c))
      (fun c ↦ update z j t (.inr c)) x e') (ball 0 R') := by
    intro x e'
    rcases j with j | c₀
    · simp only [hsf0]
      exact hU.2 _ x e'
    · simp only [hph0]
      exact hent _ _ q _ x e'
  have hHt' : ∀ x e', DifferentiableOn ℂ (fun t ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b'
      (expLinkC (-q) fun c ↦ (A + Cc + Zf fun a ↦ update z j t (.inl a))
        (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC (-q) τ fun c ↦ (A + Cc + Zf fun a ↦ update z j t (.inl a))
        (LatticeLink.equivCubicalCell.symm c))
      (fun c ↦ update z j t (.inr c)) x e') (ball 0 R') := by
    intro x e'
    rcases j with j | c₀
    · simp only [hsf0]
      exact hU'.2 _ x e'
    · simp only [hph0]
      exact hent _ _ (-q) _ x e'
  -- the source families in the moving frame `R_B = diag(e^{iqτ_c B})` (rs104 (20))
  have hφ : ∀ B : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ,
      (fun v ↦ expPhaseC q τf B v * expPhaseC q τc B (β₁ v.1)) = expPhaseC q τ B := fun B ↦ by
    funext v
    ext
    simp only [Units.val_mul, coe_expPhaseC, hfr, mul_add, Complex.exp_add]
  have hH : ∀ x e', DifferentiableOn ℂ (fun t ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
      (expPhaseC q τc fun c ↦ (A + Cc + Zf fun a ↦ update z j t (.inl a))
        (LatticeLink.equivCubicalCell.symm c)) a b'
      (expLinkC q fun c ↦ (A + Cc + Zf fun a ↦ update z j t (.inl a))
        (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τf fun c ↦ (A + Cc + Zf fun a ↦ update z j t (.inl a))
        (LatticeLink.equivCubicalCell.symm c)) (fun c ↦ update z j t (.inr c)) x e') (ball 0 R') :=
    fun x e' ↦ ((hHt x e').fun_mul (differentiableOn_coe_expPhaseC_apply q τc hAd e'.1)).congr
      fun t _ ↦ by
        rw [weakenedMeanField_coarsePhase γ w ρ p L ℓ₁ β₁ _ sc Γ cubeNeighbours π _ a b' _ _ hp,
          hφ (fun c ↦ (A + Cc + Zf fun a ↦ update z j t (.inl a))
            (LatticeLink.equivCubicalCell.symm c)), Matrix.mul_diagonal]
  have hHb : ∀ x e', DifferentiableOn ℂ (fun t ↦ barWeakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
      (expPhaseC q τc fun c ↦ (A + Cc + Zf fun a ↦ update z j t (.inl a))
        (LatticeLink.equivCubicalCell.symm c)) a b'
      (expLinkC q fun c ↦ (A + Cc + Zf fun a ↦ update z j t (.inl a))
        (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τf fun c ↦ (A + Cc + Zf fun a ↦ update z j t (.inl a))
        (LatticeLink.equivCubicalCell.symm c)) V V' (fun c ↦ update z j t (.inr c)) x e')
      (ball 0 R') :=
    fun x e' ↦ ((differentiableOn_barWeakenedMeanField_apply γ w ρ p L β₁ m Γ τ π q a b' ℓ₁ V V'
      hHt' x e').fun_mul (differentiableOn_coe_inv_expPhaseC_apply q τc hAd e'.1)).congr
      fun t _ ↦ by
        rw [barWeakenedMeanField_coarsePhase γ w ρ p L ℓ₁ β₁ _ sc Γ cubeNeighbours π _ a b' _ _ hp,
          hφ (fun c ↦ (A + Cc + Zf fun a ↦ update z j t (.inl a))
            (LatticeLink.equivCubicalCell.symm c)), Matrix.mul_diagonal]
  have hHb0 : ∀ x e', DifferentiableOn ℂ (fun t ↦ barWeakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
      (expPhaseC q τc fun c ↦ (A + Cc) (LatticeLink.equivCubicalCell.symm c)) a b'
      (expLinkC q fun c ↦ (A + Cc) (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τf fun c ↦ (A + Cc) (LatticeLink.equivCubicalCell.symm c)) V V'
      (fun c ↦ update z j t (.inr c)) x e') (ball 0 R') :=
    fun x e' ↦ ((differentiableOn_barWeakenedMeanField_apply γ w ρ p L β₁ m Γ τ π q a b' ℓ₁ V V'
      (fun x e' ↦ hent _ _ (-q) _ x e') x e').fun_mul (differentiableOn_const
        (((expPhaseC q τc (fun c ↦ (A + Cc) (LatticeLink.equivCubicalCell.symm c)) e'.1)⁻¹ :
          ℂˣ) : ℂ))).congr
      fun t _ ↦ by
        rw [barWeakenedMeanField_coarsePhase γ w ρ p L ℓ₁ β₁ _ sc Γ cubeNeighbours π _ a b' _ _ hp,
          hφ (fun c ↦ (A + Cc) (LatticeLink.equivCubicalCell.symm c)), Matrix.mul_diagonal]
  -- the transports along the curve
  have hpt : ∀ x x', DifferentiableOn ℂ (fun t ↦ pairTransport q
      (A + Cc + Zf fun a ↦ update z j t (.inl a)) x x') (ball 0 R') := fun x x' ↦
    (differentiable_pairTransport q x x').comp_differentiableOn (differentiableOn_pi.2 fun l ↦ by
      simp only [Pi.add_apply]
      exact (differentiableOn_const _).fun_add (hZd l))
  have hptb : ∀ x x', DifferentiableOn ℂ (fun t ↦ pairTransport q
      (-(A + Cc + Zf fun a ↦ update z j t (.inl a))) x x') (ball 0 R') := fun x x' ↦
    (differentiable_pairTransport q x x').comp_differentiableOn (differentiableOn_pi.2 fun l ↦ by
      simp only [Pi.neg_apply, Pi.add_apply]
      exact ((differentiableOn_const _).fun_add (hZd l)).neg)
  -- the shifts along the curve
  have hT := differentiableOn_weakenedSharpShift_apply (sc := sc) γ w ρ p L β₁ m Γ τf π
    (expPhaseC q τc) q a b' α ℓ₁ (A + Cc) hH (fun x e' ↦ hent _ _ q _ x e') hpt
  have hTb := differentiableOn_barWeakenedSharpShift_apply (sc := sc) γ w ρ p L β₁ m Γ τf π
    (expPhaseC q τc) q a b' α ℓ₁ V V' (A + Cc) hHb hHb0 hptb
  -- the three families
  have h0 : DifferentiableOn ℂ (fun t ↦
      (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2)).ExteriorAlgebra.repr
      (weakenedFirstFamily γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ V V' Zf A Cc E
        y 0 X (update z j t)) S) (ball 0 R') := by
    simp only [weakenedFirstFamily, Matrix.cons_val_zero, map_sub, Finsupp.coe_sub, Pi.sub_apply]
    refine (differentiableOn_const _).sub (differentiableOn_repr_gaussianForm (fun k l ↦ ?_) S)
    rcases k with k | k <;> rcases l with l | l <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply]
    · refine (((differentiableOn_coe_inv_expPhaseC_apply q τc hAd k.1).fun_mul
        (hU.1 X k l)).fun_mul (differentiableOn_coe_expPhaseC_apply q τc hAd l.1)).congr
        fun t _ ↦ ?_
      dsimp only [weakenedDiracCell]
      rw [weakenedDiracPrimitive_coarsePhase γ w ρ p L ℓ₁ β₁ _ sc Γ cubeNeighbours π _ a b' _ _ hp,
        hφ (fun c ↦ (A + Cc + Zf fun a ↦ update z j t (.inl a))
          (LatticeLink.equivCubicalCell.symm c)), Matrix.mul_diagonal, Matrix.diagonal_mul]
    all_goals exact differentiableOn_const _
  have h1' : DifferentiableOn ℂ (fun t ↦
      (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2)).ExteriorAlgebra.repr
      (weakenedFirstFamily γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ V V' Zf A Cc E
        y 1 X (update z j t)) S) (ball 0 R') := by
    simp only [weakenedFirstFamily, Matrix.cons_val_one, Matrix.cons_val_zero, map_sub,
      Finsupp.coe_sub, Pi.sub_apply]
    refine (differentiableOn_repr_map_pairMap_shiftRows activityLegSet hT hTb
      (fun S' ↦ hE.differentiableOn_repr_comp
        (ζ := fun t ↦ (A + Zf fun a ↦ update z j t (.inl a), Cc)) ?_ ?_ X S') S).sub
      (differentiableOn_const _)
    · exact (differentiableOn_pi.2 fun l ↦ by
        simp only [Pi.add_apply]
        exact (differentiableOn_const _).fun_add (hZd l)).prodMk (differentiableOn_const _)
    · intro t ht
      have h := (contourDomain_mem he he1 hε hcharge hA hCc (hZ _ (hph t ht))
        (by rw [norm_one]; exact hr₁.le)).1
      rw [one_smul] at h
      exact hdomU h
  have h2' : DifferentiableOn ℂ (fun t ↦
      (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2)).ExteriorAlgebra.repr
      (weakenedFirstFamily γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ V V' Zf A Cc E
        y 2 X (update z j t)) S) (ball 0 R') := by
    simp only [weakenedFirstFamily, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      map_sub, Finsupp.coe_sub, Pi.sub_apply]
    exact (differentiableOn_repr_map_pairMap_shiftRows activityLegSet hT hTb
      (fun _ ↦ differentiableOn_const _) S).sub (differentiableOn_const _)
  fin_cases i
  exacts [h0, h1', h2']

/-- **The bound on the first activity** (reduction of NLM1 Proposition 5.4, eq:rgnl-E3-bound,
QED3.tex:11816–11821,
`‖E_{≤3}(Y)‖_{h/2} ≤ 8 c_X K_pol e^{1/4 - 5ε} e^{-a₁ d_M(Y)}`, `a₁ = κ - κ₀ - 1`, to
`WeakenedHolderGaugeBounds`, NOT the source statement; the source instance is owed, Divergences
DEF-CHAMBER-HK-PHASE): the first
localization (`Polymer.weakeningCells`, `n = L K'` cubes) of the first families
`weakenedFirstFamily` followed by a substitution `sub_{Y,B}` that costs no norm from the weights
`(C_T h_{k,1}; h/2)` to `w'`, at the data of `weightedCoeffNorm_sum_weakenedFirstFamily_le` (bound
`2 e^{1/4 - 5ε} e^{-κ d_M(X)}` on the polydisc) and of `differentiableOn_repr_weakenedFirstFamily`
(holomorphy), for even activities `𝓔` and mass forms `y`, under NLM1's radius condition
`R' - 1 ≥ e^{(2L+1)³ κ + log (6 c_X)}` (`R' ≤ r`) and `κ₀ ≤ κ`; the size is the free-net size.
The families are at the fine and coarse phases `e^{iqτ_f B}`, `e^{iqτ_c B}`
(`τ = τ_f + τ_c ∘ β₁`, `τ_c` real of length `Λ_c`); `ρ_c = e^{|q| Λ_c θ₁}` enters the constants
of `G₁` and of the substitution condition only. At `τ_c = 0`, `Λ_c = 0` the families are at
coarse phases `1`. -/
theorem weightedCoeffNorm_weakenedFirstActivity_le [LinearOrder (FirstLeg (n * Nc) sc s B₁)]
    [NeZero K'] {L : ℕ} [NeZero L] {b κ ϑ C CV CC : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hC : 0 ≤ C)
    (hbd : WeakenedHolderGaugeBounds.{0} γ w ρ B B₁ Bc L b κ α ϑ C CV CC)
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hβt : IsTorusBlocks (L * ℓ₁) β) (hβ₁t : IsTorusBlocks ℓ₁ β₁)
    (hL₁ : blockMean (s := s) (fun v : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) ↦ β v.1) 1 *
      blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1)
    (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1) {c' : ℝ} (hb' : 0 < b') (hc' : 0 ≤ c')
    (hdy : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
      b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re)
    (hfy : ∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re)
    (hcy : ∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re)
    (hdi : ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b')) (hfi : 0 ≤ a * b')
    (hci : κ / ℓ₁ ≤ a * b') (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / ℓ₁) (hNK : sc * K = n * Nc)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hN3 : 3 * sc + L * ℓ₁ ≤ n * Nc) (hsc : 4 * (L * ℓ₁) < sc) {κd κ₀ r : ℝ} (hκd : 0 ≤ κd)
      (hκ₀ : 0 ≤ κ₀)
    (hrκ : Real.exp (κd + κ₀ + 3) ≤ r)
    (hQPQ : ∀ ψ : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂˣ,
      blockLiftUnits (s := s) (fun v : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (n * Nc)) ×
          SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ)
    {ctr : (Fin 3 → ZMod (n * Nc)) → Fin 3 → ZMod (n * Nc)} {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hctr : ∀ x x', β x = β x' → ctr x = ctr x')
    (hτd : ∀ (f : (Fin 3 → ZMod (n * Nc)) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
      ((f v.1 - f (ctr v.1) : ℝ) : ℂ))
    (hτr : ∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℝ) v,
      (τ (fun l ↦ (A l : ℂ)) v).im = 0)
    (hτb : ∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) v (ε : ℝ),
      (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε)
    (τf : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ))
    (Λc : ℝ)
    (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1))
    (hτcr : ∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℝ) j,
      (τc (fun l ↦ (A l : ℂ)) j).im = 0)
    (hτcb : ∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) j (ε' : ℝ),
      (∀ c, ‖A c‖ ≤ ε') → ‖τc A j‖ ≤ Λc * ε')
    {θ₀ θ₁ : ℝ} (hθ₀ : 0 ≤ θ₀)
    (hA₀ : ∀ k x μ, (∃ x', torusDist x x' ≤ 3 * (L * ℓ₁) ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
      |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀)
    {e₀ : ℝ} (hey : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e₀) (hei : |a * b'| ≤ e₀)
    (h1 : CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2)
    (hvG : 2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 *
        (|ρ| + 1)))) + 4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) * (2 * (C * ℓ₁)) ≤ 1 / 2)
    (hrq : (2 : ℝ) ^ 5 * r ^ 27 * (CC / sc + (Real.exp (ϑ / ℓ₁) *
        (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 * (|ρ| + 1)))) +
        4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤ 1 / 2)
    {dY : B₁ → B₁ → ℝ} {D : ℝ}
    (hd : ∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D)
    (htri : ∀ x y z, dY x z ≤ dY x y + dY y z) {Rπ : ℝ} (hπ : ∀ z z', π z = π z' → dY z z' ≤ Rπ)
    {cγ : ℝ} (hcγ : ∀ y, ∑ y', Real.exp (-(ϑ * dY y y')) ≤ cγ) {cube : B₁ → Fin 3 → ZMod K}
    (hcubeβ : ∀ x, cube (β₁ x) = cubeIndex sc K x) {e ε CT R θ : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200) (hM : (1 : ℝ) ≤ M)
    (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1)
    (hCT : 0 ≤ CT) (hq : |q| = e) (hscM : (sc : ℝ) ≤ M * ℓ₁) (hΛL : Λ ≤ 3 * (L * ℓ₁))
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1) (hθ₀ℓ : θ₀ * ℓ₁ ≤ e ^ (-3 / 4 + ε))
    (hθ₁ℓ : θ₁ * ℓ₁ ≤ e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4)
    (hcard : ∀ c, (#(univ.filter fun y ↦ cube y = c) : ℝ) ≤ M ^ 3) (hs4 : Fintype.card s ≤ 4)
    (hG₁ : 16 * (Polymer.sizeConst * cγ * (Real.exp (|q| * (Λc * θ₁)) ^ 2 * (|a| * b' ^ 2 *
        (Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁)) * (2 ^ 6 * r ^ 27 * (C * ℓ₁))) *
        Real.exp (ϑ / ℓ₁ * D)) * (Real.exp (κd + κ₀ + 3))⁻¹)) * CT ^ 2 * M ^ 3 *
      e ^ (ε / 2) ≤ 1)
    (hsJ : 32 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ 27 *
        ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁)))) * CT *
      e ^ (3 * ε / 2) ≤ 1) (hcharge : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1)
    {A Cc : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ}
    (hA : A ∈ splitGaugeDomain n Nc M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
      ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3))
    (hCc : Cc ∈ differenceDomain n (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
    {Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ}
    (hZ : ∀ σ', (∀ i, ‖σ' i‖ ≤ r) →
      IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (Zf σ'))
    (hBA : ∀ σ', (∀ i, ‖σ' i‖ ≤ r) → ∀ t ∈ ball (0 : ℂ) (contourRadius₁ e ε), ∀ c,
      ‖(A + Cc + t • Zf σ') (LatticeLink.equivCubicalCell.symm c) - A₀ c‖ ≤ θ₁)
    {V V' : Matrix s s ℂ} (hV : ∀ σ, ∑ τ, ‖V σ τ‖ ≤ 1) (hV' : ∀ σ, ∑ τ, ‖V' σ τ‖ ≤ 1)
    {U : Set ((LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ))}
    (hdomU : connectionDomain (ι := Fin 3) n Nc M R θ (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε)) ⊆ U)
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ)}
    (hE : IsAnalyticOn U E)
    (hnorm : activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)))
      κd (Polymer.size K) (connectionDomain (ι := Fin 3) n Nc M R θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) E ≤ ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)))
    {y : Finset (Fin 3 → ZMod K) → ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ)}
    (hy : ∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2))
      (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
        32 * M ^ 3 * e ^ (1 / 4 - 8 * ε))
    (hy1 : ∀ X, y X ≠ 0 → ∃ c, X = {c})
    (hCT0 : 0 < CT) (hZf : ∀ l, Differentiable ℂ fun σ' ↦ Zf σ' l)
    (hEe : ∀ X ζ, E X ζ ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ)))
    (hye : ∀ X, y X ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ)))
    (hLK : L * K' = K) (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (h𝒳 : ∀ X ∈ 𝒳, X.Nonempty ∧
      ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected)
    {R' : ℝ} (hR'r : R' ≤ r)
    (hR' : Real.exp ((2 * L + 1) ^ 3 * κd + Real.log (6 * Polymer.sizeConst)) ≤ R' - 1)
    (hκ : Polymer.decay₀ ≤ κd) {w' : FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℝ}
    (sub : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
        ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ))
    (hsub : ∀ Y x, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2)) w'
      (sub Y x) ≤ weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2))
        (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ) / 2) (e ^ (-1 / 4 + ε) / 2)) x)
    (Y : Finset (Fin 3 → ZMod K))
    (hY : ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
      (Y : Set (Fin 3 → ZMod K))).Connected) :
    weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2)) w'
        (firstActivity 𝒳 (fun X ↦ ({q | Polymer.weakeningCells L q ⊆ X} : Finset _))
          (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L)) sub
          (weakenedFirstFamily γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ V V' Zf A Cc E y)
          Y) ≤
      4 * Polymer.sizeConst * Polymer.count₀ * (2 * e ^ (1 / 4 - 5 * ε)) *
        Real.exp (-(κd - Polymer.decay₀ - 1) *
          (EuclideanSpace.torusFreeTreeLength K Y).toReal) := by
  obtain ⟨h88, -, h41, -, -⟩ := contourRadii_le he he1 hε hε' hM hsmall
  have hr₁ : 1 < contourRadius₁ e ε := by linarith only [h88, h41]
  have hr : 1 ≤ r := (Real.one_le_exp (by linarith)).trans hrκ
  have hθ₁ : 0 ≤ θ₁ := by
    have h := hBA (fun _ ↦ 0) (fun _ ↦ by simpa using zero_le_one.trans hr) 0
      (mem_ball_self (one_pos.trans hr₁)) (linkEquiv (0, 0))
    exact (norm_nonneg _).trans h
  -- `2 |q| Λ θ₁ ≤ 1` from NLM1's charge conditions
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
  obtain ⟨-, -, h2⟩ := transport_hypotheses_le he hε (by linarith only [hMe, hMa]) hM
    (by linarith only [hMe, hMe0]) hsmall hL1 h160 hq hθ₀ℓ hθ₁ hθ₁ℓ hscM hΛL
  -- the weights of the first families are positive
  have hw₃ : 0 < CT * e ^ (-1 / 4 : ℝ) := mul_pos hCT0 (Real.rpow_pos_of_pos he _)
  have hh₁ : 0 < e ^ (-1 / 4 : ℝ) / 2 := by positivity
  have hh₂ : 0 < e ^ (-1 / 4 + ε) / 2 := by positivity
  have : Fact (∀ g, 0 < legWeight (N := n * Nc) (sc := sc) (s := s) (B₁ := B₁)
      (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ) / 2) (e ^ (-1 / 4 + ε) / 2) g) := ⟨fun g ↦ by
    simp only [legWeight]
    rcases (ofLex g).1 with _ | _ | _
    · exact hw₃
    · exact hh₁
    · exact hh₂⟩
  have hpd : ∀ σ : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ,
      σ ∈ Set.univ.pi (fun _ ↦ ball (0 : ℂ) R') → ∀ i, ‖σ i‖ ≤ r := fun σ hσ i ↦
    (mem_ball_zero_iff.1 (Set.mem_univ_pi.1 hσ i)).le.trans hR'r
  refine Polymer.weightedCoeffNorm_firstActivity_le (Nat.pos_of_ne_zero (NeZero.ne L)) hLK 𝒳 h𝒳
    _ (fun i X σ ↦ ?_) (R := R') (fun i X _ S z hz j ↦ ?_) (by positivity) (fun X hX σ hσ ↦ ?_)
    sub hsub hκ le_rfl hR' Y hY
  · -- evenness
    fin_cases i
    · exact Subalgebra.sub_mem _ (gaussianForm_mem_even _) (gaussianForm_mem_even _)
    · exact Subalgebra.sub_mem _ (map_mem_even _ (hEe _ _)) (hEe _ _)
    · exact Subalgebra.sub_mem _ (map_mem_even _ (hye _)) (hye _)
  · exact differentiableOn_repr_weakenedFirstFamily γ w ρ p β β₁ m A₀ ν Γ τ π q a b' α ℓ₁ hbd hp
      hβt hβ₁t hL₁ hΓ hΓΓ hb' hc' hdy hfy hcy hdi hfi hci hm0 hm1 hNK hdvd hodd hN3 hsc hr hQPQ hΛ
        hctr hτd
      hτr hτb τf τc hfr hθ₀ hA₀ hey hei h1 h2 hvG hrq hd htri hπ he he1 hε hcharge hr₁ hA hCc hZf hZ
      hBA V V' hdomU hE y hR'r i X S hz j
  · have hb := weightedCoeffNorm_sum_weakenedFirstFamily_le γ w ρ p β β₁ m A₀ ν Γ τ π q a b' α ℓ₁
      hα0 hα1 hC hbd hp hβt hβ₁t hL₁ hΓ hΓΓ hb' hc' hdy hfy hcy hdi hfi hci hm0 hm1 hNK hdvd hodd
        hN3 hsc
      hκd hκ₀ hrκ hQPQ hΛ hctr hτd hτr hτb τf τc Λc hfr hτcr hτcb hθ₀ hA₀
      hey hei h1 hvG hrq hd htri hπ hcγ hcubeβ he he1
      hε hε' hM hsmall hCT hq hscM hΛL h160 hθ₀ℓ hθ₁ℓ hcard hs4 hG₁ hsJ hcharge hA hCc hZ hBA hV hV'
      hdomU hE hnorm hy hy1 (hpd σ hσ) X
    refine hb.trans (le_of_eq ?_)
    rw [neg_mul]
    rfl

end AbelianGauge
