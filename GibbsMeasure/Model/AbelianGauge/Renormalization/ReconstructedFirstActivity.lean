/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedFirstActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.DomainSubstitution

/-!
# The first activity at the reconstruction substitution

NLM1 Proposition 5.4 (eq:rgnl-E3-bound) at level `k`, with the substitution `sub_{Y,B}` of
eq:rg-step-local-substitution made concrete: the reconstruction rows `T_Y(B)` of RN1 Theorem B
(`reconstructionSubstitution`) over the sites of `Y`, at the cubical field of `B = 𝒜 + 𝒞`, with
the charge-conjugation matrices `𝖢 = V`, `𝖢⁻¹ = V'` of the barred families, and
`C_T = reconstructionRowConstant L b₀`.

* `weightedCoeffNorm_reconstructedFirstActivity_le`:
  `‖E_{≤3}(Y)‖_{(C_T h_{k,1}; h/2)} ≤ 8 c_X K₀ e^{1/4-5ε} e^{-(κ-κ₀-1) d_M(Y)}` (the bound of
  `weightedCoeffNorm_weakenedFirstActivity_le`); the substitution costs no norm because
  `(𝒜, 𝒞) ∈ R̃_k × 𝔛_k` (`contourDomain_mem` at `t = 0`) and the imaginary-part and curvature
  bounds hold there (`weightedCoeffNorm_reconstructionSubstitution_le_of_mem_connectionDomain`).

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex`), §3.4 (eq:rg-step-local-substitution,
  eq:rg-step-substitution-bound) and §5.3 (Proposition 5.4, eq:rgnl-E3-bound).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix Metric ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix ChamberDirac AffineSignedPerm

namespace AbelianGauge

variable {M : ℕ}

open Extraction

variable {L k N' K K' sc : ℕ} [NeZero L] [NeZero N'] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {B Bc : Type*}
  [DecidableEq B] [DecidableEq Bc]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * N'))) (β : (Fin 3 → ZMod (L ^ k * N')) → B)
  (β₁ : (Fin 3 → ZMod (L ^ k * N')) → Fin 3 → ZMod N') (m : ℝ)
  (A₀ : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℝ)
  (ν : (Fin 3 → ZMod K) → (Fin 3 → ZMod (L ^ k * N')) → ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod N') → Bc) (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **Reduction of NLM1 eq:rgnl-E3-bound with the reconstruction substitution** (Proposition 5.4
at level `k`) to the FBM1 bounds `hbd` at given constants; the proposition, with the constants
of `exists_weakenedFamiliesC_covariance_spec_of_gauge`, is
`exists_weightedCoeffNorm_reconstructedActivities_le` (ReconstructedSecondActivity):
the first localization of the weakened first families followed by `sub_{Y,B}` =
`reconstructionSubstitution` over the sites of `Y` at `B = 𝒜 + 𝒞` (`𝖢 = V`, `𝖢⁻¹ = V'`,
`C_T = reconstructionRowConstant L b₀`) has
`‖E_{≤3}(Y)‖ ≤ 4 c_X K₀ (2 e^{1/4-5ε}) e^{-(κ-κ₀-1) d_M(Y)}`, under the hypotheses of
`weightedCoeffNorm_weakenedFirstActivity_le` and those of the reconstruction row bound
(Hermitian Clifford family, `|w₃| ≤ 6`, `|ρ| ≤ 1`, odd `L > 1`, `N' > 1`, `R ≥ 1`, `b ≥ b₀ > 0`,
`0 ≤ μ ≤ 1`, `|h| ≤ 1`). The incoming activity `𝓔` and the mass forms `y` enter through NLM1's
input bounds (`hnorm`; `hy`, whose instance `m' ⟨ψ̄, ψ⟩_□` is
`weightedCoeffNorm_massForm_le_thirdInput`); the photon field `Z(s')` through its regularity.
The families are at the fine and coarse phases `e^{iqτ_f B}`, `e^{iqτ_c B}` (`τ = τ_f + τ_c ∘ β₁`,
`τ_c` real of length `Λ_c`); `ρ_c = e^{|q| Λ_c θ₁}` enters the constants of `G₁` (`ρ_c²`) and of
the substitution condition (`ρ_c`) only (Divergences DEF-CHAMBER-HK-PHASE). At `τ_c = 0`,
`Λ_c = 0` the families are at coarse phases `1`. -/
theorem weightedCoeffNorm_reconstructedFirstActivity_le
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))]
    [NeZero K'] {b κ ϑ C CV CC : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hC : 0 ≤ C)
    (hbd : WeakenedHolderGaugeBounds.{0} γ w ρ B (Fin 3 → ZMod N') Bc L b κ α ϑ C CV CC)
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hβt : IsTorusBlocks (L * ℓ₁) β) (hβ₁t : IsTorusBlocks ℓ₁ β₁)
    (hL₁ : blockMean (s := s) (fun v : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦ β v.1) 1 *
      blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1)
    (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1) {c' : ℝ} (hb' : 0 < b') (hc' : 0 ≤ c')
    (hdy : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
      b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re)
    (hfy : ∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re)
    (hcy : ∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re)
    (hdi : ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b')) (hfi : 0 ≤ a * b')
    (hci : κ / ℓ₁ ≤ a * b') (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / ℓ₁) (hNK : sc * K = L ^ k * N')
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hN3 : 3 * sc + L * ℓ₁ ≤ L ^ k * N') (hsc : 4 * (L * ℓ₁) < sc) {κd κ₀ r : ℝ}
      (hκd : 0 ≤ κd) (hκ₀ : 0 ≤ κ₀)
    (hrκ : Real.exp (κd + κ₀ + 3) ≤ r)
    (hQPQ : ∀ ψ : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂˣ,
      blockLiftUnits (s := s)
        (fun v : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (L ^ k * N')) ×
          SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ)
    {ctr : (Fin 3 → ZMod (L ^ k * N')) → Fin 3 → ZMod (L ^ k * N')} {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hctr : ∀ x x', β x = β x' → ctr x = ctr x')
    (hτd : ∀ (f : (Fin 3 → ZMod (L ^ k * N')) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
      ((f v.1 - f (ctr v.1) : ℝ) : ℂ))
    (hτr : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℝ) v,
      (τ (fun l ↦ (A l : ℂ)) v).im = 0)
    (hτb : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) v (ε : ℝ),
      (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε)
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ] ((Fin 3 → ZMod N') → ℂ))
    (Λc : ℝ)
    (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1))
    (hτcr : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℝ) j,
      (τc (fun l ↦ (A l : ℂ)) j).im = 0)
    (hτcb : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) j (ε' : ℝ),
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
    {dY : (Fin 3 → ZMod N') → (Fin 3 → ZMod N') → ℝ} {D : ℝ}
    (hd : ∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D)
    (htri : ∀ x y z, dY x z ≤ dY x y + dY y z) {Rπ : ℝ} (hπ : ∀ z z', π z = π z' → dY z z' ≤ Rπ)
    {cγ : ℝ} (hcγ : ∀ y, ∑ y', Real.exp (-(ϑ * dY y y')) ≤ cγ)
    {cube : (Fin 3 → ZMod N') → Fin 3 → ZMod K}
    (hcubeβ : ∀ x, cube (β₁ x) = cubeIndex sc K x) {e ε CT R θ : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200) (hM : (1 : ℝ) ≤ M)
    (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1)
    (hq : |q| = e) (hscM : (sc : ℝ) ≤ M * ℓ₁) (hΛL : Λ ≤ 3 * (L * ℓ₁))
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
    {A Cc : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ}
    (hA : A ∈ splitGaugeDomain (L ^ k) N' M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
      ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3))
    (hCc : Cc ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
    {Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ}
    (hZ : ∀ σ', (∀ i, ‖σ' i‖ ≤ r) →
      IsLocallyRegular (L ^ k) Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (Zf σ'))
    (hBA : ∀ σ', (∀ i, ‖σ' i‖ ≤ r) → ∀ t ∈ ball (0 : ℂ) (contourRadius₁ e ε), ∀ c,
      ‖(A + Cc + t • Zf σ') (LatticeLink.equivCubicalCell.symm c) - A₀ c‖ ≤ θ₁)
    {V V' : Matrix s s ℂ} (hV : ∀ σ, ∑ τ, ‖V σ τ‖ ≤ 1) (hV' : ∀ σ, ∑ τ, ‖V' σ τ‖ ≤ 1)
    {U : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ))}
    (hdomU : connectionDomain (ι := Fin 3) (L ^ k) N' M R θ (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε)) ⊆ U)
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    (hE : IsAnalyticOn U E)
    (hnorm : activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)))
      κd (Polymer.size K) (connectionDomain (ι := Fin 3) (L ^ k) N' M R θ
        (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) E ≤ ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)))
    {y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    (hy : ∀ X, weightedCoeffNorm
      (Pi.basisFun ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2))
      (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
        32 * M ^ 3 * e ^ (1 / 4 - 8 * ε))
    (hy1 : ∀ X, y X ≠ 0 → ∃ c, X = {c})
    (hZf : ∀ l, Differentiable ℂ fun σ' ↦ Zf σ' l)
    (hEe : ∀ X ζ, E X ζ ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)))
    (hye : ∀ X, y X ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)))
    (hLK : L * K' = K) (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (h𝒳 : ∀ X ∈ 𝒳, X.Nonempty ∧
      ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected)
    {R' : ℝ} (hR'r : R' ≤ r)
    (hR' : Real.exp ((2 * L + 1) ^ 3 * κd + Real.log (6 * Polymer.sizeConst)) ≤ R' - 1)
    (hκ : Polymer.decay₀ ≤ κd)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (hL : Odd L) (hL1 : 1 < L) (hN' : 1 < N')
    (hR : 1 ≤ R) {bT μT hT b₀ : ℝ} (hb₀ : 0 < b₀) (hbT : b₀ ≤ bT) (hμ0 : 0 ≤ μT)
    (hμ1 : μT ≤ 1)
    (hhT : |hT| ≤ 1) (hCTdef : reconstructionRowConstant L b₀ = CT)
    (Y : Finset (Fin 3 → ZMod K))
    (hY : ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
      (Y : Set (Fin 3 → ZMod K))).Connected) :
    weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2))
        (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ) / 2) (e ^ (-1 / 4 + ε) / 2))
        (firstActivity 𝒳 (fun X ↦ ({q | Polymer.weakeningCells L q ⊆ X} : Finset _))
          (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L))
          (fun Y ↦ (reconstructionSubstitution p γ w ρ V V' {x | cubeIndex sc K x ∈ Y} bT μT hT q
            (fun c ↦ (A + Cc) (LatticeLink.equivCubicalCell.symm c))).toLinearMap)
          (weakenedFirstFamily γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ V V' Zf A Cc E
            y) Y) ≤
      4 * Polymer.sizeConst * Polymer.count₀ * (2 * e ^ (1 / 4 - 5 * ε)) *
        Real.exp (-(κd - Polymer.decay₀ - 1) *
          (EuclideanSpace.torusFreeTreeLength K Y).toReal) := by
  -- `e^ε ≤ 1/4` from NLM1's charge conditions
  have hMc : 0 < M := Nat.one_le_cast.mp hM
  have hL1' : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hea : 0 < e ^ ε := Real.rpow_pos_of_pos he _
  have hLp : (1 : ℝ) ≤ (L : ℝ) ^ (1 + 3 * ε / 2) :=
    Real.one_le_rpow (by exact_mod_cast hL1') (by linarith)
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
  -- `(𝒜, 𝒞) ∈ R̃_k × 𝔛_k`
  have hζ : (A, Cc) ∈ connectionDomain (ι := Fin 3) (L ^ k) N' M R θ (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε)) := by
    have hr₁ : 0 ≤ contourRadius₁ e ε := by unfold contourRadius₁; positivity
    have h := (contourDomain_mem (Z := 0) he he1 hε hcharge hA hCc
      (isLocallyRegular_zero (by positivity) (by positivity) (by positivity)) (t := 0)
      (by rw [norm_zero]; exact hr₁)).1
    simpa only [zero_smul, add_zero] using h
  have hCT0 : 0 < CT := by
    rw [← hCTdef]
    unfold reconstructionRowConstant
    have : 0 < b₀⁻¹ := inv_pos.2 hb₀
    positivity
  -- `sub_{Y,B}` costs no norm
  have hsub : ∀ (Y : Finset (Fin 3 → ZMod K))
      (x : ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)),
      weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2))
          (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ) / 2) (e ^ (-1 / 4 + ε) / 2))
          ((reconstructionSubstitution p γ w ρ V V' {x | cubeIndex sc K x ∈ Y} bT μT hT q
            (fun c ↦ (A + Cc) (LatticeLink.equivCubicalCell.symm c))).toLinearMap x) ≤
        weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2))
          (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ) / 2) (e ^ (-1 / 4 + ε) / 2)) x :=
    fun Y x ↦ by
      rw [← hCTdef]
      exact weightedCoeffNorm_reconstructionSubstitution_le_of_mem_connectionDomain V V' hV' hV
        hp hL hL1 hN' hw hγ hγγ hs4 hw3 hρ1 hMc hR he he1 hε he4 hζ hq _ hb₀ hbT hμ0 hμ1 hhT x
  -- the first activity at the source frame
  exact weightedCoeffNorm_weakenedFirstActivity_le γ w ρ p β β₁ m A₀ ν Γ τ π q a b' α ℓ₁ hα0
    hα1 hC hbd hp hβt hβ₁t hL₁ hΓ hΓΓ hb' hc' hdy hfy hcy hdi hfi hci hm0 hm1 hNK hdvd hodd hN3 hsc
    hκd hκ₀ hrκ hQPQ hΛ hctr hτd hτr hτb τf τc Λc hfr hτcr hτcb hθ₀ hA₀ hey hei h1 hvG hrq hd
    htri hπ hcγ hcubeβ he he1 hε hε' hM hsmall hCT0.le hq hscM hΛL h160 hθ₀ℓ hθ₁ℓ hcard hs4 hG₁ hsJ
    hcharge hA hCc hZ hBA hV hV'
    hdomU hE hnorm hy hy1 hCT0 hZf hEe hye hLK 𝒳 h𝒳 hR'r hR' hκ
    (fun Y ↦ (reconstructionSubstitution p γ w ρ V V' {x | cubeIndex sc K x ∈ Y} bT μT hT q
      (fun c ↦ (A + Cc) (LatticeLink.equivCubicalCell.symm c))).toLinearMap) hsub Y hY

end AbelianGauge
