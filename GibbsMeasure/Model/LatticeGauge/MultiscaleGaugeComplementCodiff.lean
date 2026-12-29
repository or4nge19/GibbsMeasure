/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementCodiffField
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementCodiffCurrent

/-!
# The fields of `G` at a derivative source, in weighted sup norms

T. Bałaban, CMP 99 (1985), 389. `inv_gaugeComplementHessian_add_mulVec_eq` writes `G`, the print's
formula (below (3.122), p. 420) at the carrier's averages `Qb`, `Q′`, at a source `f` through
`w = G₀ f`, `r = 𝒲 (R Dᴴ w)` and the field `R Dᴴ G₀ r`; at a derivative source `f = ∇_U* J` the
second entry of (3.43) (p. 398) for `G` is read term by term. The operator and field bounds are in
`MultiscaleGaugeComplementCodiffLandau`, `MultiscaleGaugeComplementCodiffField` and
`MultiscaleGaugeComplementCodiffCurrent`; this file bounds the fields at a source on one cell and
assembles the second entry. Each class theorem is followed by its instance at the carrier's objects
(an `example`). The curved joint witnesses are in
`MultiscaleGaugeComplementCodiffWitness`.

* `exists_norm_gaugeDefect_landau_codiff_inv_torusHessian_add_codiff_le`: `r = 𝒲 R Dᴴ w` in `X₋₁`
  at a source on one cell;
* `exists_norm_mulVec_and_add_gaugeDefect_landau_codiff_le`: `t₁` in `Y₀` and `s` in `X₋₁` at a
  source on one cell;
* `exists_norm_pathHolonomy_smul_inv_gaugeComplementHessian_codiff_of_rows`: the second entry of
  (3.43) for `G` at a source on one cell, for a uniformly averaging frame and rows in the class;
* `exists_norm_pathHolonomy_smul_inv_gaugeComplementHessian_add_codiff_sub_le`: the second entry
  of (3.43) for `G` at a source on one cell, at the carrier's torus objects, with no remaining
  analytic premise beyond the stated regime
  (`rpow_two_sub_mul_zpow_neg_one`, `add_add_add_le_mul_of_le`: the arithmetic of the constants).

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions and
the background free outside `Ω₀` (pp. 396, 417), here all links of the torus; the hypotheses on the
background are a bound on every plaquette, in the place of (3.35), and, where a statement carries
it, the bound `ε_J ℓ⁻³` of the current on every link; `L ≥ 3` where stated (the print: `L > 1`); at
a source on one cell the nonzero components of `J` are based in that cell. The averages are the
carrier's, at the contour family of all axial orderings (`contourFamily`): `Qb` is the tower
block-sum average, a READING of `Q_j(U)` of (3.15), and `Q′` is the cell kernel of
`gaugeAverageKernel`, in the place of the single contour of (3.18)–(3.19) (`gaugeAverageKernel` at
one axial word); neither is identified with the print's. Throughout, `G` and `G₀` are the print's
formulas (pp. 420–421) at these averages, and `𝒲`, `Θ₀` are built from them; nothing here is claimed
for the print's averages.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.42)–(3.49), pp. 397–399, (3.111)–(3.132), pp. 417–422.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

section Regime

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

open scoped Matrix.Norms.L2Operator in
/-- **The field `r = 𝒲 R Dᴴ G₀ ∇_U* J` at a source on one cell, in `X₋₁`, for a uniformly averaging
frame and rows in the class (as in `exists_rate_norm_inv_torusHessian_add_codiff_le`), with the
constants chosen before the plaquette constant** (the field `r` of
`inv_gaugeComplementHessian_add_mulVec_eq` at the derivative source `f = ∇_U* J`, T. Bałaban,
CMP 99 (1985), 389, below (3.122), p. 420; `𝒲 = Δ P`, `P = D G′ R`): for `L ≥ 3` and `a > 0` there
are `C ≥ 0`, a rate `λ₀ > 0`, `ε_* > 0`, `ϱ_*` and `ν_*`, bound before the volume, the depth, the
geometry, the separation and the background, such that at every background with
`‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, and current at most `ε_J ℓ⁻³`, for every rate
`0 ≤ λ ≤ λ₀`, corner `c` and `J` supported in the cell of `c` with `‖J‖ ≤ H`, on every link:
`‖(𝒲 R Dᴴ T⁻¹ ∇_U* J)(x, μ)‖ ≤ C ε_J H ℓ(x)⁻¹ e^{-λ D(x, c)}`. Proof: `w = T⁻¹ ∇_U* J` in `X₁`
(`exists_rate_norm_inv_torusHessian_add_codiff_le`) and `𝒲 R Dᴴ : X₁ → X₋₁`
(`exists_norm_gaugeDefect_landau_conjTranspose_le_of_plaquette` at `m = 0`). -/
theorem exists_norm_gaugeDefect_landau_codiff_inv_torusHessian_add_codiff_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) (R : ℕ) {KQ : ℝ} (hKQ : 0 ≤ KQ)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C lam₀ εs ϱs q₀ : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < εs ∧ 0 < q₀ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ q : ℝ, |q| ≤ q₀ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a R q KQ Qb →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c x ↦ Φ N K F W (layer k Ω c) x) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ,
      (∀ q, J q ≠ 0 → layerCorner L k Ω q.2.1.1 = c) →
      ∀ H : ℝ, (∀ (η : ι) p, ‖euclideanField (fun s ↦ J (η, s)) p‖ ≤ H) →
      ∀ (x : ι → ZMod (towerSize L N K)) (μ' : ι),
        ‖euclideanField ((torusHessianMatrix b τᵣ W * P) *ᵥ ((Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ
              ((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
                  (q' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
                if r.1 = q'.1.2 then torusDiffMatrix (fun l ↦ 𝒜 (W l)) r.2 (q'.1.1, q'.2) else 0 :
                  Matrix _ _ ℂ)ᴴ *ᵥ J)))) (x, μ')‖ ≤
          C * εJ * H * layerScale L k Ω x ^ (-1 : ℤ) *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c)) := by
  obtain ⟨CV, δ₀, εV, ϱV, qV, νV, hCV, hδ₀, hεV, hqV, HV⟩ :=
    exists_rate_norm_inv_torusHessian_add_codiff_le b τ htr hb hL ha hΦ hγ hε₁ hC₀ R hKQ
  obtain ⟨Cd, lamd, εd, ϱd, νd, hCd, hlamd, hεd, Hd⟩ :=
    exists_norm_gaugeDefect_landau_conjTranspose_le_of_plaquette b τ htr hb hL ha hΦ hγ hε₁ hC₀
      proj hproj 0
  refine ⟨Cd * CV, min δ₀ lamd, min εV εd, max ϱV ϱd, qV, max νV νd, mul_nonneg hCd hCV,
    lt_min hδ₀ hlamd, lt_min hεV hεd, hqV, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W ε
      hε0 hε hW εJ hεJ hJ q hq Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP T hT lam hlam hlamle c hc J hJc
      H hJH x μ' ↦ ?_⟩
  have hH : 0 ≤ H := (norm_nonneg _).trans (hJH μ' (x, μ'))
  have hw := HV N K k Ω hgeom hkK ((le_max_left _ _).trans hN) ϱ ((le_max_left _ _).trans hϱ) hsep
    o ho ho' F hF W ε hε0 (hε.trans (min_le_left _ _)) hW q hq Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ T hT
    lam hlam (hlamle.trans (min_le_left _ _)) c hc J hJc H hJH
  have h := Hd N K k Ω hgeom hkK ((le_max_right _ _).trans hN) ϱ ((le_max_right _ _).trans hϱ)
    hsep o ho ho' F hF
    W ε hε0 (hε.trans (min_le_right _ _)) hW εJ hεJ hJ Q' hQ' D hD Rℓ hRℓ P hP lam hlam
    (hlamle.trans (min_le_right _ _)) c _ (CV * H) (mul_nonneg hCV hH)
    (fun l ↦ (hw l).trans_eq (by rw [zpow_one, zero_add, pow_one])) x μ'
  exact h.trans_eq (by rw [Nat.cast_zero, zero_sub]; ring)

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of
`exists_norm_gaugeDefect_landau_codiff_inv_torusHessian_add_codiff_le`. -/
example [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C lam₀ εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ,
      (∀ q, J q ≠ 0 → layerCorner L k Ω q.2.1.1 = c) →
      ∀ H : ℝ, (∀ (η : ι) p, ‖euclideanField (fun s ↦ J (η, s)) p‖ ≤ H) →
      ∀ (x : ι → ZMod (towerSize L N K)) (μ' : ι),
        ‖euclideanField ((torusHessianMatrix b τᵣ W * P) *ᵥ ((Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ
              ((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
                  (q' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
                if r.1 = q'.1.2 then torusDiffMatrix (fun l ↦ 𝒜 (W l)) r.2 (q'.1.1, q'.2) else 0 :
                  Matrix _ _ ℂ)ᴴ *ᵥ J)))) (x, μ')‖ ≤
          C * εJ * H * layerScale L k Ω x ^ (-1 : ℤ) *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c)) := by
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcb
    (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨KQ, hKQ, HQ⟩ := exists_isLevelBondRows_towerLevelLineSum_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  obtain ⟨C, lam₀, εs, ϱs, q₀, νs, hC0, hlam₀, hεs, hq₀, H⟩ :=
    exists_norm_gaugeDefect_landau_codiff_inv_torusHessian_add_codiff_le b τ htr hb
      (by omega) ha hΦ hγ hε₁ hC (2 * (Fintype.card ι + 1) * L) hKQ proj hproj
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨C, lam₀, min εs α₁, max ϱs ϱ₂, νs + ν₁, hC0, hlam₀, lt_min hεs hα₁,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW εJ hεJ hJ Qb hQb ↦ ?_⟩
  have hrows := HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (hε.trans (min_le_right _ _))
      (sq_nonneg _))) Qb hQb
  exact H N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε0 (hε.trans (min_le_left _ _)) hW εJ hεJ hJ
    q₀ (abs_of_pos hq₀).le Qb hrows

open scoped Matrix.Norms.L2Operator in
/-- **The fields `t₁ = N₀ R Dᴴ G₀ r` in `Y₀` and `s = r + 𝒲 t₁` in `X₋₁` at a source on one cell,
for a uniformly averaging frame and rows in the class, at every small enough rate, with the
constants chosen before the plaquette constant and the current constant** (the fields of
`inv_gaugeComplementHessian_add_mulVec_eq` at the derivative source `f = ∇_U* J`, `w = G₀ f`,
`r = 𝒲 (R Dᴴ w)`, T. Bałaban, CMP 99 (1985), 389, below (3.122), p. 420): for `Φ` uniformly
averaging at `Ad`, `L ≥ 2`, `a > 0`, `R ≥ 2` and `K_Q ≥ 0` there is `μ₀ > 0` such that for every
`0 < μ ≤ μ₀` there are `C_t, C_s ≥ 0`, `ε_* > 0`, `ϱ_*`, `q₀ > 0` and `ν_*`, bound before the
volume, the depth, the geometry, the separation, the background and the rows, with: for every order,
contour choice and `Qb` in `IsLevelBondRows` at the kernel of `Φ`, `R`, `|q| ≤ q₀` and `K_Q`, at
every background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, and current at most `ε_J ℓ⁻³`,
`0 ≤ ε_J ≤ ε_*`, for every two-sided `N₀`, corner `c` and `J` supported in the cell of `c` with
`‖J‖ ≤ H`: `‖t₁(z)‖ ≤ C_t ε_J H ℓ(z)⁰ e^{-(μ/256) D(z, c)}` and
`‖s(z, ν)‖ ≤ C_s ε_J H ℓ(z)⁻¹ e^{-(μ/256) D(z, c)}`. Proof: `r` in `X₋₁` at the rate `μ / 256`
(`exists_norm_gaugeDefect_landau_codiff_inv_torusHessian_add_codiff_le`), then
`exists_norm_mulVec_landau_codiff_inv_torusHessian_add_le` and
`exists_norm_add_gaugeDefect_landau_codiff_le` at `B = C_r ε_J H`. -/
theorem exists_norm_mulVec_and_add_gaugeDefect_landau_codiff_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (R : ℕ) (hR : 2 ≤ R) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ Ct Cs εs ϱs q₀ : ℝ, ∃ νs : ℕ, 0 ≤ Ct ∧ 0 ≤ Cs ∧ 0 < εs ∧ 0 < q₀ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ q : ℝ, |q| ≤ q₀ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a R q KQ Qb →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ Φ N K F W (layer k Ω c) z) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      ∀ N₀ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
          {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
        (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ * T⁻¹ *
          (torusHessianMatrix b τᵣ W * P))) * N₀ = Rℓ →
        N₀ * (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          T⁻¹ * (torusHessianMatrix b τᵣ W * P))) = Rℓ →
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ,
      (∀ q, J q ≠ 0 → layerCorner L k Ω q.2.1.1 = c) →
      ∀ H : ℝ, (∀ (η : ι) p, ‖euclideanField (fun s ↦ J (η, s)) p‖ ≤ H) →
      ∀ w r : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
        w = T⁻¹ *ᵥ ((of fun (j : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
              (q' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
            if j.1 = q'.1.2 then torusDiffMatrix (fun l ↦ 𝒜 (W l)) j.2 (q'.1.1, q'.2) else 0 :
              Matrix _ _ ℂ)ᴴ *ᵥ J) →
        r = (torusHessianMatrix b τᵣ W * P) *ᵥ ((Rℓ * Dᴴ) *ᵥ w) →
        (∀ z : ι → ZMod (towerSize L N K),
          ‖euclideanField (fun q : (ι → ZMod (towerSize L N K)) × κ ↦
              (N₀ *ᵥ ((Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ r))) ⟨q, mem_univ _⟩) z‖ ≤
            Ct * εJ * H * layerScale L k Ω z ^ (0 : ℤ) *
              Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c))) ∧
        ∀ (z : ι → ZMod (towerSize L N K)) (μ' : ι),
          ‖euclideanField (r + (torusHessianMatrix b τᵣ W * P) *ᵥ
              (N₀ *ᵥ ((Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ r)))) (z, μ')‖ ≤
            Cs * εJ * H * layerScale L k Ω z ^ (-1 : ℤ) *
              Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c)) := by
  obtain ⟨Cr, lamr, εr, ϱr, qr, νr, hCr, hlamr, hεr, hqr, Hr⟩ :=
    exists_norm_gaugeDefect_landau_codiff_inv_torusHessian_add_codiff_le b τ htr hb hL ha hΦ hγ hε₁
      hC₀ R hKQ proj hproj
  obtain ⟨μ1, hμ1, H1⟩ := exists_norm_mulVec_landau_codiff_inv_torusHessian_add_le b τ htr hb hL ha
    hΦ hγ hε₁ hC₀ proj hproj R hR hKQ
  obtain ⟨μs, hμs, Hs⟩ := exists_norm_add_gaugeDefect_landau_codiff_le b τ htr hb hL ha hΦ hγ hε₁
    hC₀ proj hproj R hR hKQ
  refine ⟨min (min μ1 μs) (256 * lamr), lt_min (lt_min hμ1 hμs) (by positivity),
    fun μ hμ hμμ ↦ ?_⟩
  obtain ⟨C1, ε1, ϱ1, q1, ν1, hC1, hε1, hq1, H1'⟩ :=
    H1 μ hμ (hμμ.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨Cs, ε2, ϱ2, q2, ν2, hCs, hε2, hq2, Hs'⟩ :=
    Hs μ hμ (hμμ.trans ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨C1 * Cr, Cs * Cr, min εr (min ε1 ε2), max ϱr (max ϱ1 ϱ2), min qr (min q1 q2),
    max νr (max ν1 ν2), mul_nonneg hC1 hCr, mul_nonneg hCs hCr, lt_min hεr (lt_min hε1 hε2),
    lt_min hqr (lt_min hq1 hq2), fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W ε hε0 hε hW εJ
      hεJ0 hεJ hJ q hq Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP T hT N₀ h₁ h₂ c hc J hJc H hJH w r hw
      hr ↦ ?_⟩
  have hlam : μ / 8 / 32 ≤ lamr := by
    have h := hμμ.trans (min_le_right _ _)
    linarith only [h]
  have hrb : ∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField r l‖ ≤
      Cr * εJ * H * layerScale L k Ω l.1 ^ (-1 : ℤ) *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c)) := fun l ↦ by
    rw [hr, hw]
    exact Hr N K k Ω hgeom hkK ((le_max_left _ _).trans hN) ϱ ((le_max_left _ _).trans hϱ) hsep
      o ho ho' F hF W ε hε0 (hε.trans (min_le_left _ _)) hW εJ hεJ0 hJ q
      (hq.trans (min_le_left _ _)) Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP T hT
      (μ / 8 / 32) (by positivity) hlam c hc J hJc H hJH l.1 l.2
  refine ⟨fun z ↦ ?_, fun z μ' ↦ ?_⟩
  · rw [← mulVec_mulVec (T⁻¹ *ᵥ r) Rℓ Dᴴ]
    exact (H1' N K k Ω hgeom hkK (((le_max_left _ _).trans (le_max_right _ _)).trans hN) ϱ
      (((le_max_left _ _).trans (le_max_right _ _)).trans hϱ) hsep o ho ho' F hF W ε hε0
      (hε.trans ((min_le_right _ _).trans (min_le_left _ _))) hW εJ hεJ0
      (hεJ.trans ((min_le_right _ _).trans (min_le_left _ _))) hJ q
      (hq.trans ((min_le_right _ _).trans (min_le_left _ _))) Qb hQb Wb hWb Q' hQ' D hD Rℓ
      hRℓ P hP T hT N₀ h₁ h₂ c r (Cr * εJ * H) hrb z).trans_eq (by ring)
  · exact (Hs' N K k Ω hgeom hkK (((le_max_right _ _).trans (le_max_right _ _)).trans hN) ϱ
      (((le_max_right _ _).trans (le_max_right _ _)).trans hϱ) hsep o ho ho' F hF W ε hε0
      (hε.trans ((min_le_right _ _).trans (min_le_right _ _))) hW εJ hεJ0
      (hεJ.trans ((min_le_right _ _).trans (min_le_right _ _))) hJ q
      (hq.trans ((min_le_right _ _).trans (min_le_right _ _))) Qb hQb Wb hWb Q' hQ' D hD Rℓ
      hRℓ P hP T hT N₀ h₁ h₂ c r (Cr * εJ * H) hrb z μ').trans_eq (by ring)

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of `exists_norm_mulVec_and_add_gaugeDefect_landau_codiff_le`. -/
example [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ Ct Cs εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ Ct ∧ 0 ≤ Cs ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      ∀ N₀ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
          {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
        (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ * T⁻¹ *
          (torusHessianMatrix b τᵣ W * P))) * N₀ = Rℓ →
        N₀ * (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          T⁻¹ * (torusHessianMatrix b τᵣ W * P))) = Rℓ →
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ,
      (∀ q, J q ≠ 0 → layerCorner L k Ω q.2.1.1 = c) →
      ∀ H : ℝ, (∀ (η : ι) p, ‖euclideanField (fun s ↦ J (η, s)) p‖ ≤ H) →
      ∀ w r : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
        w = T⁻¹ *ᵥ ((of fun (j : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
              (q' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
            if j.1 = q'.1.2 then torusDiffMatrix (fun l ↦ 𝒜 (W l)) j.2 (q'.1.1, q'.2) else 0 :
              Matrix _ _ ℂ)ᴴ *ᵥ J) →
        r = (torusHessianMatrix b τᵣ W * P) *ᵥ ((Rℓ * Dᴴ) *ᵥ w) →
        (∀ z : ι → ZMod (towerSize L N K),
          ‖euclideanField (fun q : (ι → ZMod (towerSize L N K)) × κ ↦
              (N₀ *ᵥ ((Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ r))) ⟨q, mem_univ _⟩) z‖ ≤
            Ct * εJ * H * layerScale L k Ω z ^ (0 : ℤ) *
              Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c))) ∧
        ∀ (z : ι → ZMod (towerSize L N K)) (μ' : ι),
          ‖euclideanField (r + (torusHessianMatrix b τᵣ W * P) *ᵥ
              (N₀ *ᵥ ((Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ r)))) (z, μ')‖ ≤
            Cs * εJ * H * layerScale L k Ω z ^ (-1 : ℤ) *
              Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c)) := by
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcb
    (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨KQ, hKQ, HQ⟩ := exists_isLevelBondRows_towerLevelLineSum_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  have hR : 2 ≤ 2 * (Fintype.card ι + 1) * L := by
    have h1 : 1 ≤ (Fintype.card ι + 1) * L :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero _) (NeZero.ne L))
    rw [mul_assoc]
    omega
  obtain ⟨μ₀, hμ₀, H⟩ := exists_norm_mulVec_and_add_gaugeDefect_landau_codiff_le b τ htr hb
    (by omega) ha hΦ hγ hε₁ hC proj hproj (2 * (Fintype.card ι + 1) * L) hR hKQ
  refine ⟨μ₀, hμ₀, fun μ hμ hμμ ↦ ?_⟩
  obtain ⟨Ct, Cs, εs, ϱs, q₀, νs, hCt, hCs, hεs, hq₀, H'⟩ := H μ hμ hμμ
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨Ct, Cs, min εs α₁, max ϱs ϱ₂, νs + ν₁, hCt, hCs, lt_min hεs hα₁, fun N K _ k Ω hgeom hkK
      hN ϱ hϱ hsep W ε hε0 hεm hW εJ hεJ0 hεJm hJ Qb hQb ↦ ?_⟩
  exact H' N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε0 (hεm.trans (min_le_left _ _)) hW εJ hεJ0
    (hεJm.trans (min_le_left _ _)) hJ q₀
    (abs_of_pos hq₀).le Qb
    (HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
        (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
      (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (hεm.trans (min_le_right _ _))
        (sq_nonneg _))) Qb hQb)

/-- **The scale of the Green operator at a source of `X₋₁`**: for `l > 0`,
`l^{2-β} l⁻¹ = l^{1-β}`. -/
theorem rpow_two_sub_mul_zpow_neg_one {l : ℝ} (hl : 0 < l) (β : ℝ) :
    l ^ (2 - β) * l ^ (-1 : ℤ) = l ^ (1 - β) := by
  rw [show (2 : ℝ) - β = (1 - β) + 1 by ring, Real.rpow_add hl, Real.rpow_one, _root_.zpow_neg_one,
    mul_assoc, mul_inv_cancel₀ hl.ne', mul_one]

/-- **The four bounds of the second entry, summed**: for reals with
`n₁ ≤ a₁ H Z l₁ w e_δ`, `n₂ ≤ a_f Z l₁ w (A₂ ε_J H 1 e_y)`, `n₃ ≤ a₃ Z l₂ w (A₃ ε_J H l₋ e_y)`,
`n₄ ≤ a_f Z l₁ w (A₄ ε_J H 1 e_y)`, `l₂ l₋ = l₁`, `e_δ ≤ e_c`, `e_y ≤ X e_c`, `ε_J ≤ ε_*` and the
signs below: `n₁ + n₂ + n₃ + n₄ ≤ (max(a₁, 0) + (max(a_f, 0) A₂ ε_* + a₃ A₃ ε_* +
max(a_f, 0) A₄ ε_*) X) H Z l₁ w e_c`. -/
theorem add_add_add_le_mul_of_le {n₁ n₂ n₃ n₄ a₁ af a₃ A₂ A₃ A₄ εJ εs H Zs l₁ l₂ lm wb eδ ec ey
    X : ℝ} (h₁ : n₁ ≤ a₁ * H * Zs * l₁ * wb * eδ)
    (h₂ : n₂ ≤ af * Zs * l₁ * wb * (A₂ * εJ * H * 1 * ey))
    (h₃ : n₃ ≤ a₃ * Zs * l₂ * wb * (A₃ * εJ * H * lm * ey))
    (h₄ : n₄ ≤ af * Zs * l₁ * wb * (A₄ * εJ * H * 1 * ey)) (hl : l₂ * lm = l₁) (ha₃ : 0 ≤ a₃)
    (hA₂ : 0 ≤ A₂) (hA₃ : 0 ≤ A₃) (hA₄ : 0 ≤ A₄) (hεJ0 : 0 ≤ εJ) (hεJ : εJ ≤ εs) (hH : 0 ≤ H)
    (hZs : 0 ≤ Zs) (hl₁ : 0 ≤ l₁) (hwb : 0 ≤ wb) (heδ0 : 0 ≤ eδ) (heδ : eδ ≤ ec) (hey0 : 0 ≤ ey)
    (hey : ey ≤ X * ec) :
    n₁ + n₂ + n₃ + n₄ ≤ (max a₁ 0 + (max af 0 * (A₂ * εs) + a₃ * (A₃ * εs) +
      max af 0 * (A₄ * εs)) * X) * H * Zs * l₁ * wb * ec := by
  have hεs : 0 ≤ εs := hεJ0.trans hεJ
  have hXe : 0 ≤ X * ec := hey0.trans hey
  have hf : af * Zs * l₁ * wb ≤ max af 0 * Zs * l₁ * wb :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hZs) hl₁) hwb
  have hf0 : 0 ≤ max af 0 * Zs * l₁ * wb := by positivity
  have k₁ : n₁ ≤ max a₁ 0 * H * Zs * l₁ * wb * ec :=
    calc n₁ ≤ a₁ * H * Zs * l₁ * wb * eδ := h₁
      _ ≤ max a₁ 0 * H * Zs * l₁ * wb * ec :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hH) hZs) hl₁)
          hwb) heδ heδ0 (by positivity)
  have k₂ : n₂ ≤ max af 0 * (A₂ * εs) * H * Zs * l₁ * wb * (X * ec) :=
    calc n₂ ≤ af * Zs * l₁ * wb * (A₂ * εJ * H * 1 * ey) := h₂
      _ ≤ max af 0 * Zs * l₁ * wb * (A₂ * εs * H * 1 * (X * ec)) :=
        mul_le_mul hf (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hεJ hA₂) hH) zero_le_one) hey hey0 (by positivity))
          (by positivity) hf0
      _ = max af 0 * (A₂ * εs) * H * Zs * l₁ * wb * (X * ec) := by ring
  have k₃ : n₃ ≤ a₃ * (A₃ * εs) * H * Zs * l₁ * wb * (X * ec) :=
    calc n₃ ≤ a₃ * Zs * l₂ * wb * (A₃ * εJ * H * lm * ey) := h₃
      _ = a₃ * Zs * l₁ * wb * (A₃ * εJ * H * 1 * ey) := by rw [← hl]; ring
      _ ≤ a₃ * Zs * l₁ * wb * (A₃ * εs * H * 1 * (X * ec)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεJ hA₃) hH) zero_le_one) hey hey0
          (by positivity)) (by positivity)
      _ = a₃ * (A₃ * εs) * H * Zs * l₁ * wb * (X * ec) := by ring
  have k₄ : n₄ ≤ max af 0 * (A₄ * εs) * H * Zs * l₁ * wb * (X * ec) :=
    calc n₄ ≤ af * Zs * l₁ * wb * (A₄ * εJ * H * 1 * ey) := h₄
      _ ≤ max af 0 * Zs * l₁ * wb * (A₄ * εs * H * 1 * (X * ec)) :=
        mul_le_mul hf (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hεJ hA₄) hH) zero_le_one) hey hey0 (by positivity))
          (by positivity) hf0
      _ = max af 0 * (A₄ * εs) * H * Zs * l₁ * wb * (X * ec) := by ring
  calc n₁ + n₂ + n₃ + n₄ ≤ max a₁ 0 * H * Zs * l₁ * wb * ec +
      max af 0 * (A₂ * εs) * H * Zs * l₁ * wb * (X * ec) +
      a₃ * (A₃ * εs) * H * Zs * l₁ * wb * (X * ec) +
      max af 0 * (A₄ * εs) * H * Zs * l₁ * wb * (X * ec) :=
        add_le_add (add_le_add (add_le_add k₁ k₂) k₃) k₄
    _ = _ := by ring

open scoped Matrix.Norms.L2Operator in
/-- **The second entry of (3.43) (T. Bałaban, CMP 99 (1985), 389, p. 398) for `G`, at a source on
one cell, for a uniformly averaging frame and rows in the class** (`G` the print's formula below
(3.122), p. 420, `(Δ_π + D R Dᴴ + Qbᴴ Wb Qb)⁻¹` on all links of the torus, at the kernel `Q'` of `Φ`
and the rows `Qb`; the plaquettes in the place of (3.35) and the bound `ε_J ℓ⁻³` of the current):
for `Φ` uniformly averaging at `Ad`, `L ≥ 2`, `a > 0`, a projection `π` with
`τ (⁅x, y⁆ π z) = τ (⁅x, y⁆ z)`, an observation radius `R`, `R_q ≥ 2` and `K_Q ≥ 0` there are
`C(β)`, a rate `δ > 0`, `ε_* > 0`, `ϱ_*`, `q₀ > 0` and `ν_*`, bound before the volume, the depth,
the geometry, the separation, the order, the contour choice, the background and the rows, such that
for every order, contour choice and `Qb` in `IsLevelBondRows` at the kernel of `Φ`, `R_q`,
`|q| ≤ q₀` and `K_Q`, every corner `c`, `J` supported in the cell of `c` with `‖J‖ ≤ H` and
`0 ≤ β < 1`, `u = G ∇_U* J` has
`‖T_w (ζ u_{ν'})(x_w) - (ζ u_{ν'})(x)‖ ≤ C(β) H (Z_β + Z) ℓ(y)^{1-β} |w|^β e^{-δ D(r(y), c)}`.
Proof: `exists_norm_smul_inv_gaugeComplementHessian_add_mulVec_sub_le_of_plaquette` splits the
difference over `w = G₀ ∇_U* J`, `P t₁`, `G₀ s` and `P t₂`;
`exists_norm_pathHolonomy_smul_inv_torusHessian_add_codiff_sub_le` bounds the first;
`exists_norm_mulVec_and_add_gaugeDefect_landau_codiff_le` gives `t₁ ∈ Y₀`, `s ∈ X₋₁` and
`exists_norm_gaugeDefect_conjTranspose_inv_torusHessian_add_codiff_le` gives `t₂ ∈ Y₀`, all at
`ε_J H`; `exists_norm_pathHolonomy_smul_covariantDiff_inv_landau_sub_le_of_plaquette` at `p = 0`
bounds `P t₁`, `P t₂` and `exists_norm_pathHolonomy_smul_inv_torusHessian_add_sub_le_zpow` at
`p = -1` bounds `G₀ s`; the decays are read at the corner of the cell of `y`
(`exp_neg_mul_layerDist_le_mul_layerCorner`) and summed (`add_add_add_le_mul_of_le`); `q₀` is the
least of the nodes' parameters, the rows in the class at `|q| ≤ q₀` serving each node. -/
theorem exists_norm_pathHolonomy_smul_inv_gaugeComplementHessian_codiff_of_rows
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (R Rq : ℕ) (hRq : 2 ≤ Rq) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ Cβ : ℝ → ℝ, ∃ δ εs ϱs q₀ : ℝ, ∃ νs : ℕ, 0 < δ ∧ 0 < εs ∧ 0 < q₀ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ q : ℝ, |q| ≤ q₀ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a Rq q KQ Qb →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ Φ N K F W (layer k Ω c) z) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ,
      (∀ q, J q ≠ 0 → layerCorner L k Ω q.2.1.1 = c) →
      ∀ H : ℝ, (∀ (η : ι) p, ‖euclideanField (fun s ↦ J (η, s)) p‖ ≤ H) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField ((gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
                  Qbᴴ * Wb * Qb)⁻¹ *ᵥ
                ((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
                    (q' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
                  if r.1 = q'.1.2 then torusDiffMatrix (fun l ↦ 𝒜 (W l)) r.2 (q'.1.1, q'.2)
                    else 0 : Matrix _ _ ℂ)ᴴ *ᵥ J))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, ν')) -
          ζ x • euclideanField ((gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
                  Qbᴴ * Wb * Qb)⁻¹ *ᵥ
                ((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
                    (q' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
                  if r.1 = q'.1.2 then torusDiffMatrix (fun l ↦ 𝒜 (W l)) r.2 (q'.1.1, q'.2)
                    else 0 : Matrix _ _ ℂ)ᴴ *ᵥ J)) (x, ν')‖ ≤
        Cβ β * H * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω y) c)) := by
  obtain ⟨ϱ5, ε5, q5, ν5, hε5, hq5, H5⟩ :=
    exists_norm_smul_inv_gaugeComplementHessian_add_mulVec_sub_le_of_plaquette b τ htr hb hL
    ha hΦ hγ hε₁ hC₀ Rq
  obtain ⟨C6, δ6, ε6, ϱ6, q6, ν6, hδ6, hε6, hq6, H6⟩ :=
    exists_norm_pathHolonomy_smul_inv_torusHessian_add_codiff_sub_le b τ htr hb hL ha hΦ hγ hε₁
      hC₀ R Rq hKQ
  obtain ⟨Cf, lamf, ϱf, εf, νf, hlamf, hεf, Hf⟩ :=
    exists_norm_pathHolonomy_smul_covariantDiff_inv_landau_sub_le_of_plaquette b τ htr hb hL
      ha hΦ hγ hε₁ hC₀ R 0
  obtain ⟨C3, lam3, ε3, ϱ3, q3, ν3, hC3, hlam3, hε3, hq3, H3⟩ :=
    exists_norm_pathHolonomy_smul_inv_torusHessian_add_sub_le_zpow b τ htr hb hL ha hΦ hγ hε₁ hC₀
      R (-1) Rq hRq hKQ
  obtain ⟨Ct2, lamt, εt, ϱt, qt, νt, hCt2, hlamt, hεt, hqt, Ht⟩ :=
    exists_norm_gaugeDefect_conjTranspose_inv_torusHessian_add_codiff_le b τ htr hb hL ha hΦ hγ
      hε₁ hC₀ Rq hKQ proj hproj
  obtain ⟨μ2, hμ2, H2⟩ := exists_norm_mulVec_and_add_gaugeDefect_landau_codiff_le b τ htr hb hL ha
    hΦ hγ hε₁ hC₀ proj hproj Rq hRq hKQ
  obtain ⟨lam, hlam0, hlδ, hlf, hl3, hlt⟩ : ∃ lam : ℝ, 0 < lam ∧ lam ≤ δ6 ∧ lam ≤ lamf ∧
      lam ≤ lam3 ∧ lam ≤ lamt :=
    ⟨min (min δ6 lamf) (min lam3 lamt), lt_min (lt_min hδ6 hlamf) (lt_min hlam3 hlamt),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨μ, hμ, hμ2', hμl⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ μ2 ∧ μ / 8 / 32 ≤ lam :=
    ⟨min μ2 (256 * lam), lt_min hμ2 (by positivity), min_le_left _ _, by
      have h := min_le_right μ2 (256 * lam)
      linarith only [h]⟩
  obtain ⟨Ct, Cs, ε2, ϱ2, q2, ν2, hCt, hCs, hε2, hq2, H2'⟩ := H2 μ hμ hμ2'
  obtain ⟨εs, hεs, h5, h6, hf, h3, ht, h2⟩ : ∃ εs : ℝ, 0 < εs ∧ εs ≤ ε5 ∧ εs ≤ ε6 ∧ εs ≤ εf ∧
      εs ≤ ε3 ∧ εs ≤ εt ∧ εs ≤ ε2 :=
    ⟨min (min (min ε5 ε6) (min εf ε3)) (min εt ε2),
      lt_min (lt_min (lt_min hε5 hε6) (lt_min hεf hε3)) (lt_min hεt hε2),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨ϱs, g5, g6, gf, g3, gt, g2⟩ : ∃ ϱs : ℝ, ϱ5 ≤ ϱs ∧ ϱ6 ≤ ϱs ∧ ϱf ≤ ϱs ∧ ϱ3 ≤ ϱs ∧
      ϱt ≤ ϱs ∧ ϱ2 ≤ ϱs :=
    ⟨max (max (max ϱ5 ϱ6) (max ϱf ϱ3)) (max ϱt ϱ2),
      ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _),
      ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _),
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _),
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨νs, m5, m6, mf, m3, mt, m2⟩ : ∃ νs : ℕ, ν5 ≤ νs ∧ ν6 ≤ νs ∧ νf ≤ νs ∧ ν3 ≤ νs ∧
      νt ≤ νs ∧ ν2 ≤ νs :=
    ⟨max (max (max ν5 ν6) (max νf ν3)) (max νt ν2),
      ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _),
      ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _),
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _),
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨q₀, hq₀, q5', q6', q3', qt', q2'⟩ : ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ ≤ q5 ∧ q₀ ≤ q6 ∧ q₀ ≤ q3 ∧
      q₀ ≤ qt ∧ q₀ ≤ q2 :=
    ⟨min (min (min q5 q6) q3) (min qt q2),
      lt_min (lt_min (lt_min hq5 hq6) hq3) (lt_min hqt hq2),
      ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _),
      ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨fun β ↦ max (C6 β) 0 + (max (Cf β (μ / 8 / 32)) 0 * (Ct * εs) + C3 * (Cs * εs) +
      max (Cf β (μ / 8 / 32)) 0 * (Ct2 * εs)) * Real.exp (μ / 8 / 32 * Fintype.card ι),
    μ / 8 / 32, εs, ϱs, q₀, νs, by positivity, hεs, hq₀, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho
      ho' F hF W ε hε0 hε hW εJ hεJ0 hεJ hJ q hq Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ c hc J hJc H hJH
      β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ ν' x w ↦ ?_⟩
  obtain ⟨P, hP⟩ : ∃ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb := ⟨_, rfl⟩
  have hpl : ∀ ε' : ℝ, εs ≤ ε' → ∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
        ε' / layerScale L k Ω pl.site ^ 2 := fun ε' h pl ↦
    (hW pl).trans (div_le_div_of_nonneg_right (hε.trans h)
      (pow_nonneg (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le pl.site).le 2))
  have Hc := H5 N K (m5.trans hN) k Ω hkK hgeom ϱ (g5.trans hϱ) hsep o ho ho' F hF W (hpl ε5 h5)
    q KQ (hq.trans q5') Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP T hT
  refine Hc.1.elim fun N₀ hN₀ ↦ ?_
  have hsrc := H2' N K k Ω hgeom hkK (m2.trans hN) ϱ (g2.trans hϱ) hsep o ho ho' F hF W ε hε0
    (hε.trans h2) hW εJ hεJ0 (hεJ.trans h2) hJ q (hq.trans q2') Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P
    hP T hT N₀ hN₀.1 hN₀.2 c hc J hJc H hJH _ _ rfl rfl
  have hH : 0 ≤ H := (norm_nonneg _).trans (hJH ν' (x, ν'))
  have hZ : 0 ≤ Z := (norm_nonneg _).trans (hζZ x)
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le y
  have hδ : 0 ≤ μ / 8 / 32 := by positivity
  refine (Hc.2 N₀ hN₀.1 hN₀.2 _ _ _ rfl rfl _ _ _ _ _).trans
    (add_add_add_le_mul_of_le ?_ ?_ ?_ ?_ (rpow_two_sub_mul_zpow_neg_one hℓ β) hC3 hCt hCs hCt2
      hεJ0 hεJ hH (add_nonneg hZβ hZ) (Real.rpow_nonneg hℓ.le _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le
      (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (hμl.trans hlδ)
        (layerDist_nonneg (Nat.cast_nonneg L) _ _))))
      (Real.exp_pos _).le (exp_neg_mul_layerDist_le_mul_layerCorner hgeom hδ y c))
  · exact (H6 N K k Ω hgeom hkK (m6.trans hN) ϱ (g6.trans hϱ) hsep o ho ho' F hF W (hpl ε6 h6) q
      (hq.trans q6') Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ T hT).2 c hc J hJc H hJH β hβ0
      hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ ν' x w
  · exact (Hf N K (mf.trans hN) k Ω hkK hgeom ϱ (gf.trans hϱ) hsep o ho ho' F hF W
      (hpl εf hf) Q' hQ' D hD Rℓ hRℓ
      P hP (μ / 8 / 32) hδ (hμl.trans hlf) c _ (Ct * εJ * H) hsrc.1 β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy
      hζβ ν' x w).trans_eq (by rw [zpow_zero])
  · exact (H3 N K k Ω hgeom hkK (m3.trans hN) ϱ (g3.trans hϱ) hsep o ho ho' F hF W ε hε0
      (hε.trans h3) hW q (hq.trans q3') Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ T hT).2 (μ / 8 / 32) hδ
          (hμl.trans hl3) c _ (Cs * εJ * H) hsrc.2 β
      hβ0 hβ1.le y ζ Z Zβ hZβ hζZ hζy hζβ ν' x w
  · exact (Hf N K (mf.trans hN) k Ω hkK hgeom ϱ (gf.trans hϱ) hsep o ho ho' F hF W
      (hpl εf hf) Q' hQ' D hD Rℓ hRℓ
      P hP (μ / 8 / 32) hδ (hμl.trans hlf) c _ (Ct2 * εJ * H)
      (Ht N K k Ω hgeom hkK (mt.trans hN) ϱ (gt.trans hϱ) hsep o ho ho' F hF W ε hε0 (hε.trans ht)
        hW εJ hεJ0 hJ q (hq.trans qt') Qb hQb
        Wb hWb Q' hQ' D hD Rℓ hRℓ P hP T hT (μ / 8 / 32) hδ (hμl.trans hlt) c hc J hJc H
        hJH) β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ ν' x w).trans_eq (by rw [zpow_zero])

open scoped Matrix.Norms.L2Operator in
/-- Said first: the averages are the carrier's, at the contour family of all axial orderings:
`Qb` is the tower block-sum average (a READING of `Q_j(U)` of (3.15), T. Bałaban, CMP 99 (1985),
389) and `Q′` is the cell kernel of `gaugeAverageKernel`, in the place of the single contour of
(3.18)–(3.19); neither is identified with the print's; all links of the torus stand in the place
of a domain with Dirichlet conditions and the background free outside it (pp. 396, 417); the
hypotheses on the background are a bound on every plaquette, in the place of (3.35), and the
bound `ε_J ℓ⁻³` of the current on every link; `L ≥ 3`; the nonzero components of `J` are based
in the cell of `c` (a bond entering that cell from a neighbouring one is not covered); `G` is the
print's formula (below (3.122), p. 420), `(Δ_π + D R Dᴴ + Qbᴴ Wb Qb)⁻¹` on the links, at these
averages; the print states (3.43) with one constant `B₀(β₀)` for `0 ≤ β ≤ β₀ < 1`, here `C(β)`
is finite for every `β < 1`.

**The second entry of (3.43) (p. 398) for `G`, at a source on one cell, at the carrier's torus
objects, with no remaining analytic premise beyond the stated regime, with the constants chosen
before the plaquette constant and the current constant**: for `L ≥ 3`, `a > 0` and an observation
radius `R` there are a constant `C(β)` depending on `β` and the fixed colour data only, a rate
`δ > 0`, `ε_* > 0`, `ϱ_*` and `ν_*`, bound before the volume,
the depth, the geometry, the separation and the background, such that at every background with
`‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, and current at most `ε_J ℓ⁻³`, `0 ≤ ε_J ≤ ε_*`, for every
corner `c`, `J` supported in the cell of `c` with `‖J‖ ≤ H`, `0 ≤ β < 1`, observation site `y`,
cutoff `ζ` (`|ζ| ≤ Z`, support within `R ℓ(y)` of `y`, Hölder constant `Z_β` at the scale `ℓ(y)`),
direction `ν'`, site `x` and word `w`, `u = G ∇_U* J` has
`‖T_w (ζ u_{ν'})(x_w) - (ζ u_{ν'})(x)‖ ≤ C(β) H (Z_β + Z) ℓ(y)^{1-β} |w|^β e^{-δ D(r(y), c)}`.
Proof: `exists_norm_pathHolonomy_smul_inv_gaugeComplementHessian_codiff_of_rows`
at the frames of the contour family in the adjoint representation
(`exists_isUniformAveragingFrame_contourFrame`) and the print's averages in the class
(`exists_isLevelBondRows_towerLevelLineSum_of_plaquette`). -/
theorem exists_norm_pathHolonomy_smul_inv_gaugeComplementHessian_add_codiff_sub_le [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (R : ℕ) :
    ∃ Cβ : ℝ → ℝ, ∃ δ εs ϱs : ℝ, ∃ νs : ℕ, 0 < δ ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ,
      (∀ q, J q ≠ 0 → layerCorner L k Ω q.2.1.1 = c) →
      ∀ H : ℝ, (∀ (η : ι) p, ‖euclideanField (fun s ↦ J (η, s)) p‖ ≤ H) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField ((gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
                  Qbᴴ * Wb * Qb)⁻¹ *ᵥ
                ((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
                    (q' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
                  if r.1 = q'.1.2 then torusDiffMatrix (fun l ↦ 𝒜 (W l)) r.2 (q'.1.1, q'.2)
                    else 0 : Matrix _ _ ℂ)ᴴ *ᵥ J))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, ν')) -
          ζ x • euclideanField ((gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
                  Qbᴴ * Wb * Qb)⁻¹ *ᵥ
                ((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
                    (q' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
                  if r.1 = q'.1.2 then torusDiffMatrix (fun l ↦ 𝒜 (W l)) r.2 (q'.1.1, q'.2)
                    else 0 : Matrix _ _ ℂ)ᴴ *ᵥ J)) (x, ν')‖ ≤
        Cβ β * H * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω y) c)) := by
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcb
    (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨KQ, hKQ, HQ⟩ := exists_isLevelBondRows_towerLevelLineSum_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  have hR : 2 ≤ 2 * (Fintype.card ι + 1) * L := by
    have h1 : 1 ≤ (Fintype.card ι + 1) * L :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero _) (NeZero.ne L))
    rw [mul_assoc]
    omega
  obtain ⟨Cβ, δ, εs, ϱs, q₀, νs, hδ, hεs, hq₀, H⟩ :=
    exists_norm_pathHolonomy_smul_inv_gaugeComplementHessian_codiff_of_rows b τ htr hb
      (by omega) ha hΦ hγ hε₁ hC proj hproj R (2 * (Fintype.card ι + 1) * L) hR hKQ
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨Cβ, δ, min εs α₁, max ϱs ϱ₂, νs + ν₁, hδ, lt_min hεs hα₁,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεm hW εJ hεJ0 hεJ hJ Qb hQb ↦ ?_⟩
  exact H N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε0 (hεm.trans (min_le_left _ _)) hW εJ hεJ0
    (hεJ.trans (min_le_left _ _)) hJ q₀ (abs_of_pos hq₀).le Qb
    (HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
        (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
      (fun pl ↦ (hW pl).trans (div_le_div_of_nonneg_right (hεm.trans (min_le_right _ _))
        (sq_nonneg _))) Qb hQb)

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_norm_gaugeDefect_landau_codiff_inv_torusHessian_add_codiff_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_gaugeDefect_landau_codiff_inv_torusHessian_add_codiff_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_mulVec_and_add_gaugeDefect_landau_codiff_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_mulVec_and_add_gaugeDefect_landau_codiff_le

/-- info:
'LatticeGauge.Multiscale.rpow_two_sub_mul_zpow_neg_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.rpow_two_sub_mul_zpow_neg_one

/-- info:
'LatticeGauge.Multiscale.add_add_add_le_mul_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.add_add_add_le_mul_of_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_inv_gaugeComplementHessian_add_codiff_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_inv_gaugeComplementHessian_add_codiff_sub_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_inv_gaugeComplementHessian_codiff_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_inv_gaugeComplementHessian_codiff_of_rows
