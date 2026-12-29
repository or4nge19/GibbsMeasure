/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementGradientHolder
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementLipschitz

/-!
# The first entry of (3.43) for `G₀` and the source `s` on the links

T. Bałaban, CMP 99 (1985), 389, (3.43), p. 398, first entry, for the inverse of the print's `G₀`
(p. 421) on the links, and the source `s` of the term `G₀ s` of the print's `G`, for a uniformly
averaging frame and rows in the class. Each class theorem is followed by its instance at the
carrier's objects (an `example`).

* `exists_norm_pathHolonomy_smul_covariantDiff_inv_torusHessian_add_le`: the first entry of (3.43)
  for `T = Δ + D R Dᴴ + Qbᴴ Wb Qb` on the links (the inverse of the print's `G₀`), on a source in
  one cell, read from the bonds;
* `exists_norm_pathHolonomy_smul_covariantDiff_inv_torusHessian_add_le_zpow`: the same at a source
  of `X_p` on the links;
* `exists_rate_norm_add_gaugeDefect_landau_codiff_inv_torusHessian_add_le`: the source
  `s = r + 𝒲 t₁` of the term `G₀ s` at a source on one cell is in `X₀`, at `ε_J H`
  (`add_le_add_mul_mul_mul_of_le_one`: its constant).

The readings against the print (domain, hypotheses on the background, averages) are those
of `MultiscaleGaugeComplementCovariantHolder` (AGAINST THE PRINT there).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.40), p. 397, (3.43), p. 398, pp. 417–423.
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

/-- **The first entry of (3.43) (T. Bałaban, CMP 99 (1985), 389, p. 398) for `G₀` on the links, for
a uniformly averaging frame and rows in the class, on a source in one cell**: with the constants of
`exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le` at `Φ`, `R`, `R_q` and `K_Q`,
for every order, contour choice and `Qb` in `IsLevelBondRows` at the kernel `Q'` of `Φ`, `R_q`,
`|q| ≤ q₀` and `K_Q`, `T = Δ + D R Dᴴ + Qbᴴ Wb Qb` (the inverse of the print's `G₀`, p. 421, on all
links of the torus) is invertible and, for every `f` on the links based in the cell of a corner `c`
with `‖f‖ ≤ M`, `u = T⁻¹ f` has `‖T_w (ζ D_μ' u_ν)(x_w) - (ζ D_μ' u_ν)(x)‖ ≤ C(β) (Z_β + Z)
ℓ(y)^{1-β} |w|^β M e^{-δ₀ D(r(y), c)}`. Proof: `T` read on the bonds is `G⁻¹(Qb) + Δ'`
(`multiscaleOneFormOperator_add_submatrix_eq`) and its inverse read on the bonds is `T⁻¹ f`
(`inv_submatrix_val_mulVec_apply`). -/
theorem exists_norm_pathHolonomy_smul_covariantDiff_inv_torusHessian_add_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (R Rq : ℕ) (hRq : 2 ≤ Rq) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ Cf : ℝ → ℝ, ∃ δ₀ εs ϱs q₀ : ℝ, ∃ νs : ℕ, 0 < δ₀ ∧ 0 < εs ∧ 0 < q₀ ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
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
    ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
      (∀ q, f q ≠ 0 → layerCorner L k Ω q.1.1 = c) → ∀ Ms : ℝ,
      (∀ l, ‖euclideanField f l‖ ≤ Ms) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun s ↦ (T⁻¹ *ᵥ f) ((s.1, ν), s.2))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun s ↦ (T⁻¹ *ᵥ f) ((s.1, ν), s.2)) (x, μ')‖ ≤
        Cf β * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β * Ms *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω y) c)) := by
  obtain ⟨Cf, δ₀, εs, ϱs, q₀, νs, hδ₀, hεs, hq₀, hCf, H⟩ :=
    exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le b τ htr hb hL ha hΦ hγ
      hε₁ hC₀ R Rq hRq hKQ
  refine ⟨Cf, δ₀, εs, ϱs, q₀, νs, hδ₀, hεs, hq₀, hCf, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho
    ho' F hF W ε hε0 hε hW q hq Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ T hT ↦ ?_⟩
  subst hWb hQ' hD hRℓ
  have key := H N K k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W ε hε0 hε hW q hq Qb hQb
  have hTc : multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z))
      Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val =
      T.submatrix Subtype.val Subtype.val := by
    rw [hT]
    exact multiscaleOneFormOperator_add_submatrix_eq L k Ω (fun l ↦ 𝒜 (W l)) _ Qb a
      (torusHessianMatrix b τᵣ W)
  rw [hTc] at key
  let e : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ≃
      ((ι → ZMod (towerSize L N K)) × ι) × κ :=
    Equiv.subtypeUnivEquiv fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      (Or.inl (mem_univ q.1.1) : q.1.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K))) ∨
        q.1.1 + Pi.single q.1.2 1 ∈ (univ : Finset (ι → ZMod (towerSize L N K))))
  refine ⟨(Matrix.isUnit_submatrix_equiv e e).1 key.1,
    fun c hc f hf Ms hM β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w ↦ ?_⟩
  have h := key.2 c hc (fun q ↦ f q.1) (fun i hi ↦ hf i.1 hi) Ms hM β hβ0 hβ1 y ζ Z Zβ hZβ hζZ
    hζy hζβ ν μ' x w
  simp only [inv_submatrix_val_mulVec_apply] at h
  exact h

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of `exists_norm_pathHolonomy_smul_covariantDiff_inv_torusHessian_add_le`. -/
example [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (R : ℕ) :
    ∃ Cf : ℝ → ℝ, ∃ δ₀ εs ϱs : ℝ, ∃ νs : ℕ, 0 < δ₀ ∧ 0 < εs ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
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
    ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
      (∀ q, f q ≠ 0 → layerCorner L k Ω q.1.1 = c) → ∀ M₀ : ℝ,
      (∀ l, ‖euclideanField f l‖ ≤ M₀) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun s ↦ (T⁻¹ *ᵥ f) ((s.1, ν), s.2))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun s ↦ (T⁻¹ *ᵥ f) ((s.1, ν), s.2)) (x, μ')‖ ≤
        Cf β * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β * M₀ *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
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
  obtain ⟨Cf, δ₀, εs, ϱs, q₀, νs, hδ₀, hεs, hq₀, hCf, H⟩ :=
    exists_norm_pathHolonomy_smul_covariantDiff_inv_torusHessian_add_le b τ htr hb
      (by omega) ha hΦ hγ hε₁ hC R (2 * (Fintype.card ι + 1) * L) hR hKQ
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨Cf, δ₀, min εs α₁, max ϱs ϱ₂, νs + ν₁, hδ₀, lt_min hεs hα₁, hCf,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεm hW Qb hQb ↦ ?_⟩
  exact H N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε0 (hεm.trans (min_le_left _ _)) hW q₀
    (abs_of_pos hq₀).le Qb
    (HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
        (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
      (fun pl ↦ (hW pl).trans (div_le_div_of_nonneg_right (hεm.trans (min_le_right _ _))
        (sq_nonneg _))) Qb hQb)

/-- **The transported Hölder bound of the cut covariant differences of `T⁻¹ s` at a source `s` of
`X_p` on the links, for a uniformly averaging frame and rows in the class**: with the constants of
`exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le_zpow` at `Φ`, `R`, `p`, `R_q`
and `K_Q`, for every order, contour choice and `Qb` in `IsLevelBondRows` at the kernel `Q'` of `Φ`,
`R_q`, `|q| ≤ q₀` and `K_Q`, `T = Δ + D R Dᴴ + Qbᴴ Wb Qb` is invertible and, for every rate
`0 ≤ λ ≤ λ₀`, corner `c₀` and `1`-form `s` on the links with `‖s(z, ν)‖ ≤ A ℓ(z)^p e^{-λ D(z, c₀)}`,
`‖T_w (ζ D_μ' (T⁻¹ s)_ν)(x_w) - (ζ D_μ' (T⁻¹ s)_ν)(x)‖ ≤ C(β) (Z_β + Z) ℓ(y)^{1-β} |w|^β A ℓ(y)^p
e^{-λ D(y, c₀)}`. Proof: as `exists_norm_pathHolonomy_smul_covariantDiff_inv_torusHessian_add_le`,
at the source read on the bonds. -/
theorem exists_norm_pathHolonomy_smul_covariantDiff_inv_torusHessian_add_le_zpow [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (R : ℕ) (p : ℤ) (Rq : ℕ) (hRq : 2 ≤ Rq) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ Cf : ℝ → ℝ, ∃ lam₀ εs ϱs q₀ : ℝ, ∃ νs : ℕ, 0 < lam₀ ∧ 0 < εs ∧ 0 < q₀ ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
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
    ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      IsUnit T ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (s : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
        (A' : ℝ),
        (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField s (z, ν)‖ ≤
            A' * layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              z c₀))) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun q ↦ (T⁻¹ *ᵥ s) ((q.1, ν), q.2))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun q ↦ (T⁻¹ *ᵥ s) ((q.1, ν), q.2)) (x, μ')‖ ≤
        Cf β * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          (A' * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            y c₀))) := by
  obtain ⟨Cf, lam₀, εs, ϱs, q₀, νs, hlam₀, hεs, hq₀, hCf, H⟩ :=
    exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le_zpow b τ htr hb hL ha hΦ
      hγ hε₁ hC₀ R p Rq hRq hKQ
  refine ⟨Cf, lam₀, εs, ϱs, q₀, νs, hlam₀, hεs, hq₀, hCf, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o
    ho ho' F hF W ε hε0 hε hW q hq Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ T hT ↦ ?_⟩
  subst hWb hQ' hD hRℓ
  have key := H N K k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W ε hε0 hε hW q hq Qb hQb
  have hTc : multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z))
      Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val =
      T.submatrix Subtype.val Subtype.val := by
    rw [hT]
    exact multiscaleOneFormOperator_add_submatrix_eq L k Ω (fun l ↦ 𝒜 (W l)) _ Qb a
      (torusHessianMatrix b τᵣ W)
  rw [hTc] at key
  let e : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ≃
      ((ι → ZMod (towerSize L N K)) × ι) × κ :=
    Equiv.subtypeUnivEquiv fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      (Or.inl (mem_univ q.1.1) : q.1.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K))) ∨
        q.1.1 + Pi.single q.1.2 1 ∈ (univ : Finset (ι → ZMod (towerSize L N K))))
  refine ⟨(Matrix.isUnit_submatrix_equiv e e).1 key.1,
    fun lam hlam hlamle c₀ s A' hs β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w ↦ ?_⟩
  have h := key.2 lam hlam hlamle c₀ (fun q ↦ s q.1) A' hs β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ
    ν μ' x w
  simp only [inv_submatrix_val_mulVec_apply] at h
  exact h

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of
`exists_norm_pathHolonomy_smul_covariantDiff_inv_torusHessian_add_le_zpow`. -/
example [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (R : ℕ) (p : ℤ) :
    ∃ Cf : ℝ → ℝ, ∃ lam₀ εs ϱs : ℝ, ∃ νs : ℕ, 0 < lam₀ ∧ 0 < εs ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r q ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨q.1.1, q.1.2⟩, q.2) :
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
    ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      IsUnit T ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (s : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
        (A' : ℝ),
        (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField s (z, ν)‖ ≤
            A' * layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              z c₀))) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun q ↦ (T⁻¹ *ᵥ s) ((q.1, ν), q.2))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun q ↦ (T⁻¹ *ᵥ s) ((q.1, ν), q.2)) (x, μ')‖ ≤
        Cf β * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          (A' * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            y c₀))) := by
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
  obtain ⟨Cf, lam₀, εs, ϱs, q₀, νs, hlam₀, hεs, hq₀, hCf, H⟩ :=
    exists_norm_pathHolonomy_smul_covariantDiff_inv_torusHessian_add_le_zpow b τ htr hb
      (by omega) ha hΦ hγ hε₁ hC R p (2 * (Fintype.card ι + 1) * L) hR hKQ
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨Cf, lam₀, min εs α₁, max ϱs ϱ₂, νs + ν₁, hlam₀, lt_min hεs hα₁, hCf,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεm hW Qb hQb ↦ ?_⟩
  exact H N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε0 (hεm.trans (min_le_left _ _)) hW q₀
    (abs_of_pos hq₀).le Qb
    (HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
        (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
      (fun pl ↦ (hW pl).trans (div_le_div_of_nonneg_right (hεm.trans (min_le_right _ _))
        (sq_nonneg _))) Qb hQb)

/-- **The constant of `s = r + 𝒲 t₁`**: for `n₁ ≤ C_r ε_J (C_V H) l e`,
`n₂ ≤ C_W ε_J (C_t ε_J H) l e`, `C_W, C_t, H, l, e ≥ 0` and `0 ≤ ε_J ≤ 1`,
`n₁ + n₂ ≤ (C_r C_V + C_W C_t) ε_J H l e`. -/
theorem add_le_add_mul_mul_mul_of_le_one {n₁ n₂ Cr CV CW Ct εJ H l e : ℝ}
    (h₁ : n₁ ≤ Cr * εJ * (CV * H) * l * e) (h₂ : n₂ ≤ CW * εJ * (Ct * εJ * H) * l * e)
    (hCW : 0 ≤ CW) (hCt : 0 ≤ Ct) (hε0 : 0 ≤ εJ) (hε1 : εJ ≤ 1) (hH : 0 ≤ H) (hl : 0 ≤ l)
    (he : 0 ≤ e) :
    n₁ + n₂ ≤ (Cr * CV + CW * Ct) * εJ * H * l * e := by
  have k : Ct * εJ * H ≤ Ct * H :=
    calc Ct * εJ * H = Ct * H * εJ := by ring
      _ ≤ Ct * H * 1 := mul_le_mul_of_nonneg_left hε1 (mul_nonneg hCt hH)
      _ = Ct * H := mul_one _
  have k₂ : CW * εJ * (Ct * εJ * H) * l * e ≤ CW * εJ * (Ct * H) * l * e :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left k (mul_nonneg hCW hε0)) hl) he
  calc n₁ + n₂ ≤ Cr * εJ * (CV * H) * l * e + CW * εJ * (Ct * H) * l * e :=
        add_le_add h₁ (h₂.trans k₂)
    _ = (Cr * CV + CW * Ct) * εJ * H * l * e := by ring

open scoped Matrix.Norms.L2Operator in
/-- **The field `s = r + 𝒲 t₁` at a source on one cell, in `X₀`, for a uniformly averaging frame and
rows in the class, with the rate and the constants chosen before the plaquette constant and the
current constant** (the source of the term `G₀ s` of `inv_gaugeComplementHessian_add_mulVec_eq` at a
source `f` on one cell, `w = G₀ f`, `r = 𝒲 (R Dᴴ w)`, `t₁ = N₀ R Dᴴ G₀ r`): for `Φ` uniformly
averaging at `Ad`, `L ≥ 2`, `a > 0`, `R ≥ 2` and `K_Q ≥ 0` there is `μ₀ > 0` such that for every
`0 < μ ≤ μ₀` there are `C ≥ 0`, `ε_* > 0`, `ϱ_*`, `q₀ > 0` and `ν_*`, bound before the volume, the
depth, the geometry, the separation, the background and the rows, with: for every order, contour
choice and `Qb` in `IsLevelBondRows` at the kernel of `Φ`, `R`, `|q| ≤ q₀` and `K_Q`, at every
background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, and current at most `ε_J ℓ⁻³`,
`0 ≤ ε_J ≤ ε_*`, for every two-sided `N₀` (its existence is a premise), corner `c` and `f` supported
on the links based in the cell of `c` with `‖f‖ ≤ H`:
`‖s(z, μ')‖ ≤ C ε_J H ℓ(z)⁰ e^{-(μ/256) D(z, c)}`. Proof: `w = T⁻¹ f` in `X₂`
(`exists_rate_norm_inv_torusHessian_add_le`); `r` in `X₀`
(`exists_norm_gaugeDefect_landau_conjTranspose_le_of_plaquette` at `m = 1`); `t₁` in `Y₁`
(`exists_rate_norm_and_grad_mulVec_landau_codiff_inv_torusHessian_add_le`); `𝒲 : Y₁ → X₀`
(`IsUniformAveragingFrame.exists_norm_gaugeDefect_zpow_le` at `p = 1`, read on `Δ P` by
`gaugeDefect_eq_mul_mulVec`); `ε_* ≤ 1` (`add_le_add_mul_mul_mul_of_le_one`). -/
theorem exists_rate_norm_add_gaugeDefect_landau_codiff_inv_torusHessian_add_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (R : ℕ) (hR : 2 ≤ R) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ → ∃ C εs ϱs q₀ : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < εs ∧
    0 < q₀ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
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
      ∀ f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
      (∀ q, f q ≠ 0 → layerCorner L k Ω q.1.1 = c) →
      ∀ H : ℝ, (∀ l, ‖euclideanField f l‖ ≤ H) →
      ∀ w r : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ, w = T⁻¹ *ᵥ f →
        r = (torusHessianMatrix b τᵣ W * P) *ᵥ ((Rℓ * Dᴴ) *ᵥ w) →
        ∀ (z : ι → ZMod (towerSize L N K)) (μ' : ι),
        ‖euclideanField (r + (torusHessianMatrix b τᵣ W * P) *ᵥ
            (N₀ *ᵥ ((Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ r)))) (z, μ')‖ ≤
          C * εJ * H * layerScale L k Ω z ^ (0 : ℤ) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c)) := by
  have hτs : ∀ x : A, τᵣ (star x) = τᵣ x := fun x ↦ by
    have h := map_star_of_forall_mul_star_nonneg
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x
    change ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star x)).re =
      ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) x).re
    rw [h, Complex.conj_re]
  obtain ⟨CV, δV, εV, ϱV, qV, νV, hCV, hδV, hεV, hqV, HV⟩ :=
    exists_rate_norm_inv_torusHessian_add_le b τ htr hb hL ha hΦ hγ hε₁ hC₀ R hR hKQ
  obtain ⟨Cr, lr, εr, ϱr, νr, hCr, hlr, hεr, Hr⟩ :=
    exists_norm_gaugeDefect_landau_conjTranspose_le_of_plaquette b τ htr hb hL ha hΦ hγ hε₁
      hC₀ proj hproj 1
  obtain ⟨μt, hμt, Ht⟩ := exists_rate_norm_and_grad_mulVec_landau_codiff_inv_torusHessian_add_le
    b τ htr hb hL ha hΦ hγ hε₁ hC₀ proj hproj R hR hKQ
  obtain ⟨CW, lamW, ϱW, εW, νW, hCW, hlamW, hεW, HW⟩ :=
    hΦ.exists_norm_gaugeDefect_zpow_le b (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj
      hproj hγ hε₁ hC₀ hL ha 1
  refine ⟨min (min μt (256 * δV)) (min (256 * lr) (256 * lamW)),
    lt_min (lt_min hμt (mul_pos (by norm_num) hδV)) (lt_min (mul_pos (by norm_num) hlr)
      (mul_pos (by norm_num) hlamW)), fun μ hμ hμμ ↦ ?_⟩
  obtain ⟨Ct, εt, ϱt, qt, νt, hCt, hεt, hqt, Ht'⟩ :=
    Ht μ hμ (hμμ.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hrateV : μ / 8 / 32 ≤ δV := by
    have h := hμμ.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith only [h]
  have hrateR : μ / 8 / 32 ≤ lr := by
    have h := hμμ.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [h]
  have hrateW : μ / 8 / 32 ≤ lamW := by
    have h := hμμ.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [h]
  have hrate0 : 0 ≤ μ / 8 / 32 := by positivity
  refine ⟨Cr * CV + CW * Ct, min (min εV εr) (min εt (min εW 1)), max (max ϱV ϱr) (max ϱt ϱW),
    min qV qt, max (max νV νr) (max νt (max νW M₀)), add_nonneg (mul_nonneg hCr hCV)
        (mul_nonneg hCW hCt),
    lt_min (lt_min hεV hεr) (lt_min hεt (lt_min hεW one_pos)), lt_min hqV hqt,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W ε hε0 hε hW εJ hεJ0 hεJ hJ q hq Qb hQb Wb
        hWb
      Q' hQ' D hD
      Rℓ hRℓ P hP T hT N₀ h₁ h₂ c hc f hfc H hfH w r hw hr z μ' ↦ ?_⟩
  have hεV' : ε ≤ εV := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεr' : ε ≤ εr := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεt' : ε ≤ εt := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεW' : ε ≤ εW :=
    hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hJt : εJ ≤ εt := hεJ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hJ1 : εJ ≤ 1 :=
    hεJ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hϱV : ϱV ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱr : ϱr ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱt : ϱt ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱW : ϱW ≤ ϱ := ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ
  have hνV : νV ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hνr : νr ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hνt : νt ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hνW : νW ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hM₀L : M₀ ≤ L * N := (((le_max_right _ _).trans ((le_max_right _ _).trans
    (le_max_right _ _))).trans hN).trans (le_mul_of_one_le_left (Nat.zero_le N) (by omega))
  have hqV' : |q| ≤ qV := hq.trans (min_le_left _ _)
  have hqt' : |q| ≤ qt := hq.trans (min_le_right _ _)
  have hH : 0 ≤ H := (norm_nonneg _).trans
    (hfH ((0 : ι → ZMod (towerSize L N K)), Classical.arbitrary ι))
  have hwb : ∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField w l‖ ≤
      CV * H * layerScale L k Ω l.1 ^ (1 + 1) *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c)) := fun l ↦ by
    rw [hw]
    exact (HV N K k Ω hgeom hkK hνV ϱ hϱV hsep o ho ho' F hF W ε hε0 hεV' hW q hqV' Qb hQb Wb hWb Q'
        hQ' D hD Rℓ hRℓ T
      hT (μ / 8 / 32) hrate0 hrateV c hc f hfc H hfH l).trans_eq (by norm_num)
  have hrb : ∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField r l‖ ≤
      Cr * εJ * (CV * H) * layerScale L k Ω l.1 ^ (0 : ℤ) *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c)) := fun l ↦ by
    rw [hr]
    exact (Hr N K k Ω hgeom hkK hνr ϱ hϱr hsep o ho ho' F hF W ε hε0 hεr' hW εJ hεJ0 hJ Q' hQ' D hD
        Rℓ hRℓ P hP
      (μ / 8 / 32) hrate0 hrateR c w (CV * H) (mul_nonneg hCV hH) hwb l.1 l.2).trans_eq
      (by norm_num)
  have ht1 := (Ht' N K k Ω hgeom hkK hνt ϱ hϱt hsep o ho ho' F hF W ε hε0 hεt' hW εJ hεJ0 hJt hJ q
      hqt' Qb
    hQb Wb hWb
    Q' hQ' D hD Rℓ hRℓ P hP T hT N₀ h₁ h₂ c hc f hfc H hfH w r hw hr).1
  subst hQ' hRℓ
  have hWt := HW N K k Ω hgeom hkK hM₀L hνW
    (fun j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right hϱW
      (pow_nonneg (Nat.cast_nonneg L) j)) (hsep j hj hjk x hx y hy))
    o ho ho' F hF W ε hε0 hεW' hW εJ hεJ0 hJ (μ / 8 / 32) hrate0 hrateW c _ (Ct * εJ * H) ht1 z μ'
  have hbr := gaugeDefect_eq_mul_mulVec
    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
      (fun c z ↦ Φ N K F W (layer k Ω c) z)) a)
    (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
      (fun c z ↦ Φ N K F W (layer k Ω c) z)) a)
    (multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
      (fun c z ↦ Φ N K F W (layer k Ω c) z)) a)
    (torusHessianMatrix b τᵣ W) (torusDiffMatrix (fun l ↦ 𝒜 (W l))) D P hD rfl hP
    (N₀ *ᵥ ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
      (fun c z ↦ Φ N K F W (layer k Ω c) z)) a * Dᴴ) *ᵥ (T⁻¹ *ᵥ r)))
  have h₂' := hWt.trans_eq (by rw [sub_self])
  rw [euclideanField_add, ← hbr]
  exact (norm_add_le _ _).trans (add_le_add_mul_mul_mul_of_le_one (hrb (z, μ')) h₂' hCW hCt hεJ0
    hJ1 hH (zpow_pos (layerScale_pos hgeom.one_le z) _).le (Real.exp_pos _).le)

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of
`exists_rate_norm_add_gaugeDefect_landau_codiff_inv_torusHessian_add_le`. -/
example [Nonempty ι]
    [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ → ∃ C εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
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
      ∀ f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
      (∀ q, f q ≠ 0 → layerCorner L k Ω q.1.1 = c) →
      ∀ H : ℝ, (∀ l, ‖euclideanField f l‖ ≤ H) →
      ∀ w r : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ, w = T⁻¹ *ᵥ f →
        r = (torusHessianMatrix b τᵣ W * P) *ᵥ ((Rℓ * Dᴴ) *ᵥ w) →
        ∀ (z : ι → ZMod (towerSize L N K)) (μ' : ι),
        ‖euclideanField (r + (torusHessianMatrix b τᵣ W * P) *ᵥ
            (N₀ *ᵥ ((Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ r)))) (z, μ')‖ ≤
          C * εJ * H * layerScale L k Ω z ^ (0 : ℤ) *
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
  obtain ⟨μ₀, hμ₀, H⟩ := exists_rate_norm_add_gaugeDefect_landau_codiff_inv_torusHessian_add_le b τ
      htr hb
    (by omega) ha hΦ hγ hε₁ hC proj hproj (2 * (Fintype.card ι + 1) * L) hR hKQ
  refine ⟨μ₀, hμ₀, fun μ hμ hμμ ↦ ?_⟩
  obtain ⟨C, εs, ϱs, q₀, νs, hC₀', hεs, hq₀, H'⟩ := H μ hμ hμμ
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨C, min εs α₁, max ϱs ϱ₂, νs + ν₁, hC₀', lt_min hεs hα₁,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεm hW εJ hεJ0 hεJm hJ Qb hQb ↦ ?_⟩
  exact H' N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε0 (hεm.trans (min_le_left _ _)) hW εJ hεJ0
    (hεJm.trans (min_le_left _ _)) hJ q₀ (abs_of_pos hq₀).le Qb
    (HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
        (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
      (fun pl ↦ (hW pl).trans (div_le_div_of_nonneg_right (hεm.trans (min_le_right _ _))
        (sq_nonneg _))) Qb hQb)

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantDiff_inv_torusHessian_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantDiff_inv_torusHessian_add_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantDiff_inv_torusHessian_add_le_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantDiff_inv_torusHessian_add_le_zpow

/-- info:
'LatticeGauge.Multiscale.add_le_add_mul_mul_mul_of_le_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.add_le_add_mul_mul_mul_of_le_one

/-- info:
'LatticeGauge.Multiscale.exists_rate_norm_add_gaugeDefect_landau_codiff_inv_torusHessian_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_rate_norm_add_gaugeDefect_landau_codiff_inv_torusHessian_add_le
