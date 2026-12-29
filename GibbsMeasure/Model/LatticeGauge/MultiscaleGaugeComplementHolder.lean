/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementHolderCell
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementHolderWeighted

/-!
# Transported Hölder bounds of the terms of the print's `G` at the carrier objects


T. Bałaban, CMP 99 (1985), 389, Theorem 3.3 (p. 399) states (3.43) (p. 398) for the print's `G`
(below (3.122), p. 420). `MultiscaleGaugeComplementRegroup` writes `G f` through `G₀` (p. 421) as
`w - P t₁ + G₀ s + P t₂`, with `P = D G′ ℛ` the gauge directions (`D` the covariant differences,
`G′` the multiscale Green function of the averages of the gauge functions, `ℛ` the Landau
projection) and site fields `t₁`, `t₂`. This file bounds the terms at the carrier objects: the
colour field `Ad W`, the kernel `gaugeAverageKernel` of the contour family, its Landau projection
and the Green function `G′` of the whole torus, every premise discharged at small plaquettes.
The bounds at a source on one cell are in `MultiscaleGaugeComplementHolderCell`, those at a
source of `X_p` in `MultiscaleGaugeComplementHolderWeighted`.

* `inv_submatrix_val_mulVec_conjTranspose_mulVec_apply`: the inverse on the bonds of `univ`, read
  on the links.
* `exists_norm_pathHolonomy_smul_inv_torusHessian_add_codiff_sub_le`: the same bound for
  `T = Δ + D R Dᴴ + Qbᴴ Wb Qb` on the links (the inverse of the print's `G₀`), the term `w` of
  `exists_norm_smul_inv_gaugeComplementHessian_add_mulVec_sub_le_of_plaquette` at a derivative
  source.

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions
(p. 417), here all links of the torus; the hypothesis on the background is the plaquettes only, in
the place of (3.35); the print's averages (3.15) are read as the carrier's, and the two theorems
of the second entry above hold for every uniformly averaging frame and rows in the class.

Two `example`s at the end give, at a curved background, the premises of
`exists_norm_pathHolonomy_smul_covariantDiff_inv_landau_sub_le_of_plaquette` jointly at the
Landau projection of the print's kernel (every site field, `p = 0`, `λ = 0`), and those of
`norm_pathHolonomy_smul_sub_le_of_le_of_covariantDiff` at the colour field `Ad W` for every
field of colour vectors. A third gives those of
`exists_norm_pathHolonomy_smul_inv_hessianCurlDefect_codiff_sub_le` jointly at a curved
background, with a nonzero source in the cell of a corner; a fourth those of
`exists_norm_pathHolonomy_smul_inv_hessianCurlDefect_sub_le_zpow` jointly at a curved background,
for every source at `p = 0`, `λ = 0`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The inverse on the bonds of `univ`, read on the links**: for a matrix `T` on the links of the
torus, `T_s = T` read through the bonds of `univ` (`BondOn univ κ`), a matrix `X` with columns on
the links and a vector `J`, `(T_s⁻¹ (X_s)ᴴ J)(b) = (T⁻¹ Xᴴ J)(b)` at every link `b`, `X_s` the
columns of `X` at the bonds of `univ` (`Matrix.inv_submatrix_equiv`, `Matrix.submatrix_mulVec_equiv`
at `Equiv.subtypeUnivEquiv`). -/
theorem inv_submatrix_val_mulVec_conjTranspose_mulVec_apply {n : ℕ} [NeZero n] {Y : Type*}
    [Fintype Y]
    (T : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (X : Matrix Y (((ι → ZMod n) × ι) × κ) ℂ) (J : Y → ℂ) (b : ((ι → ZMod n) × ι) × κ) :
    ((T.submatrix (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) Subtype.val)⁻¹ *ᵥ
        ((X.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ *ᵥ J))
        ⟨b, Or.inl (mem_univ _)⟩ = (T⁻¹ *ᵥ (Xᴴ *ᵥ J)) b := by
  let e : BondOn (univ : Finset (ι → ZMod n)) κ ≃ ((ι → ZMod n) × ι) × κ :=
    Equiv.subtypeUnivEquiv fun b : ((ι → ZMod n) × ι) × κ ↦
      (Or.inl (mem_univ b.1.1) : b.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
        b.1.1 + Pi.single b.1.2 1 ∈ (univ : Finset (ι → ZMod n)))
  have h1 : T.submatrix (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) Subtype.val =
      T.submatrix e e := rfl
  have h2 : (X.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ *ᵥ J =
      (Xᴴ *ᵥ J) ∘ e := by
    ext i
    rfl
  rw [h1, h2, inv_submatrix_equiv, submatrix_mulVec_equiv]
  rfl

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

attribute [local instance] instDecidableEqLevelBondRows in
/-- **The second entry of (3.43) for `G₀` on the links, for a uniformly averaging frame and rows
in the class**: with the constants of
`exists_norm_pathHolonomy_smul_inv_hessianCurlDefect_codiff_sub_le`, on every geometry, background
and rows as there, `T = Δ + D Rℓ Dᴴ + Qbᴴ Wb Qb` (the inverse of `G₀`, T. Bałaban, CMP 99 (1985),
389, p. 421, on all links of the torus) is invertible and `u = T⁻¹ ∇_U* J` obeys the same bound;
the term `w = T⁻¹ f` of `exists_norm_smul_inv_gaugeComplementHessian_add_mulVec_sub_le_of_plaquette`
at `f = ∇_U* J`. Proof: `T` read on the bonds is `G⁻¹(Qb) + Δ'`
(`multiscaleOneFormOperator_add_submatrix_eq`), so `T` is invertible
(`Matrix.isUnit_submatrix_equiv`) and its inverse read on the bonds is `T⁻¹ ∇_U* J`
(`inv_submatrix_val_mulVec_conjTranspose_mulVec_apply`). -/
theorem exists_norm_pathHolonomy_smul_inv_torusHessian_add_codiff_sub_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) (R Rq : ℕ) {KQ : ℝ}
    (hKQ : 0 ≤ KQ) :
    ∃ Cβ : ℝ → ℝ, ∃ δ₀ εs ϱs q₀ : ℝ, ∃ νs : ℕ, 0 < δ₀ ∧ 0 < εs ∧ 0 < q₀ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
    ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          εs / layerScale L k Ω p.site ^ 2) →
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
      Q' = cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x) →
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
        let u : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ := T⁻¹ *ᵥ
          ((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
              (q' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
            if r.1 = q'.1.2 then torusDiffMatrix (fun l ↦ 𝒜 (W l)) r.2 (q'.1.1, q'.2) else 0 :
              Matrix _ _ ℂ)ᴴ *ᵥ J)
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (fun s ↦ u ((s.1, ν'), s.2))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w)) -
          ζ x • euclideanField (fun s ↦ u ((s.1, ν'), s.2)) x‖ ≤
        Cβ β * H * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω y) c)) := by
  obtain ⟨Cβ, δ₀, εs, ϱs, q₀, νs, hδ₀, hεs, hq₀, H⟩ :=
    exists_norm_pathHolonomy_smul_inv_hessianCurlDefect_codiff_sub_le b τ htr hb hL ha hΦ hγ hε₁
      hC₀ R Rq hKQ
  refine ⟨Cβ, δ₀, εs, ϱs, q₀, νs, hδ₀, hεs, hq₀, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F
    hF W hW q hq Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ T hT ↦ ?_⟩
  subst hWb hQ' hD hRℓ
  have key := H N K k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W hW q hq Qb hQb
  have hTc : multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
      (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x))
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
    fun c hc J hJ H hJH β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ ν' x w ↦ ?_⟩
  have h := key.2 c hc J hJ H hJH β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ ν' x w
  simp only [inv_submatrix_val_mulVec_conjTranspose_mulVec_apply] at h
  exact h

attribute [local instance] instDecidableEqLevelBondRows in
/-- The (0.4) instance of `exists_norm_pathHolonomy_smul_inv_torusHessian_add_codiff_sub_le`. -/
example [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (R : ℕ) :
    ∃ Cβ : ℝ → ℝ, ∃ δ₀ εs ϱs : ℝ, ∃ νs : ℕ, 0 < δ₀ ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          εs / layerScale L k Ω p.site ^ 2) →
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
        let u : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ := T⁻¹ *ᵥ
          ((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
              (q' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
            if r.1 = q'.1.2 then torusDiffMatrix (fun l ↦ 𝒜 (W l)) r.2 (q'.1.1, q'.2) else 0 :
              Matrix _ _ ℂ)ᴴ *ᵥ J)
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (fun s ↦ u ((s.1, ν'), s.2))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w)) -
          ζ x • euclideanField (fun s ↦ u ((s.1, ν'), s.2)) x‖ ≤
        Cβ β * H * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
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
  obtain ⟨Cβ, δ₀, εs, ϱs, q₀, νs, hδ₀, hεs, hq₀, H⟩ :=
    exists_norm_pathHolonomy_smul_inv_torusHessian_add_codiff_sub_le b τ htr hb
      (by omega) ha hΦ hγ hε₁ hC R (2 * (Fintype.card ι + 1) * L) hKQ
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨Cβ, δ₀, min εs α₁, max ϱs ϱ₂, νs + ν₁, hδ₀, lt_min hεs hα₁,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W hW Qb hQb ↦ ?_⟩
  have hrows := HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _))) Qb hQb
  exact H N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))) q₀
    (abs_of_pos hq₀).le Qb hrows

end Regime

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

variable (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
  (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
      ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- **The premises of `exists_norm_pathHolonomy_smul_covariantDiff_inv_landau_sub_le_of_plaquette`
hold jointly at a curved background, at the Landau projection of the print's kernel**: for
`L ≥ 2`, directions `μ₁ < μ₂`, every depth `k` and radius `R` there are a base `N + 1`, a
background `W` of `2 × 2` unitaries whose plaquette in the plane `(μ₁, μ₂)` is not `1` at any
site, and a constant `C(β)`, such that with every domain the whole torus, `a = 1`, `p = 0`, the
rate `λ = 0` and the corner `0`, EVERY site field `t` (with `A = ∑_q ‖t(q)‖`), every
`0 ≤ β < 1`, observation site `y`, the cutoff `ζ = 1_{y}` (`Z = 1`, `Z_β = ℓ(y)^β`), direction
`μ`, site `x` and word `w` give the conclusion of the theorem for `P = D G′ ℛ`, `ℛ` the Landau
projection of the print's kernel itself (the generic theorem's witness reads `R = 1`).
Exercises: (i) PREMISE SATISFIABILITY: the geometry, separation, smallness, source, cutoff and
rate premises are discharged in the proof, and the conclusion is instantiated at every site field;
(iii) NON-DEGENERACY: the curvature of `W` is stated in the same example. Not (ii). NOT shown:
`P t ≠ 0`. -/
example [Nonempty κ] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {μ₁ μ₂ : ι} (hμ : μ₁ < μ₂) (k R : ℕ) :
    ∃ (N : ℕ) (W : LatticeLink (ι → ZMod (towerSize L (N + 1) k)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (Cf : ℝ → ℝ),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) k)) := fun _ ↦ univ
      let Q' := cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) k contourFamily k Ω W c z 𝒜)
      let P := (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) k)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) k)))} → _) *
        (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' 1)⁻¹ *
          multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' 1
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₁, μ₂, hμ⟩ ≠ 1) ∧
      ∀ (t : {x : (ι → ZMod (towerSize L (N + 1) k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) k)))} → ℂ) (β : ℝ), 0 ≤ β →
        β < 1 → ∀ (y : ι → ZMod (towerSize L (N + 1) k)) (μ : ι)
          (x : ι → ZMod (towerSize L (N + 1) k)) (w : List (ι × Bool)),
        let ζ : (ι → ZMod (towerSize L (N + 1) k)) → ℂ := fun z ↦ if z = y then 1 else 0
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) k))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) k)) x w) •
              euclideanField (P *ᵥ t)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) k)) x w, μ)) -
          ζ x • euclideanField (P *ᵥ t) (x, μ)‖ ≤
        Cf β * (layerScale L k Ω y ^ β + 1) * layerScale L k Ω y ^ (1 - β) *
          (w.length : ℝ) ^ β * ((∑ q, ‖euclideanField
            (fun q' : (ι → ZMod (towerSize L (N + 1) k)) × κ ↦ t ⟨q', mem_univ _⟩) q‖) *
            layerScale L k Ω y ^ (0 : ℤ) * Real.exp (-(0 * layerDist (SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) k))))
                (L : ℝ) k Ω y 0))) := by
  have : Nonempty ι := ⟨μ₁⟩
  have hcbW : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖ := by positivity
  obtain ⟨γΦW, εΦW, ϱΦW, hγΦW, hεΦW, hΦW⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcbW
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
        (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) one_pos
  have hCΦW : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖) * gaugeAverageConst (Fintype.card ι) *
      (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨Cf, lam₀, ϱ₀, ε₁, ν₀, hlam₀, hε₁, H⟩ :=
    exists_norm_pathHolonomy_smul_covariantDiff_inv_landau_sub_le_of_plaquette b τ htr hb hL one_pos
      hΦW hγΦW hεΦW hCΦW R 0
  have hls : ∀ x, layerScale L k
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (ν₀ + 1) k)))) x = (L : ℝ) ^ k :=
    fun x ↦ by
      unfold layerScale
      rw [layer_const_univ]
  obtain ⟨W, h1, -, h3⟩ := exists_const_plaquetteHolonomy_le_and_ne
    (X := ι → ZMod (towerSize L (ν₀ + 1) k)) (Pi.single · 1) hμ
    (η := ε₁ / ((L : ℝ) ^ k) ^ 2)
    (div_pos hε₁ (pow_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) 2))
  have hgeom : IsMultiscaleGeometry L k
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (ν₀ + 1) k)))) :=
    isMultiscaleGeometry_const_univ (Nat.one_le_iff_ne_zero.2 (NeZero.ne L))
      ⟨ν₀ + 1, towerSize_eq k⟩
  have hd1 : ∀ z z' : ι → ZMod (towerSize L (ν₀ + 1) k), z ≠ z' → 1 ≤ torusDist z z' := by
    intro z z' h
    obtain ⟨ν, hν⟩ := Function.ne_iff.1 h
    have h0 : (z ν - z' ν).valMinAbs ≠ 0 := by
      rw [Ne, ZMod.valMinAbs_eq_zero]
      exact sub_ne_zero.2 hν
    have h1 : (1 : ℝ) ≤ ((z ν - z' ν).valMinAbs.natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.2 h0
    exact h1.trans (single_le_sum (f := fun ν ↦ ((z ν - z' ν).valMinAbs.natAbs : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (mem_univ ν))
  have hW : ∀ pl : LatticePlaquette (ι → ZMod (towerSize L (ν₀ + 1) k)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
        ε₁ / layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (ν₀ + 1) k))))
          pl.site ^ 2 := fun pl ↦ by rw [hls]; exact h1 pl
  refine ⟨ν₀, W, fun β ↦ Cf β 0, ?_⟩
  intro Ω Q' P
  refine ⟨h3, fun t β hβ0 hβ1 y μ x w ↦ ?_⟩
  intro ζ
  have hζdef : ζ = fun z ↦ if z = y then 1 else 0 := rfl
  have hℓ : 0 < layerScale L k Ω y := layerScale_pos (NeZero.pos L) y
  have hζβ : ∀ z z', torusDist z z' ≤ layerScale L k Ω y →
      layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ layerScale L k Ω y ^ β * torusDist z z' ^ β := by
    intro z z' _
    by_cases h : z = z'
    · rw [h, sub_self, norm_zero, mul_zero, torusDist_self]
      exact mul_nonneg (Real.rpow_nonneg hℓ.le β) (Real.rpow_nonneg le_rfl β)
    · have h1 : ‖ζ z' - ζ z‖ ≤ 1 := by
        by_cases h2 : z' = y <;> by_cases h3 : z = y <;> simp [hζdef, h2, h3]
      have h2 : (1 : ℝ) ≤ torusDist z z' ^ β := Real.one_le_rpow (hd1 z z' h) hβ0
      exact mul_le_mul_of_nonneg_left (h1.trans h2) (Real.rpow_nonneg hℓ.le β)
  have hζZ : ∀ z, ‖ζ z‖ ≤ 1 := by
    intro z
    by_cases h : z = y <;> simp [hζdef, h]
  have hζy : ∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y := by
    intro z hz
    have hzy : z = y := by
      by_contra h
      exact hz (by simp [hζdef, h])
    rw [hzy, torusDist_self]
    exact mul_nonneg (Nat.cast_nonneg R) hℓ.le
  have ht : ∀ q, ‖euclideanField
      (fun q' : (ι → ZMod (towerSize L (ν₀ + 1) k)) × κ ↦ t ⟨q', mem_univ _⟩) q‖ ≤
      (∑ q, ‖euclideanField
        (fun q' : (ι → ZMod (towerSize L (ν₀ + 1) k)) × κ ↦ t ⟨q', mem_univ _⟩) q‖) *
        layerScale L k Ω q ^ (0 : ℤ) * Real.exp (-(0 * layerDist (SimpleGraph.addCayley
          (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (ν₀ + 1) k))))
            (L : ℝ) k Ω q 0)) := by
    intro q
    rw [zpow_zero, zero_mul, neg_zero, Real.exp_zero, mul_one, mul_one]
    exact single_le_sum (f := fun q ↦ ‖euclideanField
      (fun q' : (ι → ZMod (towerSize L (ν₀ + 1) k)) × κ ↦ t ⟨q', mem_univ _⟩) q‖)
      (fun _ _ ↦ norm_nonneg _) (mem_univ q)
  exact H (ν₀ + 1) k (Nat.le_succ ν₀) k Ω le_rfl hgeom ϱ₀ le_rfl
    (fun _ _ _ x hx ↦ absurd (mem_univ x) hx) univ.toList
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily isContourChoice_contourFamily
    W hW Q' rfl _ rfl
    _ rfl P rfl 0 le_rfl hlam₀.le 0 t _ ht β hβ0 hβ1 y ζ 1 (layerScale L k Ω y ^ β)
    (Real.rpow_nonneg hℓ.le β) hζZ hζy hζβ μ x w

/-- **The premises of `norm_pathHolonomy_smul_sub_le_of_le_of_covariantDiff` hold jointly at a
curved colour field**: for directions `μ₁ < μ₂` and every torus there is a background `W` of
`2 × 2` unitaries whose plaquette in the plane `(μ₁, μ₂)` is not `1` at any site such that, at the
colour field `Ad W`, EVERY field `v` of colour vectors with `V = ∑_z ‖v(z)‖` and
`D = ∑_z ∑_μ ‖Ad W(z, μ) v(z + e_μ) - v(z)‖`, every scale `s > 0`, `0 ≤ β ≤ 1`, the cutoff
`ζ = 1_{y}` (`Z = 1`, `Z_β = s^β`), site `x` and word `w` give the conclusion of the lemma.
Exercises: (i) PREMISE SATISFIABILITY: the value, difference and cutoff premises are discharged
in the proof for every `v`; (iii) NON-DEGENERACY: the curvature of `W` is stated in the same
example. Not (ii): `V` and `D` are crude sums. -/
example {n : ℕ} [NeZero n] {μ₁ μ₂ : ι} (hμ : μ₁ < μ₂) :
    ∃ W : LatticeLink (ι → ZMod n) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₁, μ₂, hμ⟩ ≠ 1) ∧
      ∀ (v : (ι → ZMod n) → EuclideanSpace ℂ κ) (s β : ℝ), 0 < s → 0 ≤ β → β ≤ 1 →
      ∀ (y x : ι → ZMod n) (w : List (ι × Bool)),
        let ζ : (ι → ZMod n) → ℂ := fun z ↦ if z = y then 1 else 0
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) (fun l ↦ 𝒜 (W l)) x w :
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
              v (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) - ζ x • v x‖ ≤
          (s ^ β + 1) * (2 * (∑ z, ‖v z‖) / s + ∑ z, ∑ μ : ι,
            ‖(𝒜 (W ⟨z, μ⟩) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (v (z + Pi.single μ 1)) - v z‖) * s ^ (1 - β) * (w.length : ℝ) ^ β := by
  obtain ⟨W, -, -, h3⟩ := exists_const_plaquetteHolonomy_le_and_ne (X := ι → ZMod n)
    (Pi.single · 1) hμ (η := 1) one_pos
  refine ⟨W, h3, fun v s β hs hβ0 hβ1 y x w ↦ ?_⟩
  intro ζ
  have hζdef : ζ = fun z ↦ if z = y then 1 else 0 := rfl
  have hd1 : ∀ z z' : ι → ZMod n, z ≠ z' → 1 ≤ torusDist z z' := by
    intro z z' h
    obtain ⟨ν, hν⟩ := Function.ne_iff.1 h
    have h0 : (z ν - z' ν).valMinAbs ≠ 0 := by
      rw [Ne, ZMod.valMinAbs_eq_zero]
      exact sub_ne_zero.2 hν
    have h1 : (1 : ℝ) ≤ ((z ν - z' ν).valMinAbs.natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.2 h0
    exact h1.trans (single_le_sum (f := fun ν ↦ ((z ν - z' ν).valMinAbs.natAbs : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (mem_univ ν))
  have hζβ : ∀ z z', torusDist z z' ≤ s → s ^ β * ‖ζ z' - ζ z‖ ≤ s ^ β * torusDist z z' ^ β := by
    intro z z' _
    by_cases h : z = z'
    · rw [h, sub_self, norm_zero, mul_zero, torusDist_self]
      exact mul_nonneg (Real.rpow_nonneg hs.le β) (Real.rpow_nonneg le_rfl β)
    · have h1 : ‖ζ z' - ζ z‖ ≤ 1 := by
        by_cases h2 : z' = y <;> by_cases h3 : z = y <;> simp [hζdef, h2, h3]
      have h2 : (1 : ℝ) ≤ torusDist z z' ^ β := Real.one_le_rpow (hd1 z z' h) hβ0
      exact mul_le_mul_of_nonneg_left (h1.trans h2) (Real.rpow_nonneg hs.le β)
  have hζZ : ∀ z, ‖ζ z‖ ≤ 1 := by
    intro z
    by_cases h : z = y <;> simp [hζdef, h]
  have hsum2 : ∀ F : (ι → ZMod n) → ι → ℝ, (∀ z μ, 0 ≤ F z μ) →
      0 ≤ ∑ z', ∑ μ' : ι, F z' μ' ∧ ∀ z μ, F z μ ≤ ∑ z', ∑ μ' : ι, F z' μ' := fun F hF ↦
    ⟨sum_nonneg fun z' _ ↦ sum_nonneg fun μ' _ ↦ hF z' μ', fun z μ ↦
      (single_le_sum (f := F z) (fun μ' _ ↦ hF z μ') (mem_univ μ)).trans
        (single_le_sum (f := fun z' ↦ ∑ μ' : ι, F z' μ')
          (fun z' _ ↦ sum_nonneg fun μ' _ ↦ hF z' μ') (mem_univ z))⟩
  obtain ⟨hD0, hD⟩ := hsum2 (fun z μ ↦
    ‖(𝒜 (W ⟨z, μ⟩) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
      (v (z + Pi.single μ 1)) - v z‖) fun _ _ ↦ norm_nonneg _
  beta_reduce at hD0 hD
  have hV0 : (0 : ℝ) ≤ ∑ z, ‖v z‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hv : ∀ z, ζ z ≠ 0 → ‖v z‖ ≤ ∑ z', ‖v z'‖ := fun z _ ↦
    single_le_sum (f := fun z' ↦ ‖v z'‖) (fun _ _ ↦ norm_nonneg _) (mem_univ z)
  have hZβ : (0 : ℝ) ≤ s ^ β := Real.rpow_nonneg hs.le β
  have key := norm_pathHolonomy_smul_sub_le_of_le_of_covariantDiff (fun l ↦ 𝒜 (W l)) v ζ hs hβ0
    hβ1 hV0 hD0 hZβ hD hv hζZ hζβ x w
  exact key

/-- **The premises of `exists_norm_pathHolonomy_smul_inv_hessianCurlDefect_codiff_sub_le` hold
jointly at a curved background, at the print's averages on the bonds**: for `L ≥ 3`, directions
`μ₁ < μ₂`, every depth `k` and radius `R` there are a base `N + 1`, a background `W` of `2 × 2`
unitaries whose plaquette in the plane `(μ₁, μ₂)` is not `1` at any site, a constant `C(β)` and a
rate `δ₀ > 0` such that, with every domain the whole torus, `a = 1` and `Qb` the print's averages
on the bonds of the levels: `T = G⁻¹(Qb) + Δ'` is invertible, the corner `c₀` of the cell of `0`
is a corner whose cell carries a nonzero two-index source, and EVERY two-index source `J` on the
bonds based in the cell of `c₀` (with `H = ∑_η ∑_p ‖J(η, p)‖`), every `0 ≤ β < 1`, observation
site `y`, the cutoff `ζ = 1_{y}` (`Z = 1`, `Z_β = ℓ(y)^β`), direction `ν'`, site `x` and word `w`
give the conclusion of the theorem.
Exercises: (i) PREMISE SATISFIABILITY: the geometry, separation, smallness, corner, source and
cutoff premises are discharged in the proof, jointly, and a nonzero source satisfies the source
premise; (iii) NON-DEGENERACY: the curvature of `W` is stated in the same example. Not (ii). NOT
shown: `u ≠ 0`. -/
example [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₁ μ₂ : ι} (hμ : μ₁ < μ₂) (k R : ℕ) :
    ∃ (N : ℕ) (W : LatticeLink (ι → ZMod (towerSize L (N + 1) k)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (Cβ : ℝ → ℝ) (δ₀ : ℝ),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) k)) := fun _ ↦ univ
      let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) k))) L k Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) k)) × ι) × κ) ℂ :=
        Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b k) (levelBasis b (k - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (k - r.1.1.1.1))
              (⟨towerIndex L (N + 1) k (k - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)))
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω
            (fun c z ↦ gaugeAverageKernel L (N + 1) k contourFamily k Ω W c z 𝒜)) Qb 1 +
          (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val
      let c₀ : ι → ZMod (towerSize L (N + 1) k) := layerCorner L k Ω 0
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₁, μ₂, hμ⟩ ≠ 1) ∧ 0 < δ₀ ∧ IsUnit T ∧
      layerCorner L k Ω c₀ = c₀ ∧
      (∃ J : ι × (((ι → ZMod (towerSize L (N + 1) k)) × ι) × κ) → ℂ, J ≠ 0 ∧
        ∀ q, J q ≠ 0 → layerCorner L k Ω q.2.1.1 = c₀) ∧
      ∀ J : ι × (((ι → ZMod (towerSize L (N + 1) k)) × ι) × κ) → ℂ,
      (∀ q, J q ≠ 0 → layerCorner L k Ω q.2.1.1 = c₀) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L (N + 1) k)) (ν' : ι) (x : ι → ZMod (towerSize L (N + 1) k))
        (w : List (ι × Bool)),
        let ζ : (ι → ZMod (towerSize L (N + 1) k)) → ℂ := fun z ↦ if z = y then 1 else 0
        let u : ((ι → ZMod (towerSize L (N + 1) k)) × ι) × κ → ℂ := fun q ↦ (T⁻¹ *ᵥ
          (((of fun (r : ι × (((ι → ZMod (towerSize L (N + 1) k)) × ι) × κ))
              (q' : ((ι → ZMod (towerSize L (N + 1) k)) × ι) × κ) ↦
            if r.1 = q'.1.2 then torusDiffMatrix (fun l ↦ 𝒜 (W l)) r.2 (q'.1.1, q'.2) else 0 :
              Matrix _ _ ℂ).submatrix id (Subtype.val : BondOn (univ : Finset
                (ι → ZMod (towerSize L (N + 1) k))) κ →
                  ((ι → ZMod (towerSize L (N + 1) k)) × ι) × κ))ᴴ *ᵥ J))
            ⟨q, Or.inl (mem_univ _)⟩
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) k))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) k)) x w) •
              euclideanField (fun s ↦ u ((s.1, ν'), s.2))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) k)) x w)) -
          ζ x • euclideanField (fun s ↦ u ((s.1, ν'), s.2)) x‖ ≤
        Cβ β * (∑ η : ι, ∑ p, ‖euclideanField (fun s ↦ J (η, s)) p‖) *
          (layerScale L k Ω y ^ β + 1) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) k)))) (L : ℝ) k Ω
            (layerCorner L k Ω y) c₀)) := by
  have : Nonempty ι := ⟨μ₁⟩
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖ := by positivity
  obtain ⟨γΦ, εΦ, ϱΦ, hγΦ, hεΦ, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcb
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
        (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) one_pos
  have hCΦ : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖) * gaugeAverageConst (Fintype.card ι) *
      (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨KQ, hKQ, HQ⟩ := exists_isLevelBondRows_towerLevelLineSum_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨Cβ, δ₀, εs', ϱs', q₀, νs', hδ₀, hεs', hq₀, H⟩ :=
    exists_norm_pathHolonomy_smul_inv_hessianCurlDefect_codiff_sub_le b τ htr hb (by omega) one_pos
      hΦ hγΦ hεΦ hCΦ R (2 * (Fintype.card ι + 1) * L) hKQ
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  obtain ⟨εs, ϱs, νs, hεs, hεs₁, hεsα, hϱs₁, hϱs₂, hνs₁, hνs₂⟩ : ∃ εs ϱs : ℝ, ∃ νs : ℕ,
      0 < εs ∧ εs ≤ εs' ∧ εs ≤ α₁ ∧ ϱs' ≤ ϱs ∧ ϱ₂ ≤ ϱs ∧ νs' ≤ νs ∧ ν₁ ≤ νs :=
    ⟨min εs' α₁, max ϱs' ϱ₂, νs' + ν₁, lt_min hεs' hα₁, min_le_left _ _, min_le_right _ _,
      le_max_left _ _, le_max_right _ _, Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  have hls : ∀ x, layerScale L k
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (νs + 1) k)))) x = (L : ℝ) ^ k :=
    fun x ↦ by
      unfold layerScale
      rw [layer_const_univ]
  obtain ⟨W, h1, -, h3⟩ := exists_const_plaquetteHolonomy_le_and_ne
    (X := ι → ZMod (towerSize L (νs + 1) k)) (Pi.single · 1) hμ
    (η := εs / ((L : ℝ) ^ k) ^ 2)
    (div_pos hεs (pow_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) 2))
  have hgeom : IsMultiscaleGeometry L k
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (νs + 1) k)))) :=
    isMultiscaleGeometry_const_univ (Nat.one_le_iff_ne_zero.2 (NeZero.ne L))
      ⟨νs + 1, towerSize_eq k⟩
  have hd1 : ∀ z z' : ι → ZMod (towerSize L (νs + 1) k), z ≠ z' → 1 ≤ torusDist z z' := by
    intro z z' h
    obtain ⟨ν, hν⟩ := Function.ne_iff.1 h
    have h0 : (z ν - z' ν).valMinAbs ≠ 0 := by
      rw [Ne, ZMod.valMinAbs_eq_zero]
      exact sub_ne_zero.2 hν
    have h1 : (1 : ℝ) ≤ ((z ν - z' ν).valMinAbs.natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.2 h0
    exact h1.trans (single_le_sum (f := fun ν ↦ ((z ν - z' ν).valMinAbs.natAbs : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (mem_univ ν))
  have hW : ∀ pl : LatticePlaquette (ι → ZMod (towerSize L (νs + 1) k)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
        εs / layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (νs + 1) k))))
          pl.site ^ 2 := fun pl ↦ by rw [hls]; exact h1 pl
  refine ⟨νs, W, Cβ, δ₀, ?_⟩
  intro Ω Qb T c₀
  have key := H (νs + 1) k k Ω hgeom le_rfl (by omega) ϱs hϱs₁
    (fun _ _ _ x hx ↦ absurd (mem_univ x) hx)
    univ.toList (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily
    isContourChoice_contourFamily W
    (fun pl ↦ (hW pl).trans (div_le_div_of_nonneg_right hεs₁ (sq_nonneg _))) q₀ (abs_of_pos hq₀).le
    Qb (HQ' (νs + 1) k k Ω hgeom le_rfl (by omega) ϱs hϱs₂
      (fun _ _ _ x hx ↦ absurd (mem_univ x) hx)
      univ.toList (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
      (fun pl ↦ (hW pl).trans (div_le_div_of_nonneg_right hεsα (sq_nonneg _))) Qb rfl)
  have hc : layerCorner L k Ω c₀ = c₀ :=
    layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block 0
  refine ⟨h3, hδ₀, key.1, hc,
    ⟨fun q ↦ if q.2.1.1 = c₀ then (1 : ℂ) else 0, fun h ↦ ?_, fun q hq ↦ ?_⟩,
    fun J hJ β hβ0 hβ1 y ν' x w ↦ ?_⟩
  · have h0 := congrFun h (μ₁, ((c₀, μ₁), Classical.arbitrary κ))
    simp at h0
  · have hq' : q.2.1.1 = c₀ := by
      by_contra h
      exact hq (by simp [h])
    rw [hq']
    exact hc
  intro ζ u
  have hζdef : ζ = fun z ↦ if z = y then 1 else 0 := rfl
  have hℓ : 0 < layerScale L k Ω y := layerScale_pos (NeZero.pos L) y
  have hζβ : ∀ z z', torusDist z z' ≤ layerScale L k Ω y →
      layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ layerScale L k Ω y ^ β * torusDist z z' ^ β := by
    intro z z' _
    by_cases h : z = z'
    · rw [h, sub_self, norm_zero, mul_zero, torusDist_self]
      exact mul_nonneg (Real.rpow_nonneg hℓ.le β) (Real.rpow_nonneg le_rfl β)
    · have h1 : ‖ζ z' - ζ z‖ ≤ 1 := by
        by_cases h2 : z' = y <;> by_cases h3 : z = y <;> simp [hζdef, h2, h3]
      have h2 : (1 : ℝ) ≤ torusDist z z' ^ β := Real.one_le_rpow (hd1 z z' h) hβ0
      exact mul_le_mul_of_nonneg_left (h1.trans h2) (Real.rpow_nonneg hℓ.le β)
  have hζZ : ∀ z, ‖ζ z‖ ≤ 1 := by
    intro z
    by_cases h : z = y <;> simp [hζdef, h]
  have hζy : ∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y := by
    intro z hz
    have hzy : z = y := by
      by_contra h
      exact hz (by simp [hζdef, h])
    rw [hzy, torusDist_self]
    exact mul_nonneg (Nat.cast_nonneg R) hℓ.le
  have hH : ∀ (η : ι) p, ‖euclideanField (fun s ↦ J (η, s)) p‖ ≤
      ∑ η' : ι, ∑ p', ‖euclideanField (fun s ↦ J (η', s)) p'‖ := fun η p ↦
    (single_le_sum (f := fun p' ↦ ‖euclideanField (fun s ↦ J (η, s)) p'‖)
      (fun _ _ ↦ norm_nonneg _) (mem_univ p)).trans
      (single_le_sum (f := fun η' ↦ ∑ p', ‖euclideanField (fun s ↦ J (η', s)) p'‖)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) (mem_univ η))
  exact key.2 c₀ hc J hJ _ hH β hβ0 hβ1 y ζ 1 (layerScale L k Ω y ^ β)
    (Real.rpow_nonneg hℓ.le β) hζZ hζy hζβ ν' x w

/-- **The premises of `exists_norm_pathHolonomy_smul_inv_hessianCurlDefect_sub_le_zpow` hold jointly
at a curved background, at the print's averages on the bonds**: for `L ≥ 3`, directions `μ₁ < μ₂`,
every depth `k` and radius `R` there are a base `N + 1`, a background `W` of `2 × 2` unitaries
whose plaquette in the plane `(μ₁, μ₂)` is not `1` at any site, and a constant `C`, such that, with
every domain the whole torus, `a = 1`, `Qb` the print's averages on the bonds of the levels,
`p = 0`, the rate `λ = 0` and the corner `0`: `T = G⁻¹(Qb) + Δ'` is invertible, and EVERY
source `s` on the bonds (with `A = ∑_{z, ν} ‖s(z, ν)‖`), every `0 ≤ β ≤ 1`, observation site `y`,
the cutoff
`ζ = 1_{y}` (`Z = 1`, `Z_β = ℓ(y)^β`), direction `ν'`, site `x` and word `w` give the conclusion
of the theorem.
Exercises: (i) PREMISE SATISFIABILITY: the geometry, separation, smallness, rate, source and cutoff
premises are discharged in the proof, jointly, for every source; (iii) NON-DEGENERACY: the
curvature of `W` is stated in the same example. Not (ii). NOT shown: `T⁻¹ s ≠ 0`. -/
example [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₁ μ₂ : ι} (hμ : μ₁ < μ₂) (k R : ℕ) :
    ∃ (N : ℕ) (W : LatticeLink (ι → ZMod (towerSize L (N + 1) k)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (C : ℝ),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) k)) := fun _ ↦ univ
      let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) k))) L k Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) k)) × ι) × κ) ℂ :=
        Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b k) (levelBasis b (k - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (k - r.1.1.1.1))
              (⟨towerIndex L (N + 1) k (k - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)))
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω
            (fun c z ↦ gaugeAverageKernel L (N + 1) k contourFamily k Ω W c z 𝒜)) Qb 1 +
          (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₁, μ₂, hμ⟩ ≠ 1) ∧ IsUnit T ∧
      ∀ (s : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) k))) κ → ℂ) (β : ℝ), 0 ≤ β →
        β ≤ 1 → ∀ (y : ι → ZMod (towerSize L (N + 1) k)) (ν' : ι)
          (x : ι → ZMod (towerSize L (N + 1) k)) (w : List (ι × Bool)),
        let ζ : (ι → ZMod (towerSize L (N + 1) k)) → ℂ := fun z ↦ if z = y then 1 else 0
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) k))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) k)) x w) •
              euclideanField (fun q ↦ (T⁻¹ *ᵥ s) ⟨((q.1, ν'), q.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) k)) x w)) -
          ζ x • euclideanField (fun q ↦ (T⁻¹ *ᵥ s) ⟨((q.1, ν'), q.2), Or.inl (mem_univ _)⟩) x‖ ≤
        C * (layerScale L k Ω y ^ β + 1) * layerScale L k Ω y ^ (2 - β) * (w.length : ℝ) ^ β *
          ((∑ z, ∑ ν : ι, ‖euclideanField (fun q ↦ s ⟨q, Or.inl (mem_univ _)⟩) (z, ν)‖) *
            layerScale L k Ω y ^ (0 : ℤ) * Real.exp (-(0 * layerDist (SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) k))))
                (L : ℝ) k Ω y 0))) := by
  have : Nonempty ι := ⟨μ₁⟩
  have hcbX : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖ := by positivity
  obtain ⟨γΦX, εΦX, ϱΦX, hγΦX, hεΦX, hΦX⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcbX
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
        (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) one_pos
  have hCΦX : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖) * gaugeAverageConst (Fintype.card ι) *
      (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨KQX, hKQX, HQX⟩ := exists_isLevelBondRows_towerLevelLineSum_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  have hRX : 2 ≤ 2 * (Fintype.card ι + 1) * L := by
    have h1 : 1 ≤ (Fintype.card ι + 1) * L :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero _) (NeZero.ne L))
    rw [mul_assoc]
    omega
  obtain ⟨C, lam₀, εs', ϱs', q₀, νs', -, hlam₀, hεs', hq₀, H⟩ :=
    exists_norm_pathHolonomy_smul_inv_hessianCurlDefect_sub_le_zpow b τ htr hb (by omega) one_pos
      hΦX hγΦX hεΦX hCΦX R 0 (2 * (Fintype.card ι + 1) * L) hRX hKQX
  obtain ⟨αX, ϱqX, νqX, hαX, HQX'⟩ := HQX q₀ hq₀
  obtain ⟨ϱs, εs, νs, hεs, gϱs, gϱqs, hεsc, hαsc, mνs, mνqs⟩ : ∃ ϱs εs : ℝ, ∃ νs : ℕ,
      0 < εs ∧ ϱs' ≤ ϱs ∧ ϱqX ≤ ϱs ∧ εs ≤ εs' ∧ εs ≤ αX ∧ νs' ≤ νs ∧ νqX ≤ νs :=
    ⟨max ϱs' ϱqX, min εs' αX, νs' + νqX, lt_min hεs' hαX, le_max_left _ _, le_max_right _ _,
      min_le_left _ _, min_le_right _ _, Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  have hls : ∀ x, layerScale L k
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (νs + 1) k)))) x = (L : ℝ) ^ k :=
    fun x ↦ by
      unfold layerScale
      rw [layer_const_univ]
  obtain ⟨W, h1, -, h3⟩ := exists_const_plaquetteHolonomy_le_and_ne
    (X := ι → ZMod (towerSize L (νs + 1) k)) (Pi.single · 1) hμ
    (η := εs / ((L : ℝ) ^ k) ^ 2)
    (div_pos hεs (pow_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) 2))
  have hgeom : IsMultiscaleGeometry L k
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (νs + 1) k)))) :=
    isMultiscaleGeometry_const_univ (Nat.one_le_iff_ne_zero.2 (NeZero.ne L))
      ⟨νs + 1, towerSize_eq k⟩
  have hd1 : ∀ z z' : ι → ZMod (towerSize L (νs + 1) k), z ≠ z' → 1 ≤ torusDist z z' := by
    intro z z' h
    obtain ⟨ν, hν⟩ := Function.ne_iff.1 h
    have h0 : (z ν - z' ν).valMinAbs ≠ 0 := by
      rw [Ne, ZMod.valMinAbs_eq_zero]
      exact sub_ne_zero.2 hν
    have h1 : (1 : ℝ) ≤ ((z ν - z' ν).valMinAbs.natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.2 h0
    exact h1.trans (single_le_sum (f := fun ν ↦ ((z ν - z' ν).valMinAbs.natAbs : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (mem_univ ν))
  have hW : ∀ pl : LatticePlaquette (ι → ZMod (towerSize L (νs + 1) k)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
        εs / layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (νs + 1) k))))
          pl.site ^ 2 := fun pl ↦ by rw [hls]; exact h1 pl
  refine ⟨νs, W, C, ?_⟩
  intro Ω Qb T
  have key := H (νs + 1) k k Ω hgeom le_rfl (mνs.trans (Nat.le_succ νs)) ϱs gϱs
    (fun _ _ _ x hx ↦ absurd (mem_univ x) hx) univ.toList (nodup_toList _)
        (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily
    isContourChoice_contourFamily W εs hεs.le hεsc hW q₀ (abs_of_pos hq₀).le Qb
    (HQX' (νs + 1) k k Ω hgeom le_rfl (mνqs.trans (Nat.le_succ νs)) ϱs gϱqs
      (fun _ _ _ x hx ↦ absurd (mem_univ x) hx) univ.toList (nodup_toList _)
          (fun μ ↦ mem_toList.2 (mem_univ μ)) W
      (fun pl ↦ (hW pl).trans (div_le_div_of_nonneg_right hαsc (sq_nonneg _))) Qb rfl)
  refine ⟨h3, key.1, fun s β hβ0 hβ1 y ν' x w ↦ ?_⟩
  intro ζ
  have hζdef : ζ = fun z ↦ if z = y then 1 else 0 := rfl
  have hℓ : 0 < layerScale L k Ω y := layerScale_pos (NeZero.pos L) y
  have hζβ : ∀ z z', torusDist z z' ≤ layerScale L k Ω y →
      layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ layerScale L k Ω y ^ β * torusDist z z' ^ β := by
    intro z z' _
    by_cases h : z = z'
    · rw [h, sub_self, norm_zero, mul_zero, torusDist_self]
      exact mul_nonneg (Real.rpow_nonneg hℓ.le β) (Real.rpow_nonneg le_rfl β)
    · have h1 : ‖ζ z' - ζ z‖ ≤ 1 := by
        by_cases h2 : z' = y <;> by_cases h3 : z = y <;> simp [hζdef, h2, h3]
      have h2 : (1 : ℝ) ≤ torusDist z z' ^ β := Real.one_le_rpow (hd1 z z' h) hβ0
      exact mul_le_mul_of_nonneg_left (h1.trans h2) (Real.rpow_nonneg hℓ.le β)
  have hζZ : ∀ z, ‖ζ z‖ ≤ 1 := by
    intro z
    by_cases h : z = y <;> simp [hζdef, h]
  have hζy : ∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y := by
    intro z hz
    have hzy : z = y := by
      by_contra h
      exact hz (by simp [hζdef, h])
    rw [hzy, torusDist_self]
    exact mul_nonneg (Nat.cast_nonneg R) hℓ.le
  have hsrc : ∀ (z : ι → ZMod (towerSize L (νs + 1) k)) (ν : ι),
      ‖euclideanField (fun q ↦ s ⟨q, Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
        (∑ z', ∑ ν'' : ι, ‖euclideanField (fun q ↦ s ⟨q, Or.inl (mem_univ _)⟩) (z', ν'')‖) *
          layerScale L k Ω z ^ (0 : ℤ) * Real.exp (-(0 * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (νs + 1) k))))
              (L : ℝ) k Ω z 0)) := by
    intro z ν
    rw [zpow_zero, zero_mul, neg_zero, Real.exp_zero, mul_one, mul_one]
    exact (single_le_sum (f := fun ν'' : ι ↦
        ‖euclideanField (fun q ↦ s ⟨q, Or.inl (mem_univ _)⟩) (z, ν'')‖)
      (fun _ _ ↦ norm_nonneg _) (mem_univ ν)).trans
      (single_le_sum (f := fun z' ↦ ∑ ν'' : ι,
          ‖euclideanField (fun q ↦ s ⟨q, Or.inl (mem_univ _)⟩) (z', ν'')‖)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) (mem_univ z))
  exact key.2 0 le_rfl hlam₀.le 0 s _ hsrc β hβ0 hβ1 y ζ 1 (layerScale L k Ω y ^ β)
    (Real.rpow_nonneg hℓ.le β) hζZ hζy hζβ ν' x w

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.inv_submatrix_val_mulVec_conjTranspose_mulVec_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.inv_submatrix_val_mulVec_conjTranspose_mulVec_apply

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_inv_torusHessian_add_codiff_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_inv_torusHessian_add_codiff_sub_le
