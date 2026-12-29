/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenDecay

/-!
# The weighted decay of the Green function of the `1`-forms of a domain

T. Bałaban, CMP 99 (1985), 389: the first estimate of (25.17) for `G = (Δ_a↾Ω₀)⁻¹`, read as the
compression to the bonds of `Ω₀` of the torus operator `Δ₁(Ad U) + M + E_P`, under (3.35) on the
plaquettes of `Ω₀` only (p. 396). It is the premise `hL2` of the Dirichlet bootstrap of
`MultiscaleDomainGreenPointwise`.

* `exists_pos_combesThomas_rate_le`: a Combes–Thomas rate within the budget;
* `isUnit_det_and_norm_star_dotProduct_inv_submatrix_le_of_le`: the compressions of the operator
  of record are invertible with the weighted decay of their inverses;
* `exists_isUnit_det_and_norm_star_dotProduct_inv_submatrix_le_of_mem`: the same at the operator
  of a domain, from the regularity on the domain.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- **A Combes–Thomas rate within the budget**: for `C, ν > 0` and `κ₀, m₀ ≥ 0` there is `t > 0`
with `t ≤ 1 / 2`, `t ≤ ν / 2` and
`2 d e t² + 4 d L² κ₀ t + t e^{2 d ν} (2 d + 2 / ν) m₀ ≤ C⁻¹ / 4`. -/
theorem exists_pos_combesThomas_rate_le (d L : ℕ) {C κ₀ ν m₀ : ℝ} (hC : 0 < C) (hκ₀ : 0 ≤ κ₀)
    (hν : 0 < ν) (hm₀ : 0 ≤ m₀) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ t ≤ ν / 2 ∧
      2 * d * Real.exp 1 * t ^ 2 + 4 * d * (L : ℝ) ^ 2 * κ₀ * t +
        t * (Real.exp (2 * d * ν) * (2 * d + 2 / ν)) * m₀ ≤ C⁻¹ / 4 := by
  obtain ⟨Bt, hBtdef⟩ : ∃ Bt : ℝ, Bt = 2 * d * Real.exp 1 + 4 * d * (L : ℝ) ^ 2 * κ₀ +
      Real.exp (2 * d * ν) * (2 * d + 2 / ν) * m₀ := ⟨_, rfl⟩
  have hBt : 0 ≤ Bt := by
    rw [hBtdef]
    exact add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) hκ₀))
      (mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)) hm₀)
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = min (1 / 2) (min (ν / 2) (C⁻¹ / 4 / (Bt + 1))) := ⟨_, rfl⟩
  have hCi : 0 < C⁻¹ / 4 / (Bt + 1) := div_pos (div_pos (inv_pos.2 hC) four_pos) (by linarith)
  have ht0 : 0 < t := by
    rw [htdef]
    exact lt_min (by norm_num) (lt_min (by linarith) hCi)
  have ht1 : t ≤ 1 / 2 := by rw [htdef]; exact min_le_left _ _
  have htν : t ≤ ν / 2 := by rw [htdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have htB : t ≤ C⁻¹ / 4 / (Bt + 1) := by
    rw [htdef]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨t, ht0, ht1, htν, ?_⟩
  have htt : t ^ 2 ≤ t := by nlinarith only [ht0, ht1]
  have hd : (0 : ℝ) ≤ 2 * d * Real.exp 1 := by positivity
  have hle : 2 * d * Real.exp 1 * t ^ 2 + 4 * d * (L : ℝ) ^ 2 * κ₀ * t +
      t * (Real.exp (2 * d * ν) * (2 * d + 2 / ν)) * m₀ ≤ t * Bt := by
    rw [hBtdef]
    nlinarith only [mul_le_mul_of_nonneg_left htt hd]
  have hB1 : 0 < Bt + 1 := by linarith
  have h2 : t * Bt ≤ C⁻¹ / 4 / (Bt + 1) * Bt := mul_le_mul_of_nonneg_right htB hBt
  have h3 : C⁻¹ / 4 / (Bt + 1) * Bt ≤ C⁻¹ / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hB1]
    nlinarith only [hCi, hB1, hBt, div_pos (inv_pos.2 hC) four_pos]
  linarith only [hle, h2, h3]

section Generic

variable {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

open scoped Matrix.Norms.L2Operator in
/-- **The weighted decay of the compressions of the `1`-form operator of record**: if
`∑ ℓ⁻² ‖v‖² ≤ C Re ⟨v, (G⁻¹ + E) v⟩` on the bonds of the torus for
`G⁻¹ + E = multiscaleOneFormOperator univ L k Ω U Q' Q a + E.submatrix val val`, the plaquettes of
`U` are within `κ₀ ℓ(p)⁻²` of `1`, the mass part `M = Qᴴ W Q - X (1 - R) Xᴴ + E` has
`𝒩_ν(ℓ M ℓ) ≤ m₀` and `t` is within the budget at `γ = C⁻¹`, then on the bonds of every set `S`
of sites `Δ₁(U) + M` is invertible and `|⟨g, T⁻¹ f⟩| ≤ 2 C e^{-D₀} ‖ℓ g‖ ‖ℓ f‖` for `f` on the
bonds based in `Z` and `g` on the bonds `b` with `D₀ ≤ t D(b, Z)`. -/
theorem isUnit_det_and_norm_star_dotProduct_inv_submatrix_le_of_le
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    {Q : Matrix (LevelBond univ L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ} {a : ℝ}
    {E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {C : ℝ}
    (h3 : ∀ v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
        C * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U Q' Q a +
          E.submatrix Subtype.val Subtype.val) *ᵥ v)))
    (hC : 0 < C) (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {ν m₀ : ℝ} (hν : 0 < ν)
    (hM : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        (Qᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q -
          (torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ) *
            (1 - multiscaleLandauProjection univ L k Ω U Q' a) *
            ((torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ))ᴴ + E) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m₀)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) (htν : t ≤ ν / 2)
    (hbud : 2 * Fintype.card ι * Real.exp 1 * t ^ 2 + 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t +
        t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₀ ≤ C⁻¹ / 4)
    (S : Finset (ι → ZMod n)) :
    IsUnit (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
        (Qᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q -
          (torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ) *
            (1 - multiscaleLandauProjection univ L k Ω U Q' a) *
            ((torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ))ᴴ + E))
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)).det ∧
    ∀ (Z : Finset (ι → ZMod n)) (hZ : Z.Nonempty) (D₀ : ℝ) (f g : BondOn S κ → ℂ),
      (∀ i, f i ≠ 0 → i.1.1.1 ∈ Z) →
      (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω Z hZ i.1.1.1) →
      ‖star g ⬝ᵥ ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
        (Qᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q -
          (torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ) *
            (1 - multiscaleLandauProjection univ L k Ω U Q' a) *
            ((torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ))ᴴ + E))
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ f)‖ ≤
        2 * C * Real.exp (-D₀) * (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) *
          √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)) := by
  have hId := submatrix_oneFormLaplacian_add_oneFormMass_eq U Q' Q a E
  have hB := inv_mul_sum_le_re_oneFormLaplacian_add_of_le h3 hC hId
  have hK : (0 : ℝ) < C⁻¹ := inv_pos.2 hC
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).1
    (isUnit_and_blockNorm_scale_inv_mul_inv_oneFormLaplacian_add_le_bondOn hB hK hgeom hadj hκ₀
      hU hν hM ht ht1 htν hbud S).1, fun Z hZ D₀ f g hf hg ↦ ?_⟩
  have h := norm_star_dotProduct_inv_oneFormLaplacian_add_le_bondOn hB hK hgeom hadj hκ₀ hU hν
    hM ht ht1 htν hbud hZ hf hg
  rwa [div_inv_eq_mul] at h

end Generic

section Domain

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The colour field `Ad W` in the coordinates of `b`. -/
local notation "𝒰" W =>
  fun l ↦ selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)

open scoped Matrix.Norms.L2Operator in
/-- THE PRINT'S HYPOTHESIS: (3.35) on the plaquettes of `S = Ω₀` only (T. Bałaban, CMP 99 (1985),
389, p. 396), with the readings of
`exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_le_of_mem`.

**The weighted decay of the Green function of the `1`-forms of `Ω₀`** (the first estimate of
(25.17) for `G = (Δ_a↾Ω₀)⁻¹`, read as the compression to the bonds of `S` of
`T = Δ₁(Ad U) + (Qᴴ W Q - X (1 - R) Xᴴ) + E_P` on the torus, `E_P = H_P - ½ Cᴴ C`): there are
`C, t > 0`, `ϱ₀`, `ε₁ > 0` and `ν₀`, bound before `N`, `K`, `k`, `Ω`, `o`, `ϱ`, `F`, `U`, `S`, such
that the compression is invertible and `|⟨g, T⁻¹ f⟩| ≤ C e^{-D₀} ‖ℓ g‖ ‖ℓ f‖` for `f` on the bonds
based in `Z` and `g` on the bonds `b` with `D₀ ≤ t D(b, Z)`. -/
theorem exists_isUnit_det_and_norm_star_dotProduct_inv_submatrix_le_of_mem [Nonempty ι]
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C t : ℝ, 0 < C ∧ 0 < t ∧ ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ QT : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (QT = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      IsUnit (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 U)) +
        torusDiffMatrix (𝒰 U) * (torusDiffMatrix (𝒰 U))ᴴ +
        (QTᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ×
            κ ↦ ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * QT -
          (torusDiffMatrix (𝒰 U)).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
            (1 - multiscaleLandauProjection univ L k Ω (𝒰 U)
              (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
              a) *
            ((torusDiffMatrix (𝒰 U)).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _))ᴴ +
          (torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U -
            ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
              covariantCurlMatrix (Pi.single · 1) (𝒰 U)))))
        (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)).det ∧
      ∀ (Z : Finset (ι → ZMod (towerSize L N K))) (hZ : Z.Nonempty) (D₀ : ℝ)
        (f g : BondOn S κ → ℂ), (∀ i, f i ≠ 0 → i.1.1.1 ∈ Z) →
        (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω Z hZ i.1.1.1) →
        ‖star g ⬝ᵥ
          ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 U)) +
        torusDiffMatrix (𝒰 U) * (torusDiffMatrix (𝒰 U))ᴴ +
        (QTᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ×
            κ ↦ ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * QT -
          (torusDiffMatrix (𝒰 U)).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
            (1 - multiscaleLandauProjection univ L k Ω (𝒰 U)
              (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
              a) *
            ((torusDiffMatrix (𝒰 U)).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _))ᴴ +
          (torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U -
            ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
              covariantCurlMatrix (Pi.single · 1) (𝒰 U)))))
        (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))⁻¹ *ᵥ f)‖ ≤
          C * Real.exp (-D₀) * (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) *
            √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)) := by
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨C₃, ϱ₃, ε₃, hC₃, hε₃, H3⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_univ_add_of_mem b τ htr hb (ι := ι)
      (κ := κ) hL ha
  obtain ⟨ν, m₀, ϱ₄, ε₄, ν₄, hν, hm₀, hε₄, H4⟩ :=
    exists_blockSchurNorm_scale_oneFormMass_add_le_of_mem b τ htr hb (ι := ι) (κ := κ) hL ha
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁ : ℝ, ε₁ = min ε₃ ε₄ := ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := by rw [hε₁def]; exact lt_min hε₃ hε₄
  have hε₁3 : ε₁ ≤ ε₃ := by rw [hε₁def]; exact min_le_left _ _
  have hε₁4 : ε₁ ≤ ε₄ := by rw [hε₁def]; exact min_le_right _ _
  obtain ⟨κ₀, hκ₀def⟩ : ∃ κ₀ : ℝ,
      κ₀ = (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * (ε₁ + 2) := ⟨_, rfl⟩
  have hκ₀ : 0 ≤ κ₀ := by rw [hκ₀def]; exact mul_nonneg hCad (by linarith)
  obtain ⟨t, ht0, ht1, htν, hbud⟩ :=
    exists_pos_combesThomas_rate_le (Fintype.card ι) L hC₃ hκ₀ hν hm₀
  refine ⟨2 * C₃, t, by positivity, ht0, max (max ϱ₃ ϱ₄) 2, ε₁, ν₄, hε₁,
    fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S hS hsepS hU QT hQT ↦ ?_⟩
  have hϱ3 : ϱ₃ ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ4 : ϱ₄ ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ1 : (1 : ℝ) < ϱ := by linarith only [(le_max_right (max ϱ₃ ϱ₄) 2).trans hϱ]
  have h3 := H3 N K hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ3 hsep F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε₁3 (sq_nonneg _))) QT hQT
  have hM := H4 N K hNν k Ω o hkK hgeom ho ho' ϱ hϱ4 hsep F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε₁4 (sq_nonneg _))) QT hQT
  have hS1 : ∀ x ∉ S, ∀ y ∈ Ω 1, 1 < torusDist x y := fun x hx y hy ↦
    lt_of_lt_of_le (by linarith only [hϱ1, hsepS x hx y hy]) (dist_le_torusDist x y)
  have hUall : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (𝒰 U) p :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2 := fun p ↦ by
    rw [hκ₀def]
    exact norm_plaquetteHolonomy_adjointColour_comp_sub_one_le b hτ hb
      (norm_plaquetteHolonomy_sub_one_le_add_two_of_mem hgeom.nested hS1
        (fun p hp ↦ exists_mem_pathLinks_not_mem_of_not_mem_filter hp) hε₁.le hU) p
  exact isUnit_det_and_norm_star_dotProduct_inv_submatrix_le_of_le h3 hC₃ hgeom
    (layer_add_single_le hgeom hsep hϱ1.le) hκ₀ hUall hν hM ht0.le ht1 htν hbud S

end Domain

/-- info:
'LatticeGauge.Multiscale.exists_pos_combesThomas_rate_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_pos_combesThomas_rate_le

/-- info:
'LatticeGauge.Multiscale.isUnit_det_and_norm_star_dotProduct_inv_submatrix_le_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.isUnit_det_and_norm_star_dotProduct_inv_submatrix_le_of_le

/-- info:
'LatticeGauge.Multiscale.exists_isUnit_det_and_norm_star_dotProduct_inv_submatrix_le_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_isUnit_det_and_norm_star_dotProduct_inv_submatrix_le_of_mem

end LatticeGauge.Multiscale
