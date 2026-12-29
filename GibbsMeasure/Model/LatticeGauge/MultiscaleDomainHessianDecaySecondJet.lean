/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenDecay
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerNewCoordHessianNear

/-!
# The Green function of the `1`-forms of a domain with the correction `Ξ`

T. Bałaban, CMP 99 (1985), 389: the operator of the domain `Ω₀` minus the correction `Ξ` of the
second jets of the rows ((3.134), (3.136), p. 422, read at the carrier's real coordinate
`towerNewCoord`), uniformly in the real multipliers of a small class, under (3.35) on `Ω₀` only.
The rows of level `0` have no second jet and the rows of positive level read only the plaquettes
near the positive layers (`TowerNewCoordHessianNear`), so `Ξ` is small in the form and in the
block Schur norm from the plaquettes of `Ω₀`.

* `exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_univ_add_sub_of_mem`: `T + E_P - Ξ` is
  coercive on the torus;
* `exists_blockSchurNorm_scale_oneFormMass_add_sub_le_of_mem`: its mass part has a block Schur
  norm at most `m₀ + m_Ξ B_φ`;
* `exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_sub_le_of_mem`: the first inequality
  of (3.46) for `(Δ_a↾Ω₀ - Ξ)⁻¹`, uniformly in the multiplier.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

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

/-- **The torus operator `T + E_P - Ξ` is coercive from the plaquettes of `S` only, uniformly in
the multiplier**: with the hypotheses of
`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_univ_add_of_mem` and a real multiplier
with `‖φ_c‖ ≤ B_φ L^{d j(c)} / L^{4 j(c)}`, `0 ≤ B_φ ≤ B_*`,
`∑ ℓ⁻² ‖v‖² ≤ C Re ⟨v, (T + E_P - Ξ) v⟩` on all bonds of the torus: the form of `Ξ` is at most
`L √#κ C_Ξ B_φ ∑ ℓ⁻² ‖v‖²` by its sup form
(`exists_norm_euclideanField_towerNewCoordHessian_mulVec_le_of_near`). -/
theorem exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_univ_add_sub_of_mem
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) :
    ∃ C Bs ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < C ∧ 0 < Bs ∧ 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N],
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
      ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) (Bφ : ℝ),
        0 ≤ Bφ → Bφ ≤ Bs → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
          ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
      ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
        Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
            fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily U
              (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                  ℝ) : ℂ)) →
      ∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          C * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω (𝒰 U)
              (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
              Q a +
            (torusHessianMatrixOn b τᵣ
                (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                  ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                    l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U -
              ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
                covariantCurlMatrix (Pi.single · 1) (𝒰 U)) - Ξ).submatrix Subtype.val
                Subtype.val) *ᵥ v)) := by
  obtain ⟨C, ϱ₃, ε₃, hC, hε₃, H3⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_univ_add_of_mem b τ htr hb (ι := ι)
      (κ := κ) hL ha
  obtain ⟨α₅, hα₅, CΞ, hCΞ, ν₅, H5⟩ :=
    exists_norm_euclideanField_towerNewCoordHessian_mulVec_le_of_near (ι := ι) b
      (by omega : 2 ≤ L)
  obtain ⟨α₆, hα₆, ν₆, H6⟩ :=
    exists_isHermitian_towerNewCoordHessian_of_near (ι := ι) b (by omega : 2 ≤ L)
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = L * √(Fintype.card κ) * CΞ := ⟨_, rfl⟩
  have hg : 0 ≤ g := by rw [hgdef]; exact mul_nonneg (by positivity) hCΞ
  have h2C0 : 0 < 2 * C := mul_pos two_pos hC
  obtain ⟨Bs, hBsdef⟩ : ∃ Bs : ℝ, Bs = (2 * C)⁻¹ / (g + 1) := ⟨_, rfl⟩
  have hBs : 0 < Bs := by rw [hBsdef]; exact div_pos (inv_pos.2 h2C0) (by linarith)
  have hgBs : g * Bs ≤ (2 * C)⁻¹ := by
    have h1 : 0 < g + 1 := by linarith
    have h2 : 0 < (2 * C)⁻¹ := inv_pos.2 h2C0
    rw [hBsdef, ← mul_div_assoc, div_le_iff₀ h1]
    linarith
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁ : ℝ, ε₁ = min ε₃ (min α₅ α₆) := ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := by rw [hε₁def]; exact lt_min hε₃ (lt_min hα₅ hα₆)
  have hε₁3 : ε₁ ≤ ε₃ := by rw [hε₁def]; exact min_le_left _ _
  have hε₁5 : ε₁ ≤ α₅ := by rw [hε₁def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε₁6 : ε₁ ≤ α₆ := by rw [hε₁def]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨2 * C, Bs, max ϱ₃ (max (2 * (2 * ((Fintype.card ι : ℝ) + 1) * L) * L)
      (((Fintype.card ι : ℝ) + 2) * L + 4)), ε₁, max ν₅ ν₆, h2C0, hBs, hε₁,
    fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S hS hsepS hU Q hQ φm Bφ hBφ
      hBφs hφ hreal Ξ hΞ v ↦ ?_⟩
  have hϱ3 : ϱ₃ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱR : 2 * (2 * ((Fintype.card ι : ℝ) + 1) * L) * L ≤ ϱ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱP : ((Fintype.card ι : ℝ) + 2) * L + 4 ≤ ϱ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hR0 : (0 : ℝ) ≤ 2 * ((Fintype.card ι : ℝ) + 1) * L := by positivity
  have e1 : (Fintype.card ι : ℝ) * L ≤ (Fintype.card ι : ℝ) * L * L :=
    le_mul_of_one_le_right (by positivity) hL1
  have e2 : (L : ℝ) ≤ L * L := le_mul_of_one_le_right (by positivity) hL1
  have e3 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) * L * L := by positivity
  have hϱ5 : 2 * ((Fintype.card ι : ℝ) + 2) * L ≤ ϱ := by linarith only [hϱR, e1, e2, e3]
  have hϱ6 : ((Fintype.card ι : ℝ) + 2) * L ≤ ϱ := by
    have h0 : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) + 2) * L := by positivity
    linarith only [hϱ5, h0]
  have hnear : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤
        ((Fintype.card ι : ℝ) + 2) * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2 := fun p hp ↦
    hU p (mem_filter.2 ⟨mem_univ _, fun l hl ↦
      Or.inl (mem_of_mem_pathLinks_of_near hgeom hsep hS hsepS hϱP hp hl)⟩)
  have h3 := H3 N K hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ3 hsep F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε₁3 (sq_nonneg _))) Q hQ v
  have hH : Ξ.IsHermitian := by
    rw [hΞ]
    exact H6 N K ((le_max_right _ _).trans hNν) hkK hgeom.nested hϱ6 hsep U ε₁ hε₁.le hε₁6
      le_rfl hnear φm hreal
  have hsup : ∀ (w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
      (x : (ι → ZMod (towerSize L N K)) × ι),
      ‖euclideanField (Ξ *ᵥ w) x‖ ≤ CΞ * Bφ / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod (towerSize L N K)) × ι // ((SimpleGraph.addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist y.1 x.1 : ℝ) ≤
            2 * ((Fintype.card ι : ℝ) + 1) * L * layerScale L k Ω x.1},
          ‖euclideanField w y.1‖ := by
    rw [hΞ]
    exact fun w x ↦ H5 N K ((le_max_left _ _).trans hNν) hkK hgeom.nested hϱ5 hsep U ε₁ hε₁.le
      hε₁5 le_rfl hnear φm Bφ hBφ hφ w x
  have hinj : Function.Injective (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K)))
      κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) := Subtype.val_injective
  have hS0 : 0 ≤ ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ by positivity
  have hcoef : L * √(Fintype.card κ) * (CΞ * Bφ) ≤ (2 * C)⁻¹ := by
    have h1 : L * √(Fintype.card κ) * (CΞ * Bφ) = g * Bφ := by rw [hgdef]; ring
    rw [h1]
    exact (mul_le_mul_of_nonneg_left hBφs hg).trans hgBs
  have hΞv := norm_star_dotProduct_mulVec_le_of_norm_euclideanField_mulVec_le_iSup
    hgeom.one_le hgeom.nested hsep hR0 hϱR (mul_nonneg hCΞ hBφ) Ξ hH hsup
    (Function.extend Subtype.val v 0)
  have hq : star v ⬝ᵥ (Ξ.submatrix Subtype.val Subtype.val *ᵥ v) =
      star (Function.extend Subtype.val v 0) ⬝ᵥ (Ξ *ᵥ Function.extend Subtype.val v 0) :=
    Matrix.star_dotProduct_submatrix_mulVec hinj Ξ v
  have hext : ∑ x : ((ι → ZMod (towerSize L N K)) × ι) × κ, (layerScale L k Ω x.1.1 ^ 2)⁻¹ *
      ‖Function.extend Subtype.val v 0 x‖ ^ 2 =
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 :=
    Matrix.sum_mul_norm_sq_extend hinj (fun x ↦ (layerScale L k Ω x.1.1 ^ 2)⁻¹) v
  rw [← hq, hext] at hΞv
  have hRe2 := (RCLike.re_le_norm _).trans (hΞv.trans (mul_le_mul_of_nonneg_right hcoef hS0))
  have hsplit : ∀ (T₀ : Matrix (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)
      (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ) ℂ)
      (E₀ Ξ₀ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
      (w : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ),
      RCLike.re (star w ⬝ᵥ ((T₀ + (E₀ - Ξ₀).submatrix Subtype.val Subtype.val) *ᵥ w)) =
        RCLike.re (star w ⬝ᵥ ((T₀ + E₀.submatrix Subtype.val Subtype.val) *ᵥ w)) -
          RCLike.re (star w ⬝ᵥ (Ξ₀.submatrix Subtype.val Subtype.val *ᵥ w)) := by
    intro T₀ E₀ Ξ₀ w
    rw [Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply, ← add_sub_assoc, sub_mulVec,
      dotProduct_sub, map_sub]
  rw [hsplit]
  have h2C : 2 * C * ((2 * C)⁻¹ * ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2) =
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 := by
    rw [← mul_assoc, mul_inv_cancel₀ h2C0.ne', one_mul]
  have h4 := (mul_le_mul_of_nonneg_left hRe2 h2C0.le).trans_eq h2C
  linarith only [h3, h4, hS0]

open scoped Matrix.Norms.L2Operator in
/-- **The mass part of `T + E_P - Ξ` from the plaquettes of `S` only**: with the rate and the bound
`m₀` of `exists_blockSchurNorm_scale_oneFormMass_add_le_of_mem` and a constant `m_Ξ`, for every
real multiplier with `‖φ_c‖ ≤ B_φ L^{d j(c)} / L^{4 j(c)}`, `B_φ ≥ 0`, the matrix
`Qᴴ W Q - X (1 - R) Xᴴ + E_P - Ξ` of the torus has `𝒩_ν(ℓ M ℓ) ≤ m₀ + m_Ξ B_φ` (the block Schur
norm of `ℓ Ξ ℓ` from its sup form,
`blockSchurNorm_scale_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup`). -/
theorem exists_blockSchurNorm_scale_oneFormMass_add_sub_le_of_mem [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ν m₀ mΞ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ν ∧ 0 ≤ m₀ ∧ 0 ≤ mΞ ∧ 0 < ε₁ ∧
    ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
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
      ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) (Bφ : ℝ),
        0 ≤ Bφ → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
          ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
      ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
        Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
            fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily U
              (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                  ℝ) : ℂ)) →
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
        (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω q.1.1)
        (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω q.1.1)
        (diagonal (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (layerScale L k Ω q.1.1 : ℂ)) *
          (Qᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q -
            (torusDiffMatrix (𝒰 U)).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
            (1 - multiscaleLandauProjection univ L k Ω (𝒰 U)
              (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a) *
            ((torusDiffMatrix (𝒰 U)).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _))ᴴ +
            (torusHessianMatrixOn b τᵣ
                (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                  ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                    l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U -
              ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
                covariantCurlMatrix (Pi.single · 1) (𝒰 U)) - Ξ)) *
          diagonal (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω q.1.1 : ℂ))) : ℝ) ≤ m₀ + mΞ * Bφ := by
  obtain ⟨ν, m₀, ϱ₄, ε₄, ν₄, hν, hm₀, hε₄, H4⟩ :=
    exists_blockSchurNorm_scale_oneFormMass_add_le_of_mem b τ htr hb (ι := ι) (κ := κ) hL ha
  obtain ⟨α₅, hα₅, CΞ, hCΞ, ν₅, H5⟩ :=
    exists_norm_euclideanField_towerNewCoordHessian_mulVec_le_of_near (ι := ι) b
      (by omega : 2 ≤ L)
  obtain ⟨α₆, hα₆, ν₆, H6⟩ :=
    exists_isHermitian_towerNewCoordHessian_of_near (ι := ι) b (by omega : 2 ≤ L)
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁ : ℝ, ε₁ = min ε₄ (min α₅ α₆) := ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := by rw [hε₁def]; exact lt_min hε₄ (lt_min hα₅ hα₆)
  have hε₁4 : ε₁ ≤ ε₄ := by rw [hε₁def]; exact min_le_left _ _
  have hε₁5 : ε₁ ≤ α₅ := by rw [hε₁def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε₁6 : ε₁ ≤ α₆ := by rw [hε₁def]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  refine ⟨ν, m₀, L * √(Fintype.card κ) * CΞ *
      Real.exp (2 * ν * (2 * ((Fintype.card ι : ℝ) + 1) * L * L + 2 * Fintype.card ι)) *
        layerSumConst (Fintype.card ι) L ν,
    max ϱ₄ (max (2 * (2 * ((Fintype.card ι : ℝ) + 1) * L) * L)
      (max (((Fintype.card ι : ℝ) + 2) * L + 4) (1 + 4 * Fintype.card ι * Real.log L / ν))),
    ε₁, max ν₄ (max ν₅ ν₆), hν, hm₀,
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hCΞ) (Real.exp_pos _).le) hκν, hε₁,
    fun N K _ hN k Ω o hkK hgeom ho ho' ϱ hϱ hsep F hF U S hS hsepS hU Q hQ φm Bφ hBφ hφ hreal Ξ
      hΞ ↦ ?_⟩
  have hϱ4 : ϱ₄ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱR : 2 * (2 * ((Fintype.card ι : ℝ) + 1) * L) * L ≤ ϱ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱP : ((Fintype.card ι : ℝ) + 2) * L + 4 ≤ ϱ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hϱ
  have hϱc : 1 + 4 * Fintype.card ι * Real.log L / ν ≤ ϱ :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hϱ
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hR0 : (0 : ℝ) ≤ 2 * ((Fintype.card ι : ℝ) + 1) * L := by positivity
  have e1 : (Fintype.card ι : ℝ) * L ≤ (Fintype.card ι : ℝ) * L * L :=
    le_mul_of_one_le_right (by positivity) hL1
  have e2 : (L : ℝ) ≤ L * L := le_mul_of_one_le_right (by positivity) hL1
  have e3 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) * L * L := by positivity
  have hϱ5 : 2 * ((Fintype.card ι : ℝ) + 2) * L ≤ ϱ := by linarith only [hϱR, e1, e2, e3]
  have hϱ6 : ((Fintype.card ι : ℝ) + 2) * L ≤ ϱ := by
    have h0 : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) + 2) * L := by positivity
    linarith only [hϱ5, h0]
  have hϱ1 : 1 < ϱ := by
    have h0 : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) + 2) * L := by positivity
    linarith only [hϱP, h0]
  have hcond : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) := by
    have h1 : 4 * Fintype.card ι * Real.log L / ν ≤ ϱ - 1 := by linarith only [hϱc]
    have h2 := (div_le_iff₀ hν).1 h1
    linarith only [h2]
  have hnear : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤
        ((Fintype.card ι : ℝ) + 2) * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2 := fun p hp ↦
    hU p (mem_filter.2 ⟨mem_univ _, fun l hl ↦
      Or.inl (mem_of_mem_pathLinks_of_near hgeom hsep hS hsepS hϱP hp hl)⟩)
  have hM := H4 N K ((le_max_left _ _).trans hN) k Ω o hkK hgeom ho ho' ϱ hϱ4 hsep F hF U S hS
    hsepS (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε₁4 (sq_nonneg _))) Q hQ
  have hH : (-Ξ).IsHermitian := by
    rw [hΞ]
    exact (H6 N K (((le_max_right _ _).trans (le_max_right _ _)).trans hN) hkK hgeom.nested hϱ6
      hsep U ε₁ hε₁.le hε₁6 le_rfl hnear φm hreal).neg
  have hsup : ∀ (w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
      (x : (ι → ZMod (towerSize L N K)) × ι),
      ‖euclideanField ((-Ξ) *ᵥ w) x‖ ≤ CΞ * Bφ / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod (towerSize L N K)) × ι // ((SimpleGraph.addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist y.1 x.1 : ℝ) ≤
            2 * ((Fintype.card ι : ℝ) + 1) * L * layerScale L k Ω x.1},
          ‖euclideanField w y.1‖ := by
    intro w x
    have e : euclideanField ((-Ξ) *ᵥ w) x = -euclideanField (Ξ *ᵥ w) x := by
      rw [Matrix.neg_mulVec]
      ext i
      rfl
    rw [e, norm_neg, hΞ]
    exact H5 N K (((le_max_left _ _).trans (le_max_right _ _)).trans hN) hkK hgeom.nested hϱ5
      hsep U ε₁ hε₁.le hε₁5 le_rfl hnear φm Bφ hBφ hφ w x
  have hΞB := blockSchurNorm_scale_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup hgeom hϱ1
    hsep hR0 hϱR (mul_nonneg hCΞ hBφ) hν hcond (-Ξ) hH hsup
  have key : ∀ (D X E Y : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (m₁ m₂ : ℝ),
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
        (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω q.1.1)
        (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω q.1.1)
        (D * (X + E) * D) : ℝ) ≤ m₁ →
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
        (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω q.1.1)
        (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω q.1.1)
        (D * (-Y) * D) : ℝ) ≤ m₂ →
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
        (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω q.1.1)
        (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω q.1.1)
        (D * (X + (E - Y)) * D) : ℝ) ≤ m₁ + m₂ := by
    intro D X E Y m₁ m₂ h1 h2
    rw [sub_eq_add_neg, ← add_assoc, Matrix.mul_add, Matrix.add_mul]
    refine (NNReal.coe_le_coe.2 (l2_blockSchurNorm_add_le _ _ _ _)).trans ?_
    rw [NNReal.coe_add]
    exact add_le_add h1 h2
  exact (key _ _ _ _ _ _ hM hΞB).trans_eq (by ring)

open scoped Matrix.Norms.L2Operator in
/-- THE PRINT'S HYPOTHESIS: (3.35) on the plaquettes of `S = Ω₀` only (T. Bałaban, CMP 99 (1985),
389, p. 396); `Sᶜ` farther than `ϱ` from `Ω₁`. READINGS, as in
`exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_le_of_mem`; `Ξ` the second jets of the
rows at the carrier's real coordinate `towerNewCoord` ((3.134), (3.136), p. 422), its multiplier
bounded by the premise `B_φ ≤ B_*` (the print bounds it from (3.36) and (3.133)).

**The Green function of the `1`-forms of `Ω₀` minus `Ξ` decays, uniformly in the multiplier,
from the regularity on `Ω₀` only**: there are `K₀, t > 0`, `B_* > 0`, `ϱ₀`, `ε₁ > 0` and `ν₀`,
bound before `N`, `K`, `k`, `Ω`, `o`, `ϱ`, `F`, `U`, `S`, `Q` and the multiplier, such that for
every real multiplier with `‖φ_c‖ ≤ B_φ L^{d j(c)} / L^{4 j(c)}`, `0 ≤ B_φ ≤ B_*`,
`Δ = (H_P - Ξ + D R Dᴴ + Qᴴ W Q)↾S` is invertible and the blocks of `ℓ⁻¹ Δ⁻¹ ℓ⁻¹` between the
cells of the corners `y`, `z` are at most `K₀ e^{-t D(y, z)}` whenever `‖U(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²`
on the plaquettes `p` of `P`. -/
theorem exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_sub_le_of_mem [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K₀ t : ℝ, 0 < K₀ ∧ 0 < t ∧ ∃ Bs ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < Bs ∧ 0 < ε₁ ∧
    ∀ (N K : ℕ) [NeZero N],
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
      ∀ Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) (Bφ : ℝ),
        0 ≤ Bφ → Bφ ≤ Bs → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
          ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
      ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
        Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
            fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily U
              (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                  ℝ) : ℂ)) →
      IsUnit ((torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U - Ξ +
            (torusDiffMatrix (𝒰 U)).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L k Ω (𝒰 U)
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 U)).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)) ∧
      ∀ y z : ι → ZMod (towerSize L N K), layerCorner L k Ω z = z →
        blockNorm (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
          (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
          (diagonal (fun i : BondOn S κ ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
            ((torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U - Ξ +
            (torusDiffMatrix (𝒰 U)).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L k Ω (𝒰 U)
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 U)).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))⁻¹ *
            diagonal (fun i : BondOn S κ ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
          K₀ * Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z)) := by
  obtain ⟨C, Bs, ϱ₃, ε₃, ν₃, hC, hBs, hε₃, H3⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_univ_add_sub_of_mem b τ htr hb
      (ι := ι) (κ := κ) hL ha
  obtain ⟨ν, mM, mΞ, ϱ₄, ε₄, ν₄, hν, hmM, hmΞ, hε₄, H4⟩ :=
    exists_blockSchurNorm_scale_oneFormMass_add_sub_le_of_mem b τ htr hb (ι := ι) (κ := κ) hL
      ha
  obtain ⟨K₀, t, hK₀, ht, ϱ₀, ε₀, hε₀, HA⟩ :=
    exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_sub_le_of_bounds b τ htr hb
      (ι := ι) (κ := κ) hL ha hC hν (add_nonneg hmM (mul_nonneg hmΞ hBs.le))
  refine ⟨K₀, t, hK₀, ht, Bs, max ϱ₀ (max ϱ₃ ϱ₄), min ε₀ (min ε₃ ε₄), max ν₃ ν₄, hBs,
    lt_min hε₀ (lt_min hε₃ hε₄),
    fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S hS hsepS hU Q hQ φm Bφ hBφ
      hBφs hφ hreal Ξ hΞ ↦ ?_⟩
  have hϱ0 : ϱ₀ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ3 : ϱ₃ ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱ4 : ϱ₄ ≤ ϱ := ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ
  have hε0 : min ε₀ (min ε₃ ε₄) ≤ ε₀ := min_le_left _ _
  have hε3 : min ε₀ (min ε₃ ε₄) ≤ ε₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hε4 : min ε₀ (min ε₃ ε₄) ≤ ε₄ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨QT, hQT⟩ : ∃ QT : Matrix
      (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      QT = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) := ⟨_, rfl⟩
  have h3 := H3 N K hN hN2 ((le_max_left _ _).trans hNν) k Ω o hkK hgeom h4L ho ho' ϱ hϱ3 hsep F
    hF U S hS hsepS (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε3 (sq_nonneg _)))
    QT hQT φm Bφ hBφ hBφs hφ hreal Ξ hΞ
  have hmle : mM + mΞ * Bφ ≤ mM + mΞ * Bs :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hBφs hmΞ)
  have hM := (H4 N K ((le_max_right _ _).trans hNν) k Ω o hkK hgeom ho ho' ϱ hϱ4 hsep F hF U S hS
    hsepS (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε4 (sq_nonneg _))) QT hQT
    φm Bφ hBφ hφ hreal Ξ hΞ).trans hmle
  exact HA N K k Ω o hkK hgeom ho ho' ϱ hϱ0 hsep F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε0 (sq_nonneg _))) Q hQ QT hQT Ξ
    h3 hM

end Domain

/-- info:
'LatticeGauge.Multiscale.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_univ_add_sub_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_univ_add_sub_of_mem

/-- info:
'LatticeGauge.Multiscale.exists_blockSchurNorm_scale_oneFormMass_add_sub_le_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_blockSchurNorm_scale_oneFormMass_add_sub_le_of_mem

/-- info:
'LatticeGauge.Multiscale.exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_sub_le_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_sub_le_of_mem

end LatticeGauge.Multiscale
