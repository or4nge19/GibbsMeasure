/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundHessianDecay
public import GibbsMeasure.Model.LatticeGauge.BlockSumAverage
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandau

/-!
# Native zero-step averages and the Landau projection

Research reconstruction rs58 (1.2), (1.16). The normalized corrected bond
average is the identity at the finest level. At depth zero every site is its own
cell, and the actual Dirichlet Landau projection vanishes on every support.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder InnerProductSpace

namespace LatticeGauge.Multiscale

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {n : ℕ} [NeZero n] (L : ℕ) (Ω : ℕ → Finset (ι → ZMod n))

omit [DecidableEq ι] in
/-- At zero depth the native cell corner is the site itself. -/
theorem layerCorner_zero (x : ι → ZMod n) : layerCorner L 0 Ω x = x := by
  have h : layer 0 Ω x = 0 := Nat.eq_zero_of_le_zero (layer_le 0 Ω x)
  ext μ
  simp [layerCorner, h, blockCorner]

/-- At zero depth the scalar Dirichlet operator is the covariant Laplacian plus
its actual positive mass, independently of the shape of the support. -/
theorem multiscaleOperatorOn_zero
    (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (a : ℝ) :
    multiscaleOperatorOn S L 0 Ω U 1 a = laplacianOn S U + (a : ℂ) • 1 := by
  have hscale (x : ι → ZMod n) : layerScale L 0 Ω x = 1 := by
    have h : layer 0 Ω x = 0 := Nat.eq_zero_of_le_zero (layer_le 0 Ω x)
    simp [layerScale, h]
  have hweight : cellWeight L 0 Ω a = fun _ ↦ a := by
    funext x
    simp [cellWeight, hscale]
  simp only [multiscaleOperatorOn, multiscaleOperator, multiscaleOperatorW, hweight,
    conjTranspose_one, Matrix.one_mul, Matrix.mul_one, submatrix_add, laplacianOn]
  ext i j
  simp [Matrix.one_apply, Matrix.diagonal_apply, Subtype.ext_iff]

/-- The native scalar inverse exists at zero depth on every support, for every
unitary background; no curvature bound is required for this identification. -/
theorem isUnit_multiscaleOperatorOn_zero
    (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {a : ℝ} (ha : 0 < a) : IsUnit (multiscaleOperatorOn S L 0 Ω U 1 a) := by
  rw [multiscaleOperatorOn_zero, laplacianOn_eq_conjTranspose_mul]
  exact (Matrix.PosDef.posSemidef_add (posSemidef_conjTranspose_mul_self _)
    (PosDef.one.smul (show (0 : ℂ) < a by exact_mod_cast ha))).isUnit

/-- The actual site-average Landau projection vanishes at zero depth on every
Dirichlet support. The average is the native identity and the scalar inverse is
constructed from its positive mass. -/
theorem multiscaleLandauProjection_zero
    (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {a : ℝ} (ha : 0 < a) : multiscaleLandauProjection S L 0 Ω U 1 a = 0 := by
  let T := {x : (ι → ZMod n) × κ // x.1 ∈ S}
  let e : CornerIndex L 0 Ω S κ ≃ T :=
    { toFun := fun x ↦ ⟨x.1, x.2.2⟩
      invFun := fun x ↦ ⟨x.1, layerCorner_zero L Ω x.1.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let B := multiscaleOperatorOn S L 0 Ω U 1 a
  let G := B⁻¹
  have hG : IsUnit G := Matrix.isUnit_nonsing_inv_iff.2
    (isUnit_multiscaleOperatorOn_zero L Ω S U ha)
  have hA : averageOn S L 0 Ω (1 : Matrix ((ι → ZMod n) × κ) _ ℂ) =
      (1 : Matrix T T ℂ).submatrix e id := by
    ext x y
    simp [averageOn, e, Matrix.one_apply, Subtype.ext_iff]
  have hX : G * (averageOn S L 0 Ω (1 : Matrix ((ι → ZMod n) × κ) _ ℂ))ᴴ =
      G.submatrix id e := by
    rw [hA, conjTranspose_submatrix, conjTranspose_one]
    simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] using
      (mul_submatrix_one (Equiv.refl T) e G)
  have hGram : (G.submatrix id e)ᴴ * G.submatrix id e = (Gᴴ * G).submatrix e e := by
    rw [conjTranspose_submatrix]
    simpa only [Equiv.coe_refl] using
      (submatrix_mul_equiv Gᴴ G e (Equiv.refl T) e)
  rw [multiscaleLandauProjection_eq]
  change 1 - (G * (averageOn S L 0 Ω 1)ᴴ) *
    ((G * (averageOn S L 0 Ω 1)ᴴ)ᴴ * (G * (averageOn S L 0 Ω 1)ᴴ))⁻¹ *
    (G * (averageOn S L 0 Ω 1)ᴴ)ᴴ = 0
  rw [hX, hGram, inv_submatrix_equiv, conjTranspose_submatrix,
    submatrix_mul_equiv _ _ id e e, submatrix_mul_equiv _ _ id e id,
    submatrix_id_id, mul_inv_mul_conjTranspose_eq_one_of_isUnit hG, sub_self]

end LatticeGauge.Multiscale

namespace LatticeGauge

open Classical in
/-- Research reconstruction rs58 (1.16): the identity lifts the actual zero-step
corrected bond mean, with the printed energy constant `a + 16d`. All supports,
periodic volumes and positive physical meshes are allowed. -/
theorem exists_dirichlet_backgroundHessian_identity_lift
    {ι κ A : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype κ]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {n L : ℕ} [NeZero n] [NeZero L]
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (W : LatticeLink (ι → ZMod (towerSize L n 0)) ι → unitary A)
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a * b) = τ (b * a))
    (b : κ → selfAdjoint A)
    (hb : ∀ i j, (τ ((b i : A) * b j)).re = if i = j then 1 else 0)
    (S : Set (ι → ZMod (towerSize L n 0))) {a ε : ℝ} (ha : 0 < a) (hε : 0 ≤ ε)
    (hε₁ : ε ≤ min 1 (a / (16 * Fintype.card ι)))
    (hW : ∀ p : LatticePlaquette (ι → ZMod (towerSize L n 0)) ι, p.Meets (Pi.single · 1) S →
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ ε) :
    let s := Finset.univ.filter fun l : LatticeLink (ι → ZMod (towerSize L n 0)) ι ↦
      l.Meets (Pi.single · 1) S
    let τℝ := Complex.reCLM.comp
      ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ).restrictScalars ℝ)
    ∃ φ : EuclideanSpace ℝ (s × κ) →L[ℝ]
        (LatticeLink (ι → ZMod (towerSize L n 0)) ι → selfAdjoint A),
      (∀ u l, φ u l = if h : l ∈ s then ∑ i, u (⟨l, h⟩, i) • b i else 0) ∧
      (∀ u, towerBlockSumAverageNormalized (L := L) (N := n) (K := 0) F W 0 (φ u) = φ u) ∧
      let K := backgroundHessianOp (Pi.single · 1) W τℝ Finset.univ φ + a • 1
      ∀ η : ℝ, 0 < η → ∀ z,
        η ^ Fintype.card ι * ⟪(η ^ (-2 : ℤ) • K) (η • z), η • z⟫_ℝ ≤
          (a + 16 * Fintype.card ι) * (η ^ Fintype.card ι * ‖z‖ ^ 2) := by
  intro s τℝ
  obtain ⟨φ, hφ, -, hform, -, -, -⟩ :=
    exists_dirichlet_backgroundHessianOp_add_mass_spec (Pi.single · 1) W τ htr b hb S
      ha hε hε₁ hW
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro u l
    by_cases hl : l ∈ s
    · dsimp only [s] at hl
      simpa only [s, dite_eq_left hl] using hφ u l
    · dsimp only [s] at hl
      simpa only [s, dite_eq_right hl] using hφ u l
  · intro u
    rw [towerBlockSumAverageNormalized_self, LinearMap.id_apply]
  · dsimp only
    intro η hη z
    have hcancel : η ^ (-2 : ℤ) * η * η = 1 := by
      simp only [_root_.zpow_neg, zpow_ofNat]
      field_simp
    have h := mul_le_mul_of_nonneg_left (hform z).2 (pow_nonneg hη.le (Fintype.card ι))
    calc
      _ = η ^ Fintype.card ι *
          ⟪(backgroundHessianOp (Pi.single · 1) W τℝ Finset.univ φ + a • 1) z, z⟫_ℝ := by
        simp only [_root_.smul_apply, map_smul, inner_smul_left, inner_smul_right,
          starRingEnd_apply, star_trivial]
        calc
          _ = (η ^ (-2 : ℤ) * η * η) * (η ^ Fintype.card ι *
              ⟪(backgroundHessianOp (Pi.single · 1) W τℝ Finset.univ φ + a • 1) z, z⟫_ℝ) :=
            by ring
          _ = _ := by rw [hcancel, one_mul]
      _ ≤ _ := by simpa only [mul_assoc, mul_left_comm, mul_comm] using h

end LatticeGauge
