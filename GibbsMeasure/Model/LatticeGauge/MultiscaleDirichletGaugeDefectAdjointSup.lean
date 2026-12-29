/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletGaugeDefectSup
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameDivergenceValue

/-!
# The adjoint gauge defect with Dirichlet conditions in weighted sup norms

T. Bałaban, CMP 99 (1985), 389, pp. 417–419, on `S = Ω₀` with Dirichlet conditions: the adjoint
`𝒲_Sᴴ = R_S G′_S ((H - Ξ)_S D_S)ᴴ` of the gauge defect, for a Hermitian `Ξ`, sends the weighted
sup space `X_q` of `1`-forms on the links with an end point in `S` (read through the extension by
zero) to the space `Y_{q-1}` of site fields of `S`. By
`submatrix_mul_torusDiffMatrix_submatrix_bondOn_eq` it is `R_S G′_S` applied to the restriction to
`S` of `((H - Ξ) D)ᴴ` of the extension by zero, so it splits as `R_S G′_S (H D)ᴴ - R_S G′_S Dᴴ Ξ`.

## Main statements

* `Multiscale.conjTranspose_submatrix_bondOn_mulVec_apply`: `(M_{S, S})ᴴ v = (Mᴴ v)|_S` for the
  extension by zero of `v`.
* `Multiscale.norm_euclideanField_extend_projection_conjTranspose_le_of_cells_adjacent`:
  `R_S G′ Kᴴ : X_q → Y_{q-1}` at one geometry.
* `Multiscale.norm_euclideanField_extend_projection_inv_conjTranspose_mulVec_le_of_cells`:
  `R_S G′ Dᴴ : X_q → Y_{q+1}` at one geometry.
* `Multiscale.norm_euclideanField_extend_gaugeDefect_on_conjTranspose_le_of_cells`: `𝒲_Sᴴ` at one
  geometry.
* `IsUniformAveragingFrame.exists_norm_extend_gaugeDefect_on_conjTranspose_zpow_le`: `𝒲_Sᴴ` with
  the norm `C ε_J + C_Ξ e` for every uniformly averaging frame family of the adjoint
  representation.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

omit [DecidableEq κ] in
/-- `(M_{S, S})ᴴ v = (Mᴴ v)|_S` for a matrix `M` from the site fields to the `1`-forms, `M_{S, S}`
its restriction to the links with an end point in `S` and the sites of `S`, and `v` extended by
zero. -/
theorem conjTranspose_submatrix_bondOn_mulVec_apply (S : Finset (ι → ZMod n))
    (M : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ) (v : BondOn S κ → ℂ)
    (y : {x : (ι → ZMod n) × κ // x.1 ∈ S}) :
    ((M.submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ *ᵥ v) y =
      (Mᴴ *ᵥ Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) v 0) y.1 := by
  rw [conjTranspose_submatrix]
  simp only [mulVec, dotProduct, submatrix_apply]
  exact (Matrix.sum_extend_zero Subtype.val_injective v (fun j w ↦ Mᴴ y.1 j * w)
    fun _ ↦ mul_zero _).symm

/-- **The adjoint gauge defect `R_S G′ Kᴴ : X_q → Y_{q-1}`, `R_S` on a domain, at one geometry**
(the form of `norm_euclideanField_projection_conjTranspose_le_of_cells_adjacent` for a matrix
`R_S` on the fields of `S`, read through the extension by zero): with the constants of the torus.
-/
theorem norm_euclideanField_extend_projection_conjTranspose_le_of_cells_adjacent
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (S : Finset (ι → ZMod n))
    (G' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) {B₁ δ' : ℝ} (hB₁ : 0 ≤ B₁)
    (hG : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ x : ι → ZMod n,
      ‖euclideanField (G' *ᵥ f) x‖ ≤ B₁ * layerScale L k Ω x ^ 2 *
        Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
          m₀)
    (K : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ) {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (hK : ∀ j y, layerScale L k Ω j.1.1 * layerScale L k Ω y.1 ^ 2 * ‖K j y‖ ≤
      E₀ * ((if j.1.1 = y.1 then 1 else 0) +
        (if j.1.1 + Pi.single j.1.2 1 = y.1 then 1 else 0)))
    (R : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)
    (q : ℤ) {lam lam₀ b CP : ℝ} (hlam : 0 ≤ lam) (hlam₀ : lam ≤ lam₀) (hb : 0 < b)
    (hrate : ((q - 3).natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - b) * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1)) (c₀ : ι → ZMod n)
    (hP : ∀ (t : (ι → ZMod n) × κ → ℂ) (A' : ℝ), (∀ y, ‖euclideanField t y‖ ≤
      A' * layerScale L k Ω y ^ (q - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
      ∀ y, ‖euclideanField (Function.extend Subtype.val
        ((1 - R) *ᵥ fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ t z.1) 0) y‖ ≤
          CP * A' * layerScale L k Ω y ^ (q - 1) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (a : ((ι → ZMod n) × ι) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ l : (ι → ZMod n) × ι, ‖euclideanField a l‖ ≤
      A * layerScale L k Ω l.1 ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀)))
    (z : ι → ZMod n) :
    ‖euclideanField (Function.extend Subtype.val
      (R *ᵥ fun y : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ (G' *ᵥ (Kᴴ *ᵥ a)) y.1) 0) z‖ ≤
      (1 + CP) * (B₁ * (L : ℝ) ^ (q - 3).natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b) *
        (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ (q - 1).natAbs *
          Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam₀)) * A *
        layerScale L k Ω z ^ (q - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)) := by
  obtain ⟨CK, hCK⟩ : ∃ CK : ℝ, CK = B₁ * (L : ℝ) ^ (q - 3).natAbs *
      Real.exp ((2 * lam₀ + b) * Fintype.card ι) * layerSumConst (Fintype.card ι) L b *
      (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ (q - 1).natAbs *
        Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam₀)) := ⟨_, rfl⟩
  have hP1 : ∀ (t : (ι → ZMod n) × κ → ℂ) (A' : ℝ), (∀ y, ‖euclideanField t y‖ ≤
      A' * layerScale L k Ω y ^ (q - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
      ∀ y, ‖euclideanField (fun w : (ι → ZMod n) × κ ↦
        ((1 - 1 : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
          {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ) *ᵥ
            fun z ↦ t z.1) ⟨w, mem_univ _⟩) y‖ ≤
          0 * A' * layerScale L k Ω y ^ (q - 1) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := fun t A' _ y ↦ by
    have h0 : euclideanField (fun w : (ι → ZMod n) × κ ↦
        ((1 - 1 : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
          {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ) *ᵥ
            fun z ↦ t z.1) ⟨w, mem_univ _⟩) y = 0 := by
      ext i
      simp [euclideanField]
    rw [h0, norm_zero, zero_mul, zero_mul, zero_mul]
  have hv : ∀ y, ‖euclideanField (G' *ᵥ (Kᴴ *ᵥ a)) y‖ ≤ CK * A *
      (layerScale L k Ω y ^ (q - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) := by
    intro y
    have h := norm_euclideanField_projection_conjTranspose_le_of_cells_adjacent hgeom hϱ hsep G'
      hB₁ hG K hE₀ hK 1 q hlam hlam₀ hb le_rfl hrate hsum c₀ hP1 a hA ha y
    rw [one_mulVec] at h
    refine h.trans_eq ?_
    rw [hCK]
    ring
  have hPv := hP _ (CK * A) fun y ↦ (hv y).trans_eq (mul_assoc _ _ _).symm
  refine (norm_euclideanField_extend_mulVec_restrict_le S R (G' *ᵥ (Kᴴ *ᵥ a))
    (fun y ↦ layerScale L k Ω y ^ (q - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    hv (fun y ↦ (hPv y).trans_eq (mul_assoc _ _ _)) z).trans_eq ?_
  rw [hCK]
  ring

/-- **`R_S G′ Dᴴ : X_q → Y_{q+1}`, `R_S` on a domain, at one geometry** (the form of
`norm_euclideanField_inv_conjTranspose_mulVec_le_of_cells` with the matrix `R_S` on the fields of
`S` read through the extension by zero), with the bound `1 - R_S : Y_{q+1} → Y_{q+1}` at the norm
`C_P`. -/
theorem norm_euclideanField_extend_projection_inv_conjTranspose_mulVec_le_of_cells
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (S : Finset (ι → ZMod n)) (Dm : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ)
    (G' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) {B₁ δ : ℝ} (hB₁ : 0 ≤ B₁)
    (hD : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c)
      (J : ((ι → ZMod n) × ι) × κ → ℂ) (m₀ : ℝ),
      (∀ l, J l ≠ 0 → layerCorner L k Ω l.1.1 = c) → (∀ l, ‖euclideanField J l‖ ≤ m₀) →
      ∀ x, ‖euclideanField (G' *ᵥ (Dmᴴ *ᵥ J)) x‖ ≤ B₁ * layerScale L k Ω x *
        Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
          m₀)
    (R : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)
    (q : ℤ) {lam b CP : ℝ} (hlam : 0 ≤ lam) (hb : 0 < b)
    (hrate : (q.natAbs : ℝ) * Real.log L ≤ (δ - lam - b) * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1)) (c₀ : ι → ZMod n)
    (hP : ∀ (t : (ι → ZMod n) × κ → ℂ) (A' : ℝ), (∀ y, ‖euclideanField t y‖ ≤
      A' * layerScale L k Ω y ^ (q + 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
      ∀ y, ‖euclideanField (Function.extend Subtype.val
        ((1 - R) *ᵥ fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ t z.1) 0) y‖ ≤
          CP * A' * layerScale L k Ω y ^ (q + 1) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (J : ((ι → ZMod n) × ι) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hJ : ∀ l : (ι → ZMod n) × ι, ‖euclideanField J l‖ ≤
      A * layerScale L k Ω l.1 ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀)))
    (x : ι → ZMod n) :
    ‖euclideanField (Function.extend Subtype.val
      (R *ᵥ fun y : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ (G' *ᵥ (Dmᴴ *ᵥ J)) y.1) 0) x‖ ≤
      (1 + CP) * (B₁ * (L : ℝ) ^ q.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b * (√(Fintype.card ι) * A)) *
          layerScale L k Ω x ^ (q + 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  have hv : ∀ y, ‖euclideanField (G' *ᵥ (Dmᴴ *ᵥ J)) y‖ ≤
      B₁ * (L : ℝ) ^ q.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b * (√(Fintype.card ι) * A) *
          (layerScale L k Ω y ^ (q + 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) :=
    fun y ↦ (norm_euclideanField_inv_conjTranspose_mulVec_le_of_cells hgeom hϱ hsep Dm G' hB₁
      hD q hlam hb hrate hsum c₀ J hA hJ y).trans_eq (mul_assoc _ _ _)
  exact (norm_euclideanField_extend_mulVec_restrict_le S R (G' *ᵥ (Dmᴴ *ᵥ J))
    (fun y ↦ layerScale L k Ω y ^ (q + 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    hv (fun y ↦ (hP _ _ (fun y' ↦ (hv y').trans_eq (mul_assoc _ _ _).symm) y).trans_eq
      (mul_assoc _ _ _)) x).trans_eq (mul_assoc _ _ _).symm

/-- **The adjoint gauge defect with Dirichlet conditions, `𝒲_Sᴴ = R_S G′_S ((H - Ξ)_S D_S)ᴴ`, at
one geometry** (CMP 99 (1985), 389, pp. 417–419, on `Ω₀ = S`): for a Hermitian `Ξ` in the sup form
with `e` and radius `r`, under the Dirichlet cell bounds of `G′_S` and of `G′_S Dᴴ`, the entry shape
of `H D` with `E₀` and the bound of `1 - R_S` on `Y_{q-1}` at the norm `C_P`, a `1`-form `a` on the
links of `S` of size `A ℓ^q e^{-λ D(·, c₀)}` (extended by zero) is sent to a site field of `S` with
`‖(𝒲_Sᴴ a)(z)‖ ≤ (1 + C_P) (C_G C_K E₀ + C_D L^{|q|} e^{λ₀ r L} e) A ℓ(z)^{q-1} e^{-λ D(z, c₀)}`.
The proof splits `((H - Ξ) D)ᴴ = (H D)ᴴ - Dᴴ Ξ`. -/
theorem norm_euclideanField_extend_gaugeDefect_on_conjTranspose_le_of_cells [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) {B₁ δ' Bc δ : ℝ}
    (hB₁ : 0 ≤ B₁) (hBc : 0 ≤ Bc) (hδ : 0 < δ) (hδ' : 0 < δ')
    (hG : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ x : ι → ZMod n,
      ‖euclideanField (dirichletSolution S L k Ω U Q a f) x‖ ≤
          B₁ * layerScale L k Ω x ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
              m₀ ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ dirichletSolution S L k Ω U Q a f)
          (x, μ)‖ ≤
        B₁ * layerScale L k Ω x *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀)
    (hGD : ∀ (c : ι → ZMod n) (hC : (univ.filter fun z ↦ layerCorner L k Ω z = c).Nonempty)
      (J : ((ι → ZMod n) × ι) × κ → ℂ) (H : ℝ), 0 ≤ H →
      (∀ b, J b ≠ 0 → layerCorner L k Ω b.1.1 = c) → (∀ b, ‖euclideanField J b‖ ≤ H) →
      ∀ x : ι → ZMod n,
        ‖euclideanField (Function.extend Subtype.val
          (((multiscaleOperatorW U Q (cellWeight L k Ω a)).submatrix Subtype.val Subtype.val :
            Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
            (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) x‖ ≤
          Bc * layerScale L k Ω x *
            Real.exp (-(δ * infLayerDist L k Ω (univ.filter fun z ↦ layerCorner L k Ω z = c) hC
              x)) * H)
    (Hs Ξ : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) (hΞh : Ξ.IsHermitian)
    {E₀ e r : ℝ} (hE₀ : 0 ≤ E₀) (he : 0 ≤ e) (hr : 0 ≤ r) (hϱr : 2 * r * L ≤ ϱ)
    (hK : ∀ j y, layerScale L k Ω j.1.1 * layerScale L k Ω y.1 ^ 2 *
      ‖(Hs * torusDiffMatrix U) j y‖ ≤ E₀ * ((if j.1.1 = y.1 then 1 else 0) +
        (if j.1.1 + Pi.single j.1.2 1 = y.1 then 1 else 0)))
    (hΞ : ∀ (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι),
      ‖euclideanField (Ξ *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod n) × ι // ((𝕋).dist y.1 x.1 : ℝ) ≤ r * layerScale L k Ω x.1},
          ‖euclideanField v y.1‖)
    (q : ℤ) {lam lam₀ CP : ℝ} (hlam : 0 ≤ lam) (hlam₀ : lam ≤ lam₀) (hCP : 0 ≤ CP)
    (hrateK : ((q - 3).natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - δ' / 4) * (ϱ - 1))
    (hsumK : 2 * Fintype.card ι * Real.log L ≤ δ' / 4 / 2 * (ϱ - 1))
    (hrateD : ((q - 2).natAbs : ℝ) * Real.log L ≤ (δ - lam₀ - δ / 4) * (ϱ - 1))
    (hsumD : 2 * Fintype.card ι * Real.log L ≤ δ / 4 / 2 * (ϱ - 1)) (c₀ : ι → ZMod n)
    (hP : ∀ (t : (ι → ZMod n) × κ → ℂ) (A' : ℝ), (∀ y, ‖euclideanField t y‖ ≤
      A' * layerScale L k Ω y ^ (q - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
      ∀ y, ‖euclideanField (Function.extend Subtype.val
        ((1 - multiscaleLandauProjection S L k Ω U Q a) *ᵥ
          fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ t z.1) 0) y‖ ≤
          CP * A' * layerScale L k Ω y ^ (q - 1) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (a' : BondOn S κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (ha' : ∀ l : (ι → ZMod n) × ι, ‖euclideanField
      (Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) a' 0) l‖ ≤
        A * layerScale L k Ω l.1 ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀)))
    (z : ι → ZMod n) :
    ‖euclideanField (Function.extend
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
      (multiscaleLandauProjection S L k Ω U Q a *ᵥ
        ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
          (((Hs - Ξ).submatrix (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
            (torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → _)
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _))ᴴ *ᵥ a'))) 0) z‖ ≤
      (1 + CP) * (B₁ * (L : ℝ) ^ (q - 3).natAbs *
          Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) *
            layerSumConst (Fintype.card ι) L (δ' / 4) *
          (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ (q - 1).natAbs *
            Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam₀)) +
        Bc * (L : ℝ) ^ (q - 2).natAbs * Real.exp ((2 * lam₀ + δ / 4) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L (δ / 4) * √(Fintype.card ι) *
          ((L : ℝ) ^ q.natAbs * Real.exp (lam₀ * (r * L))) * e) * A *
        layerScale L k Ω z ^ (q - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)) := by
  have hL1 : 1 ≤ L := hgeom.one_le
  have hS₁ := layerSumConst_nonneg (Fintype.card ι) L (δ' / 4)
  have hS₂ := layerSumConst_nonneg (Fintype.card ι) L (δ / 4)
  have hz := layerScale_pos (k := k) (Ω := Ω) hL1 z
  obtain ⟨Gm, hGm⟩ : ∃ Gm : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ,
      ∀ g, Gm *ᵥ g = dirichletSolution S L k Ω U Q a g :=
    ⟨LinearMap.toMatrix' (Function.ExtendByZero.linearMap ℂ ℂ
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) ∘ₗ
      ((multiscaleOperatorOn S L k Ω U Q a)⁻¹).mulVecLin ∘ₗ
        LinearMap.funLeft ℂ ℂ
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)),
      fun g ↦ LinearMap.toMatrix'_mulVec _ g⟩
  have hG1 : ∀ f : (ι → ZMod n) × κ → ℂ,
      (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
          (fun y : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ f y.1) =
        fun y ↦ (Gm *ᵥ f) y.1 := fun f ↦ by
    funext y
    rw [hGm, dirichletSolution, Subtype.val_injective.extend_apply]
  obtain ⟨v, hv⟩ : ∃ v : ((ι → ZMod n) × ι) × κ → ℂ,
      v = Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) a' 0 := ⟨_, rfl⟩
  have hav : ∀ l : (ι → ZMod n) × ι, ‖euclideanField v l‖ ≤
      A * layerScale L k Ω l.1 ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀)) := by
    rw [hv]
    exact ha'
  have hid : (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
      (((Hs - Ξ).submatrix (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
        (torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → _)
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _))ᴴ *ᵥ a') =
      (fun y : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
        (Gm *ᵥ ((Hs * torusDiffMatrix U)ᴴ *ᵥ v)) y.1) -
      fun y ↦ (Gm *ᵥ ((torusDiffMatrix U)ᴴ *ᵥ (Ξ *ᵥ v))) y.1 := by
    rw [submatrix_mul_torusDiffMatrix_submatrix_bondOn_eq]
    have h1 : (((Hs - Ξ) * torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → _)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _))ᴴ *ᵥ a' =
        fun y ↦ (((Hs - Ξ) * torusDiffMatrix U)ᴴ *ᵥ v) y.1 := by
      funext y
      rw [hv]
      exact conjTranspose_submatrix_bondOn_mulVec_apply S _ a' y
    have h2 : ((Hs - Ξ) * torusDiffMatrix U)ᴴ *ᵥ v =
        (Hs * torusDiffMatrix U)ᴴ *ᵥ v - (torusDiffMatrix U)ᴴ *ᵥ (Ξ *ᵥ v) := by
      rw [Matrix.sub_mul, conjTranspose_sub, Matrix.sub_mulVec,
        conjTranspose_mul Ξ (torusDiffMatrix U), hΞh.eq, ← mulVec_mulVec]
    rw [h1, h2, ← hG1 ((Hs * torusDiffMatrix U)ᴴ *ᵥ v),
      ← hG1 ((torusDiffMatrix U)ᴴ *ᵥ (Ξ *ᵥ v))]
    exact mulVec_sub _ _ _
  have hext : ∀ w₁ w₂ : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ,
      euclideanField (Function.extend
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) (w₁ - w₂) 0) z =
        euclideanField (Function.extend Subtype.val w₁ 0) z -
          euclideanField (Function.extend Subtype.val w₂ 0) z := fun w₁ w₂ ↦ by
    rw [show Function.extend
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) (w₁ - w₂) 0 =
        Function.extend Subtype.val w₁ 0 - Function.extend Subtype.val w₂ 0 from
      map_sub (Function.ExtendByZero.linearMap ℂ ℂ
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)) w₁ w₂]
    ext i
    simp [euclideanField]
  rw [hid, mulVec_sub, hext]
  have hT1 := norm_euclideanField_extend_projection_conjTranspose_le_of_cells_adjacent hgeom hϱ
    hsep S Gm hB₁ (fun c hc f m₀ h1 h2 x ↦ by rw [hGm]; exact (hG c hc f m₀ h1 h2 x).1)
    (Hs * torusDiffMatrix U) hE₀ hK (multiscaleLandauProjection S L k Ω U Q a) q hlam hlam₀
    (by positivity : (0 : ℝ) < δ' / 4) hrateK hsumK c₀ hP v hA hav z
  have hD : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c)
      (J : ((ι → ZMod n) × ι) × κ → ℂ) (m₀ : ℝ),
      (∀ l, J l ≠ 0 → layerCorner L k Ω l.1.1 = c) → (∀ l, ‖euclideanField J l‖ ≤ m₀) →
      ∀ x, ‖euclideanField (Gm *ᵥ ((torusDiffMatrix U)ᴴ *ᵥ J)) x‖ ≤ Bc * layerScale L k Ω x *
        Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
          m₀ := fun c hc J m₀ hJc hJm x ↦ by
    rw [hGm]
    exact hGD c (cellSites_nonempty hc) J m₀
      ((norm_nonneg _).trans (hJm (c, Classical.arbitrary ι))) hJc hJm x
  have hJ := norm_euclideanField_mulVec_le_zpow_of_mulVec_le_iSup hgeom hsep hr hϱr he Ξ hΞ q hlam
    c₀ v hA hav
  have e21 : q - 2 + 1 = q - 1 := by ring
  have hPc : ∀ (t : (ι → ZMod n) × κ → ℂ) (A' : ℝ), (∀ y, ‖euclideanField t y‖ ≤
      A' * layerScale L k Ω y ^ (q - 2 + 1) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
      ∀ y, ‖euclideanField (Function.extend Subtype.val
        ((1 - multiscaleLandauProjection S L k Ω U Q a) *ᵥ
          fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ t z.1) 0) y‖ ≤
          CP * A' * layerScale L k Ω y ^ (q - 2 + 1) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := by
    rw [e21]
    exact hP
  have hrateD' : ((q - 2).natAbs : ℝ) * Real.log L ≤ (δ - lam - δ / 4) * (ϱ - 1) :=
    hrateD.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hT2 := norm_euclideanField_extend_projection_inv_conjTranspose_mulVec_le_of_cells hgeom hϱ
    hsep S (torusDiffMatrix U) Gm hBc hD (multiscaleLandauProjection S L k Ω U Q a) (q - 2) hlam
    (by positivity : (0 : ℝ) < δ / 4) hrateD' hsumD c₀ hPc (Ξ *ᵥ v)
    (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ q.natAbs * Real.exp (lam * (r * L)) * e * A) hJ z
  rw [e21] at hT2
  have hE1 : Real.exp ((2 * lam + δ / 4) * Fintype.card ι) ≤
      Real.exp ((2 * lam₀ + δ / 4) * Fintype.card ι) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have hE2 : Real.exp (lam * (r * L)) ≤ Real.exp (lam₀ * (r * L)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hlam₀ (by positivity))
  have hzq := zpow_pos hz (q - 1)
  have hmono : (1 + CP) * (Bc * (L : ℝ) ^ (q - 2).natAbs *
        Real.exp ((2 * lam + δ / 4) * Fintype.card ι) * layerSumConst (Fintype.card ι) L (δ / 4) *
        (√(Fintype.card ι) * ((L : ℝ) ^ q.natAbs * Real.exp (lam * (r * L)) * e * A))) *
        layerScale L k Ω z ^ (q - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)) ≤
      (1 + CP) * (Bc * (L : ℝ) ^ (q - 2).natAbs *
        Real.exp ((2 * lam₀ + δ / 4) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L (δ / 4) *
        (√(Fintype.card ι) * ((L : ℝ) ^ q.natAbs * Real.exp (lam₀ * (r * L)) * e * A))) *
        layerScale L k Ω z ^ (q - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)) := by
    gcongr
  refine (norm_sub_le _ _).trans ((add_le_add hT1 (hT2.trans hmono)).trans_eq ?_)
  ring

end LatticeGauge.Multiscale

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

/-- **The adjoint gauge defect with Dirichlet conditions, `𝒲_Sᴴ = R_S G′_S ((H - Ξ)_S D_S)ᴴ :
X_q → Y_{q-1}`, at every uniformly averaging frame family of the adjoint representation**
(T. Bałaban, CMP 99 (1985), 389, pp. 417–419, on `Ω₀ = S` with Dirichlet conditions; the Dirichlet
form of `IsUniformAveragingFrame.exists_norm_gaugeDefect_sub_conjTranspose_zpow_le`), for a
Hermitian `Ξ` with `‖(Ξ v)(x)‖ ≤ e ℓ(x)⁻² sup_{dist(y, x) ≤ r ℓ(x)} ‖v(y)‖`. For `L ≥ 2`, `a > 0`,
`r ≥ 0` and every integer `q` there are `C, C_Ξ ≥ 0`, `λ₀ > 0`, `ϱ₀`, `ε₂ > 0` and `ν₀` such that
for every `S` whose complement is `ϱ₀`-far from `Ω₁`, under the plaquette bound and the current
bound `ε_J ℓ⁻³`, every rate `0 ≤ λ ≤ λ₀` and `1`-form `a` on the links of `S` with
`‖a(x, μ)‖ ≤ A ℓ(x)^q e^{-λ D(x, c₀)}` (extended by zero):
`‖(𝒲_Sᴴ a)(z)‖ ≤ (C ε_J + C_Ξ e) A ℓ(z)^{q-1} e^{-λ D(z, c₀)}` at every site (`𝒲_Sᴴ a` extended by
zero). VALUE norms only. -/
theorem IsUniformAveragingFrame.exists_norm_extend_gaugeDefect_on_conjTranspose_zpow_le
    [NeZero L] (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    {φ : G →* unitary B} {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ (selfAdjoint.adjointColour b τ hτ hb) a γ ε₁ ϱ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a)
    {r : ℝ} (hr : 0 ≤ r) (q : ℤ) :
    ∃ C CΞ lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ 0 ≤ CΞ ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ S : Finset (ι → ZMod (towerSize L N K)), (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (fun l ↦ φ (U l)) l‖ ≤ εJ / layerScale L k Ω l.site ^ 3) →
      ∀ (Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (e : ℝ), Ξ.IsHermitian → 0 ≤ e →
      (∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
          (x : (ι → ZMod (towerSize L N K)) × ι),
        ‖euclideanField (Ξ *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
          ⨆ y : {y : (ι → ZMod (towerSize L N K)) × ι // ((SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist y.1 x.1 :
              ℝ) ≤ r * layerScale L k Ω x.1}, ‖euclideanField v y.1‖) →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (a' : BondOn S κ → ℂ) (A : ℝ),
      (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) a' 0) l‖ ≤
        A * layerScale L k Ω l.1 ^ q *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀))) →
      ∀ z : ι → ZMod (towerSize L N K),
      ‖euclideanField (Function.extend
        (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _)
        (multiscaleLandauProjection S L k Ω
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
          ((multiscaleOperatorOn S L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
            (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ).submatrix
                (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
              (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))).submatrix
                (Subtype.val : BondOn S κ → _)
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
              a'))) 0) z‖ ≤
        (C * εJ + CΞ * e) * A * layerScale L k Ω z ^ (q - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  classical
  obtain ⟨Cρ, hCρdef⟩ : ∃ Cρ : ℝ, Cρ = 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖ :=
    ⟨_, rfl⟩
  have hCρ : 0 ≤ Cρ := by
    rw [hCρdef]
    positivity
  have hρ : ∀ u : unitary B, ‖(selfAdjoint.adjointColour b τ hτ hb u :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Cρ * ‖(u : B) - 1‖ := fun u ↦ by
    rw [hCρdef]
    exact selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb u
  obtain ⟨C₇, lam₇, ϱ₇, ε₇, ν₇, hC₇, hlam₇, hε₇, H7⟩ :=
    hΦ.exists_norm_extend_one_sub_multiscaleLandauProjection_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha
      (q - 1)
  obtain ⟨B₁, δ', ϱ₁, δ₀, ε₁', ν₁, hB₁, hδ', hδ₀, hε₁', hS1⟩ :=
    exists_norm_dirichletSolution_cellKernel_le_of_plaquette ι κ hL ha hγ
  obtain ⟨Bc, δ, ϱe, hBc, hδ, HE⟩ :=
    hΦ.exists_norm_inv_multiscaleOperatorW_on_conjTranspose_le_cell ha.le hγ (le_refl a)
  obtain ⟨ϱ₀, hϱ₀⟩ : ∃ ϱ₀ : ℝ, ϱ₀ = max (max (max ϱ₇ ϱ₁) (max ϱ ϱe))
      (max (2 + (2 * (q - 3).natAbs + 16 * Fintype.card ι) * Real.log L / δ')
        (max (2 + (2 * (q - 2).natAbs + 16 * Fintype.card ι) * Real.log L / δ) (2 * r * L))) :=
    ⟨_, rfl⟩
  obtain ⟨lam₀, hlam₀⟩ : ∃ lam₀ : ℝ, lam₀ = min lam₇ (min (δ' / 4) (δ / 4)) := ⟨_, rfl⟩
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1R
  have hϱ₇ϱ₀ : ϱ₇ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hϱ₁ϱ₀ : ϱ₁ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hϱϱ₀ : ϱ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hϱeϱ₀ : ϱe ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hϱK : 2 + (2 * (q - 3).natAbs + 16 * Fintype.card ι) * Real.log L / δ' ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hϱD : 2 + (2 * (q - 2).natAbs + 16 * Fintype.card ι) * Real.log L / δ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hϱR : 2 * r * L ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hXK0 : 0 ≤ (2 * (q - 3).natAbs + 16 * Fintype.card ι) * Real.log L / δ' := by positivity
  have hXD0 : 0 ≤ (2 * (q - 2).natAbs + 16 * Fintype.card ι) * Real.log L / δ := by positivity
  have hϱ₀1 : 1 < ϱ₀ := by linarith
  have hXK : (2 * (q - 3).natAbs + 16 * Fintype.card ι) * Real.log L ≤ (ϱ₀ - 1) * δ' :=
    (div_le_iff₀ hδ').1 (by linarith)
  have hXD : (2 * (q - 2).natAbs + 16 * Fintype.card ι) * Real.log L ≤ (ϱ₀ - 1) * δ :=
    (div_le_iff₀ hδ).1 (by linarith)
  have hlam₀₇ : lam₀ ≤ lam₇ := by
    rw [hlam₀]
    exact min_le_left _ _
  have hlam₀K : lam₀ ≤ δ' / 4 := by
    rw [hlam₀]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hlam₀D : lam₀ ≤ δ / 4 := by
    rw [hlam₀]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hlam₀0 : 0 < lam₀ := by
    rw [hlam₀]
    exact lt_min hlam₇ (lt_min (by positivity) (by positivity))
  have hmK : 0 ≤ (δ' / 4 - lam₀) * (ϱ₀ - 1) := mul_nonneg (by linarith) (by linarith)
  have hmD : 0 ≤ (δ / 4 - lam₀) * (ϱ₀ - 1) := mul_nonneg (by linarith) (by linarith)
  have hplK : 0 ≤ ((q - 3).natAbs : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hplD : 0 ≤ ((q - 2).natAbs : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hdl : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hrateK : ((q - 3).natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - δ' / 4) * (ϱ₀ - 1) := by
    nlinarith only [hXK, hmK, hdl]
  have hsumK : 2 * Fintype.card ι * Real.log L ≤ δ' / 4 / 2 * (ϱ₀ - 1) := by
    nlinarith only [hXK, hplK]
  have hrateD : ((q - 2).natAbs : ℝ) * Real.log L ≤ (δ - lam₀ - δ / 4) * (ϱ₀ - 1) := by
    nlinarith only [hXD, hmD, hdl]
  have hsumD : 2 * Fintype.card ι * Real.log L ≤ δ / 4 / 2 * (ϱ₀ - 1) := by
    nlinarith only [hXD, hplD]
  have hS₁ := layerSumConst_nonneg (Fintype.card ι) L (δ' / 4)
  have hS₂ := layerSumConst_nonneg (Fintype.card ι) L (δ / 4)
  refine ⟨(1 + C₇) * (B₁ * (L : ℝ) ^ (q - 3).natAbs *
      Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ' / 4)) *
      (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 *
        (2 * ‖τ‖ * (∑ c, ‖(b c : B)‖) ^ 2 * (L : ℝ) ^ 2) * (L : ℝ) ^ (q - 1).natAbs *
        Real.exp ((q - 1).natAbs * (Real.log L / (ϱ₀ - 1)) + lam₀)),
    (1 + C₇) * (Bc * (L : ℝ) ^ (q - 2).natAbs * Real.exp ((2 * lam₀ + δ / 4) * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L (δ / 4) * √(Fintype.card ι) *
      ((L : ℝ) ^ q.natAbs * Real.exp (lam₀ * (r * L)))), lam₀, ϱ₀,
    min (min ε₁ ε₇) (min (ε₁' / (Cρ + 1)) (δ₀ / (C₀ + 1))), max ν₇ ν₁, by positivity,
    by positivity, hlam₀0, by positivity, fun N K _ k Ω hgeom hkK hM₀ hν hsep S hSΩ o ho ho' F
      hF U ε hε hεε hU εJ hεJ hJ Ξ e hΞh he hΞ lam hlam hlamle c₀ a' A ha' z ↦ ?_⟩
  have hsep' {t : ℝ} (ht : t ≤ ϱ₀) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk x hx y hy)
  have hεa : ε ≤ ε₁ := hεε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεb : ε ≤ ε₇ := hεε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεc : Cρ * ε ≤ ε₁' :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε).trans
      ((le_div_iff₀' (by positivity)).1
        (hεε.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hεd : C₀ * ε ≤ δ₀ :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε).trans
      ((le_div_iff₀' (by positivity)).1
        (hεε.trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hL0 : 0 < L := by omega
  obtain ⟨hMk, hQ⟩ := hΦ N K k Ω hgeom hkK hM₀ (hsep' hϱϱ₀) o ho ho' F hF U ε hε hεa hU
  have hνk : ν₁ * L ^ k ≤ towerSize L N K := by
    rw [towerSize_eq]
    calc ν₁ * L ^ k ≤ N * L ^ K :=
          Nat.mul_le_mul ((le_max_right ν₇ ν₁).trans hν) (Nat.pow_le_pow_right hL0 hkK)
      _ = L ^ K * N := Nat.mul_comm _ _
  have hUρ : ∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) pl : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          Cρ * ε / layerScale L k Ω pl.site ^ 2 := by
    intro pl
    have he' : plaquetteHolonomy (Pi.single · 1)
        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) pl =
        selfAdjoint.adjointColour b τ hτ hb (φ (plaquetteHolonomy (Pi.single · 1) U pl)) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ ((selfAdjoint.adjointColour b τ hτ hb).comp φ) _ _).symm
    rw [he']
    calc _ ≤ Cρ * ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ :=
          hρ _
      _ ≤ Cρ * (ε / layerScale L k Ω pl.site ^ 2) := mul_le_mul_of_nonneg_left (hU pl) hCρ
      _ = Cρ * ε / layerScale L k Ω pl.site ^ 2 := by ring
  have hG := hS1 (towerSize L N K) k Ω hgeom hνk (hsep' hϱ₁ϱ₀) S
    (fun x hx y hy ↦ hϱ₁ϱ₀.trans_lt (hSΩ x hx y hy)) o ho ho'
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
    (fun c z ↦ Φ N K F U (layer k Ω c) z) (C₀ * ε) hMk (by positivity) hεd hQ (Cρ * ε)
    (by positivity) hεc hUρ
  have hA : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (ha' (z, Classical.arbitrary ι))
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos (zpow_pos (layerScale_pos hL0 z) q)
      (Real.exp_pos _))
  have hE₀ : 0 ≤ 2 * ‖τ‖ * (∑ c, ‖(b c : B)‖) ^ 2 * (L : ℝ) ^ 2 * εJ := by positivity
  have hK := fun j y ↦ layerScale_mul_norm_torusHessianMatrix_mul_torusDiffMatrix_apply_le b hτ
    hτs hb proj hproj hgeom hϱ₀1.le hsep hεJ (fun l ↦ φ (U l)) hJ j y
  have hW := norm_euclideanField_extend_gaugeDefect_on_conjTranspose_le_of_cells hgeom hϱ₀1 hsep
    S (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
    (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a hB₁ hBc hδ hδ' hG
    (fun c hC J H hH hJc hJH x ↦ HE N K k Ω hgeom hkK hM₀ ϱ₀ hϱeϱ₀ hϱϱ₀ hsep o ho ho' F hF U ε
      hε hεa hU (cellWeight L k Ω a) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) S c hC J H hH hJc hJH x)
    (torusHessianMatrix b τ (fun l ↦ φ (U l))) Ξ hΞh hE₀ he hr hϱR hK hΞ q hlam hlamle hC₇
    hrateK hsumK hrateD hsumD c₀
    (fun t A' ht y ↦ (H7 N K k Ω hgeom hkK hM₀ ((le_max_left ν₇ ν₁).trans hν) (hsep' hϱ₇ϱ₀) S
      (fun x hx y hy ↦ hϱ₇ϱ₀.trans_lt (hSΩ x hx y hy)) o ho ho' F hF U ε hε hεb hU lam hlam
      (hlamle.trans hlam₀₇) c₀ t A' ht y).1) a' hA ha' z
  refine hW.trans_eq ?_
  ring

end LatticeGauge

/-- info:
'LatticeGauge.Multiscale.conjTranspose_submatrix_bondOn_mulVec_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.conjTranspose_submatrix_bondOn_mulVec_apply

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_extend_projection_conjTranspose_le_of_cells_adjacent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_extend_projection_conjTranspose_le_of_cells_adjacent

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_extend_projection_inv_conjTranspose_mulVec_le_of_cells'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_extend_projection_inv_conjTranspose_mulVec_le_of_cells

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_extend_gaugeDefect_on_conjTranspose_le_of_cells'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_extend_gaugeDefect_on_conjTranspose_le_of_cells

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_extend_gaugeDefect_on_conjTranspose_zpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_extend_gaugeDefect_on_conjTranspose_zpow_le
