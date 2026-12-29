/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletGaugeDefect
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletLandauSup
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLocalSupFormValue

/-!
# The gauge defect with Dirichlet conditions in weighted sup norms

T. Bałaban, CMP 99 (1985), 389, (3.116)–(3.120), pp. 417–419: on `S = Ω₀` with Dirichlet
conditions, `𝒲_S = (H - Ξ)_S D_S G′_S R_S` sends the weighted sup space `Y_p` of site fields to
the space `X_{p-1}` of `1`-forms on the links with an end point in `S`, read on the torus through
the extension by zero. There is no boundary term
(`submatrix_mul_torusDiffMatrix_submatrix_bondOn_eq`): on those links `𝒲_S` is `(H - Ξ) D`
applied to the extension by zero of `G′_S R_S`.

## Main statements

* `Multiscale.norm_euclideanField_mulVec_mulVec_extend_le_of_cells_of_entry_adjacent`:
  `K G′ R_S : Y_p → X_{p-1}` for `R_S` with `1 - R_S : Y_p → Y_p`;
* `Multiscale.norm_euclideanField_torusDiffMatrix_mulVec_mulVec_extend_le_of_cells`:
  `D G′ R_S : Y_p → X_{p+1}`;
* `Multiscale.norm_euclideanField_extend_gaugeDefect_on_le_of_cells`: `𝒲_S` at one geometry, `Ξ`
  in the sup form;
* `IsUniformAveragingFrame.exists_norm_extend_gaugeDefect_on_zpow_le`: `𝒲_S : Y_p → X_{p-1}` with
  the norm `C ε_J + C_Ξ e` for every uniformly averaging frame family of the adjoint
  representation, and its joint witness
  `exists_norm_extend_gaugeDefect_on_zpow_le_contourFrame_const_univ`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-! ### Extensions by zero -/

section Extend

omit [Fintype ι] [LinearOrder ι] [NeZero n] [DecidableEq κ] in
/-- The extension by zero of the restriction of a field to `S` has at most its colour norms. -/
theorem norm_euclideanField_extend_restrict_le (S : Finset (ι → ZMod n))
    (s : (ι → ZMod n) × κ → ℂ) (y : ι → ZMod n) :
    ‖euclideanField (Function.extend Subtype.val
        (fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s z.1) 0) y‖ ≤ ‖euclideanField s y‖ := by
  classical
  have hf : Function.extend (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
      (fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s z.1) 0 =
      fun q ↦ if q.1 ∈ S then s q else 0 := by
    funext q
    by_cases hq : q.1 ∈ S
    · rw [ite_eq_left hq]
      exact Subtype.val_injective.extend_apply
        (fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s z.1) 0 ⟨q, hq⟩
    · rw [ite_eq_right hq]
      exact Function.extend_apply' _ _ _ fun ⟨z, hz⟩ ↦ hq (hz ▸ z.2)
  rw [hf]
  by_cases hy : y ∈ S
  · have he : euclideanField (fun q : (ι → ZMod n) × κ ↦ if q.1 ∈ S then s q else 0) y =
        euclideanField s y := by
      ext i
      simp [euclideanField, hy]
    rw [he]
  · have he : euclideanField (fun q : (ι → ZMod n) × κ ↦ if q.1 ∈ S then s q else 0) y = 0 := by
      ext i
      simp [euclideanField, hy]
    rw [he, norm_zero]
    exact norm_nonneg _

omit [Fintype ι] [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- A field on the links of `S`, extended by zero, vanishes off those links. -/
theorem extend_bondOn_apply_eq_zero (S : Finset (ι → ZMod n)) (w : BondOn S κ → ℂ)
    {b : ((ι → ZMod n) × ι) × κ} (h : ¬(b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S)) :
    Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) w 0 b = 0 :=
  Function.extend_apply' _ _ _ fun ⟨j, hj⟩ ↦ h (hj ▸ j.2)

omit [DecidableEq κ] in
/-- On a link with an end point in `S`, the extension by zero of `A_{S, S} v` is `A (ext v)`. -/
theorem extend_submatrix_mulVec_apply_bondOn (S : Finset (ι → ZMod n))
    (A : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ)
    (v : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ) (j : BondOn S κ) :
    Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (A.submatrix (Subtype.val : BondOn S κ → _)
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _) *ᵥ v) 0 j.1 =
      (A *ᵥ Function.extend
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) v 0) j.1 := by
  rw [Subtype.val_injective.extend_apply]
  simp only [mulVec, dotProduct, submatrix_apply]
  exact (Matrix.sum_extend_zero Subtype.val_injective v (fun y w ↦ A j.1 y * w)
    fun _ ↦ mul_zero _).symm

/-- The extension by zero of `(1 - R) v` and of `R v` for `v` the restriction of a field. -/
theorem extend_mulVec_restrict_eq_sub (S : Finset (ι → ZMod n))
    (R : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)
    (s : (ι → ZMod n) × κ → ℂ) :
    Function.extend (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
        (R *ᵥ fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s z.1) 0 =
      Function.extend (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
          (fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s z.1) 0 -
        Function.extend (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
          ((1 - R) *ᵥ fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s z.1) 0 := by
  have hR : R *ᵥ (fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s z.1) =
      (fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s z.1) -
        (1 - R) *ᵥ (fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s z.1) := by
    rw [sub_mulVec, one_mulVec, sub_sub_cancel]
  rw [hR]
  exact map_sub (Function.ExtendByZero.linearMap ℂ ℂ
    (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)) _ _

/-- The extension by zero of `R v` from the bound of `(1 - R) v`: `‖(R s)(y)‖ ≤ (1 + C_P) A w(y)`
when `‖s(y)‖ ≤ A w(y)` and `‖((1 - R) s)(y)‖ ≤ C_P A w(y)`. -/
theorem norm_euclideanField_extend_mulVec_restrict_le (S : Finset (ι → ZMod n))
    (R : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)
    (s : (ι → ZMod n) × κ → ℂ) {A CP : ℝ} (w : (ι → ZMod n) → ℝ)
    (hs : ∀ y, ‖euclideanField s y‖ ≤ A * w y)
    (hP : ∀ y, ‖euclideanField (Function.extend Subtype.val
      ((1 - R) *ᵥ fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s z.1) 0) y‖ ≤ CP * A * w y)
    (y : ι → ZMod n) :
    ‖euclideanField (Function.extend Subtype.val
        (R *ᵥ fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s z.1) 0) y‖ ≤ (1 + CP) * A * w y := by
  have he : euclideanField (Function.extend Subtype.val
      (R *ᵥ fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s z.1) 0) y =
      euclideanField (Function.extend Subtype.val
        (fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s z.1) 0) y -
      euclideanField (Function.extend Subtype.val
        ((1 - R) *ᵥ fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s z.1) 0) y := by
    rw [extend_mulVec_restrict_eq_sub]
    ext i
    simp [euclideanField]
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have h1 := (norm_euclideanField_extend_restrict_le S s y).trans (hs y)
  linarith [hP y]

end Extend

/-! ### The kernels on a domain -/

section Kernel

/-- **The gauge defect `K G′ R_S` on `Y_p`, `R_S` on a domain** (the form of
`norm_euclideanField_mulVec_mulVec_projection_le_of_cells_of_entry_adjacent` for a matrix `R_S`
on the fields of `S`, read through the extension by zero): if
`‖((1 - R_S) s|_S)(y)‖ ≤ C_P A ℓ(y)^p e^{-λ D(y, c₀)}`, `G′` has the cell bound of CMP 99 (3.42) and
`K` the entry shape of `H D`, then `‖(K G′ R_S s)(x, μ)‖ ≤ C (1 + C_P) A ℓ(x)^{p-1} e^{-λ D(x, c₀)}`
with the constant `C` of the torus. -/
theorem norm_euclideanField_mulVec_mulVec_extend_le_of_cells_of_entry_adjacent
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
    (p : ℤ) {lam lam₀ b CP : ℝ} (hlam : 0 ≤ lam) (hlam₀ : lam ≤ lam₀) (hb : 0 < b)
    (hCP : 0 ≤ CP) (hrate : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - b) * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1))
    (c₀ : ι → ZMod n) (s : (ι → ZMod n) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hs : ∀ y, ‖euclideanField s y‖ ≤
      A * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (hP : ∀ y, ‖euclideanField (Function.extend Subtype.val
      ((1 - R) *ᵥ fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s z.1) 0) y‖ ≤
        CP * A * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (x : ι → ZMod n) (μ : ι) :
    ‖euclideanField (K *ᵥ (G' *ᵥ Function.extend Subtype.val
      (R *ᵥ fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s z.1) 0)) (x, μ)‖ ≤
      2 * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ p.natAbs *
        Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam₀) *
        (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L b) * (1 + CP) * A *
        layerScale L k Ω x ^ (p - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  have hs' : ∀ y, ‖euclideanField s y‖ ≤
      A * (layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) :=
    fun y ↦ (hs y).trans_eq (mul_assoc _ _ _)
  have hP' : ∀ y, ‖euclideanField (Function.extend Subtype.val
      ((1 - R) *ᵥ fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s z.1) 0) y‖ ≤
      CP * A * (layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) :=
    fun y ↦ (hP y).trans_eq (mul_assoc _ _ _)
  have hRs : ∀ y, ‖euclideanField (Function.extend Subtype.val
      (R *ᵥ fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s z.1) 0) y‖ ≤
      (1 + CP) * A * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) :=
    fun y ↦ (norm_euclideanField_extend_mulVec_restrict_le S R s
      (fun y ↦ layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
      hs' hP' y).trans_eq (mul_assoc _ _ _).symm
  have hrate' : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam - b) * (ϱ - 1) :=
    hrate.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hA' : 0 ≤ (1 + CP) * A := mul_nonneg (by linarith) hA
  have h := norm_euclideanField_mulVec_mulVec_le_of_cells_of_entry_adjacent hgeom hϱ hsep G'
    hB₁ hG K hE₀ hK p hlam hb hrate' hsum c₀ _ hA' hRs x μ
  refine h.trans ?_
  have hS := layerSumConst_nonneg (Fintype.card ι) L b
  have hx := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
  calc _ ≤ 2 * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ p.natAbs *
        Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam₀) *
        (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L b * ((1 + CP) * A)) *
        layerScale L k Ω x ^ (p - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
        gcongr
    _ = _ := by ring

/-- **`A_S = D G′ R_S : Y_p → X_{p+1}`, `R_S` on a domain**: if `D G′` has the cell bound of
CMP 99 (3.42) (`‖(D G′ f)(x, μ)‖ ≤ B₁ ℓ(x) e^{-δ' ρ_c(x)} m₀` for `f` on the cell of `c`) and
`‖((1 - R_S) s|_S)(y)‖ ≤ C_P A ℓ(y)^p e^{-λ D(y, c₀)}`, then
`‖(D G′ R_S s)(x, μ)‖ ≤ C (1 + C_P) A ℓ(x)^{p+1} e^{-λ D(x, c₀)}`,
`C = B₁ L^{|p|} e^{(2λ₀ + b) d} S(d, L, b)` (CMP 96 (1984), Lemma 2.1, through
`norm_apply_le_of_forall_cell_zpow`). -/
theorem norm_euclideanField_torusDiffMatrix_mulVec_mulVec_extend_le_of_cells
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (G' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) {B₁ δ' : ℝ} (hB₁ : 0 ≤ B₁)
    (hG : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ (x : ι → ZMod n) (μ : ι),
      ‖euclideanField (torusDiffMatrix U *ᵥ (G' *ᵥ f)) (x, μ)‖ ≤ B₁ * layerScale L k Ω x *
        Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
          m₀)
    (R : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)
    (p : ℤ) {lam lam₀ b CP : ℝ} (hlam : 0 ≤ lam) (hlam₀ : lam ≤ lam₀) (hb : 0 < b)
    (hCP : 0 ≤ CP) (hrate : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - b) * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1))
    (c₀ : ι → ZMod n) (s : (ι → ZMod n) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hs : ∀ y, ‖euclideanField s y‖ ≤
      A * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (hP : ∀ y, ‖euclideanField (Function.extend Subtype.val
      ((1 - R) *ᵥ fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s z.1) 0) y‖ ≤
        CP * A * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (x : ι → ZMod n) (μ : ι) :
    ‖euclideanField (torusDiffMatrix U *ᵥ (G' *ᵥ Function.extend Subtype.val
      (R *ᵥ fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s z.1) 0)) (x, μ)‖ ≤
      B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b * ((1 + CP) * A) * layerScale L k Ω x ^ (p + 1) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  have hs' : ∀ y, ‖euclideanField s y‖ ≤
      A * (layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) :=
    fun y ↦ (hs y).trans_eq (mul_assoc _ _ _)
  have hP' : ∀ y, ‖euclideanField (Function.extend Subtype.val
      ((1 - R) *ᵥ fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s z.1) 0) y‖ ≤
      CP * A * (layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) :=
    fun y ↦ (hP y).trans_eq (mul_assoc _ _ _)
  have hRs : ∀ y, ‖euclideanField (Function.extend Subtype.val
      (R *ᵥ fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s z.1) 0) y‖ ≤
      (1 + CP) * A * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) :=
    fun y ↦ (norm_euclideanField_extend_mulVec_restrict_le S R s
      (fun y ↦ layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
      hs' hP' y).trans_eq (mul_assoc _ _ _).symm
  have hrate' : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam - b) * (ϱ - 1) :=
    hrate.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hA' : 0 ≤ (1 + CP) * A := mul_nonneg (by linarith) hA
  have hT : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField g y‖ ≤ m) → ∀ z : (ι → ZMod n) × ι,
        ‖(euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ (torusDiffMatrix U).mulVecLin ∘ₗ
            G'.mulVecLin) g z‖ ≤
          B₁ * layerScale L k Ω z.1 ^ (1 : ℤ) *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
              z.1)) * m := fun c hc g m hgc hgm z ↦ by
    have h := hG c hc g m hgc hgm z.1 z.2
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply, _root_.zpow_one, Prod.mk.eta] using h
  have h := norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ
    (euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ (torusDiffMatrix U).mulVecLin ∘ₗ
      G'.mulVecLin) Prod.fst hB₁ hT p hlam hb hrate' hsum c₀ _ hA' hRs (x, μ)
  simp only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
    Matrix.mulVecLin_apply] at h
  refine h.trans ?_
  have hS := layerSumConst_nonneg (Fintype.card ι) L b
  have hexp : Real.exp ((2 * lam + b) * Fintype.card ι) ≤
      Real.exp ((2 * lam₀ + b) * Fintype.card ι) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have hx := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
  gcongr

end Kernel

/-! ### The gauge defect on a domain -/

section GaugeDefect

omit [Fintype ι] [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- Outside the links of `S`, the extension by zero of a field on the links of `S` vanishes. -/
theorem euclideanField_extend_bondOn_eq_zero (S : Finset (ι → ZMod n)) (w : BondOn S κ → ℂ)
    {x : ι → ZMod n} {μ : ι} (h : ¬(x ∈ S ∨ x + Pi.single μ 1 ∈ S)) :
    euclideanField (Function.extend Subtype.val w 0) (x, μ) = 0 := by
  ext i
  exact extend_bondOn_apply_eq_zero S w (b := ((x, μ), i)) h

/-- **The gauge defect `𝒲_S = (H - Ξ)_S D_S G′_S R_S` on `Y_p`, at one geometry** (CMP 99 (1985),
389, (3.116)–(3.120) on `Ω₀ = S` with Dirichlet conditions, p. 417; `𝒲_S s` extended by zero).
Under the Dirichlet cell bounds of `G′_S` and `D_U G′_S`, the bound of `1 - R_S` on `Y_p` at the
norm `C_P`, the entry shape of `H D` with `E₀` and the sup form of `Ξ` with `e` and radius `r`:
`‖(𝒲_S s)(x, μ)‖ ≤ (C_K E₀ + L^{|p+1|} e^{λ₀ r L} e) C_G (1 + C_P) A ℓ(x)^{p-1} e^{-λ D(x, c₀)}`,
`C_K = 2 |κ|² L^{|p|} e^{|p| θ + λ₀}`, `C_G = B₁ L^{|p|} e^{(2λ₀ + b) d} S(d, L, b)`. There is no
boundary term (`submatrix_mul_torusDiffMatrix_submatrix_bondOn_eq`). -/
theorem norm_euclideanField_extend_gaugeDefect_on_le_of_cells
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) {B₁ δ' : ℝ} (hB₁ : 0 ≤ B₁)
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
    (Hs Ξ : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) {E₀ e r : ℝ}
    (hE₀ : 0 ≤ E₀) (he : 0 ≤ e) (hr : 0 ≤ r) (hϱr : 2 * r * L ≤ ϱ)
    (hK : ∀ j y, layerScale L k Ω j.1.1 * layerScale L k Ω y.1 ^ 2 *
      ‖(Hs * torusDiffMatrix U) j y‖ ≤ E₀ * ((if j.1.1 = y.1 then 1 else 0) +
        (if j.1.1 + Pi.single j.1.2 1 = y.1 then 1 else 0)))
    (hΞ : ∀ (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι),
      ‖euclideanField (Ξ *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod n) × ι // ((𝕋).dist y.1 x.1 : ℝ) ≤ r * layerScale L k Ω x.1},
          ‖euclideanField v y.1‖)
    (p : ℤ) {lam lam₀ b CP : ℝ} (hlam : 0 ≤ lam) (hlam₀ : lam ≤ lam₀) (hb : 0 < b)
    (hCP : 0 ≤ CP) (hrate : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - b) * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1))
    (c₀ : ι → ZMod n) (s : (ι → ZMod n) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hs : ∀ y, ‖euclideanField s y‖ ≤
      A * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (hP : ∀ y, ‖euclideanField (Function.extend Subtype.val
      ((1 - multiscaleLandauProjection S L k Ω U Q a) *ᵥ
        fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s z.1) 0) y‖ ≤
        CP * A * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (x : ι → ZMod n) (μ : ι) :
    ‖euclideanField (Function.extend Subtype.val
      (((Hs - Ξ).submatrix (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
          (torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → _)
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _)) *ᵥ
        ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
          (multiscaleLandauProjection S L k Ω U Q a *ᵥ
            fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s z.1))) 0) (x, μ)‖ ≤
      (2 * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ p.natAbs *
          Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam₀) +
        (L : ℝ) ^ (p + 1).natAbs * Real.exp (lam₀ * (r * L)) * e) *
        (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L b) * (1 + CP) * A *
        layerScale L k Ω x ^ (p - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  classical
  have hL1 : 1 ≤ L := hgeom.one_le
  have hS := layerSumConst_nonneg (Fintype.card ι) L b
  have hx := layerScale_pos (k := k) (Ω := Ω) hL1 x
  by_cases hxS : x ∈ S ∨ x + Pi.single μ 1 ∈ S
  swap
  · rw [euclideanField_extend_bondOn_eq_zero S _ hxS, norm_zero]
    have := zpow_pos hx (p - 1)
    positivity
  obtain ⟨Gm, hGm⟩ : ∃ Gm : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ,
      ∀ g, Gm *ᵥ g = dirichletSolution S L k Ω U Q a g :=
    ⟨LinearMap.toMatrix' (Function.ExtendByZero.linearMap ℂ ℂ
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) ∘ₗ
      ((multiscaleOperatorOn S L k Ω U Q a)⁻¹).mulVecLin ∘ₗ
        LinearMap.funLeft ℂ ℂ
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)),
      fun g ↦ LinearMap.toMatrix'_mulVec _ g⟩
  have hV : ∀ w : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ,
      Function.extend (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
          ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ w) 0 =
        Gm *ᵥ Function.extend
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) w 0 :=
      fun w ↦ by
    have hw : (fun p : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
        Function.extend Subtype.val w 0 p.1) = w :=
      funext fun p ↦ Subtype.val_injective.extend_apply _ _ _
    rw [hGm, dirichletSolution, hw]
  have hlink : ∀ (A' : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ)
      (v : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ),
      euclideanField (Function.extend Subtype.val (A'.submatrix (Subtype.val : BondOn S κ → _)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _) *ᵥ v) 0) (x, μ) =
      euclideanField (A' *ᵥ Function.extend Subtype.val v 0) (x, μ) := fun A' v ↦ by
    ext i
    exact extend_submatrix_mulVec_apply_bondOn S A' v ⟨((x, μ), i), hxS⟩
  have hsplit : ∀ V : (ι → ZMod n) × κ → ℂ, ((Hs - Ξ) * torusDiffMatrix U) *ᵥ V =
      (Hs * torusDiffMatrix U) *ᵥ V - Ξ *ᵥ (torusDiffMatrix U *ᵥ V) := fun V ↦ by
    rw [Matrix.sub_mul, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
  have hdiff : ∀ f g : ((ι → ZMod n) × ι) × κ → ℂ,
      euclideanField (f - g) (x, μ) = euclideanField f (x, μ) - euclideanField g (x, μ) :=
    fun f g ↦ by
      ext i
      simp [euclideanField]
  rw [submatrix_mul_torusDiffMatrix_submatrix_bondOn_eq, hlink, hV, hsplit, hdiff]
  refine (norm_sub_le _ _).trans ?_
  have hGv : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ x : ι → ZMod n,
      ‖euclideanField (Gm *ᵥ f) x‖ ≤ B₁ * layerScale L k Ω x ^ 2 *
        Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
          m₀ := fun c hc f m₀ h1 h2 z ↦ by
    rw [hGm]
    exact (hG c hc f m₀ h1 h2 z).1
  have hGd : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ (x : ι → ZMod n) (μ : ι),
      ‖euclideanField (torusDiffMatrix U *ᵥ (Gm *ᵥ f)) (x, μ)‖ ≤ B₁ * layerScale L k Ω x *
        Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
          m₀ := fun c hc f m₀ h1 h2 z ν ↦ by
    rw [hGm]
    exact (hG c hc f m₀ h1 h2 z).2 ν
  have hW := norm_euclideanField_mulVec_mulVec_extend_le_of_cells_of_entry_adjacent
    hgeom hϱ hsep S Gm hB₁ hGv (Hs * torusDiffMatrix U) hE₀ hK
    (multiscaleLandauProjection S L k Ω U Q a) p hlam hlam₀ hb hCP hrate hsum c₀ s hA hs hP x μ
  have hA' : 0 ≤ B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L b * ((1 + CP) * A) := by positivity
  have hX : ‖euclideanField (Ξ *ᵥ (torusDiffMatrix U *ᵥ (Gm *ᵥ Function.extend Subtype.val
      (multiscaleLandauProjection S L k Ω U Q a *ᵥ
        fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s z.1) 0))) (x, μ)‖ ≤
      (L : ℝ) ^ (p + 1).natAbs * Real.exp (lam * (r * L)) * e *
        (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L b * ((1 + CP) * A)) * layerScale L k Ω x ^ (p + 1 - 2) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) :=
    norm_euclideanField_mulVec_le_zpow_of_mulVec_le_iSup hgeom hsep hr hϱr he Ξ hΞ (p + 1) hlam c₀
      (torusDiffMatrix U *ᵥ (Gm *ᵥ Function.extend Subtype.val
        (multiscaleLandauProjection S L k Ω U Q a *ᵥ
          fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s z.1) 0)) hA' (fun y ↦
      norm_euclideanField_torusDiffMatrix_mulVec_mulVec_extend_le_of_cells hgeom hϱ
        hsep S U Gm hB₁ hGd (multiscaleLandauProjection S L k Ω U Q a) p hlam hlam₀ hb hCP
        hrate hsum c₀ s hA hs hP y.1 y.2) (x, μ)
  have e1 : p + 1 - 2 = p - 1 := by ring
  rw [e1] at hX
  have hexp : Real.exp (lam * (r * L)) ≤ Real.exp (lam₀ * (r * L)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hlam₀ (by positivity))
  have hX' := hX.trans (by gcongr : _ ≤ (L : ℝ) ^ (p + 1).natAbs * Real.exp (lam₀ * (r * L)) *
    e * (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L b * ((1 + CP) * A)) * layerScale L k Ω x ^ (p - 1) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)))
  refine (add_le_add hW hX').trans (le_of_eq ?_)
  ring

end GaugeDefect

end LatticeGauge.Multiscale

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

section GaugeDefect

/-- **The gauge defect with Dirichlet conditions, `𝒲_S = (H - Ξ)_S D_S G′_S R_S : Y_p → X_{p-1}`,
at every uniformly averaging frame family of the adjoint representation** (T. Bałaban, CMP 99
(1985), 389, (3.116)–(3.120), pp. 417–419, on `Ω₀ = S` with Dirichlet conditions; the Dirichlet
form of `IsUniformAveragingFrame.exists_norm_gaugeDefect_zpow_le`, with a Hermitian `Ξ` in the
sup form `‖(Ξ v)(x)‖ ≤ e ℓ(x)⁻² sup_{dist(y, x) ≤ r ℓ(x)} ‖v(y)‖`). For `L ≥ 2`, `a > 0`, a radius
`r ≥ 0` and every integer `p` there are `C, C_Ξ ≥ 0`, `λ₀ > 0`, `ϱ₀`, `ε₂ > 0` and `ν₀` such that
for every `S` whose complement is `ϱ₀`-far from `Ω₁`, under the plaquette bound and the current
bound `ε_J ℓ⁻³`, every rate `0 ≤ λ ≤ λ₀` and source with `‖s(y)‖ ≤ A ℓ(y)^p e^{-λ D(y, c₀)}`:
`‖(𝒲_S s)(x, μ)‖ ≤ (C ε_J + C_Ξ e) A ℓ(x)^{p-1} e^{-λ D(x, c₀)}` at every link (`𝒲_S s` extended
by zero). VALUE norms only. -/
theorem IsUniformAveragingFrame.exists_norm_extend_gaugeDefect_on_zpow_le [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    {φ : G →* unitary B} {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ (selfAdjoint.adjointColour b τ hτ hb) a γ ε₁ ϱ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a)
    {r : ℝ} (hr : 0 ≤ r) (p : ℤ) :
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
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (e : ℝ), 0 ≤ e →
      (∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
          (x : (ι → ZMod (towerSize L N K)) × ι),
        ‖euclideanField (Ξ *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
          ⨆ y : {y : (ι → ZMod (towerSize L N K)) × ι // ((SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist y.1 x.1 :
              ℝ) ≤ r * layerScale L k Ω x.1}, ‖euclideanField v y.1‖) →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A : ℝ),
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ (x : ι → ZMod (towerSize L N K)) (μ : ι),
      ‖euclideanField (Function.extend Subtype.val
        (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ).submatrix
            (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
          (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))).submatrix
            (Subtype.val : BondOn S κ → _)
            (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _)) *ᵥ
          ((multiscaleOperatorOn S L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
            (multiscaleLandauProjection S L k Ω
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                fun z : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ↦ s z.1))) 0)
          (x, μ)‖ ≤
        (C * εJ + CΞ * e) * A * layerScale L k Ω x ^ (p - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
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
    hΦ.exists_norm_extend_one_sub_multiscaleLandauProjection_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha p
  obtain ⟨B₁, δ', ϱ₁, δ₀, ε₁', ν₁, hB₁, hδ', hδ₀, hε₁', hS1⟩ :=
    exists_norm_dirichletSolution_cellKernel_le_of_plaquette ι κ hL ha hγ
  obtain ⟨ϱ₀, hϱ₀⟩ : ∃ ϱ₀ : ℝ, ϱ₀ = max (max ϱ₇ ϱ₁) (max ϱ
      (max (2 + (2 * p.natAbs + 16 * Fintype.card ι) * Real.log L / δ') (2 * r * L))) :=
    ⟨_, rfl⟩
  obtain ⟨lam₀, hlam₀⟩ : ∃ lam₀ : ℝ, lam₀ = min lam₇ (δ' / 4) := ⟨_, rfl⟩
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1R
  have hϱ₇ϱ₀ : ϱ₇ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hϱ₁ϱ₀ : ϱ₁ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hϱϱ₀ : ϱ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hϱr : 2 + (2 * p.natAbs + 16 * Fintype.card ι) * Real.log L / δ' ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hϱR : 2 * r * L ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hX0 : 0 ≤ (2 * p.natAbs + 16 * Fintype.card ι) * Real.log L / δ' := by positivity
  have hϱ₀1 : 1 < ϱ₀ := by linarith
  have hX : (2 * p.natAbs + 16 * Fintype.card ι) * Real.log L ≤ (ϱ₀ - 1) * δ' :=
    (div_le_iff₀ hδ').1 (by linarith)
  have hlam₀δ : lam₀ ≤ δ' / 4 := by
    rw [hlam₀]
    exact min_le_right _ _
  have hlam₀₇ : lam₀ ≤ lam₇ := by
    rw [hlam₀]
    exact min_le_left _ _
  have hlam₀0 : 0 < lam₀ := by
    rw [hlam₀]
    exact lt_min hlam₇ (by positivity)
  have hm : 0 ≤ (δ' / 4 - lam₀) * (ϱ₀ - 1) := mul_nonneg (by linarith) (by linarith)
  have hpl : 0 ≤ (p.natAbs : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hdl : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hrate : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - δ' / 4) * (ϱ₀ - 1) := by
    nlinarith only [hX, hm, hdl]
  have hsum : 2 * Fintype.card ι * Real.log L ≤ δ' / 4 / 2 * (ϱ₀ - 1) := by
    nlinarith only [hX, hpl]
  have hS := layerSumConst_nonneg (Fintype.card ι) L (δ' / 4)
  refine ⟨2 * (Fintype.card κ : ℝ) ^ 2 * (2 * ‖τ‖ * (∑ c, ‖(b c : B)‖) ^ 2 * (L : ℝ) ^ 2) *
      (L : ℝ) ^ p.natAbs * Real.exp (p.natAbs * (Real.log L / (ϱ₀ - 1)) + lam₀) *
      (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ' / 4)) * (1 + C₇),
    (L : ℝ) ^ (p + 1).natAbs * Real.exp (lam₀ * (r * L)) *
      (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ' / 4)) * (1 + C₇), lam₀, ϱ₀,
      min (min ε₁ ε₇) (min (ε₁' / (Cρ + 1)) (δ₀ / (C₀ + 1))), max ν₇ ν₁, by positivity,
      by positivity, hlam₀0, by positivity, fun N K _ k Ω hgeom hkK hM₀ hν hsep S hSΩ o ho ho' F
        hF U ε hε hεε hU εJ hεJ hJ Ξ e he hΞ lam hlam hlamle c₀ s A hs x μ ↦ ?_⟩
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
    have he : plaquetteHolonomy (Pi.single · 1)
        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) pl =
        selfAdjoint.adjointColour b τ hτ hb (φ (plaquetteHolonomy (Pi.single · 1) U pl)) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ ((selfAdjoint.adjointColour b τ hτ hb).comp φ) _ _).symm
    rw [he]
    calc _ ≤ Cρ * ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ :=
          hρ _
      _ ≤ Cρ * (ε / layerScale L k Ω pl.site ^ 2) := mul_le_mul_of_nonneg_left (hU pl) hCρ
      _ = Cρ * ε / layerScale L k Ω pl.site ^ 2 := by ring
  have hG := hS1 (towerSize L N K) k Ω hgeom hνk (hsep' hϱ₁ϱ₀) S
    (fun x hx y hy ↦ hϱ₁ϱ₀.trans_lt (hSΩ x hx y hy)) o ho ho'
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
    (fun c z ↦ Φ N K F U (layer k Ω c) z) (C₀ * ε) hMk (by positivity) hεd hQ (Cρ * ε)
    (by positivity) hεc hUρ
  have hP := fun y ↦ (H7 N K k Ω hgeom hkK hM₀ ((le_max_left ν₇ ν₁).trans hν) (hsep' hϱ₇ϱ₀) S
    (fun x hx y hy ↦ hϱ₇ϱ₀.trans_lt (hSΩ x hx y hy)) o ho ho' F hF U ε hε hεb hU lam hlam
    (hlamle.trans hlam₀₇) c₀ s A hs y).1
  have hA : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (hs x)
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos (zpow_pos (layerScale_pos hL0 x) p)
      (Real.exp_pos _))
  have hE₀ : 0 ≤ 2 * ‖τ‖ * (∑ c, ‖(b c : B)‖) ^ 2 * (L : ℝ) ^ 2 * εJ := by positivity
  have hK := fun j y ↦ layerScale_mul_norm_torusHessianMatrix_mul_torusDiffMatrix_apply_le b hτ
    hτs hb proj hproj hgeom hϱ₀1.le hsep hεJ (fun l ↦ φ (U l)) hJ j y
  have hW := norm_euclideanField_extend_gaugeDefect_on_le_of_cells hgeom hϱ₀1 hsep S
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
    (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a hB₁ hG
    (torusHessianMatrix b τ (fun l ↦ φ (U l))) Ξ hE₀ he hr hϱR hK hΞ p hlam hlamle
    (by positivity) hC₇ hrate hsum c₀ s hA hs hP x μ
  refine hW.trans_eq ?_
  ring

end GaugeDefect

/-- **Witness of the hypotheses of
`IsUniformAveragingFrame.exists_norm_extend_gaugeDefect_on_zpow_le`, jointly**: at the contour
frames of the tower for the adjoint representation, the constant domains, `S = univ`, the flat
field (plaquettes at `1`, current `0`), `Ξ = 0` with `e = 0` and every source in `Y_p`, all the
hypotheses hold together; the conclusion is stated.
Exercises: (i) premise satisfiability only. At `S = univ`, the flat field and `Ξ = 0` neither the
Dirichlet boundary nor `Ξ` is exercised; a domain `S ≠ univ` with a curved background and `Ξ ≠ 0`
is not compiled here. -/
theorem exists_norm_extend_gaugeDefect_on_zpow_le_contourFrame_const_univ [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z)) [Nonempty ι] (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) (p : ℤ) :
    ∃ (C CΞ lam₀ : ℝ) (ν₀ : ℕ), 0 ≤ C ∧ 0 ≤ CΞ ∧ 0 < lam₀ ∧
      ∀ (N : ℕ) [NeZero N], ν₀ ≤ N → ∀ (k : ℕ) (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ εJ : ℝ, 0 ≤ εJ → ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N k)) (s : (ι → ZMod (towerSize L N k)) × κ → ℂ) (A : ℝ),
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k (fun _ ↦ univ) y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) y c₀))) →
      ∀ (x : ι → ZMod (towerSize L N k)) (μ : ι),
      ‖euclideanField (Function.extend Subtype.val
        (((torusHessianMatrix b τ
              (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) -
            0).submatrix (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ → _)
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ → _) *
          (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
              ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))).submatrix
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ → _)
            (Subtype.val : {x : (ι → ZMod (towerSize L N k)) × κ //
              x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} → _)) *ᵥ
          ((multiscaleOperatorOn univ L k (fun _ ↦ univ)
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
              (cellKernelMatrix L k (fun _ ↦ univ) (fun c z ↦ contourFrame _ L N k F
                (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a)⁻¹ *ᵥ
            (multiscaleLandauProjection univ L k (fun _ ↦ univ)
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
              (cellKernelMatrix L k (fun _ ↦ univ) (fun c z ↦ contourFrame _ L N k F
                (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
              fun z : {x : (ι → ZMod (towerSize L N k)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦ s z.1))) 0) (x, μ)‖ ≤
        (C * εJ + CΞ * 0) * A * layerScale L k (fun _ ↦ univ) x ^ (p - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) x c₀)) := by
  have hCρ : (0 : ℝ) ≤ 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖ := by positivity
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) (selfAdjoint.adjointColour b τ hτ hb)
      hCρ (fun u ↦ selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb u) hL ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨C, CΞ, lam₀, ϱ₀, ε₂, ν₀, hC0, hCΞ, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_extend_gaugeDefect_on_zpow_le b hτ hτs hb proj hproj hγ hε₀ hC hL ha
      le_rfl p
  refine ⟨C, CΞ, lam₀, ν₀, hC0, hCΞ, hlam₀, fun N _ hN k o ho ho' F hF εJ hεJ lam hlam hlamle c₀
    s A hs x μ ↦ ?_⟩
  have hL1 : 1 ≤ L := by omega
  have hLn : L ^ k ∣ towerSize L N k := ⟨N, towerSize_eq k⟩
  obtain ⟨hgeom, hsep⟩ := isMultiscaleGeometry_const_univ_and_separated (ι := ι) hL1 hLn ϱ₀
  have h1 : (fun l ↦ (MonoidHom.id (unitary B))
      ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) = 1 := rfl
  have hJ : ∀ l : LatticeLink (ι → ZMod (towerSize L N k)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k))) proj 1
        (fun l ↦ (MonoidHom.id (unitary B))
          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) l‖ ≤
        εJ / layerScale L k (fun _ ↦ univ) l.site ^ 3 := fun l ↦ by
    rw [h1, current_one, norm_zero]
    exact div_nonneg hεJ (pow_nonneg (layerScale_pos hL1 _).le 3)
  have hΞ : ∀ (v : ((ι → ZMod (towerSize L N k)) × ι) × κ → ℂ)
      (y : (ι → ZMod (towerSize L N k)) × ι),
      ‖euclideanField ((0 : Matrix (((ι → ZMod (towerSize L N k)) × ι) × κ)
        (((ι → ZMod (towerSize L N k)) × ι) × κ) ℂ) *ᵥ v) y‖ ≤
        0 / layerScale L k (fun _ ↦ univ) y.1 ^ 2 *
          ⨆ z : {z : (ι → ZMod (towerSize L N k)) × ι // ((SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist z.1 y.1 :
              ℝ) ≤ 0 * layerScale L k (fun _ ↦ univ) y.1}, ‖euclideanField v z.1‖ := fun v y ↦ by
    have h0 : euclideanField ((0 : Matrix (((ι → ZMod (towerSize L N k)) × ι) × κ)
        (((ι → ZMod (towerSize L N k)) × ι) × κ) ℂ) *ᵥ v) y = 0 := by
      ext i
      simp [euclideanField]
    rw [h0, norm_zero, zero_div, zero_mul]
  exact H N k k (fun _ ↦ univ) hgeom le_rfl (Nat.zero_le _) hN hsep univ
    (fun z hz ↦ absurd (mem_univ z) hz) o ho ho' F hF 1 0 le_rfl hε₂.le
    (fun pl ↦ by simp [plaquetteHolonomy, squareHolonomy]) εJ hεJ hJ 0 0 le_rfl hΞ lam hlam
    hlamle c₀ s A hs x μ

end LatticeGauge

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_extend_restrict_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_extend_restrict_le

/-- info:
'LatticeGauge.Multiscale.extend_bondOn_apply_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.extend_bondOn_apply_eq_zero

/-- info:
'LatticeGauge.Multiscale.extend_submatrix_mulVec_apply_bondOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.extend_submatrix_mulVec_apply_bondOn

/-- info:
'LatticeGauge.Multiscale.extend_mulVec_restrict_eq_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.extend_mulVec_restrict_eq_sub

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_extend_mulVec_restrict_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_extend_mulVec_restrict_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_mulVec_mulVec_extend_le_of_cells_of_entry_adjacent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_mulVec_mulVec_extend_le_of_cells_of_entry_adjacent

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_torusDiffMatrix_mulVec_mulVec_extend_le_of_cells'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_torusDiffMatrix_mulVec_mulVec_extend_le_of_cells

/-- info:
'LatticeGauge.Multiscale.euclideanField_extend_bondOn_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.euclideanField_extend_bondOn_eq_zero

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_extend_gaugeDefect_on_le_of_cells'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_extend_gaugeDefect_on_le_of_cells

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_extend_gaugeDefect_on_zpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_extend_gaugeDefect_on_zpow_le

/-- info:
'LatticeGauge.exists_norm_extend_gaugeDefect_on_zpow_le_contourFrame_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_extend_gaugeDefect_on_zpow_le_contourFrame_const_univ
