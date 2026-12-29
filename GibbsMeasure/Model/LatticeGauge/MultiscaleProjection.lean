/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGlobal

/-!
# Steps towards `R(U)` and `H′(U)` on nested domains

T. Bałaban, CMP 99 (1985), 389, Theorems 3.1–3.2 composed: on the torus `(ℤ/n)^ι` with nested
domains of blocks, Dirichlet conditions outside a union of cells `S`, the multiscale Green function
`G′ = (Ω₀ (Δ_U + Q′* W Q′) Ω₀)⁻¹` (`multiscaleOperatorOn`), an averaging `Q′` of the cells
(`IsCellAverage`) and the coarse operator `K = Q′ G′² Q′*` (`cornerGreenSq`), the composite
`G′ Q′* K⁻¹ Q′ G′` maps a source on one cell to a field decaying in the layer distance from the
cell, with no scale factor. This file proves the coarse steps:

* `norm_averageOn_mulVec_le`: the average of a field `A ℓ^p e^{-δ d(·, c)}` is at most
  `|κ| A e^{δ d} ℓ_i^{d+p} e^{-δ d(i, c)}` at the corner `i`;
* `norm_mulVec_le_of_cornerGreenSq_decay`: a coarse kernel with the decay (3.48)
  (`exists_norm_inv_cornerGreenSq_apply_le`) maps `A ℓ^{d+2} e^{-δ d(·, c)}` to
  `C A ℓ^{-2} e^{-(δ₄/2) d(·, c)}` for `0 < δ₄ ≤ min (δ₃ - d log L / (ϱ - 1)) δ`, through the
  ratio of scales `sqrt_layerScale_pow_le` and the sum over the corners `sum_cornerIndex_exp_le`;
* `norm_averageOn_conjTranspose_mulVec_le`: the adjoint spreads a coarse field `A ℓ^{-p} e^{-δ d}`
  over the cells, `|κ| A e^{δ d} ℓ^{-p} e^{-δ d(·, c)}`.

The steps through `G′` ((3.42) on cells, `exists_norm_dirichletSolution_cellKernel_le`) and the
assembled bounds of `R(U)` and `H′(U)` are in
`GibbsMeasure.Model.LatticeGauge.MultiscaleLandauBound`.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

open Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-! ### The averaging and its adjoint on decaying fields -/

section Average

omit [DecidableEq κ] in
/-- **The sites of the cell of a site**: same scale, and within layer distance `d` of the corner. -/
theorem layerScale_eq_and_layerDist_le_of_layerCorner_eq (hgeom : IsMultiscaleGeometry L k Ω)
    {x c : ι → ZMod n} (h : layerCorner L k Ω x = c) :
    layerScale L k Ω x = layerScale L k Ω c ∧ layerDist 𝕋 (L : ℝ) k Ω c x ≤ Fintype.card ι := by
  have hL0 : 0 < L := hgeom.one_le
  subst h
  refine ⟨?_, layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block x⟩
  simp only [layerScale]
  rw [layer_layerCorner hL0 hgeom.nested hgeom.block x]

omit [DecidableEq κ] in
/-- **The average of a decaying field**: if `‖u(y)‖ ≤ A ℓ(y)^p e^{-δ d(y, c)}` on `S`, then at
every corner `i`, `‖(Q′ u)(i)‖ ≤ |κ| A e^{δ d} ℓ_i^{d+p} e^{-δ d(i, c)}`. -/
theorem norm_averageOn_mulVec_le (hgeom : IsMultiscaleGeometry L k Ω)
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    (S : Finset (ι → ZMod n)) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ) (p : ℕ) (c : ι → ZMod n)
    (u : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ)
    (hu : ∀ y, ‖u y‖ ≤ A * layerScale L k Ω y.1.1 ^ p *
      Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω y.1.1 c)))
    (i : CornerIndex L k Ω S κ) :
    ‖(averageOn S L k Ω Q *ᵥ u) i‖ ≤ Fintype.card κ * A * Real.exp (δ * Fintype.card ι) *
      layerScale L k Ω i.1.1 ^ (Fintype.card ι + p) *
        Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω i.1.1 c)) := by
  classical
  have hL0 : 0 < L := hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  set ℓ := layerScale L k Ω i.1.1
  set E := Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω i.1.1 c))
  have hℓ0 : 0 < ℓ := layerScale_pos hL0 _
  set M := A * Real.exp (δ * Fintype.card ι) * ℓ ^ p * E
  have hM : 0 ≤ M := by positivity
  set g : (ι → ZMod n) × κ → ℝ := fun y ↦ if layerCorner L k Ω y.1 = i.1.1 then M else 0
  have hterm : ∀ y : {x : (ι → ZMod n) × κ // x.1 ∈ S}, ‖Q i.1 y.1 * u y‖ ≤ g y.1 := fun y ↦ by
    by_cases hy : Q i.1 y.1 = 0
    · rw [hy, zero_mul, norm_zero]
      simp only [g]
      split_ifs <;> simp [hM]
    have hyc := hsupp i.1 y.1 hy
    obtain ⟨hℓ, hD⟩ := layerScale_eq_and_layerDist_le_of_layerCorner_eq hgeom hyc
    simp only [g, hyc, ↓reduceIte]
    rw [norm_mul]
    have htri := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0' i.1.1 y.1.1 c
    calc ‖Q i.1 y.1‖ * ‖u y‖ ≤ 1 * (A * layerScale L k Ω y.1.1 ^ p *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω y.1.1 c))) :=
          mul_le_mul (hent _ _) (hu y) (norm_nonneg _) zero_le_one
      _ ≤ M := by
          rw [one_mul, hℓ]
          have hexp : Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω y.1.1 c)) ≤
              Real.exp (δ * Fintype.card ι) * E := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.2 ?_
            nlinarith [mul_le_mul_of_nonneg_left hD hδ, mul_le_mul_of_nonneg_left htri hδ]
          calc A * layerScale L k Ω i.1.1 ^ p * Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω y.1.1 c))
              ≤ A * layerScale L k Ω i.1.1 ^ p * (Real.exp (δ * Fintype.card ι) * E) := by
                gcongr
            _ = M := by simp only [M, ℓ]; ring
  have hsum : ∑ y : {x : (ι → ZMod n) × κ // x.1 ∈ S}, g y.1 ≤ ∑ y, g y := by
    rw [← Finset.sum_subtype (univ.filter fun x : (ι → ZMod n) × κ ↦ x.1 ∈ S) (by simp) g]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ ↦ by
      simp only [g]
      split_ifs <;> simp [hM]
  have hcount : ∑ y, g y = Fintype.card κ * ℓ ^ Fintype.card ι * M := by
    have hc : layerCorner L k Ω i.1.1 = i.1.1 := i.2.1
    calc ∑ y, g y
        = ∑ y₁ : ι → ZMod n, ∑ _j : κ, (if layerCorner L k Ω y₁ = i.1.1 then M else 0) :=
          Fintype.sum_prod_type _
      _ = ∑ y₁ : ι → ZMod n, (Fintype.card κ : ℝ) *
            (if layerCorner L k Ω y₁ = i.1.1 then M else 0) :=
          sum_congr rfl fun y₁ _ ↦ by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = Fintype.card κ * (((univ.filter fun y₁ ↦ layerCorner L k Ω y₁ = i.1.1).card : ℝ) *
            M) := by
          rw [← mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = _ := by
          rw [card_filter_layerCorner_eq hL0 hgeom.pow_dvd hgeom.nested hgeom.block hc]
          ring
  calc ‖(averageOn S L k Ω Q *ᵥ u) i‖ = ‖∑ y, Q i.1 y.1 * u y‖ := by
        simp only [averageOn, mulVec, dotProduct, submatrix_apply]
    _ ≤ ∑ y, ‖Q i.1 y.1 * u y‖ := norm_sum_le _ _
    _ ≤ ∑ y : {x : (ι → ZMod n) × κ // x.1 ∈ S}, g y.1 := sum_le_sum fun y _ ↦ hterm y
    _ ≤ _ := hsum.trans (le_of_eq hcount)
    _ = _ := by simp only [M, E, ℓ]; ring

omit [DecidableEq κ] in
/-- **The adjoint of the averaging on a decaying coarse field**: if
`‖w(i)‖ ≤ A ℓ_i^{-p} e^{-δ d(i, c)}`, then
`‖(Q′* w)(y)‖ ≤ |κ| A e^{δ d} ℓ(y)^{-p} e^{-δ d(y, c)}`. -/
theorem norm_averageOn_conjTranspose_mulVec_le (hgeom : IsMultiscaleGeometry L k Ω)
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    (S : Finset (ι → ZMod n)) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ) (p : ℕ) (c : ι → ZMod n)
    (w : CornerIndex L k Ω S κ → ℂ)
    (hw : ∀ i : CornerIndex L k Ω S κ, ‖w i‖ ≤ A / layerScale L k Ω i.1.1 ^ p *
      Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω i.1.1 c)))
    (y : {x : (ι → ZMod n) × κ // x.1 ∈ S}) :
    ‖((averageOn S L k Ω Q)ᴴ *ᵥ w) y‖ ≤ Fintype.card κ * A * Real.exp (δ * Fintype.card ι) /
      layerScale L k Ω y.1.1 ^ p * Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω y.1.1 c)) := by
  classical
  have hL0 : 0 < L := hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  set ℓ := layerScale L k Ω y.1.1
  have hℓ0 : 0 < ℓ := layerScale_pos hL0 _
  set E := Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω y.1.1 c))
  set M := A * Real.exp (δ * Fintype.card ι) / ℓ ^ p * E
  have hM : 0 ≤ M := by positivity
  set c₀ := layerCorner L k Ω y.1.1
  set g : (ι → ZMod n) × κ → ℝ := fun b ↦ if b.1 = c₀ then M else 0
  have hterm : ∀ i : CornerIndex L k Ω S κ, ‖(averageOn S L k Ω Q)ᴴ y i * w i‖ ≤ g i.1 :=
    fun i ↦ by
      have hQ : (averageOn S L k Ω Q)ᴴ y i = star (Q i.1 y.1) := by
        simp [averageOn, conjTranspose_apply]
      by_cases hy : Q i.1 y.1 = 0
      · rw [hQ, hy, star_zero, zero_mul, norm_zero]
        simp only [g]
        split_ifs <;> simp [hM]
      have hyc := hsupp i.1 y.1 hy
      obtain ⟨hℓ, hD⟩ := layerScale_eq_and_layerDist_le_of_layerCorner_eq hgeom hyc
      have hic : i.1.1 = c₀ := hyc.symm
      simp only [g, hic, ↓reduceIte]
      rw [hQ, norm_mul, norm_star]
      have htri := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0' y.1.1 i.1.1 c
      have hcomm := layerDist_comm (G := 𝕋) (k := k) (Ω := Ω) hL0' y.1.1 i.1.1
      calc ‖Q i.1 y.1‖ * ‖w i‖ ≤ 1 * (A / layerScale L k Ω i.1.1 ^ p *
            Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω i.1.1 c))) :=
            mul_le_mul (hent _ _) (hw i) (norm_nonneg _) zero_le_one
        _ ≤ M := by
            rw [one_mul, ← hℓ]
            have hexp : Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω i.1.1 c)) ≤
                Real.exp (δ * Fintype.card ι) * E := by
              rw [← Real.exp_add]
              refine Real.exp_le_exp.2 ?_
              nlinarith [mul_le_mul_of_nonneg_left hD hδ, mul_le_mul_of_nonneg_left htri hδ]
            calc A / ℓ ^ p * Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω i.1.1 c))
                ≤ A / ℓ ^ p * (Real.exp (δ * Fintype.card ι) * E) := by gcongr
              _ = M := by simp only [M]; ring
  have hsum : ∑ i : CornerIndex L k Ω S κ, g i.1 ≤ ∑ b, g b := by
    rw [← Finset.sum_subtype (univ.filter fun b : (ι → ZMod n) × κ ↦
      layerCorner L k Ω b.1 = b.1 ∧ b.1 ∈ S) (by simp) g]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun b _ _ ↦ by
      simp only [g]
      split_ifs <;> simp [hM]
  have hcount : ∑ b, g b = Fintype.card κ * M := by
    rw [Fintype.sum_prod_type]
    simp only [g]
    rw [sum_eq_single c₀ (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp
  calc ‖((averageOn S L k Ω Q)ᴴ *ᵥ w) y‖ = ‖∑ i, (averageOn S L k Ω Q)ᴴ y i * w i‖ := by
        simp only [mulVec, dotProduct]
    _ ≤ ∑ i, ‖(averageOn S L k Ω Q)ᴴ y i * w i‖ := norm_sum_le _ _
    _ ≤ ∑ i : CornerIndex L k Ω S κ, g i.1 := sum_le_sum fun i _ ↦ hterm i
    _ ≤ _ := hsum.trans (le_of_eq hcount)
    _ = _ := by simp only [M, E, ℓ]; ring

omit [DecidableEq κ] in
/-- A cell sum preserves every layer-Lipschitz exponential weight, with the cell volume
and the variation of the weight inside one cell explicit. -/
theorem norm_averageOn_mulVec_le_of_weight (hgeom : IsMultiscaleGeometry L k Ω)
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1)
    (hent : ∀ b y, ‖Q b y‖ ≤ 1) (S : Finset (ι → ZMod n))
    {A t : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t) (w : (ι → ZMod n) → ℝ)
    (hw : ∀ x y, w x ≤ layerDist 𝕋 (L : ℝ) k Ω x y + w y)
    (u : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ)
    (hu : ∀ y, ‖u y‖ ≤ A * Real.exp (-(t * w y.1.1))) (i : CornerIndex L k Ω S κ) :
    ‖(averageOn S L k Ω Q *ᵥ u) i‖ ≤
      (Fintype.card κ * A * Real.exp (t * Fintype.card ι)) *
        layerScale L k Ω i.1.1 ^ Fintype.card ι * Real.exp (-(t * w i.1.1)) := by
  classical
  let v := fun y : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
    if layerCorner L k Ω y.1.1 = i.1.1 then u y else 0
  have hv : ∀ y, ‖v y‖ ≤ A * Real.exp (t * Fintype.card ι) *
      Real.exp (-(t * w i.1.1)) := by
    intro y
    dsimp only [v]
    split_ifs with hy
    · rw [mul_assoc]
      refine (hu y).trans (mul_le_mul_of_nonneg_left ?_ hA)
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have hd := (layerScale_eq_and_layerDist_le_of_layerCorner_eq hgeom hy).2
      have hh := hw i.1.1 y.1.1
      nlinarith only [mul_le_mul_of_nonneg_left hh ht,
        mul_le_mul_of_nonneg_left hd ht]
    · simp only [norm_zero]
      positivity
  have he' : (averageOn S L k Ω Q *ᵥ u) i = (averageOn S L k Ω Q *ᵥ v) i := by
    simp only [mulVec, dotProduct, averageOn, submatrix_apply]
    apply sum_congr rfl
    intro y _
    by_cases hy : Q i.1 y.1 = 0
    · simp only [hy, zero_mul]
    · simp only [v, hsupp _ _ hy, ↓reduceIte]
  rw [he']
  have hh := norm_averageOn_mulVec_le hgeom hsupp hent S
    (show 0 ≤ A * Real.exp (t * Fintype.card ι) * Real.exp (-(t * w i.1.1)) by positivity)
    (δ := 0) le_rfl 0 i.1.1 v (by simpa using hv) i
  simpa [mul_assoc, mul_left_comm, mul_comm] using hh

omit [DecidableEq κ] in
/-- The adjoint cell sum preserves the same exponential weight and scale power.
Only the coarse row at the corner of the observed cell contributes. -/
theorem norm_averageOn_conjTranspose_mulVec_le_of_weight
    (hgeom : IsMultiscaleGeometry L k Ω)
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1)
    (hent : ∀ b y, ‖Q b y‖ ≤ 1) (S : Finset (ι → ZMod n))
    {A t : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t) (p : ℕ) (w : (ι → ZMod n) → ℝ)
    (hw : ∀ x y, w x ≤ layerDist 𝕋 (L : ℝ) k Ω x y + w y)
    (v : CornerIndex L k Ω S κ → ℂ)
    (hv : ∀ i, ‖v i‖ ≤ A / layerScale L k Ω i.1.1 ^ p * Real.exp (-(t * w i.1.1)))
    (y : {x : (ι → ZMod n) × κ // x.1 ∈ S}) :
    ‖((averageOn S L k Ω Q)ᴴ *ᵥ v) y‖ ≤
      (Fintype.card κ * A * Real.exp (t * Fintype.card ι)) /
        layerScale L k Ω y.1.1 ^ p * Real.exp (-(t * w y.1.1)) := by
  classical
  have hℓ (x : ι → ZMod n) : 0 < layerScale L k Ω x :=
    layerScale_pos hgeom.one_le x
  let v' := fun i : CornerIndex L k Ω S κ ↦
    if i.1.1 = layerCorner L k Ω y.1.1 then v i else 0
  have hv' : ∀ i, ‖v' i‖ ≤
      (A * Real.exp (t * Fintype.card ι) * Real.exp (-(t * w y.1.1))) /
        layerScale L k Ω i.1.1 ^ p := by
    intro i
    dsimp only [v']
    split_ifs with hi
    · refine (hv i).trans ?_
      have he : Real.exp (-(t * w i.1.1)) ≤
          Real.exp (t * Fintype.card ι) * Real.exp (-(t * w y.1.1)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        have hd := (layerScale_eq_and_layerDist_le_of_layerCorner_eq hgeom hi.symm).2
        have hh := hw y.1.1 i.1.1
        rw [layerDist_comm (Nat.cast_nonneg L) y.1.1 i.1.1] at hh
        nlinarith only [mul_le_mul_of_nonneg_left hh ht,
          mul_le_mul_of_nonneg_left hd ht]
      calc
        _ ≤ A / layerScale L k Ω i.1.1 ^ p *
            (Real.exp (t * Fintype.card ι) * Real.exp (-(t * w y.1.1))) :=
          mul_le_mul_of_nonneg_left he (div_nonneg hA (pow_pos (hℓ _) p).le)
        _ = _ := by ring
    · simp only [norm_zero]
      exact div_nonneg (by positivity) (pow_pos (hℓ _) p).le
  have he : ((averageOn S L k Ω Q)ᴴ *ᵥ v) y =
      ((averageOn S L k Ω Q)ᴴ *ᵥ v') y := by
    simp only [mulVec, dotProduct, averageOn, conjTranspose_apply, submatrix_apply]
    apply sum_congr rfl
    intro i _
    by_cases hi : Q i.1 y.1 = 0
    · simp only [hi, star_zero, zero_mul]
    · simp only [v', (hsupp _ _ hi).symm, ↓reduceIte]
  rw [he]
  have hh := norm_averageOn_conjTranspose_mulVec_le hgeom hsupp hent S
    (show 0 ≤ A * Real.exp (t * Fintype.card ι) * Real.exp (-(t * w y.1.1)) by positivity)
    (δ := 0) le_rfl p y.1.1 v' (by simpa using hv') y
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hh

end Average

/-! ### The coarse inverse on decaying fields -/

section Coarse

omit [DecidableEq κ] in
/-- `√(ℓ^{d+4}) = √(ℓ^d) ℓ²` and `ℓ^{d+2} = √(ℓ^d)² ℓ²`. -/
theorem sqrt_pow_add_four_eq {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (d : ℕ) :
    Real.sqrt (ℓ ^ (d + 4)) = Real.sqrt (ℓ ^ d) * ℓ ^ 2 ∧
      ℓ ^ (d + 2) = Real.sqrt (ℓ ^ d) ^ 2 * ℓ ^ 2 := by
  constructor
  · rw [pow_add, Real.sqrt_mul (by positivity), show ℓ ^ 4 = (ℓ ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  · rw [Real.sq_sqrt (by positivity), pow_add]

omit [DecidableEq κ] in
/-- **A coarse kernel with the decay of (3.48) on a decaying coarse field**: if
`‖K(i, j)‖ √(ℓ_i^{d+4}) √(ℓ_j^{d+4}) ≤ B e^{-δ₃ d(i, j)}` and `‖v(j)‖ ≤ A ℓ_j^{d+2} e^{-δ d(j, c)}`,
then `‖(K v)(i)‖ ≤ B A L^d |κ| S(δ₄/2) ℓ_i^{-2} e^{-(δ₄/2) d(i, c)}` for every
`0 < δ₄ ≤ min (δ₃ - d θ) δ`, `θ = log L / (ϱ - 1)`, with `2 d log L ≤ (δ₄/4)(ϱ - 1)`. -/
theorem norm_mulVec_le_of_cornerGreenSq_decay (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (S : Finset (ι → ZMod n)) {K : Matrix (CornerIndex L k Ω S κ) (CornerIndex L k Ω S κ) ℂ}
    {B δ₃ A δ : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A) (hδ : 0 < δ)
    (hK : ∀ i j, ‖K i j‖ * (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
      Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) ≤
        B * Real.exp (-(δ₃ * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)))
    {δ₄ : ℝ} (hδ₄ : 0 < δ₄) (hδ₄a : δ₄ ≤ δ₃ - Fintype.card ι * (Real.log L / (ϱ - 1)))
    (hδ₄b : δ₄ ≤ δ) (hcond : 2 * Fintype.card ι * Real.log L ≤ δ₄ / 2 / 2 * (ϱ - 1))
    (c : ι → ZMod n) (v : CornerIndex L k Ω S κ → ℂ)
    (hv : ∀ j : CornerIndex L k Ω S κ, ‖v j‖ ≤ A * layerScale L k Ω j.1.1 ^ (Fintype.card ι + 2) *
      Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω j.1.1 c)))
    (i : CornerIndex L k Ω S κ) :
    ‖(K *ᵥ v) i‖ ≤ B * A * (L : ℝ) ^ Fintype.card ι *
      (Fintype.card κ * layerSumConst (Fintype.card ι) L (δ₄ / 2)) /
      layerScale L k Ω i.1.1 ^ 2 * Real.exp (-(δ₄ / 2 * layerDist 𝕋 (L : ℝ) k Ω i.1.1 c)) := by
  classical
  set d := Fintype.card ι
  set θ := Real.log L / (ϱ - 1)
  have hL0 : 0 < L := hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  set D := fun x y : ι → ZMod n ↦ layerDist 𝕋 (L : ℝ) k Ω x y
  set ℓ := fun x : ι → ZMod n ↦ layerScale L k Ω x
  have hℓ : ∀ x, 0 < ℓ x := fun x ↦ layerScale_pos hL0 x
  set sq := fun x : ι → ZMod n ↦ Real.sqrt (ℓ x ^ d)
  have hsq : ∀ x, 0 < sq x := fun x ↦ Real.sqrt_pos.2 (pow_pos (hℓ x) d)
  have hterm : ∀ j : CornerIndex L k Ω S κ, ‖K i j * v j‖ ≤
      B * A * (L : ℝ) ^ d / ℓ i.1.1 ^ 2 * (Real.exp (-(δ₄ / 2 * D i.1.1 c)) *
        Real.exp (-(δ₄ / 2 * D i.1.1 j.1.1))) := fun j ↦ by
    obtain ⟨hi4, -⟩ := sqrt_pow_add_four_eq (hℓ i.1.1).le d
    obtain ⟨hj4, hj2⟩ := sqrt_pow_add_four_eq (hℓ j.1.1).le d
    have hsi := hsq i.1.1
    have hsj := hsq j.1.1
    have hℓi := hℓ i.1.1
    have hℓj := hℓ j.1.1
    have hKij : ‖K i j‖ ≤ B * Real.exp (-(δ₃ * D i.1.1 j.1.1)) /
        (sq i.1.1 * ℓ i.1.1 ^ 2 * (sq j.1.1 * ℓ j.1.1 ^ 2)) := by
      have h := hK i j
      simp only [ℓ] at hi4 hj4
      rw [hi4, hj4] at h
      rw [le_div_iff₀ (by positivity)]
      exact h
    have hs := sqrt_layerScale_pow_le hgeom hϱ hsep d i.1.1 j.1.1
    have htri := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0' i.1.1 j.1.1 c
    have hDij : 0 ≤ D i.1.1 j.1.1 := layerDist_nonneg hL0' _ _
    have hDjc : 0 ≤ D j.1.1 c := layerDist_nonneg hL0' _ _
    rw [norm_mul]
    calc ‖K i j‖ * ‖v j‖
        ≤ (B * Real.exp (-(δ₃ * D i.1.1 j.1.1)) /
            (sq i.1.1 * ℓ i.1.1 ^ 2 * (sq j.1.1 * ℓ j.1.1 ^ 2))) *
          (A * (sq j.1.1 ^ 2 * ℓ j.1.1 ^ 2) * Real.exp (-(δ * D j.1.1 c))) := by
          refine mul_le_mul hKij ((hv j).trans (le_of_eq ?_)) (norm_nonneg _) (by positivity)
          simp only [ℓ] at hj2
          rw [hj2]
      _ = B * A / ℓ i.1.1 ^ 2 * (sq j.1.1 / sq i.1.1) *
          (Real.exp (-(δ₃ * D i.1.1 j.1.1)) * Real.exp (-(δ * D j.1.1 c))) := by
          field_simp
      _ ≤ B * A / ℓ i.1.1 ^ 2 * ((L : ℝ) ^ d * Real.exp (d * θ * D i.1.1 j.1.1)) *
          (Real.exp (-(δ₃ * D i.1.1 j.1.1)) * Real.exp (-(δ * D j.1.1 c))) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (by positivity)
          rw [div_le_iff₀ hsi]
          calc sq j.1.1 ≤ (L : ℝ) ^ d * sq i.1.1 * Real.exp (d * θ * D i.1.1 j.1.1) := hs
            _ = _ := by ring
      _ = B * A * (L : ℝ) ^ d / ℓ i.1.1 ^ 2 *
          Real.exp (-((δ₃ - d * θ) * D i.1.1 j.1.1 + δ * D j.1.1 c)) := by
          rw [show Real.exp (-((δ₃ - d * θ) * D i.1.1 j.1.1 + δ * D j.1.1 c)) =
              Real.exp (d * θ * D i.1.1 j.1.1) * (Real.exp (-(δ₃ * D i.1.1 j.1.1)) *
                Real.exp (-(δ * D j.1.1 c))) by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf]
          ring
      _ ≤ _ := by
          rw [← Real.exp_add]
          gcongr
          nlinarith [mul_le_mul_of_nonneg_right hδ₄a hDij, mul_le_mul_of_nonneg_right hδ₄b hDjc,
            mul_le_mul_of_nonneg_left htri hδ₄.le]
  have hsum := sum_cornerIndex_exp_le hgeom hϱ hsep (κ := κ) (half_pos hδ₄) hcond S i.1.1
  calc ‖(K *ᵥ v) i‖ = ‖∑ j, K i j * v j‖ := by simp only [mulVec, dotProduct]
    _ ≤ ∑ j, ‖K i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ j : CornerIndex L k Ω S κ, B * A * (L : ℝ) ^ d / ℓ i.1.1 ^ 2 *
          (Real.exp (-(δ₄ / 2 * D i.1.1 c)) * Real.exp (-(δ₄ / 2 * D i.1.1 j.1.1))) :=
        sum_le_sum fun j _ ↦ hterm j
    _ = B * A * (L : ℝ) ^ d / ℓ i.1.1 ^ 2 * Real.exp (-(δ₄ / 2 * D i.1.1 c)) *
          ∑ j : CornerIndex L k Ω S κ, Real.exp (-(δ₄ / 2 * D i.1.1 j.1.1)) := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ ↦ by ring
    _ ≤ B * A * (L : ℝ) ^ d / ℓ i.1.1 ^ 2 * Real.exp (-(δ₄ / 2 * D i.1.1 c)) *
          (Fintype.card κ * layerSumConst d L (δ₄ / 2)) := by
        have := hℓ i.1.1
        gcongr
    _ = _ := by simp only [ℓ, D, d]; ring

omit [DecidableEq κ] in
/-- **The coarse inverse on a coarse field of the cell-sum size**: if
`‖K(i, j)‖ √(ℓ_i^{d+4}) √(ℓ_j^{d+4}) ≤ B e^{-δ₃ d(i, j)}` and `‖X(j)‖ ≤ N ℓ_j^d`, then
`ℓ_i^4 ‖(K X)(i)‖ ≤ B L^{d+4} L^d |κ| S(δ₃/2) N`, for `(2d + 4) log L ≤ (δ₃/2)(ϱ - 1)` and
`2 d log L ≤ (δ₃/4)(ϱ - 1)`. -/
theorem norm_mulVec_le_of_cornerGreenSq_decay_of_sum {ϱ : ℝ}
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (S : Finset (ι → ZMod n)) {K : Matrix (CornerIndex L k Ω S κ) (CornerIndex L k Ω S κ) ℂ}
    {B δ₃ N : ℝ} (hB : 0 ≤ B) (hδ₃ : 0 < δ₃)
    (hK : ∀ i j, ‖K i j‖ * (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
      Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) ≤
        B * Real.exp (-(δ₃ * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)))
    (hrate : (2 * Fintype.card ι + 4) * Real.log L ≤ δ₃ / 2 * (ϱ - 1))
    (hcond : 2 * Fintype.card ι * Real.log L ≤ δ₃ / 2 / 2 * (ϱ - 1))
    (X : CornerIndex L k Ω S κ → ℂ)
    (hX : ∀ j, ‖X j‖ ≤ N * layerScale L k Ω j.1.1 ^ Fintype.card ι)
    (i : CornerIndex L k Ω S κ) :
    layerScale L k Ω i.1.1 ^ 4 * ‖(K *ᵥ X) i‖ ≤ B * (L : ℝ) ^ (Fintype.card ι + 4) *
      (L : ℝ) ^ Fintype.card ι * (Fintype.card κ * layerSumConst (Fintype.card ι) L (δ₃ / 2)) *
        N := by
  classical
  set d := Fintype.card ι
  have hL0 : 0 < L := hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  set θ := Real.log L / (ϱ - 1)
  have hθ : 0 ≤ θ := div_nonneg (Real.log_nonneg hL1) (by linarith)
  have hθrate : (2 * (d : ℝ) + 4) * θ ≤ δ₃ / 2 := by
    simp only [θ]
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    exact hrate
  set D := fun u v : ι → ZMod n ↦ layerDist 𝕋 (L : ℝ) k Ω u v
  set ℓ := fun x : ι → ZMod n ↦ layerScale L k Ω x
  have hℓ : ∀ x, 0 < ℓ x := fun x ↦ layerScale_pos hL0 x
  have hN : 0 ≤ N := by
    obtain ⟨j⟩ : Nonempty (CornerIndex L k Ω S κ) := ⟨i⟩
    have h := (norm_nonneg _).trans (hX j)
    have := pow_pos (hℓ j.1.1) d
    exact nonneg_of_mul_nonneg_left h this
  have hterm : ∀ j, ℓ i.1.1 ^ 4 * ‖K i j * X j‖ ≤ B * (L : ℝ) ^ (d + 4) * (L : ℝ) ^ d * N *
      Real.exp (-(δ₃ / 2 * D i.1.1 j.1.1)) := fun j ↦ by
    have hi := hℓ i.1.1
    have hj := hℓ j.1.1
    set si := Real.sqrt (ℓ i.1.1 ^ (d + 4))
    set sj := Real.sqrt (ℓ j.1.1 ^ (d + 4))
    have hsi : 0 < si := Real.sqrt_pos.2 (pow_pos hi _)
    have hsj : 0 < sj := Real.sqrt_pos.2 (pow_pos hj _)
    have hsq : ℓ i.1.1 ^ (d + 4) = si * si := (Real.mul_self_sqrt (by positivity)).symm
    have hs := sqrt_layerScale_pow_le hgeom hϱ hsep (d + 4) j.1.1 i.1.1
    have hDji : D j.1.1 i.1.1 = D i.1.1 j.1.1 := layerDist_comm hL0' _ _
    have hD0 : 0 ≤ D i.1.1 j.1.1 := layerDist_nonneg hL0' _ _
    -- the column of `K`
    have e1 : ‖K i j‖ * ℓ i.1.1 ^ (d + 4) ≤ B * (L : ℝ) ^ (d + 4) *
        Real.exp (-((δ₃ - (d + 4) * θ) * D i.1.1 j.1.1)) := by
      have hs' : si ≤ (L : ℝ) ^ (d + 4) * sj *
          Real.exp ((d + 4 : ℕ) * θ * D i.1.1 j.1.1) := by
        have := hs
        simp only [D] at hDji
        rw [hDji] at this
        exact this
      calc ‖K i j‖ * ℓ i.1.1 ^ (d + 4) = ‖K i j‖ * (si * sj) * (si / sj) := by
            rw [hsq]; field_simp
        _ ≤ B * Real.exp (-(δ₃ * D i.1.1 j.1.1)) *
              ((L : ℝ) ^ (d + 4) * Real.exp ((d + 4 : ℕ) * θ * D i.1.1 j.1.1)) := by
            refine mul_le_mul (hK i j) ?_ (by positivity) (by positivity)
            rw [div_le_iff₀ hsj]
            calc si ≤ (L : ℝ) ^ (d + 4) * sj * Real.exp ((d + 4 : ℕ) * θ * D i.1.1 j.1.1) := hs'
              _ = _ := by ring
        _ = _ := by
            rw [mul_mul_mul_comm, ← Real.exp_add]
            push_cast
            ring_nf
    -- the coarse field
    have e2 : ‖X j‖ ≤ N * ((L : ℝ) ^ d * ℓ i.1.1 ^ d * Real.exp (d * θ * D i.1.1 j.1.1)) := by
      have h1 := layerScale_le_mul_exp_layerDist (k := k) (Ω := Ω) hgeom.one_le hϱ
        hgeom.nested hsep i.1.1 j.1.1
      have h2 : ℓ j.1.1 ^ d ≤ ((L : ℝ) * ℓ i.1.1 * Real.exp (θ * D i.1.1 j.1.1)) ^ d :=
        pow_le_pow_left₀ (hℓ _).le h1 d
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul] at h2
      refine (hX j).trans (mul_le_mul_of_nonneg_left (h2.trans (le_of_eq ?_)) hN)
      ring_nf
    have hexp : Real.exp (-((δ₃ - (d + 4) * θ) * D i.1.1 j.1.1)) *
        Real.exp (d * θ * D i.1.1 j.1.1) ≤ Real.exp (-(δ₃ / 2 * D i.1.1 j.1.1)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_right hθrate hD0]
    have hmain : ℓ i.1.1 ^ 4 * ‖K i j * X j‖ * ℓ i.1.1 ^ d ≤
        B * (L : ℝ) ^ (d + 4) * (L : ℝ) ^ d * N * Real.exp (-(δ₃ / 2 * D i.1.1 j.1.1)) *
          ℓ i.1.1 ^ d := by
      calc ℓ i.1.1 ^ 4 * ‖K i j * X j‖ * ℓ i.1.1 ^ d = (‖K i j‖ * ℓ i.1.1 ^ (d + 4)) * ‖X j‖ := by
            rw [norm_mul]; ring
        _ ≤ (B * (L : ℝ) ^ (d + 4) * Real.exp (-((δ₃ - (d + 4) * θ) * D i.1.1 j.1.1))) *
              (N * ((L : ℝ) ^ d * ℓ i.1.1 ^ d * Real.exp (d * θ * D i.1.1 j.1.1))) :=
            mul_le_mul e1 e2 (norm_nonneg _) (by positivity)
        _ = B * (L : ℝ) ^ (d + 4) * (L : ℝ) ^ d * N * ℓ i.1.1 ^ d *
              (Real.exp (-((δ₃ - (d + 4) * θ) * D i.1.1 j.1.1)) *
                Real.exp (d * θ * D i.1.1 j.1.1)) := by ring
        _ ≤ B * (L : ℝ) ^ (d + 4) * (L : ℝ) ^ d * N * ℓ i.1.1 ^ d *
              Real.exp (-(δ₃ / 2 * D i.1.1 j.1.1)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_right hmain (pow_pos hi d)
  have hsum := sum_cornerIndex_exp_le hgeom hϱ hsep (κ := κ) (half_pos hδ₃) hcond S i.1.1
  calc ℓ i.1.1 ^ 4 * ‖(K *ᵥ X) i‖ = ℓ i.1.1 ^ 4 * ‖∑ j, K i j * X j‖ := by
        simp only [mulVec, dotProduct]
    _ ≤ ℓ i.1.1 ^ 4 * ∑ j, ‖K i j * X j‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_pos (hℓ _) 4).le
    _ = ∑ j, ℓ i.1.1 ^ 4 * ‖K i j * X j‖ := mul_sum _ _ _
    _ ≤ ∑ j : CornerIndex L k Ω S κ, B * (L : ℝ) ^ (d + 4) * (L : ℝ) ^ d * N *
          Real.exp (-(δ₃ / 2 * D i.1.1 j.1.1)) := sum_le_sum fun j _ ↦ hterm j
    _ = B * (L : ℝ) ^ (d + 4) * (L : ℝ) ^ d * N *
          ∑ j : CornerIndex L k Ω S κ, Real.exp (-(δ₃ / 2 * D i.1.1 j.1.1)) :=
        (mul_sum _ _ _).symm
    _ ≤ B * (L : ℝ) ^ (d + 4) * (L : ℝ) ^ d * N *
          (Fintype.card κ * layerSumConst d L (δ₃ / 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring


omit [DecidableEq κ] in
/-- Exponential conjugation of a coarse inverse preserves the source weight. A fixed
half of the kernel rate absorbs its variation; the other half controls scale ratios
and the sum over corners. The kernel and source are in cell-sum normalization. -/
theorem norm_mulVec_le_of_cornerGreenSq_decay_of_weight
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (S : Finset (ι → ZMod n)) {K : Matrix (CornerIndex L k Ω S κ) (CornerIndex L k Ω S κ) ℂ}
    {B β t N : ℝ} (hB : 0 ≤ B) (hβ : 0 < β) (ht : 0 ≤ t) (htβ : t ≤ β / 2)
    (hK : ∀ i j, ‖K i j‖ * (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
      Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) ≤
        B * Real.exp (-(β * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)))
    (hrate : (2 * Fintype.card ι + 4) * Real.log L ≤ β / 2 / 2 * (ϱ - 1))
    (hcond : 2 * Fintype.card ι * Real.log L ≤ β / 2 / 2 / 2 * (ϱ - 1))
    (w : (ι → ZMod n) → ℝ)
    (hw : ∀ x y, w x ≤ layerDist 𝕋 (L : ℝ) k Ω x y + w y)
    (v : CornerIndex L k Ω S κ → ℂ)
    (hv : ∀ j, ‖v j‖ ≤ N * layerScale L k Ω j.1.1 ^ Fintype.card ι *
      Real.exp (-(t * w j.1.1))) (i : CornerIndex L k Ω S κ) :
    layerScale L k Ω i.1.1 ^ 4 * ‖(K *ᵥ v) i‖ ≤
      (B * (L : ℝ) ^ (Fintype.card ι + 4) * (L : ℝ) ^ Fintype.card ι *
        (Fintype.card κ * layerSumConst (Fintype.card ι) L (β / 2 / 2))) *
          N * Real.exp (-(t * w i.1.1)) := by
  classical
  let K' : Matrix (CornerIndex L k Ω S κ) (CornerIndex L k Ω S κ) ℂ :=
    fun i j ↦ (Real.exp (t * (w i.1.1 - w j.1.1)) : ℂ) * K i j
  let v' : CornerIndex L k Ω S κ → ℂ :=
    fun j ↦ (Real.exp (t * w j.1.1) : ℂ) * v j
  have he (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hK' : ∀ i j, ‖K' i j‖ *
      (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
        Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) ≤
      B * Real.exp (-(β / 2 * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)) := by
    intro i j
    simp only [K', norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hK i j) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hB
    apply Real.exp_le_exp.2
    have hd := layerDist_nonneg (G := 𝕋) (k := k) (Ω := Ω) (Nat.cast_nonneg L) i.1.1 j.1.1
    have hh := hw i.1.1 j.1.1
    nlinarith only [mul_le_mul_of_nonneg_left hh ht,
      mul_le_mul_of_nonneg_right htβ hd]
  have hv' : ∀ j, ‖v' j‖ ≤ N * layerScale L k Ω j.1.1 ^ Fintype.card ι := by
    intro j
    simp only [v', norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ Real.exp (t * w j.1.1) *
          (N * layerScale L k Ω j.1.1 ^ Fintype.card ι * Real.exp (-(t * w j.1.1))) :=
        mul_le_mul_of_nonneg_left (hv j) (Real.exp_pos _).le
      _ = _ := by rw [mul_left_comm, mul_assoc, he, mul_one]
  have hmul : (K' *ᵥ v') i = (Real.exp (t * w i.1.1) : ℂ) * (K *ᵥ v) i := by
    simp only [mulVec, dotProduct, K', v', mul_sum]
    apply sum_congr rfl
    intro j _
    have hh : (Real.exp (t * (w i.1.1 - w j.1.1)) : ℂ) *
        (Real.exp (t * w j.1.1) : ℂ) = Real.exp (t * w i.1.1) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      ring
    calc
      _ = ((Real.exp (t * (w i.1.1 - w j.1.1)) : ℂ) *
          (Real.exp (t * w j.1.1) : ℂ)) * (K i j * v j) := by ring
      _ = _ := by rw [hh]
  have hh := norm_mulVec_le_of_cornerGreenSq_decay_of_sum hgeom hϱ hsep S hB
    (half_pos hβ) hK' hrate hcond v' hv' i
  rw [hmul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hh
  have hh' := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-(t * w i.1.1))).le
  have hr : layerScale L k Ω i.1.1 ^ 4 *
      (Real.exp (t * w i.1.1) * ‖(K *ᵥ v) i‖) * Real.exp (-(t * w i.1.1)) =
      layerScale L k Ω i.1.1 ^ 4 * ‖(K *ᵥ v) i‖ := by
    calc
      _ = layerScale L k Ω i.1.1 ^ 4 * ‖(K *ᵥ v) i‖ *
          (Real.exp (t * w i.1.1) * Real.exp (-(t * w i.1.1))) := by ring
      _ = _ := by rw [he, mul_one]
  rwa [hr] at hh'

end Coarse

end LatticeGauge.Multiscale
