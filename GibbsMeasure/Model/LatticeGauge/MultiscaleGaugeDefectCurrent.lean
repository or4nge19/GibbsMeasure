/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.ComplementForm
public import GibbsMeasure.Model.LatticeGauge.TorusHessianMatrixCurrent
public import GibbsMeasure.Model.LatticeGauge.TorusHessianMatrixTower
public import GibbsMeasure.Model.LatticeGauge.MultiscalePatchField
public import GibbsMeasure.Model.LatticeGauge.MultiscaleProfile
public import GibbsMeasure.Model.LatticeGauge.GaugeAverageKernel
public import GibbsMeasure.Model.LatticeGauge.CellPathAverage

/-!
# The form bound of `Δ'_π` under the current at the scale `ℓ⁻³`

T. Bałaban, CMP 99 (1985), 389: `Δ'_π = H - Δ_π` of (3.119)–(3.120), p. 419, pairs the current
`J = D* η⁻² Im ∂U` with three commutator terms, and the print says it is small "because the
function `J` ... is small, if `U` satisfies the condition (3.36)" (p. 419); (3.36), p. 396, asks
`|∂^{η*} ∂^η A| < O(1) M α₀ (L^j η)⁻³` on the cubes of the class, in a gauge of the cube. Here
the hypothesis is the bound of the current itself, `‖J(l)‖ ≤ ε ℓ(l)⁻³` at `η = 1`, on every link
of the torus, `ℓ` the scale of the cell of the site of the link (`layerScale`); the operators
are on all links and plaquettes of the torus (the print's are on a domain with Dirichlet
conditions, p. 417). No plaquette hypothesis is used.

* `norm_diagonal_mul_torusHessianMatrix_mul_torusDiffMatrix_mul_diagonal_apply_le`: an entry of
  `ℓ 𝒦' ℓ²` is at most `2 ‖τ‖ B² L² ε` at an end of the link and `0` elsewhere;
* `l2_opNorm_diagonal_mul_torusHessianMatrix_mul_torusDiffMatrix_mul_diagonal_le`: **the scaled
  matrix `ℓ 𝒦' ℓ²` is `O(ε)`**: `‖ℓ 𝒦' ℓ²‖ ≤ 4 d |κ| ‖τ‖ B² L² ε`, `𝒦' = H D'` the columns on a
  set `S` of sites of `𝒦 = H D`, `B = ∑_c ‖b_c‖`, `d = |ι|`;
* `norm_star_dotProduct_torusHessianMatrix_sub_gaugeComplement_mulVec_le_of_current`: **the form
  bound of `Δ'_π`** for every set `S` and every matrix `𝖵` from the `1`-forms to the gauge
  functions of `S`:
  `‖⟨v, Δ'_π v⟩‖ ≤ 4 d |κ| ‖τ‖ B² L² ε ‖ℓ⁻² 𝖵 ℓ‖ (2 + ‖ℓ⁻¹ D' 𝖵 ℓ‖) ∑ ‖v‖² / ℓ²`;
* `norm_star_dotProduct_gaugeComplement_towerHessianMatrix_mulVec_le_of_current`: the same at the
  Hessian of the action on the finest torus of the tower (`towerHessianMatrix` at depth `0` and
  zero multipliers) and the Landau gauge function of the averages of gauge transformations
  (`gaugeAverageKernel`), the sum over the links.

The scaled norms of `𝖵` and of `D' 𝖵` are not bounded here.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ]

section Count

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq κ] in
/-- The number of pairs `(y, c)` with `y = s` is the number of colours. -/
theorem sum_ite_eq_fst_one (s : X) :
    ∑ y : X × κ, (if s = y.1 then (1 : ℝ) else 0) = Fintype.card κ := by
  simp only [Fintype.sum_prod_type_right]
  simp

omit [LinearOrder ι] [DecidableEq κ] in
/-- The number of triples `((x, μ), c)` with `x = y` is `|ι| |κ|`. -/
theorem sum_ite_fst_fst_eq (y : X) :
    ∑ j : (X × ι) × κ, (if j.1.1 = y then (1 : ℝ) else 0) =
      Fintype.card ι * Fintype.card κ := by
  simp only [Fintype.sum_prod_type_right]
  simp [mul_comm]

omit [LinearOrder ι] [DecidableEq κ] in
/-- The number of triples `((x, μ), c)` with `x + e μ = y` is `|ι| |κ|`. -/
theorem sum_ite_fst_fst_add_eq [AddGroup X] (e : ι → X) (y : X) :
    ∑ j : (X × ι) × κ, (if j.1.1 + e j.1.2 = y then (1 : ℝ) else 0) =
      Fintype.card ι * Fintype.card κ := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp_rw [← eq_sub_iff_add_eq]
  simp

end Count

section Torus

variable {n : ℕ} [NeZero n]

/-- **An entry of the scaled matrix `ℓ 𝒦' ℓ²` under the current at the scale `ℓ⁻³`** (T. Bałaban,
CMP 99 (1985), 389, (3.116)–(3.117), pp. 418–419, and p. 419: the error terms of `Δ'_π` are small
because `J` is small under (3.36), p. 396; the source's operators are on a domain with Dirichlet
conditions, p. 417, here all links and plaquettes of the torus): under the hypotheses of
`l2_opNorm_diagonal_mul_torusHessianMatrix_mul_torusDiffMatrix_mul_diagonal_le`, the entry of
`ℓ 𝒦' ℓ²` at the row `(l, c)` and the column `(x, a)` is at most `2 ‖τ‖ B² L² ε` when `x` is an
end of `l` and `0` otherwise, `B = ∑_c ‖b_c‖`. -/
theorem norm_diagonal_mul_torusHessianMatrix_mul_torusDiffMatrix_mul_diagonal_apply_le
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z)) {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    {ε : ℝ} (hε : 0 ≤ ε) (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (hJ : ∀ l : LatticeLink (ι → ZMod n) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) proj 1 W l‖ ≤
        ε / layerScale L k Ω l.site ^ 3)
    (S : Finset (ι → ZMod n))
    (j : ((ι → ZMod n) × ι) × κ) (x : {x : (ι → ZMod n) × κ // x.1 ∈ S}) :
    ‖(diagonal (fun p : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω p.1.1 : ℂ)) *
        (torusHessianMatrix b τ W *
          (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)) *
        diagonal (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
          (layerScale L k Ω x.1.1 : ℂ) ^ 2)) j x‖ ≤
      2 * ‖τ‖ * (∑ c, ‖(b c : A)‖) ^ 2 * (L : ℝ) ^ 2 * ε *
        ((if j.1.1 = x.1.1 then 1 else 0) +
          (if j.1.1 + Pi.single j.1.2 1 = x.1.1 then 1 else 0)) := by
  set B := ∑ c, ‖(b c : A)‖
  have hB0 : 0 ≤ B := sum_nonneg fun c _ ↦ norm_nonneg _
  have hbB (c : κ) : ‖(b c : A)‖ ≤ B :=
    single_le_sum (fun c _ ↦ norm_nonneg (b c : A)) (mem_univ c)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hpos (x : ι → ZMod n) : 0 < layerScale L k Ω x := layerScale_pos hgeom.one_le x
  have hE0 : 0 ≤ 2 * ‖τ‖ * B ^ 2 * (L : ℝ) ^ 2 * ε := mul_nonneg (by positivity) hε
  have hite (P : Prop) [Decidable P] : (0 : ℝ) ≤ if P then 1 else 0 := by
    split_ifs <;> norm_num
  have hHD : (torusHessianMatrix b τ W *
      (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)) j x =
      (torusHessianMatrix b τ W *
        torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))) j x.1 := by
    simp only [Matrix.mul_apply, submatrix_apply, id]
  have he : (diagonal (fun p : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω p.1.1 : ℂ)) *
          (torusHessianMatrix b τ W *
            (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)) *
          diagonal (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
            (layerScale L k Ω x.1.1 : ℂ) ^ 2)) j x =
      (layerScale L k Ω j.1.1 : ℂ) *
      (torusHessianMatrix b τ W *
        torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))) j x.1 *
      (layerScale L k Ω x.1.1 : ℂ) ^ 2 := by
    rw [mul_diagonal, diagonal_mul, hHD]
  rw [he]
  by_cases hor : j.1.1 = x.1.1 ∨ j.1.1 + Pi.single j.1.2 1 = x.1.1
  · have hσ : layerScale L k Ω x.1.1 ≤ L * layerScale L k Ω j.1.1 := by
      rcases hor with h | h
      · rw [← h]
        exact le_mul_of_one_le_left (hpos _).le hL1
      · rw [← h]
        exact layerScale_le_mul hgeom.one_le (layer_add_single_le hgeom hsep hϱ j.1.1 j.1.2)
    have hind : (1 : ℝ) ≤ (if j.1.1 = x.1.1 then 1 else 0) +
        (if j.1.1 + Pi.single j.1.2 1 = x.1.1 then 1 else 0) := by
      split_ifs <;> first | (exfalso; rcases hor with h | h <;> contradiction) | norm_num
    have hK := norm_torusHessianMatrix_mul_torusDiffMatrix_adjointColour_apply_le b hτ hτs hb
      proj hproj W j x.1
    have hJj : ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) proj 1 W ⟨j.1.1, j.1.2⟩‖ ≤
        ε / layerScale L k Ω j.1.1 ^ 3 := hJ ⟨j.1.1, j.1.2⟩
    have hs0 := hpos j.1.1
    have hbb : ‖(b j.2 : A)‖ * ‖(b x.1.2 : A)‖ ≤ B * B :=
      mul_le_mul (hbB _) (hbB _) (norm_nonneg _) hB0
    have hX0 : 0 ≤ 2 * ‖τ‖ * (B * B * (ε / layerScale L k Ω j.1.1 ^ 3)) :=
      mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hB0 hB0)
        (div_nonneg hε (pow_nonneg hs0.le 3)))
    have hKb : ‖(torusHessianMatrix b τ W *
        torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))) j x.1‖ ≤
        2 * ‖τ‖ * (B * B * (ε / layerScale L k Ω j.1.1 ^ 3)) :=
      hK.trans (Eq.trans_le (by ring) (mul_le_mul_of_nonneg_left
        (mul_le_mul hbb hJj (norm_nonneg _) (mul_nonneg hB0 hB0))
        (show (0 : ℝ) ≤ 2 * ‖τ‖ by positivity)))
    have hs3 : layerScale L k Ω j.1.1 ^ 3 ≠ 0 := pow_ne_zero 3 hs0.ne'
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hpos _).le, Real.norm_of_nonneg (hpos _).le]
    calc layerScale L k Ω j.1.1 * ‖(torusHessianMatrix b τ W *
          torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))) j x.1‖ *
          layerScale L k Ω x.1.1 ^ 2
        ≤ layerScale L k Ω j.1.1 * (2 * ‖τ‖ * (B * B * (ε / layerScale L k Ω j.1.1 ^ 3))) *
          (L * layerScale L k Ω j.1.1) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hKb hs0.le)
            (pow_le_pow_left₀ (hpos _).le hσ 2) (sq_nonneg _) (mul_nonneg hs0.le hX0)
      _ = 2 * ‖τ‖ * B ^ 2 * (L : ℝ) ^ 2 * ε *
          (layerScale L k Ω j.1.1 ^ 3 / layerScale L k Ω j.1.1 ^ 3) := by ring
      _ = 2 * ‖τ‖ * B ^ 2 * (L : ℝ) ^ 2 * ε := by rw [div_self hs3, mul_one]
      _ ≤ 2 * ‖τ‖ * B ^ 2 * (L : ℝ) ^ 2 * ε * ((if j.1.1 = x.1.1 then 1 else 0) +
          (if j.1.1 + Pi.single j.1.2 1 = x.1.1 then 1 else 0)) :=
          le_mul_of_one_le_right hE0 hind
  · obtain ⟨h1, h2⟩ := not_or.mp hor
    rw [torusHessianMatrix_mul_torusDiffMatrix_adjointColour_apply_eq_zero b hτ hb W h1 h2,
      mul_zero, zero_mul, norm_zero]
    exact mul_nonneg hE0 (add_nonneg (hite _) (hite _))


/-- **The scaled matrix `ℓ 𝒦' ℓ²` is `O(ε)` under the current at the scale `ℓ⁻³`** (T. Bałaban,
CMP 99 (1985), 389, p. 419: the error terms of `Δ'_π` are small because `J` is small under (3.36),
p. 396; the source's operators are on a domain with Dirichlet conditions, p. 417, here all links
and plaquettes of the torus): for a trace `τ` with `τ (a⋆) = τ a`, `b` orthonormal for `τ`, a
projection that commutators do not see, a multiscale geometry with domains separated by `ϱ ≥ 1`
and `‖J(l)‖ ≤ ε ℓ(l)⁻³` on every link (`J = current e proj 1 W`), the matrix `𝒦' = H D'` (`D'`
the covariant differences at `Ad W` on the gauge functions of a set `S` of sites), scaled by `ℓ`
at the site of the link on the left and by `ℓ²` at the site on the right, has `ℓ²` operator norm
at most `4 d |κ| ‖τ‖ B² L² ε`, `B = ∑_c ‖b_c‖`, `d = |ι|`. -/
theorem l2_opNorm_diagonal_mul_torusHessianMatrix_mul_torusDiffMatrix_mul_diagonal_le
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z)) {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    {ε : ℝ} (hε : 0 ≤ ε) (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (hJ : ∀ l : LatticeLink (ι → ZMod n) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) proj 1 W l‖ ≤
        ε / layerScale L k Ω l.site ^ 3)
    (S : Finset (ι → ZMod n)) :
    ‖diagonal (fun p : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω p.1.1 : ℂ)) *
        (torusHessianMatrix b τ W *
          (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)) *
        diagonal (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
          (layerScale L k Ω x.1.1 : ℂ) ^ 2)‖ ≤
      4 * Fintype.card ι * Fintype.card κ * ‖τ‖ * (∑ c, ‖(b c : A)‖) ^ 2 * (L : ℝ) ^ 2 * ε := by
  have hentry := norm_diagonal_mul_torusHessianMatrix_mul_torusDiffMatrix_mul_diagonal_apply_le b
    hτ hτs hb proj hproj hgeom hϱ hsep hε W hJ S
  set E := 2 * ‖τ‖ * (∑ c, ‖(b c : A)‖) ^ 2 * (L : ℝ) ^ 2 * ε with hE
  have hE0 : 0 ≤ E := mul_nonneg (by positivity) hε
  set M := diagonal (fun p : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω p.1.1 : ℂ)) *
      (torusHessianMatrix b τ W *
        (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)) *
      diagonal (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ (layerScale L k Ω x.1.1 : ℂ) ^ 2)
  obtain ⟨g, hg⟩ : ∃ g : ((ι → ZMod n) × ι) × κ → (ι → ZMod n) × κ → ℝ,
      g = fun j y ↦ (if j.1.1 = y.1 then 1 else 0) +
        (if j.1.1 + Pi.single j.1.2 1 = y.1 then 1 else 0) := ⟨_, rfl⟩
  have hg0 (j : ((ι → ZMod n) × ι) × κ) (y : (ι → ZMod n) × κ) : 0 ≤ g j y := by
    simp only [hg]
    split_ifs <;> norm_num
  have hMg (j : ((ι → ZMod n) × ι) × κ) (x : {x : (ι → ZMod n) × κ // x.1 ∈ S}) :
      ‖M j x‖ ≤ E * g j x.1 := by
    simp only [hg]
    exact hentry j x
  have hrow (j : ((ι → ZMod n) × ι) × κ) : ∑ y, g j y = 2 * Fintype.card κ := by
    simp only [hg]
    rw [sum_add_distrib, sum_ite_eq_fst_one, sum_ite_eq_fst_one]
    ring
  have hcol (y : (ι → ZMod n) × κ) :
      ∑ j, g j y = 2 * ((Fintype.card ι : ℝ) * Fintype.card κ) := by
    simp only [hg]
    rw [sum_add_distrib, sum_ite_fst_fst_eq,
      sum_ite_fst_fst_add_eq (fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))]
    ring
  have hsub (f : (ι → ZMod n) × κ → ℝ) (hf : ∀ y, 0 ≤ f y) :
      ∑ x : {x : (ι → ZMod n) × κ // x.1 ∈ S}, f x.1 ≤ ∑ y, f y := by
    rw [← Finset.sum_subtype (p := fun y : (ι → ZMod n) × κ ↦ y.1 ∈ S)
      (univ.filter fun y : (ι → ZMod n) × κ ↦ y.1 ∈ S) (fun y ↦ by simp) f]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ ↦ hf y
  have hκ : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hR0 : 0 ≤ 2 * (Fintype.card ι : ℝ) * Fintype.card κ * E :=
    mul_nonneg (by positivity) hE0
  have hR (j : ((ι → ZMod n) × ι) × κ) :
      ∑ x, ‖M j x‖ ≤ 2 * (Fintype.card ι : ℝ) * Fintype.card κ * E := by
    have hι0 : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j.1.2⟩
    have hι : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι0
    calc ∑ x, ‖M j x‖ ≤ ∑ x : {x : (ι → ZMod n) × κ // x.1 ∈ S}, E * g j x.1 :=
          sum_le_sum fun x _ ↦ hMg j x
      _ = E * ∑ x : {x : (ι → ZMod n) × κ // x.1 ∈ S}, g j x.1 := (mul_sum _ _ _).symm
      _ ≤ E * ∑ y, g j y := mul_le_mul_of_nonneg_left (hsub (g j) (hg0 j)) hE0
      _ = 2 * Fintype.card κ * E * 1 := by rw [hrow]; ring
      _ ≤ 2 * Fintype.card κ * E * Fintype.card ι :=
          mul_le_mul_of_nonneg_left hι (mul_nonneg (mul_nonneg (by norm_num) hκ) hE0)
      _ = 2 * (Fintype.card ι : ℝ) * Fintype.card κ * E := by ring
  have hC (x : {x : (ι → ZMod n) × κ // x.1 ∈ S}) :
      ∑ j, ‖M j x‖ ≤ 2 * (Fintype.card ι : ℝ) * Fintype.card κ * E := by
    calc ∑ j, ‖M j x‖ ≤ ∑ j, E * g j x.1 := sum_le_sum fun j _ ↦ hMg j x
      _ = E * ∑ j, g j x.1 := (mul_sum _ _ _).symm
      _ = 2 * (Fintype.card ι : ℝ) * Fintype.card κ * E := by rw [hcol]; ring
  refine (l2_opNorm_le_sqrt_mul_of_row_col_sum_le hR0 hR0 hR hC).trans (le_of_eq ?_)
  rw [Real.sqrt_mul_self hR0, hE]
  ring

/-- **The form bound of `Δ'_π` under the current at the scale `ℓ⁻³`** (T. Bałaban, CMP 99 (1985),
389, (3.119)–(3.120), p. 419, with the current bound in the place of (3.36), p. 396; the source's
operators are on a domain with Dirichlet conditions, p. 417, here all links and plaquettes of
the torus): under the hypotheses of
`l2_opNorm_diagonal_mul_torusHessianMatrix_mul_torusDiffMatrix_mul_diagonal_le`, for every set
`S` of sites, every matrix `𝖵` from the `1`-forms to the gauge functions of `S` (the source's
`G' R D*` is one) and every `v`,
`‖⟨v, (H - (1 - D' 𝖵)ᴴ H (1 - D' 𝖵)) v⟩‖ ≤
4 d |κ| ‖τ‖ B² L² ε ‖ℓ⁻² 𝖵 ℓ‖ (2 + ‖ℓ⁻¹ D' 𝖵 ℓ‖) ∑ ‖v‖² / ℓ²`, `ℓ` the scale of the site of a
link or of a site, `B = ∑_c ‖b_c‖`, `d = |ι|`. The scaled norms of `𝖵` and of `D' 𝖵` are not
bounded here. -/
theorem norm_star_dotProduct_torusHessianMatrix_sub_gaugeComplement_mulVec_le_of_current
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z)) {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    {ε : ℝ} (hε : 0 ≤ ε) (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (hJ : ∀ l : LatticeLink (ι → ZMod n) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) proj 1 W l‖ ≤
        ε / layerScale L k Ω l.site ^ 3)
    (S : Finset (ι → ZMod n))
    (V : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} (((ι → ZMod n) × ι) × κ) ℂ)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    ‖star v ⬝ᵥ ((torusHessianMatrix b τ W -
        (1 - (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) * V)ᴴ *
          torusHessianMatrix b τ W *
        (1 - (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) * V)) *ᵥ v)‖ ≤
      4 * Fintype.card ι * Fintype.card κ * ‖τ‖ * (∑ c, ‖(b c : A)‖) ^ 2 * (L : ℝ) ^ 2 * ε *
        ‖diagonal (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
            ((layerScale L k Ω x.1.1 : ℂ) ^ 2)⁻¹) * V *
          diagonal (fun p : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω p.1.1 : ℂ))‖ *
        (2 + ‖diagonal (fun p : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω p.1.1 : ℂ)⁻¹) *
          ((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) * V) *
          diagonal (fun p : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω p.1.1 : ℂ))‖) *
        ∑ p, ‖v p‖ ^ 2 / layerScale L k Ω p.1.1 ^ 2 := by
  have hpos (x : ι → ZMod n) : 0 < layerScale L k Ω x := layerScale_pos hgeom.one_le x
  set H := torusHessianMatrix b τ W
  set D' := (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))).submatrix id
    (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
  set Lm := diagonal (fun p : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω p.1.1 : ℂ))
  set Lmi := diagonal (fun p : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω p.1.1 : ℂ)⁻¹)
  set Sg2 := diagonal (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
    (layerScale L k Ω x.1.1 : ℂ) ^ 2) with hSg2
  set Sgi2 := diagonal (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
    ((layerScale L k Ω x.1.1 : ℂ) ^ 2)⁻¹) with hSgi2
  have hgen : ‖star v ⬝ᵥ ((H - (1 - D' * V)ᴴ * H * (1 - D' * V)) *ᵥ v)‖ ≤
      ‖Lm * (H * (D' * V)) * Lm‖ * (2 + ‖Lmi * (D' * V) * Lm‖) *
        ∑ p, ‖v p‖ ^ 2 / layerScale L k Ω p.1.1 ^ 2 :=
    norm_star_dotProduct_sub_conjTranspose_one_sub_mul_mulVec_le
      (isHermitian_torusHessianMatrix b τ W) (D' * V)
      (σ := fun p : ((ι → ZMod n) × ι) × κ ↦ layerScale L k Ω p.1.1) (fun p ↦ hpos p.1.1) v
  have hA : ‖Lm * (H * D') * Sg2‖ ≤
      4 * Fintype.card ι * Fintype.card κ * ‖τ‖ * (∑ c, ‖(b c : A)‖) ^ 2 * (L : ℝ) ^ 2 * ε :=
    l2_opNorm_diagonal_mul_torusHessianMatrix_mul_torusDiffMatrix_mul_diagonal_le b hτ hτs hb
      proj hproj hgeom hϱ hsep hε W hJ S
  have hSg : Sg2 * Sgi2 = 1 := by
    rw [hSg2, hSgi2, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    exact mul_inv_cancel₀ (pow_ne_zero 2 (by exact_mod_cast (hpos x.1.1).ne'))
  have heq : Lm * (H * (D' * V)) * Lm = (Lm * (H * D') * Sg2) * (Sgi2 * V * Lm) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Sg2, hSg, Matrix.one_mul]
  have hHM : ‖Lm * (H * (D' * V)) * Lm‖ ≤
      4 * Fintype.card ι * Fintype.card κ * ‖τ‖ * (∑ c, ‖(b c : A)‖) ^ 2 * (L : ℝ) ^ 2 * ε *
        ‖Sgi2 * V * Lm‖ := by
    rw [heq]
    exact (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  refine hgen.trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHM (by positivity))
    (by positivity)

end Torus

/-- **The form bound of `Δ'_π` at the Hessian of the action on the tower torus, under the
current at the scale `ℓ⁻³`** (T. Bałaban, CMP 99 (1985), 389, (3.119)–(3.120), p. 419, with the
current bound in the place of (3.36), p. 396; the source's operators are on a domain with
Dirichlet conditions, p. 417, here all links and plaquettes of the finest torus of the tower):
at `H` the Hessian of the action (`towerHessianMatrix` at depth `0` and zero multipliers,
reindexed and cast) and `𝖵` the Landau gauge function of the averages of gauge transformations
(`multiscaleLandauGauge` at `cellKernelMatrix` of `gaugeAverageKernel` in the adjoint
representation, every contour family `F`, every `a`), for every `v`, the form of
`Δ'_π = H - (1 - D 𝖵)ᴴ H (1 - D 𝖵)` is at most
`4 d |κ| ‖τ‖ B² L² ε ‖ℓ⁻² 𝖵 ℓ‖ (2 + ‖ℓ⁻¹ D 𝖵 ℓ‖) ∑_l ℓ(l)⁻² ∑_c |v(l, c)|²`; the constant
`4 d |κ| ‖τ‖ B² L²` depends on `d`, `|κ|`, `τ`, `b` and `L` only. The scaled norms of `𝖵` and of
`D 𝖵` are not bounded here. -/
theorem norm_star_dotProduct_gaugeComplement_towerHessianMatrix_mulVec_le_of_current
    {L : ℕ} [NeZero L] (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (a : ℝ) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z)) (N K : ℕ) [NeZero N] (k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 1 ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
          K))))).dist x y :
        ℝ))
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε : ℝ} (hε : 0 ≤ ε)
    (hJ : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 U l‖ ≤
        ε / layerScale L k Ω l.site ^ 3)
    (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) :
    ‖star v ⬝ᵥ ((((towerHessianMatrix b τ univ U 0 0).submatrix
            (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (⟨p.1.1, p.1.2⟩, p.2))
            (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (⟨p.1.1, p.1.2⟩, p.2))).map
              (algebraMap ℝ ℂ) - (1 - (torusDiffMatrix (fun l ↦
            selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
            multiscaleLandauGauge univ L k Ω
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
              (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                (selfAdjoint.adjointColour b τ hτ hb))) a)ᴴ *
          ((towerHessianMatrix b τ univ U 0 0).submatrix
            (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (⟨p.1.1, p.1.2⟩, p.2))
            (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (⟨p.1.1, p.1.2⟩, p.2))).map
              (algebraMap ℝ ℂ) *
          (1 - (torusDiffMatrix (fun l ↦
            selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
            multiscaleLandauGauge univ L k Ω
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
              (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                (selfAdjoint.adjointColour b τ hτ hb))) a)) *ᵥ v)‖ ≤
      4 * Fintype.card ι * Fintype.card κ * ‖τ‖ * (∑ c, ‖(b c : A)‖) ^ 2 * (L : ℝ) ^ 2 * ε *
        ‖diagonal (fun x : {x : (ι → ZMod (towerSize L N K)) × κ //
              x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ↦
            ((layerScale L k Ω x.1.1 : ℂ) ^ 2)⁻¹) *
          multiscaleLandauGauge univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
              (selfAdjoint.adjointColour b τ hτ hb))) a *
          diagonal (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω p.1.1 : ℂ))‖ *
        (2 + ‖diagonal (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω p.1.1 : ℂ)⁻¹) *
          ((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
            multiscaleLandauGauge univ L k Ω
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
              (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                (selfAdjoint.adjointColour b τ hτ hb))) a) *
          diagonal (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω p.1.1 : ℂ))‖) *
        ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          (∑ i, ‖v ((l.site, l.dir), i)‖ ^ 2) / layerScale L k Ω l.site ^ 2 := by
  rw [← torusHessianMatrix_eq_map_submatrix_towerHessianMatrix b τ U 0]
  refine (norm_star_dotProduct_torusHessianMatrix_sub_gaugeComplement_mulVec_le_of_current b hτ
    hτs hb proj hproj hgeom hϱ hsep hε U hJ univ _ v).trans (le_of_eq ?_)
  congr 1
  rw [Fintype.sum_prod_type]
  refine (Fintype.sum_equiv LatticeLink.equivProd _ _ fun l ↦ ?_).symm
  simp only [LatticeLink.equivProd_apply, Finset.sum_div]

end LatticeGauge
