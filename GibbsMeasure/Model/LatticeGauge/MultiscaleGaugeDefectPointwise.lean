/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowGreenPointwise
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameLandauSup
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugePlaquette
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeDefectCurrent

/-!
# The gauge defect `H D G′ R` in weighted sup norms

T. Bałaban, CMP 99 (1985), 389, (3.116)–(3.117), pp. 418–419: `𝒦 = H D`, the Hessian of the
action on the covariant differences of the gauge functions, is a nearest-neighbour kernel from the
site fields to the `1`-forms whose entries are of order `ε ℓ⁻³` under the current bound
(`norm_diagonal_mul_torusHessianMatrix_mul_torusDiffMatrix_mul_diagonal_apply_le`). This file
bounds such kernels between the weighted sup spaces
`‖g‖_{Y_p} = sup_x e^{λ D(x, c₀)} ℓ(x)^{-p} ‖g(x)‖` of site fields and
`‖w‖_{X_q} = sup_{x, μ} e^{λ D(x, c₀)} ℓ(x)^{-q} ‖w(x, μ)‖` of `1`-forms (colour-vector norms).

* `layerScale_zpow_mul_exp_le_of_add_single`: the weight `ℓ^q e^{-λ D(·, c₀)}` at the two ends of
  a link agrees up to the factor `L^{|q|} e^{|q| θ + λ}`, `θ = log L / (ϱ - 1)`.
* `norm_euclideanField_mulVec_le_of_entry_adjacent`: a kernel `K` from site fields to `1`-forms
  with `ℓ(x) ℓ(y)² ‖K((x, μ, c), (y, a))‖ ≤ E₀` at the two ends `y ∈ {x, x + e_μ}` of the link and
  `0` elsewhere maps `Y_p` to `X_{p-3}` with the norm `2 |κ|² E₀ L^{|p-2|} e^{|p-2| θ + λ}`.
* `norm_euclideanField_conjTranspose_mulVec_le_of_entry_adjacent`: its adjoint maps `X_q` to
  `Y_{q-3}` with the norm `2 d |κ|² E₀ L^{|q-1|} e^{|q-1| θ + λ}`, `d = |ι|` (the columns are read
  entry by entry; no sup bound is transposed).
* `norm_euclideanField_mulVec_mulVec_le_of_cells_of_entry_adjacent`: `K G′ : Y_p → X_{p-1}` for a
  matrix `G′` with the cell bound of CMP 99 (3.42) (the cell summation of CMP 96, Lemma 2.1, then
  the kernel bound at `p + 2`).
* `norm_euclideanField_mulVec_mulVec_projection_le_of_cells_of_entry_adjacent`: `K G′ R : Y_p →
  X_{p-1}` for a matrix `R` with `1 - R : Y_p → Y_p` (the form of the Landau projection's
  complement), at every rate `λ ≤ λ₀` with one constant.
* `norm_euclideanField_projection_conjTranspose_le_of_cells_adjacent`: the
  adjoint form `R G′ Kᴴ : X_q → Y_{q-1}` at one geometry.
* `norm_euclideanField_projection_conjTranspose_diff_projection_le_of_cells`: the first term
  `R G′ Kᴴ D G′ R : Y_p → Y_p` (`𝒲ᴴ A` with `A = D G′ R`) at one geometry, value norms only.
* `norm_euclideanField_projection_conjTranspose_diff_sub_le_of_cells`: the contraction
  `Θ = 𝒲ᴴ A - 𝒲ᴴ G 𝒲 : Y_p → Y_p` at one geometry for a map `G : X_{p-1} → X_{p+1}` of
  `1`-forms (the Green function for `Θ₀`, its constrained form `G̃` for `Θ`).
* `norm_euclideanField_le_div_of_eq_add_of_contract`: if `T` contracts a weighted sup norm by
  `θ < 1`, every solution of `t = s + T t` has `‖t‖_w ≤ (1 - θ)⁻¹ ‖s‖_w` (the a priori Neumann
  bound; no linearity used).
* `norm_euclideanField_bondOn_mulVec_le_of_layerCorner`: a map of `1`-forms on `BondOn univ κ`
  with the cell-weighted bound `ℓ^p e^{-r₁ D(r(·), c)} → ℓ^{p+2} e^{-r₀ D(r(·), c)}` (the form
  of the weighted bounds of `G` and `G̃`) maps the site-weighted `X_p` at a rate `λ ≥ r₀` to
  `X_{p+2}` at the rate `r₀`, with the factor `e^{(λ + r₀) d}`.
* `IsUniformAveragingFrame.exists_norm_gaugeDefect_zpow_le`: the class instance, `𝒲 = H D G′ R :
  Y_p → X_{p-1}` with the norm `C ε_J` for every uniformly averaging frame family of the adjoint
  representation, under the plaquette bound and the current bound `ε_J ℓ⁻³` (whole torus);
  `exists_norm_gaugeDefect_zpow_le_contourFrame_const_univ`: its hypotheses hold jointly at the
  contour frames, the constant domains and the flat field.
* `IsUniformAveragingFrame.exists_norm_gaugeDefect_conjTranspose_zpow_le`: the class instance of
  `𝒲ᴴ = R G′ (H D)ᴴ : X_q → Y_{q-1}` with the norm `C ε_J`;
  `exists_norm_gaugeDefect_conjTranspose_zpow_le_contourFrame_const_univ`: its joint witness.
* `IsUniformAveragingFrame.exists_norm_gaugeDefect_conjTranspose_diff_zpow_le`: the class instance
  of the first term `𝒲ᴴ A = R G′ (H D)ᴴ D G′ R : Y_p → Y_p` with the norm `C ε_J`;
  `exists_norm_gaugeDefect_conjTranspose_diff_zpow_le_contourFrame_const_univ`: its joint witness.
* `IsUniformAveragingFrame.exists_norm_gaugeDefect_sub_zpow_le`: the contraction
  `Θ = 𝒲ᴴ A - 𝒲ᴴ G 𝒲 : Y_p → Y_p` with the norm `C₁ ε_J + C₂ ε_J² e^{2 r₀ d} C_G` for every map `G`
  of `1`-forms with the cell-weighted bounds of the Green function of the `1`-forms (REDUCTION on
  that bound); `exists_norm_gaugeDefect_sub_zpow_le_contourFrame_const_univ`: its witness.
* `IsUniformAveragingFrame.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub`: the a priori bound
  `‖t‖ ≤ 2 ‖s‖` in `Y_p` for every solution of `t = s + Θ t` when `θ ≤ 1/2` (`N₀`, `N` bounded by
  `2`; the existence of `N` is not stated);
  `exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_contourFrame_const_univ`: its witness.
* `IsUniformAveragingFrame.exists_norm_gaugeDefect_sub_zpow_le_of_rows`: the contractions `Θ₀` at
  the Green function `G = T⁻¹` of the `1`-forms and `Θ` at its constrained form `G̃`, the bound of
  `G` discharged by the class bounds of `G` and `G̃` (REDUCTION to the hypotheses on the rows, the
  Hermitian part, the regime and the current);
  `exists_norm_gaugeDefect_sub_zpow_le_of_rows_contourFrame_const_univ`: its joint witness.
* `IsUniformAveragingFrame.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_rows`: the a priori
  bounds `‖u‖ ≤ 2 ‖s‖` in `Y_p` for `u = s + Θ₀ u` and for `u = s + Θ u` at `θ₀, θ ≤ 1/2` with the
  same discharge of the bound of `G`;
  `exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_rows_contourFrame_const_univ`: its joint
  witness.
* `layerScale_mul_norm_torusHessianMatrix_mul_torusDiffMatrix_apply_le`: `𝒦 = H D` (at a
  background `W`, `D` at `Ad W`) has that entry shape with `E₀ = 2 ‖τ‖ B² L² ε` under the current
  bound `‖J(l)‖ ≤ ε ℓ(l)⁻³`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-! ### The two ends of a link -/

section Neighbours

omit [NeZero n] in
/-- **The weight at the two ends of a link**: on a multiscale geometry separated at `ϱ > 1`, for
every integer `q`, rate `λ ≥ 0`, corner `c₀` and link `(x, μ)`,
`ℓ(x + e_μ)^q e^{-λ D(x + e_μ, c₀)} ≤ L^{|q|} e^{|q| θ + λ} ℓ(x)^q e^{-λ D(x, c₀)}` and the same
with the two ends exchanged, `θ = log L / (ϱ - 1)` (`layerScale_zpow_le_mul_exp_layerDist` and
`layerDist_add_single_le`: the two ends are at layer distance at most `1`). -/
theorem layerScale_zpow_mul_exp_le_of_add_single (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (q : ℤ) {lam : ℝ} (hlam : 0 ≤ lam) (c₀ x : ι → ZMod n) (μ : ι) :
    layerScale L k Ω (x + Pi.single μ 1) ^ q *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (x + Pi.single μ 1) c₀)) ≤
      (L : ℝ) ^ q.natAbs * Real.exp (q.natAbs * (Real.log L / (ϱ - 1)) + lam) *
        (layerScale L k Ω x ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀))) ∧
    layerScale L k Ω x ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) ≤
      (L : ℝ) ^ q.natAbs * Real.exp (q.natAbs * (Real.log L / (ϱ - 1)) + lam) *
        (layerScale L k Ω (x + Pi.single μ 1) ^ q *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (x + Pi.single μ 1) c₀))) := by
  have hL1 : 1 ≤ L := hgeom.one_le
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hθ : 0 ≤ Real.log L / (ϱ - 1) := div_nonneg (Real.log_nonneg hL1R) (by linarith)
  have key : ∀ u v : ι → ZMod n, layerDist 𝕋 (L : ℝ) k Ω u v ≤ 1 →
      layerScale L k Ω v ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω v c₀)) ≤
        (L : ℝ) ^ q.natAbs * Real.exp (q.natAbs * (Real.log L / (ϱ - 1)) + lam) *
          (layerScale L k Ω u ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω u c₀))) := by
    intro u v huv
    have h1 := layerScale_zpow_le_mul_exp_layerDist hgeom hϱ hsep q u v
    have htri := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 u v c₀
    have h0 : 0 ≤ (q.natAbs : ℝ) * (Real.log L / (ϱ - 1)) := mul_nonneg (Nat.cast_nonneg _) hθ
    have he1 : Real.exp (q.natAbs * (Real.log L / (ϱ - 1)) * layerDist 𝕋 (L : ℝ) k Ω u v) ≤
        Real.exp (q.natAbs * (Real.log L / (ϱ - 1))) := by
      refine Real.exp_le_exp.2 ?_
      have h2 := mul_le_mul_of_nonneg_left huv h0
      rwa [mul_one] at h2
    have he2 : Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω v c₀)) ≤
        Real.exp lam * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω u c₀)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_left huv hlam, mul_le_mul_of_nonneg_left htri hlam]
    have hu := zpow_nonneg (layerScale_pos (k := k) (Ω := Ω) hL1 u).le q
    calc layerScale L k Ω v ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω v c₀))
        ≤ ((L : ℝ) ^ q.natAbs * layerScale L k Ω u ^ q *
            Real.exp (q.natAbs * (Real.log L / (ϱ - 1)))) *
          (Real.exp lam * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω u c₀))) := by
          refine mul_le_mul (h1.trans ?_) he2 (Real.exp_pos _).le (by positivity)
          exact mul_le_mul_of_nonneg_left he1 (mul_nonneg (pow_nonneg hL0 _) hu)
      _ = (L : ℝ) ^ q.natAbs * Real.exp (q.natAbs * (Real.log L / (ϱ - 1)) + lam) *
          (layerScale L k Ω u ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω u c₀))) := by
          rw [Real.exp_add]
          ring
  have hd := layerDist_add_single_le (k := k) (Ω := Ω) hL1 x μ
  have hxy : layerDist 𝕋 (L : ℝ) k Ω x (x + Pi.single μ 1) ≤ 1 :=
    hd.1.trans (inv_le_one_of_one_le₀ (one_le_layerScale hL1 x))
  refine ⟨key x _ hxy, key _ x ?_⟩
  rw [layerDist_comm hL0]
  exact hxy

end Neighbours

/-! ### Nearest-neighbour kernels between the weighted spaces -/

section Kernel

/-- **A nearest-neighbour kernel from site fields to `1`-forms: `Y_p → X_{p-3}`** (the entry
shape of `𝒦 = H D`, T. Bałaban, CMP 99 (1985), 389, (3.116)–(3.117), pp. 418–419, under the
current bound: `norm_diagonal_mul_torusHessianMatrix_mul_torusDiffMatrix_mul_diagonal_apply_le`).
Let `K` map the colour fields on the sites to the colour fields on the links with
`ℓ(x) ℓ(y)² ‖K((x, μ, c), (y, a))‖ ≤ E₀ (1_{y = x} + 1_{y = x + e_μ})`, `E₀ ≥ 0`. If
`‖s(y)‖ ≤ A ℓ(y)^p e^{-λ D(y, c₀)}` at every site, then
`‖(K s)(x, μ)‖ ≤ 2 |κ|² E₀ L^{|p - 2|} e^{|p - 2| θ + λ} A ℓ(x)^{p - 3} e^{-λ D(x, c₀)}`,
`θ = log L / (ϱ - 1)`, for every integer `p` and rate `λ ≥ 0`. -/
theorem norm_euclideanField_mulVec_le_of_entry_adjacent (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (K : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ) {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (hK : ∀ j y, layerScale L k Ω j.1.1 * layerScale L k Ω y.1 ^ 2 * ‖K j y‖ ≤
      E₀ * ((if j.1.1 = y.1 then 1 else 0) +
        (if j.1.1 + Pi.single j.1.2 1 = y.1 then 1 else 0)))
    (p : ℤ) {lam : ℝ} (hlam : 0 ≤ lam) (c₀ : ι → ZMod n) (s : (ι → ZMod n) × κ → ℂ) {A : ℝ}
    (hA : 0 ≤ A)
    (hs : ∀ y, ‖euclideanField s y‖ ≤
      A * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (x : ι → ZMod n) (μ : ι) :
    ‖euclideanField (K *ᵥ s) (x, μ)‖ ≤
      2 * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ (p - 2).natAbs *
        Real.exp ((p - 2).natAbs * (Real.log L / (ϱ - 1)) + lam) * A *
          layerScale L k Ω x ^ (p - 3) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  have hL1 : 1 ≤ L := hgeom.one_le
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hθ : 0 ≤ Real.log L / (ϱ - 1) := div_nonneg (Real.log_nonneg hL1R) (by linarith)
  have hx := layerScale_pos (k := k) (Ω := Ω) hL1 x
  have hκ0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  obtain ⟨g, hg⟩ : ∃ g : (ι → ZMod n) → ℝ, g = fun v ↦ layerScale L k Ω v ^ (p - 2) *
      Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω v c₀)) := ⟨_, rfl⟩
  have hgv : ∀ v, g v = layerScale L k Ω v ^ (p - 2) *
      Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω v c₀)) := fun v ↦ by rw [hg]
  have hind : ∀ (z : ι → ZMod n) (y : (ι → ZMod n) × κ),
      (if z = y.1 then (1 : ℝ) else 0) * g y.1 = (if z = y.1 then (1 : ℝ) else 0) * g z := by
    intro z y
    split_ifs with h
    · rw [h]
    · simp
  have h2 : ∀ (c : κ) (y : (ι → ZMod n) × κ), ‖K ((x, μ), c) y‖ * ‖s y‖ ≤
      E₀ * A * (layerScale L k Ω x)⁻¹ * ((if x = y.1 then (1 : ℝ) else 0) * g y.1 +
        (if x + Pi.single μ 1 = y.1 then (1 : ℝ) else 0) * g y.1) := by
    intro c y
    have hy := layerScale_pos (k := k) (Ω := Ω) hL1 y.1
    have hP : 0 < layerScale L k Ω x * layerScale L k Ω y.1 ^ 2 := mul_pos hx (pow_pos hy 2)
    have hKy : layerScale L k Ω x * layerScale L k Ω y.1 ^ 2 * ‖K ((x, μ), c) y‖ ≤
        E₀ * ((if x = y.1 then (1 : ℝ) else 0) +
          (if x + Pi.single μ 1 = y.1 then (1 : ℝ) else 0)) :=
      hK ((x, μ), c) y
    have hsy : ‖s y‖ ≤ A * layerScale L k Ω y.1 ^ p *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y.1 c₀)) :=
      (norm_le_norm_euclideanField s y.1 y.2).trans (hs y.1)
    have hI : 0 ≤ E₀ * ((if x = y.1 then (1 : ℝ) else 0) +
        (if x + Pi.single μ 1 = y.1 then (1 : ℝ) else 0)) :=
      mul_nonneg hE₀ (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
    have hzp : layerScale L k Ω y.1 ^ 2 * layerScale L k Ω y.1 ^ (p - 2) =
        layerScale L k Ω y.1 ^ p := by
      rw [← zpow_natCast, ← zpow_add₀ hy.ne']
      congr 1
      push_cast
      ring
    have hxx : layerScale L k Ω x * (layerScale L k Ω x)⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
    refine le_of_mul_le_mul_left ?_ hP
    calc layerScale L k Ω x * layerScale L k Ω y.1 ^ 2 * (‖K ((x, μ), c) y‖ * ‖s y‖)
        = layerScale L k Ω x * layerScale L k Ω y.1 ^ 2 * ‖K ((x, μ), c) y‖ * ‖s y‖ := by
          ring
      _ ≤ E₀ * ((if x = y.1 then (1 : ℝ) else 0) +
            (if x + Pi.single μ 1 = y.1 then (1 : ℝ) else 0)) *
          (A * layerScale L k Ω y.1 ^ p *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y.1 c₀))) :=
          mul_le_mul hKy hsy (norm_nonneg _) hI
      _ = layerScale L k Ω x * (layerScale L k Ω x)⁻¹ *
          (E₀ * ((if x = y.1 then (1 : ℝ) else 0) +
            (if x + Pi.single μ 1 = y.1 then (1 : ℝ) else 0)) *
          (A * (layerScale L k Ω y.1 ^ 2 * layerScale L k Ω y.1 ^ (p - 2)) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y.1 c₀)))) := by
          rw [hxx, hzp, one_mul]
      _ = layerScale L k Ω x * layerScale L k Ω y.1 ^ 2 *
          (E₀ * A * (layerScale L k Ω x)⁻¹ * ((if x = y.1 then (1 : ℝ) else 0) * g y.1 +
            (if x + Pi.single μ 1 = y.1 then (1 : ℝ) else 0) * g y.1)) := by
          rw [hgv]
          ring
  have e1 : ∀ z : ι → ZMod n,
      ∑ y : (ι → ZMod n) × κ, (if z = y.1 then (1 : ℝ) else 0) * g y.1 =
        Fintype.card κ * g z := by
    intro z
    rw [← sum_ite_eq_fst_one (κ := κ) z, sum_mul]
    exact sum_congr rfl fun y _ ↦ hind z y
  have hent : ∀ c : κ, ‖(K *ᵥ s) ((x, μ), c)‖ ≤ E₀ * A * (layerScale L k Ω x)⁻¹ *
      (Fintype.card κ * g x + Fintype.card κ * g (x + Pi.single μ 1)) := by
    intro c
    have e : (K *ᵥ s) ((x, μ), c) = ∑ y, K ((x, μ), c) y * s y := rfl
    have h1 : ‖(K *ᵥ s) ((x, μ), c)‖ ≤ ∑ y, ‖K ((x, μ), c) y‖ * ‖s y‖ := by
      rw [e]
      exact (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun y _ ↦ norm_mul _ _))
    refine h1.trans ((sum_le_sum fun y _ ↦ h2 c y).trans (le_of_eq ?_))
    rw [← mul_sum, sum_add_distrib, e1 x, e1 (x + Pi.single μ 1)]
  have hg0 : 0 ≤ g x := by
    rw [hgv]
    exact mul_nonneg (zpow_nonneg hx.le _) (Real.exp_pos _).le
  have hM1 : 1 ≤ (L : ℝ) ^ (p - 2).natAbs *
      Real.exp ((p - 2).natAbs * (Real.log L / (ϱ - 1)) + lam) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL1R)
      (Real.one_le_exp (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hθ) hlam))
  have hgx' : g (x + Pi.single μ 1) ≤ (L : ℝ) ^ (p - 2).natAbs *
      Real.exp ((p - 2).natAbs * (Real.log L / (ϱ - 1)) + lam) * g x := by
    rw [hgv, hgv]
    exact (layerScale_zpow_mul_exp_le_of_add_single hgeom hϱ hsep (p - 2) hlam c₀ x μ).1
  have hsum2 : (Fintype.card κ : ℝ) * g x + Fintype.card κ * g (x + Pi.single μ 1) ≤
      Fintype.card κ * ((L : ℝ) ^ (p - 2).natAbs *
        Real.exp ((p - 2).natAbs * (Real.log L / (ϱ - 1)) + lam) * g x) +
      Fintype.card κ * ((L : ℝ) ^ (p - 2).natAbs *
        Real.exp ((p - 2).natAbs * (Real.log L / (ϱ - 1)) + lam) * g x) :=
    add_le_add (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hg0 hM1) hκ0)
      (mul_le_mul_of_nonneg_left hgx' hκ0)
  have hpre : 0 ≤ E₀ * A * (layerScale L k Ω x)⁻¹ :=
    mul_nonneg (mul_nonneg hE₀ hA) (inv_nonneg.2 hx.le)
  have hzx : (layerScale L k Ω x)⁻¹ * layerScale L k Ω x ^ (p - 2) =
      layerScale L k Ω x ^ (p - 3) := by
    rw [← _root_.zpow_neg_one, ← zpow_add₀ hx.ne']
    congr 1
    ring
  have hcol : ‖euclideanField (K *ᵥ s) (x, μ)‖ ≤ Fintype.card κ * (E₀ * A *
      (layerScale L k Ω x)⁻¹ *
        (Fintype.card κ * g x + Fintype.card κ * g (x + Pi.single μ 1))) := by
    refine (norm_euclideanField_le_sum _ _).trans ((sum_le_sum fun c _ ↦ hent c).trans
      (le_of_eq ?_))
    rw [sum_const, card_univ, nsmul_eq_mul]
  refine hcol.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum2 hpre)
    hκ0).trans (le_of_eq ?_))
  rw [hgv x]
  calc _ = 2 * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ (p - 2).natAbs *
        Real.exp ((p - 2).natAbs * (Real.log L / (ϱ - 1)) + lam) * A *
          ((layerScale L k Ω x)⁻¹ * layerScale L k Ω x ^ (p - 2)) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by ring
    _ = _ := by rw [hzx]

/-- **The adjoint of a nearest-neighbour kernel: `X_q → Y_{q-3}`** (the entry shape of `𝒦 = H D`
as in `norm_euclideanField_mulVec_le_of_entry_adjacent`, read by columns: each site is an end of
the `2 d` links `(z, μ)` and `(z - e_μ, μ)`). If
`ℓ(x) ℓ(y)² ‖K((x, μ, c), (y, a))‖ ≤ E₀ (1_{y = x} + 1_{y = x + e_μ})`, `E₀ ≥ 0`, and the
`1`-form `a` has `‖a(x, μ)‖ ≤ A ℓ(x)^q e^{-λ D(x, c₀)}` on every link, then
`‖(Kᴴ a)(z)‖ ≤ 2 d |κ|² E₀ L^{|q - 1|} e^{|q - 1| θ + λ} A ℓ(z)^{q - 3} e^{-λ D(z, c₀)}`,
`d = |ι|`, `θ = log L / (ϱ - 1)`, for every integer `q` and rate `λ ≥ 0`. No sup bound is
transposed: the columns of `K` are read entry by entry. -/
theorem norm_euclideanField_conjTranspose_mulVec_le_of_entry_adjacent
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (K : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ) {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (hK : ∀ j y, layerScale L k Ω j.1.1 * layerScale L k Ω y.1 ^ 2 * ‖K j y‖ ≤
      E₀ * ((if j.1.1 = y.1 then 1 else 0) +
        (if j.1.1 + Pi.single j.1.2 1 = y.1 then 1 else 0)))
    (q : ℤ) {lam : ℝ} (hlam : 0 ≤ lam) (c₀ : ι → ZMod n) (a : ((ι → ZMod n) × ι) × κ → ℂ)
    {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ l : (ι → ZMod n) × ι, ‖euclideanField a l‖ ≤
      A * layerScale L k Ω l.1 ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀)))
    (z : ι → ZMod n) :
    ‖euclideanField (Kᴴ *ᵥ a) z‖ ≤
      2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ (q - 1).natAbs *
        Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam) * A *
          layerScale L k Ω z ^ (q - 3) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)) := by
  have hL1 : 1 ≤ L := hgeom.one_le
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hθ : 0 ≤ Real.log L / (ϱ - 1) := div_nonneg (Real.log_nonneg hL1R) (by linarith)
  have hz := layerScale_pos (k := k) (Ω := Ω) hL1 z
  have hκ0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hι0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  obtain ⟨h, hh⟩ : ∃ h : (ι → ZMod n) → ℝ, h = fun v ↦ layerScale L k Ω v ^ (q - 1) *
      Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω v c₀)) := ⟨_, rfl⟩
  have hhv : ∀ v, h v = layerScale L k Ω v ^ (q - 1) *
      Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω v c₀)) := fun v ↦ by rw [hh]
  have hpre : 0 ≤ E₀ * A * (layerScale L k Ω z ^ 2)⁻¹ :=
    mul_nonneg (mul_nonneg hE₀ hA) (inv_nonneg.2 (pow_pos hz 2).le)
  have h2 : ∀ (b : κ) (j : ((ι → ZMod n) × ι) × κ), ‖K j (z, b)‖ * ‖a j‖ ≤
      E₀ * A * (layerScale L k Ω z ^ 2)⁻¹ * ((if j.1.1 = z then (1 : ℝ) else 0) * h j.1.1 +
        (if j.1.1 + Pi.single j.1.2 1 = z then (1 : ℝ) else 0) * h j.1.1) := by
    intro b j
    have hj0 := layerScale_pos (k := k) (Ω := Ω) hL1 j.1.1
    have hP : 0 < layerScale L k Ω j.1.1 * layerScale L k Ω z ^ 2 := mul_pos hj0 (pow_pos hz 2)
    have hKy : layerScale L k Ω j.1.1 * layerScale L k Ω z ^ 2 * ‖K j (z, b)‖ ≤
        E₀ * ((if j.1.1 = z then (1 : ℝ) else 0) +
          (if j.1.1 + Pi.single j.1.2 1 = z then (1 : ℝ) else 0)) :=
      hK j (z, b)
    have hay : ‖a j‖ ≤ A * layerScale L k Ω j.1.1 ^ q *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω j.1.1 c₀)) :=
      (norm_le_norm_euclideanField a j.1 j.2).trans (ha j.1)
    have hI : 0 ≤ E₀ * ((if j.1.1 = z then (1 : ℝ) else 0) +
        (if j.1.1 + Pi.single j.1.2 1 = z then (1 : ℝ) else 0)) :=
      mul_nonneg hE₀ (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
    have hzq : layerScale L k Ω j.1.1 * layerScale L k Ω j.1.1 ^ (q - 1) =
        layerScale L k Ω j.1.1 ^ q := by
      rw [mul_comm, ← zpow_add_one₀ hj0.ne']
      congr 1
      ring
    have hzz : layerScale L k Ω z ^ 2 * (layerScale L k Ω z ^ 2)⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_pos hz 2).ne'
    refine le_of_mul_le_mul_left ?_ hP
    calc layerScale L k Ω j.1.1 * layerScale L k Ω z ^ 2 * (‖K j (z, b)‖ * ‖a j‖)
        = layerScale L k Ω j.1.1 * layerScale L k Ω z ^ 2 * ‖K j (z, b)‖ * ‖a j‖ := by ring
      _ ≤ E₀ * ((if j.1.1 = z then (1 : ℝ) else 0) +
            (if j.1.1 + Pi.single j.1.2 1 = z then (1 : ℝ) else 0)) *
          (A * layerScale L k Ω j.1.1 ^ q *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω j.1.1 c₀))) :=
          mul_le_mul hKy hay (norm_nonneg _) hI
      _ = layerScale L k Ω z ^ 2 * (layerScale L k Ω z ^ 2)⁻¹ *
          (E₀ * ((if j.1.1 = z then (1 : ℝ) else 0) +
            (if j.1.1 + Pi.single j.1.2 1 = z then (1 : ℝ) else 0)) *
          (A * (layerScale L k Ω j.1.1 * layerScale L k Ω j.1.1 ^ (q - 1)) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω j.1.1 c₀)))) := by
          rw [hzz, hzq, one_mul]
      _ = layerScale L k Ω j.1.1 * layerScale L k Ω z ^ 2 *
          (E₀ * A * (layerScale L k Ω z ^ 2)⁻¹ * ((if j.1.1 = z then (1 : ℝ) else 0) * h j.1.1 +
            (if j.1.1 + Pi.single j.1.2 1 = z then (1 : ℝ) else 0) * h j.1.1)) := by
          rw [hhv]
          ring
  have hj : ∀ j : ((ι → ZMod n) × ι) × κ,
      (if j.1.1 = z then (1 : ℝ) else 0) * h j.1.1 +
        (if j.1.1 + Pi.single j.1.2 1 = z then (1 : ℝ) else 0) * h j.1.1 ≤
      (if j.1.1 = z then (1 : ℝ) else 0) * h z +
        (if j.1.1 + Pi.single j.1.2 1 = z then (1 : ℝ) else 0) * ((L : ℝ) ^ (q - 1).natAbs *
          Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam) * h z) := by
    intro j
    refine add_le_add (le_of_eq ?_) ?_
    · split_ifs with h1
      · rw [h1]
      · simp
    · split_ifs with h2
      · rw [one_mul, one_mul, ← h2, hhv, hhv]
        exact (layerScale_zpow_mul_exp_le_of_add_single hgeom hϱ hsep (q - 1) hlam c₀ j.1.1
          j.1.2).2
      · simp
  have hI2 : ∑ j : ((ι → ZMod n) × ι) × κ,
      (if j.1.1 + Pi.single j.1.2 1 = z then (1 : ℝ) else 0) =
        Fintype.card ι * Fintype.card κ := by
    have e := sum_ite_fst_fst_add_eq (κ := κ) (fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)) z
    simpa only using e
  have hent : ∀ b : κ, ‖(Kᴴ *ᵥ a) (z, b)‖ ≤ E₀ * A * (layerScale L k Ω z ^ 2)⁻¹ *
      (Fintype.card ι * Fintype.card κ * h z + Fintype.card ι * Fintype.card κ *
        ((L : ℝ) ^ (q - 1).natAbs * Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam) *
          h z)) := by
    intro b
    have e : (Kᴴ *ᵥ a) (z, b) = ∑ j, star (K j (z, b)) * a j := rfl
    have h1 : ‖(Kᴴ *ᵥ a) (z, b)‖ ≤ ∑ j, ‖K j (z, b)‖ * ‖a j‖ := by
      rw [e]
      refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ ↦ ?_))
      rw [norm_mul, norm_star]
    refine h1.trans ((sum_le_sum fun j _ ↦ (h2 b j).trans
      (mul_le_mul_of_nonneg_left (hj j) hpre)).trans (le_of_eq ?_))
    rw [← mul_sum, sum_add_distrib, ← sum_mul, ← sum_mul, sum_ite_fst_fst_eq, hI2]
  have hh0 : 0 ≤ h z := by
    rw [hhv]
    exact mul_nonneg (zpow_nonneg hz.le _) (Real.exp_pos _).le
  have hM1 : 1 ≤ (L : ℝ) ^ (q - 1).natAbs *
      Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL1R)
      (Real.one_le_exp (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hθ) hlam))
  have hdk : (0 : ℝ) ≤ Fintype.card ι * Fintype.card κ := mul_nonneg hι0 hκ0
  have hsum2 : (Fintype.card ι : ℝ) * Fintype.card κ * h z + Fintype.card ι * Fintype.card κ *
        ((L : ℝ) ^ (q - 1).natAbs * Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam) *
          h z) ≤
      Fintype.card ι * Fintype.card κ * ((L : ℝ) ^ (q - 1).natAbs *
        Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam) * h z) +
      Fintype.card ι * Fintype.card κ * ((L : ℝ) ^ (q - 1).natAbs *
        Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam) * h z) :=
    add_le_add (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hh0 hM1) hdk) le_rfl
  have hzx : (layerScale L k Ω z ^ 2)⁻¹ * layerScale L k Ω z ^ (q - 1) =
      layerScale L k Ω z ^ (q - 3) := by
    rw [← zpow_natCast, ← _root_.zpow_neg, ← zpow_add₀ hz.ne']
    congr 1
    push_cast
    ring
  have hcol : ‖euclideanField (Kᴴ *ᵥ a) z‖ ≤ Fintype.card κ * (E₀ * A *
      (layerScale L k Ω z ^ 2)⁻¹ * (Fintype.card ι * Fintype.card κ * h z +
        Fintype.card ι * Fintype.card κ * ((L : ℝ) ^ (q - 1).natAbs *
          Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam) * h z))) := by
    refine (norm_euclideanField_le_sum _ _).trans ((sum_le_sum fun b _ ↦ hent b).trans
      (le_of_eq ?_))
    rw [sum_const, card_univ, nsmul_eq_mul]
  refine hcol.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum2 hpre)
    hκ0).trans (le_of_eq ?_))
  rw [hhv z]
  calc _ = 2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ (q - 1).natAbs *
        Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam) * A *
          ((layerScale L k Ω z ^ 2)⁻¹ * layerScale L k Ω z ^ (q - 1)) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)) := by ring
    _ = _ := by rw [hzx]

/-- **`K G′ : Y_p → X_{p-1}`** for a matrix `G′` on the site fields with the cell bound of
T. Bałaban, CMP 99 (1985), 389, (3.42) (`‖(G′ f)(x)‖ ≤ B₁ ℓ(x)² e^{-δ' ρ_c(x)} m₀` for `f` on the
cell of a corner `c` with `‖f‖ ≤ m₀`, `ρ_c` the layer distance to the cell) and a
nearest-neighbour kernel `K` with the entry shape of
`norm_euclideanField_mulVec_le_of_entry_adjacent`: for every integer `p` and rate `λ ≥ 0` with
`|p| log L ≤ (δ' - λ - b)(ϱ - 1)` and `2 d log L ≤ (b / 2)(ϱ - 1)`, `b > 0`, a source with
`‖t(y)‖ ≤ A ℓ(y)^p e^{-λ D(y, c₀)}` gives `‖(K G′ t)(x, μ)‖ ≤ C A ℓ(x)^{p-1} e^{-λ D(x, c₀)}`,
`C = 2 |κ|² E₀ L^{|p|} e^{|p| θ + λ} B₁ L^{|p|} e^{(2λ + b) d} S(d, L, b)` (CMP 96 (1984),
Lemma 2.1, through `norm_apply_le_of_forall_cell_zpow`, then the kernel bound at `p + 2`). -/
theorem norm_euclideanField_mulVec_mulVec_le_of_cells_of_entry_adjacent
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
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
    (p : ℤ) {lam b : ℝ} (hlam : 0 ≤ lam) (hb : 0 < b)
    (hrate : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam - b) * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1))
    (c₀ : ι → ZMod n) (t : (ι → ZMod n) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (ht : ∀ y, ‖euclideanField t y‖ ≤
      A * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (x : ι → ZMod n) (μ : ι) :
    ‖euclideanField (K *ᵥ (G' *ᵥ t)) (x, μ)‖ ≤
      2 * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ p.natAbs *
        Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam) *
        (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L b * A) *
        layerScale L k Ω x ^ (p - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  have hTv : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField g y‖ ≤ m) → ∀ z : ι → ZMod n,
        ‖(euclideanFieldLinearMap (ι → ZMod n) κ ∘ₗ G'.mulVecLin) g z‖ ≤
          B₁ * layerScale L k Ω z ^ (2 : ℤ) *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) z)) *
              m := fun c hc g m hgc hgm z ↦ by
    have h := hG c hc g m hgc hgm z
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply, zpow_ofNat] using h
  have hv := norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ
    (euclideanFieldLinearMap (ι → ZMod n) κ ∘ₗ G'.mulVecLin) (fun z ↦ z) hB₁ hTv p hlam hb
    hrate hsum c₀ t hA ht
  have hv' : ∀ y, ‖euclideanField (G' *ᵥ t) y‖ ≤ (B₁ * (L : ℝ) ^ p.natAbs *
      Real.exp ((2 * lam + b) * Fintype.card ι) * layerSumConst (Fintype.card ι) L b * A) *
        layerScale L k Ω y ^ (p + 2) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) :=
    fun y ↦ by
      have h := hv y
      simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
        Matrix.mulVecLin_apply] using h
  have hS := layerSumConst_nonneg (Fintype.card ι) L b
  have hA' : 0 ≤ B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L b * A := by
    positivity
  have h := norm_euclideanField_mulVec_le_of_entry_adjacent hgeom hϱ hsep K hE₀ hK (p + 2) hlam
    c₀ (G' *ᵥ t) hA' hv' x μ
  have e1 : p + 2 - 2 = p := by ring
  have e2 : p + 2 - 3 = p - 1 := by ring
  rw [e1, e2] at h
  exact h

/-- **The gauge defect `K G′ R` on `Y_p`, at one geometry** (`𝒲 = H D G′ R` of T. Bałaban,
CMP 99 (1985), 389, (3.116)–(3.120), pp. 418–419, at `K = H D`, `R` the Landau projection): for a
matrix `R` on the site fields of the whole torus with
`‖((1 - R) s)(y)‖ ≤ C_P A ℓ(y)^p e^{-λ D(y, c₀)}` for the source `s` (the form of
`IsUniformAveragingFrame.exists_norm_one_sub_multiscaleLandauProjection_zpow_le`), the cell
bound of `G′` and the entry shape of `K` of
`norm_euclideanField_mulVec_mulVec_le_of_cells_of_entry_adjacent`, and `0 ≤ λ ≤ λ₀` with the
rate condition at `λ₀`: `‖(K G′ R s)(x, μ)‖ ≤ C (1 + C_P) A ℓ(x)^{p-1} e^{-λ D(x, c₀)}`,
`C = 2 |κ|² E₀ L^{|p|} e^{|p| θ + λ₀} B₁ L^{|p|} e^{(2λ₀ + b) d} S(d, L, b)`. -/
theorem norm_euclideanField_mulVec_mulVec_projection_le_of_cells_of_entry_adjacent
    [DecidableEq κ] (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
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
    (R : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (p : ℤ) {lam lam₀ b CP : ℝ} (hlam : 0 ≤ lam) (hlam₀ : lam ≤ lam₀) (hb : 0 < b)
    (hCP : 0 ≤ CP) (hrate : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - b) * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1))
    (c₀ : ι → ZMod n) (s : (ι → ZMod n) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hs : ∀ y, ‖euclideanField s y‖ ≤
      A * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (hP : ∀ y, ‖euclideanField (fun q : (ι → ZMod n) × κ ↦
      ((1 - R) *ᵥ fun z ↦ s z.1) ⟨q, mem_univ _⟩) y‖ ≤
        CP * A * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (x : ι → ZMod n) (μ : ι) :
    ‖euclideanField (K *ᵥ (G' *ᵥ fun q : (ι → ZMod n) × κ ↦
      (R *ᵥ fun z ↦ s z.1) ⟨q, mem_univ _⟩)) (x, μ)‖ ≤
      2 * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ p.natAbs *
        Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam₀) *
        (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L b) * (1 + CP) * A *
        layerScale L k Ω x ^ (p - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  have hL1 : 1 ≤ L := hgeom.one_le
  have hx := layerScale_pos (k := k) (Ω := Ω) hL1 x
  have hRs : ∀ y, ‖euclideanField (fun q : (ι → ZMod n) × κ ↦
      (R *ᵥ fun z ↦ s z.1) ⟨q, mem_univ _⟩) y‖ ≤ (1 + CP) * A * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := by
    intro y
    have he : euclideanField (fun q : (ι → ZMod n) × κ ↦
        (R *ᵥ fun z ↦ s z.1) ⟨q, mem_univ _⟩) y =
        euclideanField s y - euclideanField (fun q : (ι → ZMod n) × κ ↦
          ((1 - R) *ᵥ fun z ↦ s z.1) ⟨q, mem_univ _⟩) y := by
      ext i
      simp [euclideanField, sub_mulVec, one_mulVec]
    rw [he]
    exact (norm_sub_le _ _).trans ((add_le_add (hs y) (hP y)).trans_eq (by ring))
  have hrate' : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam - b) * (ϱ - 1) :=
    hrate.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hA' : 0 ≤ (1 + CP) * A := mul_nonneg (by linarith) hA
  have h := norm_euclideanField_mulVec_mulVec_le_of_cells_of_entry_adjacent hgeom hϱ hsep G'
    hB₁ hG K hE₀ hK p hlam hb hrate' hsum c₀ _ hA' hRs x μ
  refine h.trans ?_
  have hS := layerSumConst_nonneg (Fintype.card ι) L b
  calc _ ≤ 2 * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ p.natAbs *
        Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam₀) *
        (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L b * ((1 + CP) * A)) *
        layerScale L k Ω x ^ (p - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
        gcongr
    _ = _ := by ring

/-- **The adjoint gauge defect `R G′ Kᴴ : X_q → Y_{q-1}`, at one geometry** (`𝒲ᴴ = R G′ (H D)ᴴ`
of T. Bałaban, CMP 99 (1985), 389, pp. 418–419, at `K = H D`): for a nearest-neighbour kernel `K`
with the entry shape of `norm_euclideanField_conjTranspose_mulVec_le_of_entry_adjacent`, a matrix
`G′` with the cell bound of CMP 99 (3.42) and a matrix `R` on the site fields of the whole torus
with `1 - R : Y_{q-1} → Y_{q-1}` at the norm `C_P`, a `1`-form with
`‖a(x, μ)‖ ≤ A ℓ(x)^q e^{-λ D(x, c₀)}` gives
`‖(R G′ Kᴴ a)(z)‖ ≤ (1 + C_P) C_G C_K A ℓ(z)^{q-1} e^{-λ D(z, c₀)}`, with
`C_K = 2 d |κ|² E₀ L^{|q-1|} e^{|q-1| θ + λ₀}` and
`C_G = B₁ L^{|q-3|} e^{(2λ₀ + b) d} S(d, L, b)`, at every rate `0 ≤ λ ≤ λ₀` with the rate
conditions at `λ₀`. VALUE norms only; no sup bound is transposed. -/
theorem norm_euclideanField_projection_conjTranspose_le_of_cells_adjacent
    [DecidableEq κ] (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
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
    (R : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (q : ℤ) {lam lam₀ b CP : ℝ} (hlam : 0 ≤ lam) (hlam₀ : lam ≤ lam₀) (hb : 0 < b)
    (hCP : 0 ≤ CP) (hrate : ((q - 3).natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - b) * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1)) (c₀ : ι → ZMod n)
    (hP : ∀ (t : (ι → ZMod n) × κ → ℂ) (A' : ℝ), (∀ y, ‖euclideanField t y‖ ≤
      A' * layerScale L k Ω y ^ (q - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
      ∀ y, ‖euclideanField (fun w : (ι → ZMod n) × κ ↦
        ((1 - R) *ᵥ fun z ↦ t z.1) ⟨w, mem_univ _⟩) y‖ ≤
          CP * A' * layerScale L k Ω y ^ (q - 1) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (a : ((ι → ZMod n) × ι) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ l : (ι → ZMod n) × ι, ‖euclideanField a l‖ ≤
      A * layerScale L k Ω l.1 ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀)))
    (z : ι → ZMod n) :
    ‖euclideanField (fun w : (ι → ZMod n) × κ ↦
      (R *ᵥ fun y ↦ (G' *ᵥ (Kᴴ *ᵥ a)) y.1) ⟨w, mem_univ _⟩) z‖ ≤
      (1 + CP) * (B₁ * (L : ℝ) ^ (q - 3).natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b) *
        (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ (q - 1).natAbs *
          Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam₀)) * A *
        layerScale L k Ω z ^ (q - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)) := by
  have hS := layerSumConst_nonneg (Fintype.card ι) L b
  have hK1 := norm_euclideanField_conjTranspose_mulVec_le_of_entry_adjacent hgeom hϱ hsep K hE₀
    hK q hlam c₀ a hA ha
  have hA₁ : 0 ≤ 2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ *
      (L : ℝ) ^ (q - 1).natAbs * Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam) * A :=
    by positivity
  have hTv : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField g y‖ ≤ m) → ∀ x : ι → ZMod n,
        ‖(euclideanFieldLinearMap (ι → ZMod n) κ ∘ₗ G'.mulVecLin) g x‖ ≤
          B₁ * layerScale L k Ω x ^ (2 : ℤ) *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
              m := fun c hc g m hgc hgm x ↦ by
    have h := hG c hc g m hgc hgm x
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply, zpow_ofNat] using h
  have hrate' : ((q - 3).natAbs : ℝ) * Real.log L ≤ (δ' - lam - b) * (ϱ - 1) :=
    hrate.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hv := norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ
    (euclideanFieldLinearMap (ι → ZMod n) κ ∘ₗ G'.mulVecLin) (fun x ↦ x) hB₁ hTv (q - 3) hlam hb
    hrate' hsum c₀ (Kᴴ *ᵥ a) hA₁ hK1
  have e3 : q - 3 + 2 = q - 1 := by ring
  have hGt : ∀ y, ‖euclideanField (G' *ᵥ (Kᴴ *ᵥ a)) y‖ ≤
      B₁ * (L : ℝ) ^ (q - 3).natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b *
        (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ (q - 1).natAbs *
          Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam) * A) *
        layerScale L k Ω y ^ (q - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) :=
    fun y ↦ by
      have h := hv y
      rw [e3] at h
      simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
        Matrix.mulVecLin_apply] using h
  have hPt := hP _ _ hGt
  have hRt : ∀ y, ‖euclideanField (fun w : (ι → ZMod n) × κ ↦
      (R *ᵥ fun y ↦ (G' *ᵥ (Kᴴ *ᵥ a)) y.1) ⟨w, mem_univ _⟩) y‖ ≤
      (1 + CP) * (B₁ * (L : ℝ) ^ (q - 3).natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b *
        (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ (q - 1).natAbs *
          Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam) * A)) *
        layerScale L k Ω y ^ (q - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := by
    intro y
    have he : euclideanField (fun w : (ι → ZMod n) × κ ↦
        (R *ᵥ fun y ↦ (G' *ᵥ (Kᴴ *ᵥ a)) y.1) ⟨w, mem_univ _⟩) y =
        euclideanField (G' *ᵥ (Kᴴ *ᵥ a)) y - euclideanField (fun w : (ι → ZMod n) × κ ↦
          ((1 - R) *ᵥ fun z ↦ (G' *ᵥ (Kᴴ *ᵥ a)) z.1) ⟨w, mem_univ _⟩) y := by
      ext i
      simp [euclideanField, sub_mulVec, one_mulVec]
    rw [he]
    exact (norm_sub_le _ _).trans ((add_le_add (hGt y) (hPt y)).trans_eq (by ring))
  refine (hRt z).trans ?_
  have hz := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le z
  calc _ ≤ (1 + CP) * (B₁ * (L : ℝ) ^ (q - 3).natAbs *
        Real.exp ((2 * lam₀ + b) * Fintype.card ι) * layerSumConst (Fintype.card ι) L b *
        (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ (q - 1).natAbs *
          Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam₀) * A)) *
        layerScale L k Ω z ^ (q - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)) := by
        gcongr
    _ = _ := by ring

/-- **The first term `𝒲ᴴ A = R G′ Kᴴ D G′ R` on `Y_p`, at one geometry** (T. Bałaban, CMP 99
(1985), 389, pp. 418–419, at `K = H D`, `D` the covariant differences and `R` the Landau
projection: with `𝒲ᴴ = R G′ Kᴴ` and `A = D G′ R` this is the term `𝒲ᴴ A`): for a
nearest-neighbour kernel `K` with the entry shape of
`norm_euclideanField_conjTranspose_mulVec_le_of_entry_adjacent`, a matrix `G′` with the cell bound
of CMP 99 (3.42) for its values and for its differences `D G′` (one power of `ℓ` less), and a
matrix `R` on the site fields of the whole torus with `1 - R : Y_p → Y_p` at the norm `C_P`, a
source with `‖s(y)‖ ≤ A ℓ(y)^p e^{-λ D(y, c₀)}` gives
`‖(R G′ Kᴴ D G′ R s)(z)‖ ≤ C_G(p - 2) C_K C_G(p) (1 + C_P)² A ℓ(z)^p e^{-λ D(z, c₀)}`, with
`C_G(r) = B₁ L^{|r|} e^{(2λ₀ + b) d} S(d, L, b)` and
`C_K = 2 d |κ|² E₀ L^{|p|} e^{|p| θ + λ₀}`, at every rate `0 ≤ λ ≤ λ₀` with the rate conditions
at `λ₀`: `D G′ R s ∈ X_{p+1}` by the cell summation (CMP 96 (1984), Lemma 2.1), then
`norm_euclideanField_projection_conjTranspose_le_of_cells_adjacent` at `q = p + 1`. VALUE norms
only: no derivative of `s` is read. -/
theorem norm_euclideanField_projection_conjTranspose_diff_projection_le_of_cells
    [DecidableEq κ] (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (G' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) {B₁ δ' : ℝ} (hB₁ : 0 ≤ B₁)
    (hG : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ x : ι → ZMod n,
      ‖euclideanField (G' *ᵥ f) x‖ ≤ B₁ * layerScale L k Ω x ^ 2 *
        Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
          m₀)
    (Dm : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ)
    (hD : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ (x : ι → ZMod n) (μ : ι),
      ‖euclideanField (Dm *ᵥ (G' *ᵥ f)) (x, μ)‖ ≤ B₁ * layerScale L k Ω x *
        Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
          m₀)
    (K : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ) {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (hK : ∀ j y, layerScale L k Ω j.1.1 * layerScale L k Ω y.1 ^ 2 * ‖K j y‖ ≤
      E₀ * ((if j.1.1 = y.1 then 1 else 0) +
        (if j.1.1 + Pi.single j.1.2 1 = y.1 then 1 else 0)))
    (R : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (p : ℤ) {lam lam₀ b CP : ℝ} (hlam : 0 ≤ lam) (hlam₀ : lam ≤ lam₀) (hb : 0 < b)
    (hCP : 0 ≤ CP) (hrate : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - b) * (ϱ - 1))
    (hrate₂ : ((p - 2).natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - b) * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1)) (c₀ : ι → ZMod n)
    (hP : ∀ (t : (ι → ZMod n) × κ → ℂ) (A' : ℝ), (∀ y, ‖euclideanField t y‖ ≤
      A' * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
      ∀ y, ‖euclideanField (fun w : (ι → ZMod n) × κ ↦
        ((1 - R) *ᵥ fun v ↦ t v.1) ⟨w, mem_univ _⟩) y‖ ≤
          CP * A' * layerScale L k Ω y ^ p *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (s : (ι → ZMod n) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hs : ∀ y, ‖euclideanField s y‖ ≤
      A * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (z : ι → ZMod n) :
    ‖euclideanField (fun w : (ι → ZMod n) × κ ↦
      (R *ᵥ fun y ↦ (G' *ᵥ (Kᴴ *ᵥ (Dm *ᵥ (G' *ᵥ fun q : (ι → ZMod n) × κ ↦
        (R *ᵥ fun v ↦ s v.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩) z‖ ≤
      (B₁ * (L : ℝ) ^ (p - 2).natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b) *
        (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ p.natAbs *
          Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam₀)) *
        (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L b) * (1 + CP) ^ 2 * A *
        layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)) := by
  have hL1 : 1 ≤ L := hgeom.one_le
  have hS := layerSumConst_nonneg (Fintype.card ι) L b
  have hPs := hP s A hs
  have hRs : ∀ y, ‖euclideanField (fun q : (ι → ZMod n) × κ ↦
      (R *ᵥ fun v ↦ s v.1) ⟨q, mem_univ _⟩) y‖ ≤ (1 + CP) * A * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := by
    intro y
    have he : euclideanField (fun q : (ι → ZMod n) × κ ↦
        (R *ᵥ fun v ↦ s v.1) ⟨q, mem_univ _⟩) y =
        euclideanField s y - euclideanField (fun q : (ι → ZMod n) × κ ↦
          ((1 - R) *ᵥ fun v ↦ s v.1) ⟨q, mem_univ _⟩) y := by
      ext i
      simp [euclideanField, sub_mulVec, one_mulVec]
    rw [he]
    exact (norm_sub_le _ _).trans ((add_le_add (hs y) (hPs y)).trans_eq (by ring))
  have hTd : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField g y‖ ≤ m) → ∀ l : (ι → ZMod n) × ι,
        ‖(euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ Dm.mulVecLin ∘ₗ G'.mulVecLin) g l‖ ≤
          B₁ * layerScale L k Ω l.1 ^ (1 : ℤ) *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
              l.1)) * m := fun c hc g m hgc hgm l ↦ by
    have h := hD c hc g m hgc hgm l.1 l.2
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply, _root_.zpow_one, Prod.mk.eta] using h
  have hRA : 0 ≤ (1 + CP) * A := mul_nonneg (by linarith) hA
  have hratel : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam - b) * (ϱ - 1) :=
    hrate.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hd := fun l : (ι → ZMod n) × ι ↦ norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ
    (euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ Dm.mulVecLin ∘ₗ G'.mulVecLin)
    Prod.fst hB₁ hTd p hlam hb hratel hsum c₀ _ hRA hRs l
  have ha : ∀ l : (ι → ZMod n) × ι, ‖euclideanField (Dm *ᵥ (G' *ᵥ fun q : (ι → ZMod n) × κ ↦
      (R *ᵥ fun v ↦ s v.1) ⟨q, mem_univ _⟩)) l‖ ≤
      B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b * ((1 + CP) * A) *
        layerScale L k Ω l.1 ^ (p + 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀)) :=
    fun l ↦ by
      have h := hd l
      simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
        Matrix.mulVecLin_apply] using h
  have hAa : 0 ≤ B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L b * ((1 + CP) * A) := by
    positivity
  have hrate3 : ((p + 1 - 3).natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - b) * (ϱ - 1) := by
    have e : p + 1 - 3 = p - 2 := by ring
    rw [e]
    exact hrate₂
  have hP' : ∀ (t : (ι → ZMod n) × κ → ℂ) (A' : ℝ), (∀ y, ‖euclideanField t y‖ ≤
      A' * layerScale L k Ω y ^ (p + 1 - 1) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
      ∀ y, ‖euclideanField (fun w : (ι → ZMod n) × κ ↦
        ((1 - R) *ᵥ fun v ↦ t v.1) ⟨w, mem_univ _⟩) y‖ ≤
          CP * A' * layerScale L k Ω y ^ (p + 1 - 1) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := by
    have e : p + 1 - 1 = p := by ring
    rw [e]
    exact hP
  have hW := norm_euclideanField_projection_conjTranspose_le_of_cells_adjacent hgeom hϱ hsep G'
    hB₁ hG K hE₀ hK R (p + 1) hlam hlam₀ hb hCP hrate3 hsum c₀ hP' _ hAa ha z
  have e1 : p + 1 - 3 = p - 2 := by ring
  have e2 : p + 1 - 1 = p := by ring
  rw [e1, e2] at hW
  refine hW.trans ?_
  have hz := layerScale_pos (k := k) (Ω := Ω) hL1 z
  calc _ ≤ (1 + CP) * (B₁ * (L : ℝ) ^ (p - 2).natAbs *
        Real.exp ((2 * lam₀ + b) * Fintype.card ι) * layerSumConst (Fintype.card ι) L b) *
        (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ p.natAbs *
          Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam₀)) *
        (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L b * ((1 + CP) * A)) *
        layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)) := by
        gcongr
    _ = _ := by ring

/-- **The contraction `Θ = 𝒲ᴴ A - 𝒲ᴴ G 𝒲` on `Y_p`, at one geometry** (T. Bałaban, CMP 99 (1985),
389, pp. 418–419, at `K = H D`, with `𝒲 = K G′ R`, `𝒲ᴴ = R G′ Kᴴ`, `A = D G′ R` and `G` a map of
`1`-forms: the Green function of the `1`-forms for `Θ₀`, its constrained form `G̃` for `Θ`): under
the hypotheses of `norm_euclideanField_projection_conjTranspose_diff_projection_le_of_cells` and
for a map `G` of `1`-forms with `G : X_{p-1} → X_{p+1}` at the norm `C_G` (site weights, the rate
`λ`), a source with `‖s(y)‖ ≤ A ℓ(y)^p e^{-λ D(y, c₀)}` gives
`‖(Θ s)(z)‖ ≤ C_G(p - 2) C_K (C_G(p) + C_G C_𝒲) (1 + C_P)² A ℓ(z)^p e^{-λ D(z, c₀)}`, with
`C_G(r) = B₁ L^{|r|} e^{(2λ₀ + b) d} S(d, L, b)`, `C_K = 2 d |κ|² E₀ L^{|p|} e^{|p| θ + λ₀}` and
`C_𝒲 = 2 |κ|² E₀ L^{|p|} e^{|p| θ + λ₀} C_G(p)`: the first term by
`norm_euclideanField_projection_conjTranspose_diff_projection_le_of_cells`, the second by
`norm_euclideanField_mulVec_mulVec_projection_le_of_cells_of_entry_adjacent` (`𝒲 s ∈ X_{p-1}`),
`G` and `norm_euclideanField_projection_conjTranspose_le_of_cells_adjacent` at `q = p + 1`.
VALUE norms only; `E₀` enters the first term once and the second twice. -/
theorem norm_euclideanField_projection_conjTranspose_diff_sub_le_of_cells
    [DecidableEq κ] (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (G' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) {B₁ δ' : ℝ} (hB₁ : 0 ≤ B₁)
    (hG : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ x : ι → ZMod n,
      ‖euclideanField (G' *ᵥ f) x‖ ≤ B₁ * layerScale L k Ω x ^ 2 *
        Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
          m₀)
    (Dm : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ)
    (hD : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ (x : ι → ZMod n) (μ : ι),
      ‖euclideanField (Dm *ᵥ (G' *ᵥ f)) (x, μ)‖ ≤ B₁ * layerScale L k Ω x *
        Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
          m₀)
    (K : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ) {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (hK : ∀ j y, layerScale L k Ω j.1.1 * layerScale L k Ω y.1 ^ 2 * ‖K j y‖ ≤
      E₀ * ((if j.1.1 = y.1 then 1 else 0) +
        (if j.1.1 + Pi.single j.1.2 1 = y.1 then 1 else 0)))
    (R : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (p : ℤ) {lam lam₀ b CP : ℝ} (hlam : 0 ≤ lam) (hlam₀ : lam ≤ lam₀) (hb : 0 < b)
    (hCP : 0 ≤ CP) (hrate : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - b) * (ϱ - 1))
    (hrate₂ : ((p - 2).natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - b) * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1)) (c₀ : ι → ZMod n)
    (hP : ∀ (t : (ι → ZMod n) × κ → ℂ) (A' : ℝ), (∀ y, ‖euclideanField t y‖ ≤
      A' * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
      ∀ y, ‖euclideanField (fun w : (ι → ZMod n) × κ ↦
        ((1 - R) *ᵥ fun v ↦ t v.1) ⟨w, mem_univ _⟩) y‖ ≤
          CP * A' * layerScale L k Ω y ^ p *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (Gop : (((ι → ZMod n) × ι) × κ → ℂ) → (((ι → ZMod n) × ι) × κ → ℂ)) {CG : ℝ} (hCG : 0 ≤ CG)
    (hGop : ∀ (a : ((ι → ZMod n) × ι) × κ → ℂ) (A' : ℝ), 0 ≤ A' →
      (∀ l : (ι → ZMod n) × ι, ‖euclideanField a l‖ ≤
        A' * layerScale L k Ω l.1 ^ (p - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀))) →
      ∀ l : (ι → ZMod n) × ι, ‖euclideanField (Gop a) l‖ ≤
        CG * A' * layerScale L k Ω l.1 ^ (p + 1) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀)))
    (s : (ι → ZMod n) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hs : ∀ y, ‖euclideanField s y‖ ≤
      A * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (z : ι → ZMod n) :
    ‖euclideanField (fun w : (ι → ZMod n) × κ ↦
      (R *ᵥ fun y ↦ (G' *ᵥ (Kᴴ *ᵥ (Dm *ᵥ (G' *ᵥ fun q : (ι → ZMod n) × κ ↦
        (R *ᵥ fun v ↦ s v.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
      (R *ᵥ fun y ↦ (G' *ᵥ (Kᴴ *ᵥ Gop (K *ᵥ (G' *ᵥ fun q : (ι → ZMod n) × κ ↦
        (R *ᵥ fun v ↦ s v.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩) z‖ ≤
      (B₁ * (L : ℝ) ^ (p - 2).natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b) *
        (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ p.natAbs *
          Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam₀)) *
        ((B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L b) +
          CG * (2 * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ p.natAbs *
            Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam₀) *
            (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
              layerSumConst (Fintype.card ι) L b))) * (1 + CP) ^ 2 * A *
        layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)) := by
  have hL1 : 1 ≤ L := hgeom.one_le
  have hS := layerSumConst_nonneg (Fintype.card ι) L b
  have h1 := norm_euclideanField_projection_conjTranspose_diff_projection_le_of_cells hgeom hϱ
    hsep G' hB₁ hG Dm hD K hE₀ hK R p hlam hlam₀ hb hCP hrate hrate₂ hsum c₀ hP s hA hs z
  have hW : ∀ l : (ι → ZMod n) × ι, ‖euclideanField (K *ᵥ (G' *ᵥ fun q : (ι → ZMod n) × κ ↦
      (R *ᵥ fun v ↦ s v.1) ⟨q, mem_univ _⟩)) l‖ ≤
      2 * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ p.natAbs *
        Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam₀) *
        (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L b) * (1 + CP) * A *
        layerScale L k Ω l.1 ^ (p - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀)) :=
    fun l ↦ norm_euclideanField_mulVec_mulVec_projection_le_of_cells_of_entry_adjacent hgeom hϱ
      hsep G' hB₁ hG K hE₀ hK R p hlam hlam₀ hb hCP hrate hsum c₀ s hA hs (hP s A hs) l.1 l.2
  have hA' : 0 ≤ 2 * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ p.natAbs *
      Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam₀) *
      (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b) * (1 + CP) * A := by
    positivity
  have hGW := hGop _ _ hA' hW
  have hCA : 0 ≤ CG * (2 * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ p.natAbs *
      Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam₀) *
      (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b) * (1 + CP) * A) := mul_nonneg hCG hA'
  have hrate3 : ((p + 1 - 3).natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - b) * (ϱ - 1) := by
    have e : p + 1 - 3 = p - 2 := by ring
    rw [e]
    exact hrate₂
  have hP' : ∀ (t : (ι → ZMod n) × κ → ℂ) (A' : ℝ), (∀ y, ‖euclideanField t y‖ ≤
      A' * layerScale L k Ω y ^ (p + 1 - 1) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
      ∀ y, ‖euclideanField (fun w : (ι → ZMod n) × κ ↦
        ((1 - R) *ᵥ fun v ↦ t v.1) ⟨w, mem_univ _⟩) y‖ ≤
          CP * A' * layerScale L k Ω y ^ (p + 1 - 1) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := by
    have e : p + 1 - 1 = p := by ring
    rw [e]
    exact hP
  have h2 := norm_euclideanField_projection_conjTranspose_le_of_cells_adjacent hgeom hϱ hsep G'
    hB₁ hG K hE₀ hK R (p + 1) hlam hlam₀ hb hCP hrate3 hsum c₀ hP' _ hCA hGW z
  have e1 : p + 1 - 3 = p - 2 := by ring
  have e2 : p + 1 - 1 = p := by ring
  rw [e1, e2] at h2
  have hsub : ∀ X Y : (ι → ZMod n) × κ → ℂ,
      euclideanField (fun w ↦ X w - Y w) z = euclideanField X z - euclideanField Y z :=
    fun X Y ↦ by
      ext i
      simp [euclideanField]
  refine (congrArg norm (hsub _ _)).trans_le ((norm_sub_le _ _).trans ?_)
  refine (add_le_add h1 h2).trans_eq ?_
  ring

end Kernel

/-! ### The kernel `H D` of the Hessian on the gauge directions -/

section Hessian

variable {A : Type*} [CStarAlgebra A] [DecidableEq κ]

/-- **`𝒦 = H D` has the entry shape of a nearest-neighbour kernel** (T. Bałaban, CMP 99 (1985),
389, (3.116)–(3.117), pp. 418–419, under the current bound `‖J(l)‖ ≤ ε ℓ(l)⁻³` on every link): the
entries of `H D` (`H` the Hessian matrix of the action at `W`, `D` the covariant differences at
`Ad W`) satisfy `ℓ(x) ℓ(y)² ‖(H D)((x, μ, c), (y, a))‖ ≤ E₀ (1_{y = x} + 1_{y = x + e_μ})` with
`E₀ = 2 ‖τ‖ B² L² ε`, `B = ∑_c ‖b_c‖`: the hypothesis of
`norm_euclideanField_mulVec_le_of_entry_adjacent` and
`norm_euclideanField_conjTranspose_mulVec_le_of_entry_adjacent`
(`norm_diagonal_mul_torusHessianMatrix_mul_torusDiffMatrix_mul_diagonal_apply_le` with all
sites). -/
theorem layerScale_mul_norm_torusHessianMatrix_mul_torusDiffMatrix_apply_le
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {ε : ℝ} (hε : 0 ≤ ε) (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (hJ : ∀ l : LatticeLink (ι → ZMod n) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) proj 1 W l‖ ≤
        ε / layerScale L k Ω l.site ^ 3)
    (j : ((ι → ZMod n) × ι) × κ) (y : (ι → ZMod n) × κ) :
    layerScale L k Ω j.1.1 * layerScale L k Ω y.1 ^ 2 *
        ‖(torusHessianMatrix b τ W *
          torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))) j y‖ ≤
      2 * ‖τ‖ * (∑ c, ‖(b c : A)‖) ^ 2 * (L : ℝ) ^ 2 * ε *
        ((if j.1.1 = y.1 then 1 else 0) + (if j.1.1 + Pi.single j.1.2 1 = y.1 then 1 else 0)) := by
  have hL1 : 1 ≤ L := hgeom.one_le
  have hj := layerScale_pos (k := k) (Ω := Ω) hL1 j.1.1
  have hy := layerScale_pos (k := k) (Ω := Ω) hL1 y.1
  have h := norm_diagonal_mul_torusHessianMatrix_mul_torusDiffMatrix_mul_diagonal_apply_le b hτ
    hτs hb proj hproj hgeom hϱ hsep hε W hJ univ j ⟨y, mem_univ _⟩
  have hHD : (torusHessianMatrix b τ W *
      (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
          (ι → ZMod n) × κ)) j ⟨y, mem_univ _⟩ =
      (torusHessianMatrix b τ W *
        torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))) j y := by
    simp only [Matrix.mul_apply, submatrix_apply, id]
  rw [mul_diagonal, diagonal_mul, hHD, norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hj.le, Real.norm_of_nonneg hy.le] at h
  exact (mul_right_comm _ _ _).trans_le h

end Hessian

/-! ### Weighted sup bounds of the solutions of `t = s + T t` -/

section Neumann

/-- **A weighted sup bound for the solutions of `t = s + T t` when `T` contracts the weight** (the
a priori form of the Neumann bound `‖(1 - T)⁻¹‖ ≤ (1 - θ)⁻¹` in a weighted sup norm, read at a
maximiser of `‖t‖ / w`): on a finite set of sites with positive weights `w`, if `T` sends every
field `u` with `‖u(x)‖ ≤ M w(x)`, `M ≥ 0`, to a field with `‖(T u)(x)‖ ≤ θ M w(x)`, `θ < 1`, then
every solution of `t = s + T t` with `‖s(x)‖ ≤ A w(x)` has `‖t(x)‖ ≤ A (1 - θ)⁻¹ w(x)`. No
linearity of `T` is used; norms are colour-vector norms. -/
theorem norm_euclideanField_le_div_of_eq_add_of_contract {X : Type*} [Finite X] (w : X → ℝ)
    (hw : ∀ x, 0 < w x) (T : (X × κ → ℂ) → (X × κ → ℂ)) {θ : ℝ} (hθ : θ < 1)
    (hT : ∀ (u : X × κ → ℂ) (M : ℝ), 0 ≤ M → (∀ x, ‖euclideanField u x‖ ≤ M * w x) →
      ∀ x, ‖euclideanField (T u) x‖ ≤ θ * M * w x)
    {t s : X × κ → ℂ} (hts : t = s + T t) {A : ℝ}
    (hs : ∀ x, ‖euclideanField s x‖ ≤ A * w x) (x : X) :
    ‖euclideanField t x‖ ≤ A / (1 - θ) * w x := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max (fun y ↦ ‖euclideanField t y‖ / w y)
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ‖euclideanField t x₀‖ / w x₀ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hMdef]
    exact div_nonneg (norm_nonneg _) (hw x₀).le
  have hbound : ∀ y, ‖euclideanField t y‖ ≤ M * w y := fun y ↦ by
    have h := hx₀ y
    rw [← hMdef, div_le_iff₀ (hw y)] at h
    exact h
  have hTt := hT t M hM0 hbound
  have hsum : ∀ y, ‖euclideanField t y‖ ≤ (A + θ * M) * w y := fun y ↦ by
    have e : euclideanField t y = euclideanField s y + euclideanField (T t) y := by
      conv_lhs => rw [hts]
      ext i
      simp [euclideanField]
    rw [e]
    calc _ ≤ ‖euclideanField s y‖ + ‖euclideanField (T t) y‖ := norm_add_le _ _
      _ ≤ A * w y + θ * M * w y := add_le_add (hs y) (hTt y)
      _ = (A + θ * M) * w y := by ring
  have hMle : M ≤ A + θ * M := by
    have h := hsum x₀
    rw [← div_le_iff₀ (hw x₀), ← hMdef] at h
    exact h
  have hMA : M ≤ A / (1 - θ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  exact (hbound x).trans (mul_le_mul_of_nonneg_right hMA (hw x).le)

end Neumann

/-! ### From the cell-weighted to the site-weighted norms of `1`-forms -/

section Corners

/-- **A map of `1`-forms on the bonds of the torus, from the cell-weighted to the site-weighted
sup norms**: if a matrix `T` on `BondOn univ κ` sends every `1`-form `f` with
`‖f(z, ν)‖ ≤ B ℓ(z)^p e^{-r₁ D(r(z), c)}` at a rate `r₁ ≥ r₀` (`r(z)` the corner of the cell of
`z`) to a field with `‖(T f)(x, ν)‖ ≤ C B ℓ(x)^{p+2} e^{-r₀ D(r(x), c)}` (the form of the weighted
bounds of the Green function `G` of the `1`-forms and of `G̃ = (1 - H Q) G`), then `T` sends every
`1`-form `a` on the links with `‖a(z, ν)‖ ≤ A ℓ(z)^p e^{-λ D(z, c)}` at a rate `λ ≥ r₀` to
`‖(T a)(x, ν)‖ ≤ e^{(λ + r₀) d} C A ℓ(x)^{p+2} e^{-r₀ D(x, c)}`, `d = |ι|`: a site and the corner
of its cell are within layer distance `d`, in both directions (`exp_layerDist_layerCorner_le_mul`).
-/
theorem norm_euclideanField_bondOn_mulVec_le_of_layerCorner (hgeom : IsMultiscaleGeometry L k Ω)
    (T : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn (univ : Finset (ι → ZMod n)) κ) ℂ)
    (p : ℤ) {C r₀ : ℝ} (hC : 0 ≤ C) (hr₀ : 0 ≤ r₀) (c : ι → ZMod n)
    (hT : ∀ (f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) (B r₁ : ℝ), r₀ ≤ r₁ →
      (∀ (z : ι → ZMod n) (ν : ι), ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
        B * layerScale L k Ω z ^ p *
          Real.exp (-(r₁ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
      ∀ (x : ι → ZMod n) (ν : ι),
        ‖euclideanField (fun b ↦ (T *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
          C * B * layerScale L k Ω x ^ (p + 2) *
            Real.exp (-(r₀ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)))
    (a : ((ι → ZMod n) × ι) × κ → ℂ) {A lam : ℝ} (hA : 0 ≤ A) (hlam : r₀ ≤ lam)
    (ha : ∀ l : (ι → ZMod n) × ι, ‖euclideanField a l‖ ≤
      A * layerScale L k Ω l.1 ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c)))
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField (fun b ↦ (T *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦ a j.1)
        ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
      Real.exp ((lam + r₀) * Fintype.card ι) * C * A * layerScale L k Ω x ^ (p + 2) *
        Real.exp (-(r₀ * layerDist 𝕋 (L : ℝ) k Ω x c)) := by
  have hL1 : 1 ≤ L := hgeom.one_le
  have hlam0 : 0 ≤ lam := hr₀.trans hlam
  have hf : ∀ (z : ι → ZMod n) (ν' : ι),
      ‖euclideanField (fun b ↦ (fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦ a j.1)
        ⟨b, Or.inl (mem_univ _)⟩) (z, ν')‖ ≤
      Real.exp (lam * Fintype.card ι) * A * layerScale L k Ω z ^ p *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro z ν'
    have h := ha (z, ν')
    have hw := (exp_layerDist_layerCorner_le_mul hgeom (-lam) c z).2
    simp only [abs_neg, abs_of_nonneg hlam0, neg_mul] at hw
    have hℓ := layerScale_pos (k := k) (Ω := Ω) hL1 z
    calc ‖euclideanField (fun b ↦ (fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦ a j.1)
          ⟨b, Or.inl (mem_univ _)⟩) (z, ν')‖ = ‖euclideanField a (z, ν')‖ := rfl
      _ ≤ A * layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c)) := h
      _ ≤ A * layerScale L k Ω z ^ p * (Real.exp (lam * Fintype.card ι) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c))) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by ring
  have hT1 := hT (fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦ a j.1)
    (Real.exp (lam * Fintype.card ι) * A) lam hlam hf x ν
  have hw := (exp_layerDist_layerCorner_le_mul hgeom (-r₀) c x).1
  simp only [abs_neg, abs_of_nonneg hr₀, neg_mul] at hw
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hL1 x
  refine hT1.trans ?_
  calc C * (Real.exp (lam * Fintype.card ι) * A) * layerScale L k Ω x ^ (p + 2) *
        Real.exp (-(r₀ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) ≤
      C * (Real.exp (lam * Fintype.card ι) * A) * layerScale L k Ω x ^ (p + 2) *
        (Real.exp (r₀ * Fintype.card ι) * Real.exp (-(r₀ * layerDist 𝕋 (L : ℝ) k Ω x c))) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by
      rw [show (lam + r₀) * (Fintype.card ι : ℝ) = lam * Fintype.card ι + r₀ * Fintype.card ι by
        ring, Real.exp_add]
      ring

end Corners

end LatticeGauge.Multiscale

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

/-! ### The gauge defect at a uniformly averaging frame family -/

section GaugeDefect

/-- **The gauge defect `𝒲 = H D G′ R` in weighted sup norms, `Y_p → X_{p-1}`, at every uniformly
averaging frame family of the adjoint representation** (T. Bałaban, CMP 99 (1985), 389,
(3.116)–(3.120), pp. 418–419: `H` the Hessian matrix of the action at the background `W = φ ∘ U`,
`D` the covariant differences at `Ad W`, `G′` the multiscale Green function of the frame kernel and
`R` the Landau projection (3.25); here on the whole torus, the print's operators being on a domain
with Dirichlet conditions, p. 417). If `Φ` is uniformly averaging for the
adjoint representation `Ad` of an orthonormal basis `b` of a trace `τ`, then for `L ≥ 2`, `a > 0`
and every integer `p` there are `C ≥ 0`, `λ₀ > 0`, `ϱ₀`, `ε₂ > 0` and `ν₀` such that on every
torus with `M₀ ≤ L N`, `ν₀ ≤ N`, for every geometry separated by `ϱ₀`, contour choice and field
whose plaquettes `p` are within `ε ℓ(p)^{-2}` of `1`, `ε ≤ ε₂`, and whose current is at most
`ε_J ℓ(l)^{-3}` on every link (CMP 99 (3.36), p. 396, read through the current): for every rate
`0 ≤ λ ≤ λ₀`, corner `c₀` and source with `‖s(y)‖ ≤ A ℓ(y)^p e^{-λ D(y, c₀)}`,
`‖(𝒲 s)(x, μ)‖ ≤ C ε_J A ℓ(x)^{p-1} e^{-λ D(x, c₀)}`. VALUE norms only: no derivative of `s` is
read. Proof: the class bounds of `1 - R`
(`IsUniformAveragingFrame.exists_norm_one_sub_multiscaleLandauProjection_zpow_le`) and of `G′`
(`Multiscale.exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette`), the entry shape of
`H D` (`Multiscale.layerScale_mul_norm_torusHessianMatrix_mul_torusDiffMatrix_apply_le`) and
`Multiscale.norm_euclideanField_mulVec_mulVec_projection_le_of_cells_of_entry_adjacent`. -/
theorem IsUniformAveragingFrame.exists_norm_gaugeDefect_zpow_le [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    {φ : G →* unitary B} {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ (selfAdjoint.adjointColour b τ hτ hb) a γ ε₁ ϱ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) (p : ℤ) :
    ∃ C lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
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
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A : ℝ),
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ (x : ι → ZMod (towerSize L N K)) (μ : ι),
      ‖euclideanField ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
          torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))) *ᵥ
        ((multiscaleOperator L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
          fun q : (ι → ZMod (towerSize L N K)) × κ ↦
            (multiscaleLandauProjection univ L k Ω
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                fun y ↦ s y.1) ⟨q, mem_univ _⟩)) (x, μ)‖ ≤
        C * εJ * A * layerScale L k Ω x ^ (p - 1) *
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
    hΦ.exists_norm_one_sub_multiscaleLandauProjection_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha p
  obtain ⟨B₁, δ', ϱ₁, δ₀, ε₁', ν₁, hB₁, hδ', hδ₀, hε₁', hS1⟩ :=
    exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette ι κ hL ha hγ
  obtain ⟨ϱ₀, hϱ₀⟩ : ∃ ϱ₀ : ℝ, ϱ₀ = max (max ϱ₇ ϱ₁)
      (max ϱ (2 + (2 * p.natAbs + 16 * Fintype.card ι) * Real.log L / δ')) := ⟨_, rfl⟩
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
    exact (le_max_right _ _).trans (le_max_right _ _)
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
        layerSumConst (Fintype.card ι) L (δ' / 4)) * (1 + C₇), lam₀, ϱ₀,
      min (min ε₁ ε₇) (min (ε₁' / (Cρ + 1)) (δ₀ / (C₀ + 1))), max ν₇ ν₁, by positivity,
      hlam₀0, by positivity, fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε hε hεε hU
        εJ hεJ hJ lam hlam hlamle c₀ s A hs x μ ↦ ?_⟩
  have hsep' {r : ℝ} (hr : r ≤ ϱ₀) := fun t ht htk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
      (hsep t ht htk x hx y hy)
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
  have hG := hS1 (towerSize L N K) k Ω hgeom hνk (hsep' hϱ₁ϱ₀) o ho ho'
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
    (fun c z ↦ Φ N K F U (layer k Ω c) z) (C₀ * ε) hMk (by positivity) hεd hQ (Cρ * ε)
    (by positivity) hεc hUρ
  have hP := fun y ↦ (H7 N K k Ω hgeom hkK hM₀ ((le_max_left ν₇ ν₁).trans hν) (hsep' hϱ₇ϱ₀) o
    ho ho' F hF U ε hε hεb hU lam hlam (hlamle.trans hlam₀₇) c₀ s A hs y).1
  have hA : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (hs x)
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos (zpow_pos (layerScale_pos hL0 x) p)
      (Real.exp_pos _))
  have hE₀ : 0 ≤ 2 * ‖τ‖ * (∑ c, ‖(b c : B)‖) ^ 2 * (L : ℝ) ^ 2 * εJ := by positivity
  have hK := fun j y ↦ layerScale_mul_norm_torusHessianMatrix_mul_torusDiffMatrix_apply_le b hτ
    hτs hb proj hproj hgeom hϱ₀1.le hsep hεJ (fun l ↦ φ (U l)) hJ j y
  have hW := norm_euclideanField_mulVec_mulVec_projection_le_of_cells_of_entry_adjacent hgeom
    hϱ₀1 hsep ((multiscaleOperator L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹) hB₁
    (fun c hc f m₀ h1 h2 x ↦ (hG c hc f m₀ h1 h2 x).1)
    (torusHessianMatrix b τ (fun l ↦ φ (U l)) *
      torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))) hE₀ hK
    (multiscaleLandauProjection univ L k Ω
      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)
    p hlam hlamle (by positivity) hC₇ hrate hsum c₀ s hA hs hP x μ
  refine hW.trans_eq ?_
  ring

/-- **Witness of the hypotheses of `IsUniformAveragingFrame.exists_norm_gaugeDefect_zpow_le`,
jointly**: at the contour frames of the tower for the adjoint representation
(`exists_isUniformAveragingFrame_contourFrame`, with the linear bound
`selfAdjoint.norm_adjointColour_sub_one_le_mul_norm`), the constant domains, the flat field
(plaquettes at `1`, current `0`: every `ε_J ≥ 0` is admissible) and every source in `Y_p`, all the
hypotheses hold together, for every depth `k`, ordering `o` and contour family `F`; the conclusion
is stated.
Exercises: (i) premise satisfiability only. At the flat field the background is critical and the
bound is not exercised; the smallness of `ε`, `ε_J` and the separation are regime-dependent. -/
theorem exists_norm_gaugeDefect_zpow_le_contourFrame_const_univ [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z)) [Nonempty ι] (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) (p : ℤ) :
    ∃ (C lam₀ : ℝ) (ν₀ : ℕ), 0 ≤ C ∧ 0 < lam₀ ∧
      ∀ (N : ℕ) [NeZero N], ν₀ ≤ N → ∀ (k : ℕ) (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ εJ : ℝ, 0 ≤ εJ → ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N k)) (s : (ι → ZMod (towerSize L N k)) × κ → ℂ) (A : ℝ),
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k (fun _ ↦ univ) y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) y c₀))) →
      ∀ (x : ι → ZMod (towerSize L N k)) (μ : ι),
      ‖euclideanField ((torusHessianMatrix b τ
            (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) *
          torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
            ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) *ᵥ
        ((multiscaleOperator L k (fun _ ↦ univ) (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
            ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
            (cellKernelMatrix L k (fun _ ↦ univ) (fun c z ↦ contourFrame _ L N k F
              (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
              (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a)⁻¹ *ᵥ
          fun q : (ι → ZMod (towerSize L N k)) × κ ↦
            (multiscaleLandauProjection univ L k (fun _ ↦ univ)
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
              (cellKernelMatrix L k (fun _ ↦ univ) (fun c z ↦ contourFrame _ L N k F
                (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
                fun y ↦ s y.1) ⟨q, mem_univ _⟩)) (x, μ)‖ ≤
        C * εJ * A * layerScale L k (fun _ ↦ univ) x ^ (p - 1) *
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
  obtain ⟨C, lam₀, ϱ₀, ε₂, ν₀, hC0, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_gaugeDefect_zpow_le b hτ hτs hb proj hproj hγ hε₀ hC hL ha p
  refine ⟨C, lam₀, ν₀, hC0, hlam₀, fun N _ hN k o ho ho' F hF εJ hεJ lam hlam hlamle c₀ s A hs x
    μ ↦ ?_⟩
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
  exact H N k k (fun _ ↦ univ) hgeom le_rfl (Nat.zero_le _) hN hsep o ho ho' F hF 1 0 le_rfl
    hε₂.le (fun pl ↦ by simp [plaquetteHolonomy, squareHolonomy]) εJ hεJ hJ lam hlam hlamle c₀ s
    A hs x μ

/-- **The adjoint gauge defect `𝒲ᴴ = R G′ (H D)ᴴ` in weighted sup norms, `X_q → Y_{q-1}`, at
every uniformly averaging frame family of the adjoint representation** (the objects of
`IsUniformAveragingFrame.exists_norm_gaugeDefect_zpow_le`; T. Bałaban, CMP 99 (1985), 389,
pp. 418–419; here on the whole torus). Under the same premises, for every integer `q` there are
`C ≥ 0`, `λ₀ > 0`, `ϱ₀`, `ε₂ > 0` and `ν₀` such that every `1`-form with
`‖a(x, μ)‖ ≤ A ℓ(x)^q e^{-λ D(x, c₀)}` on every link has
`‖(𝒲ᴴ a)(z)‖ ≤ C ε_J A ℓ(z)^{q-1} e^{-λ D(z, c₀)}`, `0 ≤ λ ≤ λ₀`. VALUE norms only; the columns of
`H D` are read entry by entry (no sup bound is transposed). Proof: the class bounds of `1 - R` at
`q - 1` and of `G′`, the entry shape of `H D` and
`Multiscale.norm_euclideanField_projection_conjTranspose_le_of_cells_adjacent`. -/
theorem IsUniformAveragingFrame.exists_norm_gaugeDefect_conjTranspose_zpow_le [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    {φ : G →* unitary B} {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ (selfAdjoint.adjointColour b τ hτ hb) a γ ε₁ ϱ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) (q : ℤ) :
    ∃ C lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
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
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (a' : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (A : ℝ),
      (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField a' l‖ ≤
        A * layerScale L k Ω l.1 ^ q *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀))) →
      ∀ z : ι → ZMod (towerSize L N K),
      ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                  torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                    a')) y.1) ⟨w, mem_univ _⟩) z‖ ≤
        C * εJ * A * layerScale L k Ω z ^ (q - 1) *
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
    hΦ.exists_norm_one_sub_multiscaleLandauProjection_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha (q - 1)
  obtain ⟨B₁, δ', ϱ₁, δ₀, ε₁', ν₁, hB₁, hδ', hδ₀, hε₁', hS1⟩ :=
    exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette ι κ hL ha hγ
  obtain ⟨ϱ₀, hϱ₀⟩ : ∃ ϱ₀ : ℝ, ϱ₀ = max (max ϱ₇ ϱ₁)
      (max ϱ (2 + (2 * (q - 3).natAbs + 16 * Fintype.card ι) * Real.log L / δ')) := ⟨_, rfl⟩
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
  have hϱr : 2 + (2 * (q - 3).natAbs + 16 * Fintype.card ι) * Real.log L / δ' ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hX0 : 0 ≤ (2 * (q - 3).natAbs + 16 * Fintype.card ι) * Real.log L / δ' := by positivity
  have hϱ₀1 : 1 < ϱ₀ := by linarith
  have hX : (2 * (q - 3).natAbs + 16 * Fintype.card ι) * Real.log L ≤ (ϱ₀ - 1) * δ' :=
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
  have hpl : 0 ≤ ((q - 3).natAbs : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hdl : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hrate : ((q - 3).natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - δ' / 4) * (ϱ₀ - 1) := by
    nlinarith only [hX, hm, hdl]
  have hsum : 2 * Fintype.card ι * Real.log L ≤ δ' / 4 / 2 * (ϱ₀ - 1) := by
    nlinarith only [hX, hpl]
  have hS := layerSumConst_nonneg (Fintype.card ι) L (δ' / 4)
  refine ⟨(1 + C₇) * (B₁ * (L : ℝ) ^ (q - 3).natAbs *
      Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) * layerSumConst (Fintype.card ι) L (δ' / 4)) *
      (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 *
        (2 * ‖τ‖ * (∑ c, ‖(b c : B)‖) ^ 2 * (L : ℝ) ^ 2) * (L : ℝ) ^ (q - 1).natAbs *
        Real.exp ((q - 1).natAbs * (Real.log L / (ϱ₀ - 1)) + lam₀)), lam₀, ϱ₀,
      min (min ε₁ ε₇) (min (ε₁' / (Cρ + 1)) (δ₀ / (C₀ + 1))), max ν₇ ν₁, by positivity,
      hlam₀0, by positivity, fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε hε hεε hU
        εJ hεJ hJ lam hlam hlamle c₀ a' A ha' z ↦ ?_⟩
  have hsep' {r : ℝ} (hr : r ≤ ϱ₀) := fun t ht htk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
      (hsep t ht htk x hx y hy)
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
  have hG := hS1 (towerSize L N K) k Ω hgeom hνk (hsep' hϱ₁ϱ₀) o ho ho'
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
    (fun c z ↦ Φ N K F U (layer k Ω c) z) (C₀ * ε) hMk (by positivity) hεd hQ (Cρ * ε)
    (by positivity) hεc hUρ
  have hP := fun (t : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A' : ℝ) ht y ↦
    (H7 N K k Ω hgeom hkK hM₀ ((le_max_left ν₇ ν₁).trans hν) (hsep' hϱ₇ϱ₀) o ho ho' F hF U ε hε
      hεb hU lam hlam (hlamle.trans hlam₀₇) c₀ t A' ht y).1
  have hA : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (ha' (z, Classical.arbitrary ι))
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos (zpow_pos (layerScale_pos hL0 z) q)
      (Real.exp_pos _))
  have hE₀ : 0 ≤ 2 * ‖τ‖ * (∑ c, ‖(b c : B)‖) ^ 2 * (L : ℝ) ^ 2 * εJ := by positivity
  have hK := fun j y ↦ layerScale_mul_norm_torusHessianMatrix_mul_torusDiffMatrix_apply_le b hτ
    hτs hb proj hproj hgeom hϱ₀1.le hsep hεJ (fun l ↦ φ (U l)) hJ j y
  have hW := norm_euclideanField_projection_conjTranspose_le_of_cells_adjacent
    hgeom hϱ₀1 hsep ((multiscaleOperator L k Ω
      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹) hB₁
    (fun c hc f m₀ h1 h2 x ↦ (hG c hc f m₀ h1 h2 x).1)
    (torusHessianMatrix b τ (fun l ↦ φ (U l)) *
      torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))) hE₀ hK
    (multiscaleLandauProjection univ L k Ω
      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)
    q hlam hlamle (by positivity) hC₇ hrate hsum c₀ hP a' hA ha' z
  refine hW.trans_eq ?_
  ring

/-- **Witness of the hypotheses of
`IsUniformAveragingFrame.exists_norm_gaugeDefect_conjTranspose_zpow_le`, jointly**: at the contour
frames of the tower for the adjoint representation
(`exists_isUniformAveragingFrame_contourFrame`, with the linear bound
`selfAdjoint.norm_adjointColour_sub_one_le_mul_norm`), the constant domains, the flat field
(plaquettes at `1`, current `0`: every `ε_J ≥ 0` is admissible) and every `1`-form in `X_q`, all the
hypotheses hold together, for every depth `k`, ordering `o` and contour family `F`; the conclusion
is stated.
Exercises: (i) premise satisfiability only. At the flat field the background is critical and the
bound is not exercised; the smallness of `ε`, `ε_J` and the separation are regime-dependent. -/
theorem exists_norm_gaugeDefect_conjTranspose_zpow_le_contourFrame_const_univ [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z)) [Nonempty ι] (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) (q : ℤ) :
    ∃ (C lam₀ : ℝ) (ν₀ : ℕ), 0 ≤ C ∧ 0 < lam₀ ∧
      ∀ (N : ℕ) [NeZero N], ν₀ ≤ N → ∀ (k : ℕ) (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ εJ : ℝ, 0 ≤ εJ → ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N k)) (a' : ((ι → ZMod (towerSize L N k)) × ι) × κ → ℂ) (A : ℝ),
      (∀ l : (ι → ZMod (towerSize L N k)) × ι, ‖euclideanField a' l‖ ≤
        A * layerScale L k (fun _ ↦ univ) l.1 ^ q *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) l.1 c₀))) →
      ∀ z : ι → ZMod (towerSize L N k),
      ‖euclideanField (fun w : (ι → ZMod (towerSize L N k)) × κ ↦
          (multiscaleLandauProjection univ L k (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
              ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
            (cellKernelMatrix L k (fun _ ↦ univ) (fun c z ↦ contourFrame _ L N k F
              (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
              (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
            fun y ↦ ((multiscaleOperator L k (fun _ ↦ univ)
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
              (cellKernelMatrix L k (fun _ ↦ univ) (fun c z ↦ contourFrame _ L N k F
                (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a)⁻¹ *ᵥ
              ((torusHessianMatrix b τ
                  (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) *
                torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                  ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)))ᴴ *ᵥ a')) y.1)
            ⟨w, mem_univ _⟩) z‖ ≤
        C * εJ * A * layerScale L k (fun _ ↦ univ) z ^ (q - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) z c₀)) := by
  have hCρ : (0 : ℝ) ≤ 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖ := by positivity
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) (selfAdjoint.adjointColour b τ hτ hb)
      hCρ (fun u ↦ selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb u) hL ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨C, lam₀, ϱ₀, ε₂, ν₀, hC0, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_gaugeDefect_conjTranspose_zpow_le b hτ hτs hb proj hproj hγ hε₀ hC hL ha q
  refine ⟨C, lam₀, ν₀, hC0, hlam₀, fun N _ hN k o ho ho' F hF εJ hεJ lam hlam hlamle c₀ a' A ha'
    z ↦ ?_⟩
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
  exact H N k k (fun _ ↦ univ) hgeom le_rfl (Nat.zero_le _) hN hsep o ho ho' F hF 1 0 le_rfl
    hε₂.le (fun pl ↦ by simp [plaquetteHolonomy, squareHolonomy]) εJ hεJ hJ lam hlam hlamle c₀ a'
    A ha' z

/-- **The first term `𝒲ᴴ A = R G′ (H D)ᴴ D G′ R` in weighted sup norms, `Y_p → Y_p`, at every
uniformly averaging frame family of the adjoint representation** (the objects of
`IsUniformAveragingFrame.exists_norm_gaugeDefect_zpow_le`, `A = D G′ R`; T. Bałaban, CMP 99 (1985),
389, pp. 418–419; here on the whole torus). Under the same premises, for every integer `p` there
are `C ≥ 0`, `λ₀ > 0`, `ϱ₀`, `ε₂ > 0` and `ν₀` such that every source with
`‖s(y)‖ ≤ A ℓ(y)^p e^{-λ D(y, c₀)}` has
`‖(𝒲ᴴ A s)(z)‖ ≤ C ε_J A ℓ(z)^p e^{-λ D(z, c₀)}`, `0 ≤ λ ≤ λ₀`. VALUE norms only: no derivative
of `s` is read. Proof: the class bounds of `1 - R` at `p` and of `G′` and `D G′`
(`Multiscale.exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette`, both conjuncts), the
entry shape of `H D` and
`Multiscale.norm_euclideanField_projection_conjTranspose_diff_projection_le_of_cells`. -/
theorem IsUniformAveragingFrame.exists_norm_gaugeDefect_conjTranspose_diff_zpow_le [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    {φ : G →* unitary B} {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ (selfAdjoint.adjointColour b τ hτ hb) a γ ε₁ ϱ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) (p : ℤ) :
    ∃ C lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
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
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A : ℝ),
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ z : ι → ZMod (towerSize L N K),
      ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                  torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ
                    ((multiscaleOperator L k Ω
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                      fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                        (multiscaleLandauProjection univ L k Ω
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                            fun y ↦ s y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩) z‖ ≤
        C * εJ * A * layerScale L k Ω z ^ p *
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
    hΦ.exists_norm_one_sub_multiscaleLandauProjection_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha p
  obtain ⟨B₁, δ', ϱ₁, δ₀, ε₁', ν₁, hB₁, hδ', hδ₀, hε₁', hS1⟩ :=
    exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette ι κ hL ha hγ
  obtain ⟨ϱ₀, hϱ₀⟩ : ∃ ϱ₀ : ℝ, ϱ₀ = max (max ϱ₇ ϱ₁)
      (max ϱ (2 + (2 * (p.natAbs + 2) + 16 * Fintype.card ι) * Real.log L / δ')) := ⟨_, rfl⟩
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
  have hϱr : 2 + (2 * (p.natAbs + 2) + 16 * Fintype.card ι) * Real.log L / δ' ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hX0 : 0 ≤ (2 * (p.natAbs + 2) + 16 * Fintype.card ι) * Real.log L / δ' := by positivity
  have hϱ₀1 : 1 < ϱ₀ := by linarith
  have hX : (2 * (p.natAbs + 2) + 16 * Fintype.card ι) * Real.log L ≤ (ϱ₀ - 1) * δ' :=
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
  have hn : (p - 2).natAbs ≤ p.natAbs + 2 := by omega
  have hn' : ((p - 2).natAbs : ℝ) ≤ p.natAbs + 2 := by exact_mod_cast hn
  have hn2 : ((p - 2).natAbs : ℝ) * Real.log L ≤ (p.natAbs + 2) * Real.log L :=
    mul_le_mul_of_nonneg_right hn' hlog
  have hrate : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - δ' / 4) * (ϱ₀ - 1) := by
    nlinarith only [hX, hm, hdl, hlog]
  have hrate₂ : ((p - 2).natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - δ' / 4) * (ϱ₀ - 1) := by
    nlinarith only [hX, hm, hdl, hlog, hn2]
  have hsum : 2 * Fintype.card ι * Real.log L ≤ δ' / 4 / 2 * (ϱ₀ - 1) := by
    nlinarith only [hX, hpl, hlog]
  have hS := layerSumConst_nonneg (Fintype.card ι) L (δ' / 4)
  refine ⟨(B₁ * (L : ℝ) ^ (p - 2).natAbs * Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L (δ' / 4)) *
      (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 *
        (2 * ‖τ‖ * (∑ c, ‖(b c : B)‖) ^ 2 * (L : ℝ) ^ 2) * (L : ℝ) ^ p.natAbs *
        Real.exp (p.natAbs * (Real.log L / (ϱ₀ - 1)) + lam₀)) *
      (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ' / 4)) * (1 + C₇) ^ 2, lam₀, ϱ₀,
      min (min ε₁ ε₇) (min (ε₁' / (Cρ + 1)) (δ₀ / (C₀ + 1))), max ν₇ ν₁, by positivity,
      hlam₀0, by positivity, fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε hε hεε hU
        εJ hεJ hJ lam hlam hlamle c₀ s A hs z ↦ ?_⟩
  have hsep' {r : ℝ} (hr : r ≤ ϱ₀) := fun t ht htk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
      (hsep t ht htk x hx y hy)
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
  have hG := hS1 (towerSize L N K) k Ω hgeom hνk (hsep' hϱ₁ϱ₀) o ho ho'
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
    (fun c z ↦ Φ N K F U (layer k Ω c) z) (C₀ * ε) hMk (by positivity) hεd hQ (Cρ * ε)
    (by positivity) hεc hUρ
  have hP := fun (t : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A' : ℝ) ht y ↦
    (H7 N K k Ω hgeom hkK hM₀ ((le_max_left ν₇ ν₁).trans hν) (hsep' hϱ₇ϱ₀) o ho ho' F hF U ε hε
      hεb hU lam hlam (hlamle.trans hlam₀₇) c₀ t A' ht y).1
  have hA : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (hs z)
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos (zpow_pos (layerScale_pos hL0 z) p)
      (Real.exp_pos _))
  have hE₀ : 0 ≤ 2 * ‖τ‖ * (∑ c, ‖(b c : B)‖) ^ 2 * (L : ℝ) ^ 2 * εJ := by positivity
  have hK := fun j y ↦ layerScale_mul_norm_torusHessianMatrix_mul_torusDiffMatrix_apply_le b hτ
    hτs hb proj hproj hgeom hϱ₀1.le hsep hεJ (fun l ↦ φ (U l)) hJ j y
  have hW := norm_euclideanField_projection_conjTranspose_diff_projection_le_of_cells
    hgeom hϱ₀1 hsep ((multiscaleOperator L k Ω
      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹) hB₁
    (fun c hc f m₀ h1 h2 x ↦ (hG c hc f m₀ h1 h2 x).1)
    (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))
    (fun c hc f m₀ h1 h2 x ↦ (hG c hc f m₀ h1 h2 x).2)
    (torusHessianMatrix b τ (fun l ↦ φ (U l)) *
      torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))) hE₀ hK
    (multiscaleLandauProjection univ L k Ω
      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)
    p hlam hlamle (by positivity) hC₇ hrate hrate₂ hsum c₀ hP s hA hs z
  refine hW.trans_eq ?_
  ring

/-- **Witness of the hypotheses of
`IsUniformAveragingFrame.exists_norm_gaugeDefect_conjTranspose_diff_zpow_le`, jointly**: at the
contour frames of the tower for the adjoint representation
(`exists_isUniformAveragingFrame_contourFrame`, with the linear bound
`selfAdjoint.norm_adjointColour_sub_one_le_mul_norm`), the constant domains, the flat field
(plaquettes at `1`, current `0`: every `ε_J ≥ 0` is admissible) and every source in `Y_p`, all the
hypotheses hold together, for every depth `k`, ordering `o` and contour family `F`; the conclusion
is stated.
Exercises: (i) premise satisfiability only. At the flat field the background is critical and the
bound is not exercised; the smallness of `ε`, `ε_J` and the separation are regime-dependent. -/
theorem exists_norm_gaugeDefect_conjTranspose_diff_zpow_le_contourFrame_const_univ [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z)) [Nonempty ι] (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) (p : ℤ) :
    ∃ (C lam₀ : ℝ) (ν₀ : ℕ), 0 ≤ C ∧ 0 < lam₀ ∧
      ∀ (N : ℕ) [NeZero N], ν₀ ≤ N → ∀ (k : ℕ) (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ εJ : ℝ, 0 ≤ εJ → ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N k)) (s : (ι → ZMod (towerSize L N k)) × κ → ℂ) (A : ℝ),
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k (fun _ ↦ univ) y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) y c₀))) →
      ∀ z : ι → ZMod (towerSize L N k),
      ‖euclideanField (fun w : (ι → ZMod (towerSize L N k)) × κ ↦
          (multiscaleLandauProjection univ L k (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
              ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
            (cellKernelMatrix L k (fun _ ↦ univ) (fun c z ↦ contourFrame _ L N k F
              (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
              (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
            fun y ↦ ((multiscaleOperator L k (fun _ ↦ univ)
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
              (cellKernelMatrix L k (fun _ ↦ univ) (fun c z ↦ contourFrame _ L N k F
                (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a)⁻¹ *ᵥ
              ((torusHessianMatrix b τ
                  (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) *
                torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                  ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)))ᴴ *ᵥ
                (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                    ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) *ᵥ
                  ((multiscaleOperator L k (fun _ ↦ univ)
                    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                      ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                    (cellKernelMatrix L k (fun _ ↦ univ) (fun c z ↦ contourFrame _ L N k F
                      (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                      (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a)⁻¹ *ᵥ
                    fun q : (ι → ZMod (towerSize L N k)) × κ ↦
                      (multiscaleLandauProjection univ L k (fun _ ↦ univ)
                        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                        (cellKernelMatrix L k (fun _ ↦ univ) (fun c z ↦ contourFrame _ L N k F
                          (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                          (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb)))
                        a *ᵥ fun y ↦ s y.1) ⟨q, mem_univ _⟩)))) y.1)
            ⟨w, mem_univ _⟩) z‖ ≤
        C * εJ * A * layerScale L k (fun _ ↦ univ) z ^ p *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) z c₀)) := by
  have hCρ : (0 : ℝ) ≤ 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖ := by positivity
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) (selfAdjoint.adjointColour b τ hτ hb)
      hCρ (fun u ↦ selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb u) hL ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨C, lam₀, ϱ₀, ε₂, ν₀, hC0, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_gaugeDefect_conjTranspose_diff_zpow_le b hτ hτs hb proj hproj hγ hε₀ hC hL ha p
  refine ⟨C, lam₀, ν₀, hC0, hlam₀, fun N _ hN k o ho ho' F hF εJ hεJ lam hlam hlamle c₀ s A hs
    z ↦ ?_⟩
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
  exact H N k k (fun _ ↦ univ) hgeom le_rfl (Nat.zero_le _) hN hsep o ho ho' F hF 1 0 le_rfl
    hε₂.le (fun pl ↦ by simp [plaquetteHolonomy, squareHolonomy]) εJ hεJ hJ lam hlam hlamle c₀ s
    A hs z

/-- **The contraction `Θ = 𝒲ᴴ A - 𝒲ᴴ G 𝒲` in weighted sup norms, `Y_p → Y_p`, at every uniformly
averaging frame family of the adjoint representation, for every map `G` of `1`-forms on the bonds
with the cell-weighted bounds** (the objects of
`IsUniformAveragingFrame.exists_norm_gaugeDefect_zpow_le`, `A = D G′ R`; T. Bałaban, CMP 99 (1985),
389, pp. 418–419; here on the whole torus). REDUCTION on the bound of `G`: a matrix `G` on
`BondOn univ κ` that sends the cell-weighted `X_{p-1}` at every rate `r₁ ≥ r₀` to the
cell-weighted `X_{p+1}` at the rate `r₀` with the norm `C_G` (the form of the conclusions of
`IsUniformAveragingFrame.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows` for the
Green function of the `1`-forms, giving `Θ₀`, and for its constrained form `G̃`, giving `Θ`).
Under the premises of the class theorem of `𝒲`, for every integer `p` there are `C₁, C₂ ≥ 0`,
`λ₀ > 0`, `ϱ₀`, `ε₂ > 0` and `ν₀` such that for every such `G` at a rate `0 ≤ r₀ ≤ λ₀` every
source with `‖s(y)‖ ≤ A ℓ(y)^p e^{-r₀ D(y, c₀)}` has
`‖(Θ s)(z)‖ ≤ (C₁ ε_J + C₂ ε_J² e^{2 r₀ d} C_G) A ℓ(z)^p e^{-r₀ D(z, c₀)}`. VALUE norms only.
Proof: the class bounds of `1 - R` at `p` and of `G′`, `D G′`, the entry shape of `H D`,
`Multiscale.norm_euclideanField_bondOn_mulVec_le_of_layerCorner` (the bound of `G` in the site
weights) and `Multiscale.norm_euclideanField_projection_conjTranspose_diff_sub_le_of_cells`. -/
theorem IsUniformAveragingFrame.exists_norm_gaugeDefect_sub_zpow_le [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    {φ : G →* unitary B} {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ (selfAdjoint.adjointColour b τ hτ hb) a γ ε₁ ϱ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) (p : ℤ) :
    ∃ C₁ C₂ lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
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
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (Tm : Matrix (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)
          (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ) ℂ) (CG r₀ : ℝ),
      0 ≤ CG → 0 ≤ r₀ → r₀ ≤ lam₀ →
      (∀ (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (B r₁ : ℝ), r₀ ≤ r₁ →
        (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun l' ↦ f ⟨l', Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
            B * layerScale L k Ω z ^ (p - 1) *
              Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω z) c₀))) →
        ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun l' ↦ (Tm *ᵥ f) ⟨l', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
            CG * B * layerScale L k Ω x ^ (p - 1 + 2) *
              Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) c₀))) →
      ∀ (s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A : ℝ),
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ z : ι → ZMod (towerSize L N K),
      ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ
                    ((multiscaleOperator L k Ω
                        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                        (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                      fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                        (multiscaleLandauProjection univ L k Ω
                            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                              fun y ↦ s y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  fun l' ↦ (Tm *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                    ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                        torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))) *ᵥ
                      ((multiscaleOperator L k Ω
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                        fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                          (multiscaleLandauProjection univ L k Ω
                              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                                fun y ↦ s y.1) ⟨q, mem_univ _⟩)) j.1)
                    ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) z‖ ≤
        (C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG)) * A *
          layerScale L k Ω z ^ p *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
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
    hΦ.exists_norm_one_sub_multiscaleLandauProjection_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha p
  obtain ⟨B₁, δ', ϱ₁, δ₀, ε₁', ν₁, hB₁, hδ', hδ₀, hε₁', hS1⟩ :=
    exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette ι κ hL ha hγ
  obtain ⟨ϱ₀, hϱ₀⟩ : ∃ ϱ₀ : ℝ, ϱ₀ = max (max ϱ₇ ϱ₁)
      (max ϱ (2 + (2 * (p.natAbs + 2) + 16 * Fintype.card ι) * Real.log L / δ')) := ⟨_, rfl⟩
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
  have hϱr : 2 + (2 * (p.natAbs + 2) + 16 * Fintype.card ι) * Real.log L / δ' ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hX0 : 0 ≤ (2 * (p.natAbs + 2) + 16 * Fintype.card ι) * Real.log L / δ' := by positivity
  have hϱ₀1 : 1 < ϱ₀ := by linarith
  have hX : (2 * (p.natAbs + 2) + 16 * Fintype.card ι) * Real.log L ≤ (ϱ₀ - 1) * δ' :=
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
  have hn : (p - 2).natAbs ≤ p.natAbs + 2 := by omega
  have hn' : ((p - 2).natAbs : ℝ) ≤ p.natAbs + 2 := by exact_mod_cast hn
  have hn2 : ((p - 2).natAbs : ℝ) * Real.log L ≤ (p.natAbs + 2) * Real.log L :=
    mul_le_mul_of_nonneg_right hn' hlog
  have hrate : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - δ' / 4) * (ϱ₀ - 1) := by
    nlinarith only [hX, hm, hdl, hlog]
  have hrate₂ : ((p - 2).natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - δ' / 4) * (ϱ₀ - 1) := by
    nlinarith only [hX, hm, hdl, hlog, hn2]
  have hsum : 2 * Fintype.card ι * Real.log L ≤ δ' / 4 / 2 * (ϱ₀ - 1) := by
    nlinarith only [hX, hpl, hlog]
  have hS := layerSumConst_nonneg (Fintype.card ι) L (δ' / 4)
  refine ⟨(B₁ * (L : ℝ) ^ (p - 2).natAbs * Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ' / 4)) *
      (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 *
        (2 * ‖τ‖ * (∑ c, ‖(b c : B)‖) ^ 2 * (L : ℝ) ^ 2) * (L : ℝ) ^ p.natAbs *
        Real.exp (p.natAbs * (Real.log L / (ϱ₀ - 1)) + lam₀)) *
      (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ' / 4)) * (1 + C₇) ^ 2,
      (B₁ * (L : ℝ) ^ (p - 2).natAbs * Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ' / 4)) *
      (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 *
        (2 * ‖τ‖ * (∑ c, ‖(b c : B)‖) ^ 2 * (L : ℝ) ^ 2) * (L : ℝ) ^ p.natAbs *
        Real.exp (p.natAbs * (Real.log L / (ϱ₀ - 1)) + lam₀)) *
      (2 * (Fintype.card κ : ℝ) ^ 2 * (2 * ‖τ‖ * (∑ c, ‖(b c : B)‖) ^ 2 * (L : ℝ) ^ 2) *
        (L : ℝ) ^ p.natAbs * Real.exp (p.natAbs * (Real.log L / (ϱ₀ - 1)) + lam₀) *
        (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L (δ' / 4))) * (1 + C₇) ^ 2, lam₀, ϱ₀,
      min (min ε₁ ε₇) (min (ε₁' / (Cρ + 1)) (δ₀ / (C₀ + 1))), max ν₇ ν₁, by positivity,
      by positivity, hlam₀0, by positivity, fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε
        hε hεε hU εJ hεJ hJ c₀ Tm CG r₀ hCG hr₀ hr₀l hT s A hs z ↦ ?_⟩
  have hsep' {r : ℝ} (hr : r ≤ ϱ₀) := fun t ht htk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
      (hsep t ht htk x hx y hy)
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
  have hG := hS1 (towerSize L N K) k Ω hgeom hνk (hsep' hϱ₁ϱ₀) o ho ho'
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
    (fun c z ↦ Φ N K F U (layer k Ω c) z) (C₀ * ε) hMk (by positivity) hεd hQ (Cρ * ε)
    (by positivity) hεc hUρ
  have hP := fun (t : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A' : ℝ) ht y ↦
    (H7 N K k Ω hgeom hkK hM₀ ((le_max_left ν₇ ν₁).trans hν) (hsep' hϱ₇ϱ₀) o ho ho' F hF U ε hε
      hεb hU r₀ hr₀ (hr₀l.trans hlam₀₇) c₀ t A' ht y).1
  have hA : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (hs z)
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos (zpow_pos (layerScale_pos hL0 z) p)
      (Real.exp_pos _))
  have hE₀ : 0 ≤ 2 * ‖τ‖ * (∑ c, ‖(b c : B)‖) ^ 2 * (L : ℝ) ^ 2 * εJ := by positivity
  have hK := fun j y ↦ layerScale_mul_norm_torusHessianMatrix_mul_torusDiffMatrix_apply_le b hτ
    hτs hb proj hproj hgeom hϱ₀1.le hsep hεJ (fun l ↦ φ (U l)) hJ j y
  have hGop : ∀ (a' : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (A' : ℝ), 0 ≤ A' →
      (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField a' l‖ ≤
        A' * layerScale L k Ω l.1 ^ (p - 1) *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀))) →
      ∀ l : (ι → ZMod (towerSize L N K)) × ι,
        ‖euclideanField (fun l' ↦ (Tm *ᵥ
          fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦ a' j.1)
          ⟨l', Or.inl (mem_univ _)⟩) l‖ ≤
        Real.exp ((r₀ + r₀) * Fintype.card ι) * CG * A' * layerScale L k Ω l.1 ^ (p + 1) *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀)) := by
    intro a' A' hA' ha' l
    have h := norm_euclideanField_bondOn_mulVec_le_of_layerCorner hgeom Tm (p - 1) hCG hr₀ c₀
      hT a' hA' le_rfl ha' l.1 l.2
    have e : p - 1 + 2 = p + 1 := by ring
    rw [e] at h
    exact h
  have hΘ := norm_euclideanField_projection_conjTranspose_diff_sub_le_of_cells
    hgeom hϱ₀1 hsep ((multiscaleOperator L k Ω
      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹) hB₁
    (fun c hc f m₀ h1 h2 x ↦ (hG c hc f m₀ h1 h2 x).1)
    (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))
    (fun c hc f m₀ h1 h2 x ↦ (hG c hc f m₀ h1 h2 x).2)
    (torusHessianMatrix b τ (fun l ↦ φ (U l)) *
      torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))) hE₀ hK
    (multiscaleLandauProjection univ L k Ω
      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)
    p hr₀ hr₀l (by positivity) hC₇ hrate hrate₂ hsum c₀ hP
    (fun (a' : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
      (l' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
        (Tm *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦ a' j.1)
          ⟨l', Or.inl (mem_univ _)⟩)
    (mul_nonneg (Real.exp_pos _).le hCG) hGop s hA hs z
  refine hΘ.trans_eq ?_
  ring

/-- **Witness of the hypotheses of `IsUniformAveragingFrame.exists_norm_gaugeDefect_sub_zpow_le`,
jointly, except the bound of `G`**: at the contour frames of the tower for the adjoint
representation (`exists_isUniformAveragingFrame_contourFrame`, with the linear bound
`selfAdjoint.norm_adjointColour_sub_one_le_mul_norm`), the constant domains, the flat field
(plaquettes at `1`, current `0`: every `ε_J ≥ 0` is admissible) and every source in `Y_p`, all the
hypotheses other than the bound of `G` hold together, for every depth `k`, ordering `o` and
contour family `F`; the conclusion is stated for every `G` with that bound. The bound of `G` is the
conclusion of `IsUniformAveragingFrame.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows`
(for the Green function of the `1`-forms and for its constrained form), whose joint witness is
`exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows_contourFrame_const_univ`.
Exercises: (i) premise satisfiability only. At the flat field the background is critical and the
bound is not exercised; the smallness of `ε`, `ε_J` and the separation are regime-dependent. -/
theorem exists_norm_gaugeDefect_sub_zpow_le_contourFrame_const_univ [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z)) [Nonempty ι] (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) (p : ℤ) :
    ∃ (C₁ C₂ lam₀ : ℝ) (ν₀ : ℕ), 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < lam₀ ∧
      ∀ (N : ℕ) [NeZero N], ν₀ ≤ N → ∀ (k : ℕ) (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ εJ : ℝ, 0 ≤ εJ →
      ∀ (c₀ : ι → ZMod (towerSize L N k))
        (Tm : Matrix (BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ)
          (BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ) ℂ) (CG r₀ : ℝ),
      0 ≤ CG → 0 ≤ r₀ → r₀ ≤ lam₀ →
      (∀ (f : BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ → ℂ) (B r₁ : ℝ), r₀ ≤ r₁ →
        (∀ (z : ι → ZMod (towerSize L N k)) (ν : ι),
          ‖euclideanField (fun l' ↦ f ⟨l', Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
            B * layerScale L k (fun _ ↦ univ) z ^ (p - 1) *
              Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ)
                (layerCorner L k (fun _ ↦ univ) z) c₀))) →
        ∀ (x : ι → ZMod (towerSize L N k)) (ν : ι),
          ‖euclideanField (fun l' ↦ (Tm *ᵥ f) ⟨l', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
            CG * B * layerScale L k (fun _ ↦ univ) x ^ (p - 1 + 2) *
              Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ)
                (layerCorner L k (fun _ ↦ univ) x) c₀))) →
      ∀ (s : (ι → ZMod (towerSize L N k)) × κ → ℂ) (A : ℝ),
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k (fun _ ↦ univ) y ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) y c₀))) →
      ∀ z : ι → ZMod (towerSize L N k),
      ‖euclideanField (fun w : (ι → ZMod (towerSize L N k)) × κ ↦
          (multiscaleLandauProjection univ L k (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
            (cellKernelMatrix L k (fun _ ↦ univ)
                (fun c z ↦ contourFrame _ L N k F
                    (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                      (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
              fun y ↦ ((multiscaleOperator L k (fun _ ↦ univ)
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                      ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                  (cellKernelMatrix L k (fun _ ↦ univ)
                      (fun c z ↦ contourFrame _ L N k F
                          (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                            (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb)))
                              a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ
                      (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) *
                    torusDiffMatrix
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)))ᴴ *ᵥ
                  (torusDiffMatrix
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) *ᵥ
                    ((multiscaleOperator L k (fun _ ↦ univ)
                        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                            ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                        (cellKernelMatrix L k (fun _ ↦ univ)
                            (fun c z ↦ contourFrame _ L N k F
                                (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                                  (layer k (fun _ ↦ univ) c) z
                                    (selfAdjoint.adjointColour b τ hτ hb))) a)⁻¹ *ᵥ
                      fun q : (ι → ZMod (towerSize L N k)) × κ ↦
                        (multiscaleLandauProjection univ L k (fun _ ↦ univ)
                            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                            (cellKernelMatrix L k (fun _ ↦ univ)
                                (fun c z ↦ contourFrame _ L N k F
                                    (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                                      (layer k (fun _ ↦ univ) c) z
                                        (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
                              fun y ↦ s y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
          (multiscaleLandauProjection univ L k (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
            (cellKernelMatrix L k (fun _ ↦ univ)
                (fun c z ↦ contourFrame _ L N k F
                    (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                      (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
              fun y ↦ ((multiscaleOperator L k (fun _ ↦ univ)
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                      ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                  (cellKernelMatrix L k (fun _ ↦ univ)
                      (fun c z ↦ contourFrame _ L N k F
                          (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                            (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb)))
                              a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ
                      (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) *
                    torusDiffMatrix
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)))ᴴ *ᵥ
                  fun l' ↦ (Tm *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ ↦
                    ((torusHessianMatrix b τ
                          (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) *
                        torusDiffMatrix
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                              ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) *ᵥ
                      ((multiscaleOperator L k (fun _ ↦ univ)
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                              ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                          (cellKernelMatrix L k (fun _ ↦ univ)
                              (fun c z ↦ contourFrame _ L N k F
                                  (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                                    (layer k (fun _ ↦ univ) c) z
                                      (selfAdjoint.adjointColour b τ hτ hb))) a)⁻¹ *ᵥ
                        fun q : (ι → ZMod (towerSize L N k)) × κ ↦
                          (multiscaleLandauProjection univ L k (fun _ ↦ univ)
                              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                                  ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                              (cellKernelMatrix L k (fun _ ↦ univ)
                                  (fun c z ↦ contourFrame _ L N k F
                                      (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                                        (layer k (fun _ ↦ univ) c) z
                                          (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
                                fun y ↦ s y.1) ⟨q, mem_univ _⟩)) j.1)
                    ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) z‖ ≤
        (C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG)) * A *
          layerScale L k (fun _ ↦ univ) z ^ p *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) z c₀)) := by
  have hCρ : (0 : ℝ) ≤ 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖ := by positivity
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) (selfAdjoint.adjointColour b τ hτ hb)
      hCρ (fun u ↦ selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb u) hL ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨C₁, C₂, lam₀, ϱ₀, ε₂, ν₀, hC₁, hC₂, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_gaugeDefect_sub_zpow_le b hτ hτs hb proj hproj hγ hε₀ hC hL ha p
  refine ⟨C₁, C₂, lam₀, ν₀, hC₁, hC₂, hlam₀, fun N _ hN k o ho ho' F hF εJ hεJ c₀ Tm CG r₀ hCG
    hr₀ hr₀l hT s A hs z ↦ ?_⟩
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
  exact H N k k (fun _ ↦ univ) hgeom le_rfl (Nat.zero_le _) hN hsep o ho ho' F hF 1 0 le_rfl
    hε₂.le (fun pl ↦ by simp [plaquetteHolonomy, squareHolonomy]) εJ hεJ hJ c₀ Tm CG r₀ hCG hr₀
    hr₀l hT s A hs z

/-- **The a priori bound `‖N s‖ ≤ 2 ‖s‖` in weighted sup norms, `N = (1 - Θ)⁻¹` on `Y_p`, at every
uniformly averaging frame family of the adjoint representation** (`Θ = 𝒲ᴴ A - 𝒲ᴴ G 𝒲` with the
objects and the reduction on the bound of `G` of
`IsUniformAveragingFrame.exists_norm_gaugeDefect_sub_zpow_le`: the Green function of the
`1`-forms for `N₀`, its constrained form `G̃` for `N`; T. Bałaban, CMP 99 (1985), 389,
pp. 418–419; here on the whole torus). With the constants of that theorem, if
`θ = C₁ ε_J + C₂ ε_J² e^{2 r₀ d} C_G ≤ 1/2`, every solution of `t = s + Θ t` with
`‖s(y)‖ ≤ A ℓ(y)^p e^{-r₀ D(y, c₀)}` has `‖t(z)‖ ≤ 2 A ℓ(z)^p e^{-r₀ D(z, c₀)}`. An a priori bound:
the existence of `N` is not stated here. Proof: the contraction bound of `Θ` and
`Multiscale.norm_euclideanField_le_div_of_eq_add_of_contract` (read at a maximiser of the weighted
norm; no linearity used). VALUE norms only. -/
theorem IsUniformAveragingFrame.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    {φ : G →* unitary B} {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ (selfAdjoint.adjointColour b τ hτ hb) a γ ε₁ ϱ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) (p : ℤ) :
    ∃ C₁ C₂ lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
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
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (Tm : Matrix (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)
          (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ) ℂ) (CG r₀ : ℝ),
      0 ≤ CG → 0 ≤ r₀ → r₀ ≤ lam₀ →
      (∀ (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (B r₁ : ℝ), r₀ ≤ r₁ →
        (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun l' ↦ f ⟨l', Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
            B * layerScale L k Ω z ^ (p - 1) *
              Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω z) c₀))) →
        ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun l' ↦ (Tm *ᵥ f) ⟨l', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
            CG * B * layerScale L k Ω x ^ (p - 1 + 2) *
              Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) c₀))) →
      C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) ≤ 1 / 2 →
      ∀ (t s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A : ℝ),
      t = s + (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ
                    ((multiscaleOperator L k Ω
                        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                        (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                      fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                        (multiscaleLandauProjection univ L k Ω
                            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                              fun y ↦ t y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  fun l' ↦ (Tm *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                    ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                        torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))) *ᵥ
                      ((multiscaleOperator L k Ω
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                        fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                          (multiscaleLandauProjection univ L k Ω
                              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                                fun y ↦ t y.1) ⟨q, mem_univ _⟩)) j.1)
                    ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ z : ι → ZMod (towerSize L N K),
      ‖euclideanField t z‖ ≤ 2 * A * layerScale L k Ω z ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  obtain ⟨C₁, C₂, lam₀, ϱ₀, ε₂, ν₀, hC₁, hC₂, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_gaugeDefect_sub_zpow_le b hτ hτs hb proj hproj hγ hε₁ hC₀ hL ha p
  refine ⟨C₁, C₂, lam₀, ϱ₀, ε₂, ν₀, hC₁, hC₂, hlam₀, hε₂, fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho
    ho' F hF U ε hε hεε hU εJ hεJ hJ c₀ Tm CG r₀ hCG hr₀ hr₀l hT hθ t s A hts hs z ↦ ?_⟩
  have HΘ := H N K k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε hε hεε hU εJ hεJ hJ c₀ Tm CG r₀
    hCG hr₀ hr₀l hT
  have hL0 : 0 < L := by omega
  have hw : ∀ y : ι → ZMod (towerSize L N K), 0 < layerScale L k Ω y ^ p *
      Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀)) := fun y ↦
    mul_pos (zpow_pos (layerScale_pos hL0 y) p) (Real.exp_pos _)
  have hA : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (hs z)
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (hw z)
  have hθ1 : C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) < 1 := by
    linarith
  have key := norm_euclideanField_le_div_of_eq_add_of_contract
    (fun y : ι → ZMod (towerSize L N K) ↦ layerScale L k Ω y ^ p *
      Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) hw _ hθ1
    (fun u M _ hu x ↦ (HΘ u M (fun y ↦ (hu y).trans_eq (mul_assoc _ _ _).symm) x).trans_eq
      (by ring)) hts (fun y ↦ (hs y).trans_eq (mul_assoc _ _ _)) z
  have h2 : ∀ θ' : ℝ, θ' ≤ 1 / 2 → A / (1 - θ') ≤ 2 * A := fun θ' h ↦ by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  exact key.trans ((mul_le_mul_of_nonneg_right (h2 _ hθ) (hw z).le).trans_eq (by ring))

/-- **Witness of the hypotheses of
`IsUniformAveragingFrame.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub`, jointly, except the
bound of `G`**: at the contour frames of the tower for the adjoint representation
(`exists_isUniformAveragingFrame_contourFrame`, with the linear bound
`selfAdjoint.norm_adjointColour_sub_one_le_mul_norm`), the constant domains, the flat field
(plaquettes at `1`, current `0`: every `ε_J ≥ 0` is admissible), all the hypotheses other than the
bound of `G` hold together, for every depth `k`, ordering `o` and contour family `F`; the
conclusion is stated for every `G` with that bound. The bound of `G` is the conclusion of
`IsUniformAveragingFrame.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows`, whose joint
witness is `exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows_contourFrame_const_univ`.
Exercises: (i) premise satisfiability only. At the flat field the background is critical and the
bound is not exercised; the smallness of `ε`, `ε_J`, of `θ` and the separation are
regime-dependent. -/
theorem exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_contourFrame_const_univ [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z)) [Nonempty ι] (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) (p : ℤ) :
    ∃ (C₁ C₂ lam₀ : ℝ) (ν₀ : ℕ), 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < lam₀ ∧
      ∀ (N : ℕ) [NeZero N], ν₀ ≤ N → ∀ (k : ℕ) (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ εJ : ℝ, 0 ≤ εJ →
      ∀ (c₀ : ι → ZMod (towerSize L N k))
        (Tm : Matrix (BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ)
          (BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ) ℂ) (CG r₀ : ℝ),
      0 ≤ CG → 0 ≤ r₀ → r₀ ≤ lam₀ →
      (∀ (f : BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ → ℂ) (B r₁ : ℝ), r₀ ≤ r₁ →
        (∀ (z : ι → ZMod (towerSize L N k)) (ν : ι),
          ‖euclideanField (fun l' ↦ f ⟨l', Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
            B * layerScale L k (fun _ ↦ univ) z ^ (p - 1) *
              Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ)
                (layerCorner L k (fun _ ↦ univ) z) c₀))) →
        ∀ (x : ι → ZMod (towerSize L N k)) (ν : ι),
          ‖euclideanField (fun l' ↦ (Tm *ᵥ f) ⟨l', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
            CG * B * layerScale L k (fun _ ↦ univ) x ^ (p - 1 + 2) *
              Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ)
                (layerCorner L k (fun _ ↦ univ) x) c₀))) →
      C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) ≤ 1 / 2 →
      ∀ (t s : (ι → ZMod (towerSize L N k)) × κ → ℂ) (A : ℝ),
      t = s + (fun w : (ι → ZMod (towerSize L N k)) × κ ↦
          (multiscaleLandauProjection univ L k (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
            (cellKernelMatrix L k (fun _ ↦ univ)
                (fun c z ↦ contourFrame _ L N k F
                    (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                      (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
              fun y ↦ ((multiscaleOperator L k (fun _ ↦ univ)
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                      ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                  (cellKernelMatrix L k (fun _ ↦ univ)
                      (fun c z ↦ contourFrame _ L N k F
                          (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                            (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb)))
                              a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ
                      (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) *
                    torusDiffMatrix
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)))ᴴ *ᵥ
                  (torusDiffMatrix
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) *ᵥ
                    ((multiscaleOperator L k (fun _ ↦ univ)
                        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                            ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                        (cellKernelMatrix L k (fun _ ↦ univ)
                            (fun c z ↦ contourFrame _ L N k F
                                (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                                  (layer k (fun _ ↦ univ) c) z
                                    (selfAdjoint.adjointColour b τ hτ hb))) a)⁻¹ *ᵥ
                      fun q : (ι → ZMod (towerSize L N k)) × κ ↦
                        (multiscaleLandauProjection univ L k (fun _ ↦ univ)
                            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                            (cellKernelMatrix L k (fun _ ↦ univ)
                                (fun c z ↦ contourFrame _ L N k F
                                    (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                                      (layer k (fun _ ↦ univ) c) z
                                        (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
                              fun y ↦ t y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
          (multiscaleLandauProjection univ L k (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
            (cellKernelMatrix L k (fun _ ↦ univ)
                (fun c z ↦ contourFrame _ L N k F
                    (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                      (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
              fun y ↦ ((multiscaleOperator L k (fun _ ↦ univ)
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                      ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                  (cellKernelMatrix L k (fun _ ↦ univ)
                      (fun c z ↦ contourFrame _ L N k F
                          (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                            (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb)))
                              a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ
                      (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) *
                    torusDiffMatrix
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)))ᴴ *ᵥ
                  fun l' ↦ (Tm *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ ↦
                    ((torusHessianMatrix b τ
                          (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) *
                        torusDiffMatrix
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                              ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) *ᵥ
                      ((multiscaleOperator L k (fun _ ↦ univ)
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                              ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                          (cellKernelMatrix L k (fun _ ↦ univ)
                              (fun c z ↦ contourFrame _ L N k F
                                  (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                                    (layer k (fun _ ↦ univ) c) z
                                      (selfAdjoint.adjointColour b τ hτ hb))) a)⁻¹ *ᵥ
                        fun q : (ι → ZMod (towerSize L N k)) × κ ↦
                          (multiscaleLandauProjection univ L k (fun _ ↦ univ)
                              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                                  ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                              (cellKernelMatrix L k (fun _ ↦ univ)
                                  (fun c z ↦ contourFrame _ L N k F
                                      (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                                        (layer k (fun _ ↦ univ) c) z
                                          (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
                                fun y ↦ t y.1) ⟨q, mem_univ _⟩)) j.1)
                    ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k (fun _ ↦ univ) y ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) y c₀))) →
      ∀ z : ι → ZMod (towerSize L N k),
      ‖euclideanField t z‖ ≤ 2 * A * layerScale L k (fun _ ↦ univ) z ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) z c₀)) := by
  have hCρ : (0 : ℝ) ≤ 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖ := by positivity
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) (selfAdjoint.adjointColour b τ hτ hb)
      hCρ (fun u ↦ selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb u) hL ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨C₁, C₂, lam₀, ϱ₀, ε₂, ν₀, hC₁, hC₂, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub b hτ hτs hb proj hproj hγ hε₀ hC hL
      ha p
  refine ⟨C₁, C₂, lam₀, ν₀, hC₁, hC₂, hlam₀, fun N _ hN k o ho ho' F hF εJ hεJ c₀ Tm CG r₀ hCG
    hr₀ hr₀l hT hθ t s A hts hs z ↦ ?_⟩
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
  exact H N k k (fun _ ↦ univ) hgeom le_rfl (Nat.zero_le _) hN hsep o ho ho' F hF 1 0 le_rfl
    hε₂.le (fun pl ↦ by simp [plaquetteHolonomy, squareHolonomy]) εJ hεJ hJ c₀ Tm CG r₀ hCG hr₀
    hr₀l hT hθ t s A hts hs z

open scoped Matrix.Norms.L2Operator in
attribute [local instance] instDecidableEqLevelBondRows in
/-- **The contractions `Θ₀ = 𝒲ᴴ A - 𝒲ᴴ G 𝒲` and `Θ = 𝒲ᴴ A - 𝒲ᴴ G̃ 𝒲` in weighted sup norms,
`Y_p → Y_p`, at every uniformly averaging frame family of the adjoint representation, a class of
rows and a Hermitian part in the sup form, with `G = T⁻¹` the Green function of the `1`-forms and
`G̃ = (1 - H Q) G` its constrained form** (REDUCTION, to the hypotheses of
`IsUniformAveragingFrame.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows` and of
`IsUniformAveragingFrame.exists_norm_gaugeDefect_sub_zpow_le`, of the contraction bounds of
T. Bałaban, CMP 99 (1985), 389, pp. 418–419; AGAINST THE PRINT, FIRST: the torus in the place of
the domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`; the plaquettes only). The bound of `G` assumed
by the contraction theorem is discharged here by the cell-weighted bounds of `G` and `G̃`. For
`|p - 1| ≤ 3`, with `r = min (μ/8) (t_C/2)` and the rate `r₀ = r/32`: if `r₀ ≤ λ₀`, every source
with `‖s(y)‖ ≤ A ℓ(y)^p e^{-r₀ D(y, c₀)}` has
`‖(Θ₀ s)(z)‖ ≤ (C₁ ε_J + C₂ ε_J² e^{2 r₀ d} C_G) A ℓ(z)^p e^{-r₀ D(z, c₀)}` with
`C_G = 2 c_p κ_{μ/4} F₀ L^{|p-1|} κ_{r/64}`, and the same for `Θ` with the constant `C_G̃` of the
constrained form. VALUE norms only. Proof: the class bounds of `G` and `G̃` at `p - 1` (all their
constants exported) supply the premise on `G` of the class contraction theorem at `G = T⁻¹` and at
`G = G̃`; the separation at `ϱ₀ ≤ ϱ` by monotonicity. -/
theorem IsUniformAveragingFrame.exists_norm_gaugeDefect_sub_zpow_le_of_rows [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    {φ : G →* unitary B} {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ (selfAdjoint.adjointColour b τ hτ hb) a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(selfAdjoint.adjointColour b τ hτ hb u :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Cρ * ‖(u : B) - 1‖) [Nonempty ι]
    (hL : 2 ≤ L) (ha : 0 < a) (p : ℤ) (hp : (p - 1).natAbs ≤ 3) :
    ∃ K₀ c_p δ c_g c_K lam lamK ϱK εK : ℝ, ∃ ν₀ : ℕ,
    ∃ K₀' c_g' c_K' lam' lamK' ϱK' εK' : ℝ, ∃ C₁ C₂ lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₁ : ℕ,
    0 < K₀ ∧ 0 ≤ c_p ∧ 0 < δ ∧ 0 ≤ c_g ∧
    0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱK ∧ 0 < εK ∧ 0 < K₀' ∧ 0 ≤ c_g' ∧ 0 ≤ c_K' ∧
    0 < lam' ∧ 0 < lamK' ∧ 1 < ϱK' ∧ 0 < εK' ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (o : List ι), IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N →
      4 * L ^ k ≤ towerSize L N K → ν₀ ≤ N → o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱK ≤ ϱ →
      12 * L ^ (k + 1) + 2 ≤ towerSize L N K → ϱK' ≤ ϱ →
      2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ → 4 * Fintype.card ι * L ≤ ϱ →
      2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εK →
      ε ≤ εK' →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ R : ℕ, 2 * ((R : ℝ) + 1) * L ≤ ϱ → ∀ σ : ℝ, 0 < σ →
      2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → Real.log L / (ϱ - 1) ≤ ν →
      4 * ν ≤ lam' → 4 * ν ≤ lamK' →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      ∀ (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (q₂ KQ : ℝ), 0 ≤ q₂ → 0 ≤ KQ →
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b.1 c.1.1.2 : ℝ) →
          (Matrix.of fun i i' : κ ↦ Q (c, i) (b, i')) = 0) →
      (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        ∃ Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        ∀ v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
          ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (c, i) : EuclideanSpace ℂ κ) -
              ((Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
                EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (WithLp.toLp 2 fun i ↦
                (levelLineSumMatrix univ o L k Ω
                    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ v) (c, i))‖ ^ 2 ≤
            q₂ ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
              ∑ b ∈ univ.filter (fun b : (ι → ZMod (towerSize L N K)) × ι ↦
                ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b.1 c.1.1.2 : ℝ) ≤
                  (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2) →
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (b, i'))‖ ≤ KQ * (L : ℝ) ^ (c.1.1.1 : ℕ)) →
      ∀ (E : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (e : ℝ), 0 ≤ e → E.IsHermitian →
      (∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        ‖euclideanField (E *ᵥ v) b‖ ≤ e / layerScale L k Ω b.1 ^ 2 *
          ⨆ b' : {b' : (ι → ZMod (towerSize L N K)) × ι //
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b'.1 b.1 : ℝ) ≤
              (R : ℝ) * layerScale L k Ω b.1}, ‖euclideanField v b'.1‖) →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * e ≤ (4 * K₀)⁻¹ →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * e ≤ (4 * K₀')⁻¹ →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ)) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * e * Real.exp (2 * ν * ((R : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₀)⁻¹ / 4 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ)) ^ 2 +
              (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K' * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * e * Real.exp (2 * ν * ((R : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₀')⁻¹ / 4 →
      ∀ μ : ℝ, 0 < μ → μ ≤ t → 8 * μ ≤ δ → 2 * μ ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
      c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) *
        Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
          Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * e) *
            Real.exp (μ / 4 * ((R : ℝ) * L + 2 * Fintype.card ι))) ≤ 1 / 2 →
      2 * Fintype.card ι * Real.log L ≤ μ / 8 / 2 * (ϱ - 1) →
      ∀ δ₁ δ₂ : ℝ, δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)))) →
      δ₂ = q₂ * √(2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2 *
        ((L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) → δ₁ + δ₂ < 1 →
      ∀ ν' : ℝ, 0 < ν' → 2 * ν' ≤ t → 2 * Fintype.card ι * Real.log L ≤ ν' / 2 * (ϱ - 1) →
      ∀ cC y₀ a₀ : ℝ,
      cC = 2 * (((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2) →
      y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν' + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ) →
      a₀ = 2 * (4 * K₀') * Real.exp (2 * Fintype.card ι * t) *
        layerSumConst (Fintype.card ι) L ν' →
      |1 - (Fintype.card ι : ℝ) / 2| * (Real.log L / (ϱ - 1)) ≤
        min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2 →
      8 * (Real.log L / (ϱ - 1)) ≤ min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) →
      2 * Fintype.card ι * Real.log L ≤
        min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 2 / 2 * (ϱ - 1) →
      8 * (Real.log L / (ϱ - 1)) ≤ min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 4 →
      2 * Fintype.card ι * Real.log L ≤
        min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 4 / 2 / 2 * (ϱ - 1) →
      3 * (Real.log L / (ϱ - 1)) ≤ min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 64 →
      2 * Fintype.card ι * Real.log L ≤
        min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 64 / 2 * (ϱ - 1) →
      ν₁ ≤ N → ϱ₀ ≤ ϱ → ε ≤ ε₂ →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (fun l ↦ φ (U l)) l‖ ≤ εJ / layerScale L k Ω l.site ^ 3) →
      let T := multiscaleOneFormOperator univ L k Ω
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
          (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) Q a +
        E.submatrix Subtype.val Subtype.val
      let F₀ : ℝ := 1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ *
          Real.exp (2 * Fintype.card ι * t)) *
          (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) *
              √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
              Real.exp (2 * μ * (((R : ℝ) + 1) * L + Fintype.card ι)) *
              (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
                Real.exp (σ * (((R : ℝ) + 1) * L + Fintype.card ι))) +
            c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))
      let Gt : Matrix (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)
          (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ) ℂ :=
        (1 - constrainedMinimizer T⁻¹
          (Q.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          Q.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) * T⁻¹
      let r : ℝ := min (μ / 8) (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2)
      let CG : ℝ := 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ *
          (L : ℝ) ^ (p - 1).natAbs * layerSumConst (Fintype.card ι) L (r / 64)
      let CGt : ℝ :=
        (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ +
          2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ *
          layerSumConst (Fintype.card ι) L (μ / 8) *
          (KQ * Real.exp (μ / 8 * (((R : ℝ) + 1) * L + Fintype.card ι))) *
          (2 * cC * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
            (r / 2)) *
          (Fintype.card ι * (2 * R + 1) ^ Fintype.card ι * KQ * (L : ℝ) ^ 2 *
            Real.exp (μ / 4 * (((R : ℝ) + 1) * L + Fintype.card ι))) *
          (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
            (r / 4 / 2))) *
          (L : ℝ) ^ (p - 1).natAbs * layerSumConst (Fintype.card ι) L (r / 64)
      r / 32 ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (s : (ι → ZMod (towerSize L N K)) × κ → ℂ)
        (A : ℝ),
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ z : ι → ZMod (towerSize L N K),
      ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ
                    ((multiscaleOperator L k Ω
                        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                        (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                      fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                        (multiscaleLandauProjection univ L k Ω
                            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                              fun y ↦ s y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  fun l' ↦ (T⁻¹ *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                    ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                        torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))) *ᵥ
                      ((multiscaleOperator L k Ω
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                        fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                          (multiscaleLandauProjection univ L k Ω
                              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                                fun y ↦ s y.1) ⟨q, mem_univ _⟩)) j.1)
                    ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) z‖ ≤
        (C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r / 32 + r / 32) * Fintype.card ι) * CG)) * A *
          layerScale L k Ω z ^ p *
          Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) ∧
      ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ
                    ((multiscaleOperator L k Ω
                        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                        (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                      fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                        (multiscaleLandauProjection univ L k Ω
                            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                              fun y ↦ s y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  fun l' ↦ (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                    ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                        torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))) *ᵥ
                      ((multiscaleOperator L k Ω
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                        fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                          (multiscaleLandauProjection univ L k Ω
                              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                                fun y ↦ s y.1) ⟨q, mem_univ _⟩)) j.1)
                    ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) z‖ ≤
        (C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r / 32 + r / 32) * Fintype.card ι) * CGt)) * A *
          layerScale L k Ω z ^ p *
          Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, hϱK, hεK, hK₀', hcg', hcK', hlam', hlamK', hϱK', hεK',
    H66⟩ := hΦ.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨C₁, C₂, lam₀, ϱ₀, ε₂, ν₁, hC₁, hC₂, hlam₀, hε₂, HΘ⟩ :=
    hΦ.exists_norm_gaugeDefect_sub_zpow_le b hτ hτs hb proj hproj hγ hε₁ hC₀ hL ha p
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hF₀ : ∀ (t μ σ ν q₂ KQ : ℝ) (R : ℕ), 0 ≤ KQ →
      0 ≤ 1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ * Real.exp (2 * Fintype.card ι * t)) * (√a * KQ *
          √((L : ℝ) ^ (Fintype.card ι + 2)) * √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) * Real.exp (2 *
          μ * (((R : ℝ) + 1) * L + Fintype.card ι)) * (2 * Fintype.card ι *
          layerSumConst (Fintype.card ι) L σ * Real.exp (σ * (((R : ℝ) + 1) * L +
          Fintype.card ι))) + c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * (c_K *
          layerSumConst (Fintype.card ι) L ν) * (c_g * L * layerSumConst (Fintype.card ι) L ν) *
          layerSumConst (Fintype.card ι) L μ ^ 2 + a) * layerSumConst (Fintype.card ι) L (μ / 2) *
          √((L : ℝ) ^ (Fintype.card ι + 2)) := by
    intro t μ σ ν q₂ KQ R hKQ
    have h1 := layerSumConst_nonneg (Fintype.card ι) L σ
    have h2 := layerSumConst_nonneg (Fintype.card ι) L ν
    have h3 := layerSumConst_nonneg (Fintype.card ι) L μ
    have h4 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
    positivity
  have hcC : ∀ (cC δ₁ δ₂ ε : ℝ), cC = 2 * (((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2) → 0 ≤ cC := by
    intro cC δ₁ δ₂ ε h
    rw [h]
    positivity
  have hCG : ∀ (X μ r : ℝ), 0 ≤ X → 0 ≤ 2 * c_p * layerSumConst (Fintype.card ι) L μ * X *
      (L : ℝ) ^ (p - 1).natAbs * layerSumConst (Fintype.card ι) L r := by
    intro X μ r hX
    have h1 := layerSumConst_nonneg (Fintype.card ι) L μ
    have h2 := layerSumConst_nonneg (Fintype.card ι) L r
    positivity
  have hCGt : ∀ (X KQ cC μ r : ℝ) (R : ℕ), 0 ≤ X → 0 ≤ KQ → 0 ≤ cC → 0 ≤ (X + X *
      layerSumConst (Fintype.card ι) L (μ / 8) * (KQ * Real.exp (μ / 8 * (((R : ℝ) + 1) * L +
      Fintype.card ι))) * (2 * cC * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 * (2 *
      Fintype.card ι * layerSumConst (Fintype.card ι) L (r / 2)) * (Fintype.card ι * (2 * R +
      1) ^ Fintype.card ι * KQ * (L : ℝ) ^ 2 * Real.exp (μ / 4 * (((R : ℝ) + 1) * L +
      Fintype.card ι))) * X * (L : ℝ) ^ 2 * (2 * Fintype.card ι *
      layerSumConst (Fintype.card ι) L (r / 4 / 2))) * (L : ℝ) ^ (p - 1).natAbs *
      layerSumConst (Fintype.card ι) L (r / 64) := by
    intro X KQ cC μ r R hX hKQ hcC0
    have h1 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8)
    have h2 := layerSumConst_nonneg (Fintype.card ι) L (r / 2)
    have h3 := layerSumConst_nonneg (Fintype.card ι) L (r / 4 / 2)
    have h4 := layerSumConst_nonneg (Fintype.card ι) L (r / 64)
    positivity
  refine ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    C₁, C₂, lam₀, ϱ₀, ε₂, ν₁, hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, hϱK, hεK, hK₀', hcg', hcK',
    hlam', hlamK', hϱK', hεK', hC₁, hC₂, hlam₀, hε₂,
    fun N K _ k Ω o hgeom hkK hM' h4L hN ho ho' ϱ hϱ h12 hϱ' hϱA hϱA₂ hϱA₃ hsep F hF U ε hε hεε
      hεε' hU R hR σ hσ hcond ν hν hνl hνK hθ hνl' hνK' hcondν Q q₂ KQ hq₂ hKQ hB1 hB2a hB2b E e he
      hH hE1 hβe hβe' t ht ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂ hδ₁
      hδ₂ hδ ν' hν' hν't hcond' cC y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH hθG hcondG h3θ h64 hN₁ hϱ₀ hεε₂
          εJ hεJ hJ ↦ ?_⟩
  have h66 := H66 N K k Ω o hgeom hkK hM' h4L hN ho ho' ϱ hϱ h12 hϱ' hϱA hϱA₂ hϱA₃ hsep F hF U ε hε
    hεε hεε' hU R hR σ hσ hcond ν hν hνl hνK hθ hνl' hνK' hcondν Q q₂ KQ hq₂ hKQ hB1 hB2a hB2b E e
    he hH hE1 hβe hβe' t ht ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂ hδ₁
    hδ₂ hδ ν' hν' hν't hcond' cC y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH hθG hcondG h3θ h64
  have hθ0 : 0 < Real.log L / (ϱ - 1) :=
    div_pos (Real.log_pos hL1) (by linarith only [hϱK, hϱ])
  have hr0 : 0 ≤ min (μ / 8) (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 *
      a₀))) / 2) / 32 := by
    linarith only [hθ0, h3θ]
  have hsep₀ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y :=
    fun j hj hjk x hx y hy ↦ (mul_le_mul_of_nonneg_right hϱ₀
      (pow_nonneg (Nat.cast_nonneg L) j)).trans_lt (hsep j hj hjk x hx y hy)
  have hcC0 := hcC cC δ₁ δ₂ ε hc
  intro T F₀ Gt r CG CGt hr₀l c₀ s A hs z
  have hF₀' : 0 ≤ F₀ := hF₀ t μ σ ν q₂ KQ R hKQ
  have hX : 0 ≤ 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hcp) (layerSumConst_nonneg _ _ _)) hF₀'
  have hCG0 : 0 ≤ CG := hCG F₀ (μ / 4) (r / 64) hF₀'
  have hCGt0 : 0 ≤ CGt := hCGt _ KQ cC μ r R hX hKQ hcC0
  have hT1 : ∀ (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (B r₁ : ℝ),
      r / 32 ≤ r₁ →
        (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun l' ↦ f ⟨l', Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
            B * layerScale L k Ω z ^ (p - 1) *
              Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω z) c₀))) →
        ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun l' ↦ (T⁻¹ *ᵥ f) ⟨l', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
            CG * B * layerScale L k Ω x ^ (p - 1 + 2) *
              Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) c₀)) :=
    fun f B r₁ hr hf x ν ↦ ((h66.2 (p - 1) hp c₀ f B r₁ hr hf x ν).1).1
  have hT2 : ∀ (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (B r₁ : ℝ),
      r / 32 ≤ r₁ →
        (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun l' ↦ f ⟨l', Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
            B * layerScale L k Ω z ^ (p - 1) *
              Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω z) c₀))) →
        ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun l' ↦ (Gt *ᵥ f) ⟨l', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
            CGt * B * layerScale L k Ω x ^ (p - 1 + 2) *
              Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) c₀)) :=
    fun f B r₁ hr hf x ν ↦ ((h66.2 (p - 1) hp c₀ f B r₁ hr hf x ν).2).1
  exact ⟨HΘ N K k Ω hgeom hkK hM' hN₁ hsep₀ o ho ho' F hF U ε hε hεε₂ hU εJ hεJ hJ c₀ T⁻¹ CG
      (r / 32) hCG0 hr0 hr₀l hT1 s A hs z,
    HΘ N K k Ω hgeom hkK hM' hN₁ hsep₀ o ho ho' F hF U ε hε hεε₂ hU εJ hεJ hJ c₀ Gt CGt
      (r / 32) hCGt0 hr0 hr₀l hT2 s A hs z⟩

open scoped Matrix.Norms.L2Operator in
attribute [local instance] instDecidableEqLevelBondRows in
/-- **Witness of the hypotheses of
`IsUniformAveragingFrame.exists_norm_gaugeDefect_sub_zpow_le_of_rows`, jointly**: at the contour
frames of the adjoint representation, the constant domains, the flat field, the line-sum rows
(`q₂ = 0`, `K_Q = 1`), `E = 0`, `ε = ε_J = 0` and the data of the witness of the bounds of `G` and
`G̃` (`exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows_contourFrame_const_univ`) with
`μ` lowered to at most `256 λ₀` (so that `r/32 ≤ λ₀`) and the separation raised to at least `ϱ₀`,
all the hypotheses hold together, for every depth `k`, ordering `o` and contour family `F`; the
conclusion's first conjunct is stated: the current vanishes at the flat field, so `Θ₀` vanishes on
every source with the weighted bound at the rate `r/32`.
Exercises: (i) premise satisfiability only. At the flat field the background is critical and the
bound is not exercised; the smallness of `q₂`, `e`, `ε`, `ε_J`, `t`, `μ` and `r`, the size of `ϱ`
and of the volume are regime-dependent. -/
theorem exists_norm_gaugeDefect_sub_zpow_le_of_rows_contourFrame_const_univ [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z)) [Nonempty ι] (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) (p : ℤ) (hp : (p - 1).natAbs ≤ 3) :
    ∃ ν₀ : ℕ, ∀ (N : ℕ) [NeZero N], ν₀ ≤ N → 12 * L + 2 ≤ N → ∀ (k : ℕ) (o : List ι),
      o.Nodup → (∀ μ, μ ∈ o) → ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      let T := multiscaleOneFormOperator univ L k (fun _ ↦ univ)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
              ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
          (cellKernelMatrix L k (fun _ ↦ univ) (fun c x ↦ contourFrame _ L N k F
            (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
            (layer k (fun _ ↦ univ) c) x
            (selfAdjoint.adjointColour b τ hτ hb)))
          (levelLineSumMatrix univ o L k (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) a +
        (0 : Matrix (((ι → ZMod (towerSize L N k)) × ι) × κ)
          (((ι → ZMod (towerSize L N k)) × ι) × κ) ℂ).submatrix Subtype.val Subtype.val
      ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (c₀ : ι → ZMod (towerSize L N k)) (s : (ι → ZMod (towerSize L N k)) × κ → ℂ) (A : ℝ),
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k (fun _ ↦ univ) y ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) y c₀))) →
      ∀ z : ι → ZMod (towerSize L N k),
      ‖euclideanField (fun w : (ι → ZMod (towerSize L N k)) × κ ↦
          (multiscaleLandauProjection univ L k (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
            (cellKernelMatrix L k (fun _ ↦ univ)
                (fun c z ↦ contourFrame _ L N k F
                    (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                      (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
              fun y ↦ ((multiscaleOperator L k (fun _ ↦ univ)
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                      ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                  (cellKernelMatrix L k (fun _ ↦ univ)
                      (fun c z ↦ contourFrame _ L N k F
                          (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                            (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb)))
                              a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ
                      (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) *
                    torusDiffMatrix
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)))ᴴ *ᵥ
                  (torusDiffMatrix
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) *ᵥ
                    ((multiscaleOperator L k (fun _ ↦ univ)
                        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                            ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                        (cellKernelMatrix L k (fun _ ↦ univ)
                            (fun c z ↦ contourFrame _ L N k F
                                (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                                  (layer k (fun _ ↦ univ) c) z
                                    (selfAdjoint.adjointColour b τ hτ hb))) a)⁻¹ *ᵥ
                      fun q : (ι → ZMod (towerSize L N k)) × κ ↦
                        (multiscaleLandauProjection univ L k (fun _ ↦ univ)
                            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                            (cellKernelMatrix L k (fun _ ↦ univ)
                                (fun c z ↦ contourFrame _ L N k F
                                    (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                                      (layer k (fun _ ↦ univ) c) z
                                        (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
                              fun y ↦ s y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
          (multiscaleLandauProjection univ L k (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
            (cellKernelMatrix L k (fun _ ↦ univ)
                (fun c z ↦ contourFrame _ L N k F
                    (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                      (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
              fun y ↦ ((multiscaleOperator L k (fun _ ↦ univ)
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                      ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                  (cellKernelMatrix L k (fun _ ↦ univ)
                      (fun c z ↦ contourFrame _ L N k F
                          (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                            (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb)))
                              a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ
                      (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) *
                    torusDiffMatrix
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)))ᴴ *ᵥ
                  fun l' ↦ (T⁻¹ *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ ↦
                    ((torusHessianMatrix b τ
                          (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) *
                        torusDiffMatrix
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                              ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) *ᵥ
                      ((multiscaleOperator L k (fun _ ↦ univ)
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                              ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                          (cellKernelMatrix L k (fun _ ↦ univ)
                              (fun c z ↦ contourFrame _ L N k F
                                  (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                                    (layer k (fun _ ↦ univ) c) z
                                      (selfAdjoint.adjointColour b τ hτ hb))) a)⁻¹ *ᵥ
                        fun q : (ι → ZMod (towerSize L N k)) × κ ↦
                          (multiscaleLandauProjection univ L k (fun _ ↦ univ)
                              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                                  ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                              (cellKernelMatrix L k (fun _ ↦ univ)
                                  (fun c z ↦ contourFrame _ L N k F
                                      (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                                        (layer k (fun _ ↦ univ) c) z
                                          (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
                                fun y ↦ s y.1) ⟨q, mem_univ _⟩)) j.1)
                    ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) z‖ ≤ 0 := by
  by_contra hne₀
  obtain ⟨Cρ, hCρdef⟩ : ∃ Cρ : ℝ, Cρ = 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖ :=
    ⟨_, rfl⟩
  have hCρ : 0 ≤ Cρ := by
    rw [hCρdef]
    positivity
  have hρ : ∀ u : unitary B, ‖(selfAdjoint.adjointColour b τ hτ hb u :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Cρ * ‖(u : B) - 1‖ := fun u ↦ by
    rw [hCρdef]
    exact selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb u
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) (selfAdjoint.adjointColour b τ hτ hb)
      hCρ hρ hL ha
  have hC : 0 ≤ Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    C₁, C₂, lam₀, ϱ₀, ε₂, ν₁, hK₀, -, hδ, -, hcK, hlam, hlamK, -, hεK, hK₀', -, hcK', hlam', hlamK',
    -, hεK', -, -, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_gaugeDefect_sub_zpow_le_of_rows b hτ hτs hb proj hproj hγ hε₀ hC hCρ hρ hL ha p
      hp
  apply hne₀
  refine ⟨max ν₀ ν₁, fun N _ hN₀₁ h12N k o ho ho' F hF ↦ ?_⟩
  intro T
  by_contra hne
  have hN : ν₀ ≤ N := (le_max_left _ _).trans hN₀₁
  have hN₁ : ν₁ ≤ N := (le_max_right _ _).trans hN₀₁
  have hL1 : 1 ≤ L := by omega
  have hLn : L ^ k ∣ towerSize L N k := ⟨N, towerSize_eq k⟩
  have h4 : 4 ≤ N := by omega
  have h4L : 4 * L ^ k ≤ towerSize L N k := by
    rw [towerSize_eq]
    exact (Nat.mul_comm 4 (L ^ k)).le.trans (Nat.mul_le_mul_left _ h4)
  have hn : 12 * L ^ (k + 1) + 2 ≤ towerSize L N k := by
    have h1 : 1 ≤ L ^ k := Nat.one_le_pow _ _ (by omega)
    have h2 := Nat.mul_le_mul_left (L ^ k) h12N
    rw [towerSize_eq, pow_succ]
    nlinarith
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hd' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hd
  have hL1' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hlog : 0 < Real.log L := Real.log_pos hL1'
  have hm : 0 < min (min lam lam') (min lamK lamK') :=
    lt_min (lt_min hlam hlam') (lt_min hlamK hlamK')
  obtain ⟨ν, hν, hνl₀, hνK₀, hθ₂, hcond₂⟩ := Multiscale.exists_rate_of_one_add_le hd hL1'
    (lt_min hlam hlam') (lt_min hlamK hlamK')
    (ϱ := 1 + 16 * Fintype.card ι * Real.log L / min (min lam lam') (min lamK lamK')) le_rfl
  have hνl : 4 * ν ≤ lam := hνl₀.trans (min_le_left _ _)
  have hνl' : 4 * ν ≤ lam' := hνl₀.trans (min_le_right _ _)
  have hνK : 4 * ν ≤ lamK := hνK₀.trans (min_le_left _ _)
  have hνK' : 4 * ν ≤ lamK' := hνK₀.trans (min_le_right _ _)
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hK4 : (0 : ℝ) < (4 * K₀)⁻¹ := inv_pos.2 (by positivity)
  have hK4' : (0 : ℝ) < (4 * K₀')⁻¹ := inv_pos.2 (by positivity)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = Real.exp (2 * Fintype.card ι * ν) *
      (2 * Fintype.card ι + 2 / ν) := ⟨_, rfl⟩
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℝ, m₁ = (√(2 * a * (1 + (0 : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((ν + ν) * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + Fintype.card ι)) *
      ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card ι) L ν) := ⟨_, rfl⟩
  obtain ⟨m₁', hm₁'⟩ : ∃ m₁' : ℝ, m₁' = (√(2 * a * (1 + (0 : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((ν + ν) * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + Fintype.card ι)) *
      ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K' * layerSumConst (Fintype.card ι) L ν) := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by
    rw [hc₁]
    positivity
  have hm₁0 : 0 ≤ m₁ := by
    rw [hm₁]
    positivity
  have hm₁0' : 0 ≤ m₁' := by
    rw [hm₁']
    positivity
  have hC1 : 0 < 2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
      (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹) := by positivity
  have hC1' : 0 < 2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
      (Cρ * 0) + c₁ * (m₁' + (4 * K₀')⁻¹) := by positivity
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = min (min (1 / 2) (ν / 2)) (min ((4 * K₀)⁻¹ /
      (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
        (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹)))) ((4 * K₀')⁻¹ /
      (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
        (Cρ * 0) + c₁ * (m₁' + (4 * K₀')⁻¹))))) := ⟨_, rfl⟩
  have ht : 0 < t := by
    rw [ht_def]
    exact lt_min (lt_min (by norm_num) (half_pos hν))
      (lt_min (div_pos hK4 (by positivity)) (div_pos hK4' (by positivity)))
  have ht1 : t ≤ 1 / 2 := by
    rw [ht_def]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have htν : t ≤ ν / 2 := by
    rw [ht_def]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have htB : t ≤ (4 * K₀)⁻¹ / (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 +
      4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹))) := by
    rw [ht_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have htB' : t ≤ (4 * K₀')⁻¹ / (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 +
      4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * 0) + c₁ * (m₁' + (4 * K₀')⁻¹))) := by
    rw [ht_def]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have he₀ : (L : ℝ) * √(Fintype.card κ) * 0 *
      Real.exp (2 * ν * ((((Fintype.card ι + 1 : ℕ) : ℝ)) * L + 2 * Fintype.card ι)) *
        layerSumConst (Fintype.card ι) L ν ≤ (4 * K₀)⁻¹ := by
    rw [mul_zero, zero_mul, zero_mul]
    exact hK4.le
  have he₀' : (L : ℝ) * √(Fintype.card κ) * 0 *
      Real.exp (2 * ν * ((((Fintype.card ι + 1 : ℕ) : ℝ)) * L + 2 * Fintype.card ι)) *
        layerSumConst (Fintype.card ι) L ν ≤ (4 * K₀')⁻¹ := by
    rw [mul_zero, zero_mul, zero_mul]
    exact hK4'.le
  have hbud := conjugationBudget_le_of_le (Nat.cast_nonneg (Fintype.card ι))
    (sq_nonneg (L : ℝ)) hCρ hc₁0 le_rfl he₀ ht.le (ht1.trans (by norm_num)) hC1 htB
  have hbud' := conjugationBudget_le_of_le (Nat.cast_nonneg (Fintype.card ι))
    (sq_nonneg (L : ℝ)) hCρ hc₁0 le_rfl he₀' ht.le (ht1.trans (by norm_num)) hC1' htB'
  rw [hc₁, hm₁] at hbud
  rw [hc₁, hm₁'] at hbud'
  obtain ⟨μ, hμ_def⟩ : ∃ μ : ℝ, μ = min t (min (δ / 8) (256 * lam₀)) := ⟨_, rfl⟩
  have hμ : 0 < μ := by
    rw [hμ_def]
    exact lt_min ht (lt_min (by positivity) (by positivity))
  have hμt : μ ≤ t := by
    rw [hμ_def]
    exact min_le_left _ _
  have hμ8 : μ ≤ δ / 8 := by
    rw [hμ_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hμl : μ ≤ 256 * lam₀ := by
    rw [hμ_def]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hν' : 0 < t / 2 := half_pos ht
  have h4ν' : 0 < 4 * (t / 2) := by positivity
  have hκνpos := layerSumConst_pos (Fintype.card ι) L (by omega) hν
  have hκν'pos := layerSumConst_pos (Fintype.card ι) L (by omega) hν'
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ₁ : ℝ, δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * 0)) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * 0)))) := ⟨_, rfl⟩
  obtain ⟨δ₂, hδ₂⟩ : ∃ δ₂ : ℝ, δ₂ = 0 * √(2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
        Real.exp (ν * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2 *
        ((L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) := ⟨_, rfl⟩
  have hδ : δ₁ + δ₂ < 1 := by
    rw [hδ₁, hδ₂]
    norm_num
  have hδpos : 0 < 1 - (δ₁ + δ₂) := by linarith only [hδ]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * (((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * 0)) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2) := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    exact mul_pos two_pos (mul_pos (by positivity) (pow_pos (inv_pos.2 hδpos) 2))
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = √(2 * (1 + (0 : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((t / 2 + ν) * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + Fintype.card ι)) *
      ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) := ⟨_, rfl⟩
  have hy₀pos : 0 < y₀ := by
    rw [hy₀]
    positivity
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 2 * (4 * K₀') * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (t / 2) := ⟨_, rfl⟩
  have ha₀pos : 0 < a₀ := by
    rw [ha₀]
    positivity
  obtain ⟨tC, htC⟩ : ∃ tC : ℝ,
      tC = min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * c * (y₀ ^ 2 * a₀))) := ⟨_, rfl⟩
  have htCpos : 0 < tC := by
    rw [htC]
    exact lt_min (by positivity) (by positivity)
  obtain ⟨r₀, hr₀_def⟩ : ∃ r₀ : ℝ, r₀ = min (μ / 8) (tC / 2) := ⟨_, rfl⟩
  have hr₀ : 0 < r₀ := by
    rw [hr₀_def]
    exact lt_min (by positivity) (by positivity)
  obtain ⟨ϱ, hϱ_def⟩ : ∃ ϱ : ℝ, ϱ = max ϱ₀ (max ϱK (max ϱK' (max (1 + 16 * Fintype.card ι *
      Real.log L /
      min (min lam lam') (min lamK lamK')) (max (1 + 32 * Fintype.card ι * Real.log L / μ)
        (max (1 + 16 * Fintype.card ι * Real.log L / (4 * (t / 2)))
          (max (2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L)
            (max (2 * Fintype.card ι * ((L : ℝ) + 2) + 3)
              (max (4 * Fintype.card ι * (L : ℝ))
                (max (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L)
                  (max (1 + (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L / (tC / 2))
                    (1 + 256 * (Fintype.card ι + 1) * Real.log L / r₀))))))))))) := ⟨_, rfl⟩
  have hall : ϱ₀ ≤ ϱ ∧ ϱK ≤ ϱ ∧ ϱK' ≤ ϱ ∧
      1 + 16 * Fintype.card ι * Real.log L / min (min lam lam') (min lamK lamK') ≤ ϱ ∧
      1 + 32 * Fintype.card ι * Real.log L / μ ≤ ϱ ∧
      1 + 16 * Fintype.card ι * Real.log L / (4 * (t / 2)) ≤ ϱ ∧
      2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L ≤ ϱ ∧
      2 * Fintype.card ι * ((L : ℝ) + 2) + 3 ≤ ϱ ∧ 4 * Fintype.card ι * (L : ℝ) ≤ ϱ ∧
      2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L ≤ ϱ ∧
      1 + (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L / (tC / 2) ≤ ϱ ∧
      1 + 256 * (Fintype.card ι + 1) * Real.log L / r₀ ≤ ϱ := by
    rw [hϱ_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [le_max_iff, le_refl, true_or, or_true]
  obtain ⟨hϱ₀ϱ, hϱK1, hϱK3, hϱ₂, hϱμ32, hϱμ, hϱR, hϱ5, hϱA₂, hϱA₃, hϱθ, hϱr⟩ := hall
  have hϱA : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ := by linarith only [hϱ5]
  have hϱ₂1 : 0 < 16 * (Fintype.card ι : ℝ) * Real.log L / min (min lam lam') (min lamK lamK') :=
    div_pos (by positivity) hm
  have hθ : Real.log L / (ϱ - 1) ≤ ν :=
    (div_le_div_of_nonneg_left hlog.le (by linarith only [hϱ₂1]) (by linarith only [hϱ₂])).trans hθ₂
  have hcondν : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) :=
    hcond₂.trans (mul_le_mul_of_nonneg_left (by linarith only [hϱ₂]) (by positivity))
  have hdl : 0 ≤ Fintype.card ι * Real.log L / μ :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog.le) hμ.le
  have hϱμ16 : 1 + 16 * Fintype.card ι * Real.log L / μ ≤ ϱ := by
    have e16 : 16 * (Fintype.card ι : ℝ) * Real.log L / μ =
        16 * (Fintype.card ι * Real.log L / μ) := by ring
    have e32 : 32 * (Fintype.card ι : ℝ) * Real.log L / μ =
        32 * (Fintype.card ι * Real.log L / μ) := by ring
    rw [e16]
    rw [e32] at hϱμ32
    linarith only [hϱμ32, hdl]
  have hcond8 : 2 * Fintype.card ι * Real.log L ≤ μ / 8 / 2 * (ϱ - 1) := by
    have h1 : 32 * (Fintype.card ι : ℝ) * Real.log L / μ ≤ ϱ - 1 := by linarith only [hϱμ32]
    have h2 : 32 * (Fintype.card ι : ℝ) * Real.log L ≤ (ϱ - 1) * μ := (div_le_iff₀ hμ).1 h1
    linarith only [h2]
  obtain ⟨hθμ, hcondμ⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1' hμ hϱμ16
  have hcond' : 2 * Fintype.card ι * Real.log L ≤ t / 2 / 2 * (ϱ - 1) := by
    have h := (Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1' h4ν' hϱμ).2
    have e4 : 4 * (t / 2) / 4 / 2 = t / 2 / 2 := by ring
    rwa [e4] at h
  have hϱ1 : 0 < ϱ - 1 := by linarith only [hϱ₂, hϱ₂1]
  have hθC : |1 - (Fintype.card ι : ℝ) / 2| * (Real.log L / (ϱ - 1)) ≤ tC / 2 := by
    have hs : 0 < tC / 2 := half_pos htCpos
    have h1 : (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L ≤ tC / 2 * (ϱ - 1) := by
      have h2 := (div_le_iff₀ hs).1 (show (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L /
        (tC / 2) ≤ ϱ - 1 by linarith only [hϱθ])
      linarith only [h2]
    rw [mul_div_assoc', div_le_iff₀ hϱ1]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hlog.le).trans h1
  have hr8 : 256 * (Fintype.card ι + 1) * Real.log L ≤ (ϱ - 1) * r₀ :=
    (div_le_iff₀ hr₀).1 (by linarith only [hϱr])
  have hdlog : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog.le
  have hθH : 8 * (Real.log L / (ϱ - 1)) ≤ r₀ := by
    rw [mul_div_assoc', div_le_iff₀ hϱ1]
    linarith only [hr8, hdlog, hlog]
  have hcondH : 2 * Fintype.card ι * Real.log L ≤ r₀ / 2 / 2 * (ϱ - 1) := by
    linarith only [hr8, hlog, hdlog]
  have hθG : 8 * (Real.log L / (ϱ - 1)) ≤ r₀ / 4 := by
    rw [mul_div_assoc', div_le_iff₀ hϱ1]
    linarith only [hr8, hdlog, hlog]
  have hcondG : 2 * Fintype.card ι * Real.log L ≤ r₀ / 4 / 2 / 2 * (ϱ - 1) := by
    linarith only [hr8, hlog, hdlog]
  have h3θ : 3 * (Real.log L / (ϱ - 1)) ≤ r₀ / 64 := by
    rw [mul_div_assoc', div_le_iff₀ hϱ1]
    linarith only [hr8, hdlog, hlog]
  have h64 : 2 * Fintype.card ι * Real.log L ≤ r₀ / 64 / 2 * (ϱ - 1) := by
    linarith only [hr8, hlog, hdlog]
  obtain ⟨hgeom, hsep⟩ := isMultiscaleGeometry_const_univ_and_separated (ι := ι) hL1 hLn ϱ
  have h0 : ∀ b : (ι → ZMod (towerSize L N k)) × ι,
      euclideanField (0 : ((ι → ZMod (towerSize L N k)) × ι) × κ → ℂ) b = 0 := fun b ↦ by
    rw [euclideanField]
    exact WithLp.toLp_zero 2
  rw [htC] at hθC hr₀_def
  rw [hr₀_def] at hθH hcondH hθG hcondG h3θ h64
  have h1 : (fun l ↦ (MonoidHom.id (unitary B))
      ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) = 1 := rfl
  have hJ : ∀ l : LatticeLink (ι → ZMod (towerSize L N k)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k))) proj 1
        (fun l ↦ (MonoidHom.id (unitary B))
          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) l‖ ≤
        0 / layerScale L k (fun _ ↦ univ) l.site ^ 3 := fun l ↦ by
    rw [h1, current_one, norm_zero]
    exact div_nonneg le_rfl (pow_nonneg (layerScale_pos hL1 _).le 3)
  have hrl : min (μ / 8) (min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * c * (y₀ ^ 2 * a₀))) / 2)
      / 32 ≤ lam₀ := by
    have h := min_le_left (μ / 8)
      (min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * c * (y₀ ^ 2 * a₀))) / 2)
    linarith only [h, hμl]
  have hr32 : 0 < min (μ / 8) (min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * c * (y₀ ^ 2 * a₀))) / 2)
      / 32 := by
    rw [← hr₀_def]
    exact div_pos hr₀ (by norm_num)
  have hz : ∀ X Y Z W : ℝ, (C₁ * 0 + C₂ * 0 ^ 2 * X) * Y * Z * W = 0 := fun X Y Z W ↦ by ring
  refine hne ⟨_, hr32, fun c₀ s A hs z ↦ ?_⟩
  have key := H N k k (fun _ ↦ univ) o hgeom le_rfl (Nat.zero_le _) h4L hN ho ho' ϱ hϱK1 hn hϱK3 hϱA
    hϱA₂ hϱA₃ hsep F hF 1 0 le_rfl hεK.le hεK'.le
    (fun p ↦ by simp [plaquetteHolonomy, squareHolonomy]) (Fintype.card ι + 1) hϱR ν hν hcondν
    ν hν hνl hνK hθ hνl' hνK' hcondν
    (levelLineSumMatrix univ o L k (fun _ ↦ univ)
      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) 0 1
    le_rfl zero_le_one
    (fun c b h ↦ levelLineSumMatrix_block_eq_zero_of_lt_dist o hgeom _ c b (by
      push_cast at h
      exact h))
    (fun c ↦ ⟨1, fun w ↦ by simp⟩) (fun c b ↦ norm_levelLineSumMatrix_block_le o _ c b) 0 0
    le_rfl isHermitian_zero
    (fun w b ↦ by
      rw [zero_mulVec, h0 b, norm_zero]
      exact mul_nonneg (div_nonneg le_rfl (sq_nonneg _))
        (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
    (by simpa using hK4.le) (by simpa using hK4'.le) t ht.le ht1 htν hbud hbud' μ hμ hμt
    (by linarith only [hμ8]) (by linarith only [hμt, htν]) hθμ hcondμ (by norm_num) hcond8 δ₁ δ₂
    hδ₁ hδ₂ hδ (t / 2) hν'
    (by linarith only []) hcond' c y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH hθG hcondG h3θ h64
    hN₁ hϱ₀ϱ hε₂.le 0 le_rfl hJ hrl c₀ s A hs z
  exact key.1.trans_eq (hz _ _ _ _)

open scoped Matrix.Norms.L2Operator in
attribute [local instance] instDecidableEqLevelBondRows in
/-- **The a priori bounds `‖N₀ s‖ ≤ 2 ‖s‖` and `‖N s‖ ≤ 2 ‖s‖` in weighted sup norms, `Y_p`,
`N₀ = (1 - Θ₀)⁻¹`, `N = (1 - Θ)⁻¹`, at every uniformly averaging frame family of the adjoint
representation, a class of rows and a Hermitian part in the sup form** (`Θ₀`, `Θ` and the constants
of `IsUniformAveragingFrame.exists_norm_gaugeDefect_sub_zpow_le_of_rows`: `G = T⁻¹` the Green
function of the `1`-forms, `G̃ = (1 - H Q) G` its constrained form; REDUCTION, to the hypotheses of
`IsUniformAveragingFrame.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows` and of
`IsUniformAveragingFrame.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub`, of the bound of `N` in
T. Bałaban, CMP 99 (1985), 389, pp. 418–419; AGAINST THE PRINT, FIRST: the torus in the place of
the domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`; the plaquettes only). For `|p - 1| ≤ 3` and
the rate `r₀ = r/32 ≤ λ₀`: if `θ₀ = C₁ ε_J + C₂ ε_J² e^{2 r₀ d} C_G ≤ 1/2`, every solution of
`u = s + Θ₀ u` with `‖s(y)‖ ≤ A ℓ(y)^p e^{-r₀ D(y, c₀)}` has `‖u(z)‖ ≤ 2 A ℓ(z)^p e^{-r₀ D(z, c₀)}`;
the same for `Θ` with `C_G̃`. An a priori bound: the existence of `N₀`, `N` is not stated here.
VALUE norms only. Proof: the bound of `G` discharged by the class bounds of `G` and `G̃` at `p - 1`,
as in the contraction theorem, and the a priori class bound at `G = T⁻¹` and at `G = G̃`. -/
theorem IsUniformAveragingFrame.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_rows
    [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    {φ : G →* unitary B} {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ (selfAdjoint.adjointColour b τ hτ hb) a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(selfAdjoint.adjointColour b τ hτ hb u :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Cρ * ‖(u : B) - 1‖) [Nonempty ι]
    (hL : 2 ≤ L) (ha : 0 < a) (p : ℤ) (hp : (p - 1).natAbs ≤ 3) :
    ∃ K₀ c_p δ c_g c_K lam lamK ϱK εK : ℝ, ∃ ν₀ : ℕ,
    ∃ K₀' c_g' c_K' lam' lamK' ϱK' εK' : ℝ, ∃ C₁ C₂ lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₁ : ℕ,
    0 < K₀ ∧ 0 ≤ c_p ∧ 0 < δ ∧ 0 ≤ c_g ∧
    0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱK ∧ 0 < εK ∧ 0 < K₀' ∧ 0 ≤ c_g' ∧ 0 ≤ c_K' ∧
    0 < lam' ∧ 0 < lamK' ∧ 1 < ϱK' ∧ 0 < εK' ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (o : List ι), IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N →
      4 * L ^ k ≤ towerSize L N K → ν₀ ≤ N → o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱK ≤ ϱ →
      12 * L ^ (k + 1) + 2 ≤ towerSize L N K → ϱK' ≤ ϱ →
      2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ → 4 * Fintype.card ι * L ≤ ϱ →
      2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εK →
      ε ≤ εK' →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ R : ℕ, 2 * ((R : ℝ) + 1) * L ≤ ϱ → ∀ σ : ℝ, 0 < σ →
      2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → Real.log L / (ϱ - 1) ≤ ν →
      4 * ν ≤ lam' → 4 * ν ≤ lamK' →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      ∀ (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (q₂ KQ : ℝ), 0 ≤ q₂ → 0 ≤ KQ →
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b.1 c.1.1.2 : ℝ) →
          (Matrix.of fun i i' : κ ↦ Q (c, i) (b, i')) = 0) →
      (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        ∃ Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        ∀ v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
          ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (c, i) : EuclideanSpace ℂ κ) -
              ((Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
                EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (WithLp.toLp 2 fun i ↦
                (levelLineSumMatrix univ o L k Ω
                    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ v) (c, i))‖ ^ 2 ≤
            q₂ ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
              ∑ b ∈ univ.filter (fun b : (ι → ZMod (towerSize L N K)) × ι ↦
                ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b.1 c.1.1.2 : ℝ) ≤
                  (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2) →
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (b, i'))‖ ≤ KQ * (L : ℝ) ^ (c.1.1.1 : ℕ)) →
      ∀ (E : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (e : ℝ), 0 ≤ e → E.IsHermitian →
      (∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        ‖euclideanField (E *ᵥ v) b‖ ≤ e / layerScale L k Ω b.1 ^ 2 *
          ⨆ b' : {b' : (ι → ZMod (towerSize L N K)) × ι //
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b'.1 b.1 : ℝ) ≤
              (R : ℝ) * layerScale L k Ω b.1}, ‖euclideanField v b'.1‖) →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * e ≤ (4 * K₀)⁻¹ →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * e ≤ (4 * K₀')⁻¹ →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ)) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * e * Real.exp (2 * ν * ((R : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₀)⁻¹ / 4 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ)) ^ 2 +
              (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K' * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * e * Real.exp (2 * ν * ((R : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₀')⁻¹ / 4 →
      ∀ μ : ℝ, 0 < μ → μ ≤ t → 8 * μ ≤ δ → 2 * μ ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
      c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) *
        Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
          Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * e) *
            Real.exp (μ / 4 * ((R : ℝ) * L + 2 * Fintype.card ι))) ≤ 1 / 2 →
      2 * Fintype.card ι * Real.log L ≤ μ / 8 / 2 * (ϱ - 1) →
      ∀ δ₁ δ₂ : ℝ, δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)))) →
      δ₂ = q₂ * √(2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2 *
        ((L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) → δ₁ + δ₂ < 1 →
      ∀ ν' : ℝ, 0 < ν' → 2 * ν' ≤ t → 2 * Fintype.card ι * Real.log L ≤ ν' / 2 * (ϱ - 1) →
      ∀ cC y₀ a₀ : ℝ,
      cC = 2 * (((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2) →
      y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν' + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ) →
      a₀ = 2 * (4 * K₀') * Real.exp (2 * Fintype.card ι * t) *
        layerSumConst (Fintype.card ι) L ν' →
      |1 - (Fintype.card ι : ℝ) / 2| * (Real.log L / (ϱ - 1)) ≤
        min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2 →
      8 * (Real.log L / (ϱ - 1)) ≤ min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) →
      2 * Fintype.card ι * Real.log L ≤
        min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 2 / 2 * (ϱ - 1) →
      8 * (Real.log L / (ϱ - 1)) ≤ min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 4 →
      2 * Fintype.card ι * Real.log L ≤
        min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 4 / 2 / 2 * (ϱ - 1) →
      3 * (Real.log L / (ϱ - 1)) ≤ min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 64 →
      2 * Fintype.card ι * Real.log L ≤
        min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 64 / 2 * (ϱ - 1) →
      ν₁ ≤ N → ϱ₀ ≤ ϱ → ε ≤ ε₂ →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (fun l ↦ φ (U l)) l‖ ≤ εJ / layerScale L k Ω l.site ^ 3) →
      let T := multiscaleOneFormOperator univ L k Ω
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
          (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) Q a +
        E.submatrix Subtype.val Subtype.val
      let F₀ : ℝ := 1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ *
          Real.exp (2 * Fintype.card ι * t)) *
          (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) *
              √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
              Real.exp (2 * μ * (((R : ℝ) + 1) * L + Fintype.card ι)) *
              (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
                Real.exp (σ * (((R : ℝ) + 1) * L + Fintype.card ι))) +
            c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))
      let Gt : Matrix (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)
          (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ) ℂ :=
        (1 - constrainedMinimizer T⁻¹
          (Q.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          Q.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) * T⁻¹
      let r : ℝ := min (μ / 8) (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2)
      let CG : ℝ := 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ *
          (L : ℝ) ^ (p - 1).natAbs * layerSumConst (Fintype.card ι) L (r / 64)
      let CGt : ℝ :=
        (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ +
          2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ *
          layerSumConst (Fintype.card ι) L (μ / 8) *
          (KQ * Real.exp (μ / 8 * (((R : ℝ) + 1) * L + Fintype.card ι))) *
          (2 * cC * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
            (r / 2)) *
          (Fintype.card ι * (2 * R + 1) ^ Fintype.card ι * KQ * (L : ℝ) ^ 2 *
            Real.exp (μ / 4 * (((R : ℝ) + 1) * L + Fintype.card ι))) *
          (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
            (r / 4 / 2))) *
          (L : ℝ) ^ (p - 1).natAbs * layerSumConst (Fintype.card ι) L (r / 64)
      r / 32 ≤ lam₀ →
      ∀ c₀ : ι → ZMod (towerSize L N K),
      (C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r / 32 + r / 32) * Fintype.card ι) * CG) ≤ 1 / 2 →
      ∀ (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A : ℝ),
      u = s + (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ
                    ((multiscaleOperator L k Ω
                        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                        (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                      fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                        (multiscaleLandauProjection univ L k Ω
                            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                              fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  fun l' ↦ (T⁻¹ *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                    ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                        torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))) *ᵥ
                      ((multiscaleOperator L k Ω
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                        fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                          (multiscaleLandauProjection univ L k Ω
                              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                                fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
                    ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ z : ι → ZMod (towerSize L N K),
      ‖euclideanField u z‖ ≤ 2 * A * layerScale L k Ω z ^ p *
        Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀))) ∧
      (C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r / 32 + r / 32) * Fintype.card ι) * CGt) ≤ 1 / 2 →
      ∀ (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A : ℝ),
      u = s + (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ
                    ((multiscaleOperator L k Ω
                        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                        (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                      fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                        (multiscaleLandauProjection univ L k Ω
                            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                              fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  fun l' ↦ (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                    ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                        torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))) *ᵥ
                      ((multiscaleOperator L k Ω
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                        fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                          (multiscaleLandauProjection univ L k Ω
                              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                                fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
                    ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ z : ι → ZMod (towerSize L N K),
      ‖euclideanField u z‖ ≤ 2 * A * layerScale L k Ω z ^ p *
        Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀))) := by
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, hϱK, hεK, hK₀', hcg', hcK', hlam', hlamK', hϱK', hεK',
    H66⟩ := hΦ.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨C₁, C₂, lam₀, ϱ₀, ε₂, ν₁, hC₁, hC₂, hlam₀, hε₂, HN⟩ :=
    hΦ.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub b hτ hτs hb proj hproj hγ hε₁ hC₀ hL ha p
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hF₀ : ∀ (t μ σ ν q₂ KQ : ℝ) (R : ℕ), 0 ≤ KQ →
      0 ≤ 1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ * Real.exp (2 * Fintype.card ι * t)) * (√a * KQ *
          √((L : ℝ) ^ (Fintype.card ι + 2)) * √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) * Real.exp (2 *
          μ * (((R : ℝ) + 1) * L + Fintype.card ι)) * (2 * Fintype.card ι *
          layerSumConst (Fintype.card ι) L σ * Real.exp (σ * (((R : ℝ) + 1) * L +
          Fintype.card ι))) + c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * (c_K *
          layerSumConst (Fintype.card ι) L ν) * (c_g * L * layerSumConst (Fintype.card ι) L ν) *
          layerSumConst (Fintype.card ι) L μ ^ 2 + a) * layerSumConst (Fintype.card ι) L (μ / 2) *
          √((L : ℝ) ^ (Fintype.card ι + 2)) := by
    intro t μ σ ν q₂ KQ R hKQ
    have h1 := layerSumConst_nonneg (Fintype.card ι) L σ
    have h2 := layerSumConst_nonneg (Fintype.card ι) L ν
    have h3 := layerSumConst_nonneg (Fintype.card ι) L μ
    have h4 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
    positivity
  have hcC : ∀ (cC δ₁ δ₂ ε : ℝ), cC = 2 * (((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2) → 0 ≤ cC := by
    intro cC δ₁ δ₂ ε h
    rw [h]
    positivity
  have hCG : ∀ (X μ r : ℝ), 0 ≤ X → 0 ≤ 2 * c_p * layerSumConst (Fintype.card ι) L μ * X *
      (L : ℝ) ^ (p - 1).natAbs * layerSumConst (Fintype.card ι) L r := by
    intro X μ r hX
    have h1 := layerSumConst_nonneg (Fintype.card ι) L μ
    have h2 := layerSumConst_nonneg (Fintype.card ι) L r
    positivity
  have hCGt : ∀ (X KQ cC μ r : ℝ) (R : ℕ), 0 ≤ X → 0 ≤ KQ → 0 ≤ cC → 0 ≤ (X + X *
      layerSumConst (Fintype.card ι) L (μ / 8) * (KQ * Real.exp (μ / 8 * (((R : ℝ) + 1) * L +
      Fintype.card ι))) * (2 * cC * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 * (2 *
      Fintype.card ι * layerSumConst (Fintype.card ι) L (r / 2)) * (Fintype.card ι * (2 * R +
      1) ^ Fintype.card ι * KQ * (L : ℝ) ^ 2 * Real.exp (μ / 4 * (((R : ℝ) + 1) * L +
      Fintype.card ι))) * X * (L : ℝ) ^ 2 * (2 * Fintype.card ι *
      layerSumConst (Fintype.card ι) L (r / 4 / 2))) * (L : ℝ) ^ (p - 1).natAbs *
      layerSumConst (Fintype.card ι) L (r / 64) := by
    intro X KQ cC μ r R hX hKQ hcC0
    have h1 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8)
    have h2 := layerSumConst_nonneg (Fintype.card ι) L (r / 2)
    have h3 := layerSumConst_nonneg (Fintype.card ι) L (r / 4 / 2)
    have h4 := layerSumConst_nonneg (Fintype.card ι) L (r / 64)
    positivity
  refine ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    C₁, C₂, lam₀, ϱ₀, ε₂, ν₁, hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, hϱK, hεK, hK₀', hcg', hcK',
    hlam', hlamK', hϱK', hεK', hC₁, hC₂, hlam₀, hε₂,
    fun N K _ k Ω o hgeom hkK hM' h4L hN ho ho' ϱ hϱ h12 hϱ' hϱA hϱA₂ hϱA₃ hsep F hF U ε hε hεε
      hεε' hU R hR σ hσ hcond ν hν hνl hνK hθ hνl' hνK' hcondν Q q₂ KQ hq₂ hKQ hB1 hB2a hB2b E e he
      hH hE1 hβe hβe' t ht ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂ hδ₁
      hδ₂ hδ ν' hν' hν't hcond' cC y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH hθG hcondG h3θ h64 hN₁ hϱ₀ hεε₂
          εJ hεJ hJ ↦ ?_⟩
  have h66 := H66 N K k Ω o hgeom hkK hM' h4L hN ho ho' ϱ hϱ h12 hϱ' hϱA hϱA₂ hϱA₃ hsep F hF U ε hε
    hεε hεε' hU R hR σ hσ hcond ν hν hνl hνK hθ hνl' hνK' hcondν Q q₂ KQ hq₂ hKQ hB1 hB2a hB2b E e
    he hH hE1 hβe hβe' t ht ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂ hδ₁
    hδ₂ hδ ν' hν' hν't hcond' cC y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH hθG hcondG h3θ h64
  have hθ0 : 0 < Real.log L / (ϱ - 1) :=
    div_pos (Real.log_pos hL1) (by linarith only [hϱK, hϱ])
  have hr0 : 0 ≤ min (μ / 8) (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 *
      a₀))) / 2) / 32 := by
    linarith only [hθ0, h3θ]
  have hsep₀ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y :=
    fun j hj hjk x hx y hy ↦ (mul_le_mul_of_nonneg_right hϱ₀
      (pow_nonneg (Nat.cast_nonneg L) j)).trans_lt (hsep j hj hjk x hx y hy)
  have hcC0 := hcC cC δ₁ δ₂ ε hc
  intro T F₀ Gt r CG CGt hr₀l c₀
  have hF₀' : 0 ≤ F₀ := hF₀ t μ σ ν q₂ KQ R hKQ
  have hX : 0 ≤ 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hcp) (layerSumConst_nonneg _ _ _)) hF₀'
  have hCG0 : 0 ≤ CG := hCG F₀ (μ / 4) (r / 64) hF₀'
  have hCGt0 : 0 ≤ CGt := hCGt _ KQ cC μ r R hX hKQ hcC0
  have hT1 : ∀ (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (B r₁ : ℝ),
      r / 32 ≤ r₁ →
        (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun l' ↦ f ⟨l', Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
            B * layerScale L k Ω z ^ (p - 1) *
              Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω z) c₀))) →
        ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun l' ↦ (T⁻¹ *ᵥ f) ⟨l', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
            CG * B * layerScale L k Ω x ^ (p - 1 + 2) *
              Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) c₀)) :=
    fun f B r₁ hr hf x ν ↦ ((h66.2 (p - 1) hp c₀ f B r₁ hr hf x ν).1).1
  have hT2 : ∀ (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (B r₁ : ℝ),
      r / 32 ≤ r₁ →
        (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun l' ↦ f ⟨l', Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
            B * layerScale L k Ω z ^ (p - 1) *
              Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω z) c₀))) →
        ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun l' ↦ (Gt *ᵥ f) ⟨l', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
            CGt * B * layerScale L k Ω x ^ (p - 1 + 2) *
              Real.exp (-(r / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) c₀)) :=
    fun f B r₁ hr hf x ν ↦ ((h66.2 (p - 1) hp c₀ f B r₁ hr hf x ν).2).1
  exact ⟨HN N K k Ω hgeom hkK hM' hN₁ hsep₀ o ho ho' F hF U ε hε hεε₂ hU εJ hεJ hJ c₀ T⁻¹ CG
      (r / 32) hCG0 hr0 hr₀l hT1,
    HN N K k Ω hgeom hkK hM' hN₁ hsep₀ o ho ho' F hF U ε hε hεε₂ hU εJ hεJ hJ c₀ Gt CGt
      (r / 32) hCGt0 hr0 hr₀l hT2⟩

open scoped Matrix.Norms.L2Operator in
attribute [local instance] instDecidableEqLevelBondRows in
/-- **Witness of the hypotheses of
`IsUniformAveragingFrame.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_rows`, jointly**: at
the data of `exists_norm_gaugeDefect_sub_zpow_le_of_rows_contourFrame_const_univ` (the contour
frames, the constant domains, the flat field, the line-sum rows, `E = 0`, `ε = ε_J = 0`) all the
hypotheses hold together, `θ₀ = θ = 0 ≤ 1/2` included; the conclusion's first conjunct is stated:
every solution of `u = s + Θ₀ u` with the weighted bound of `s` at the rate `r/32` has
`‖u(z)‖ ≤ 2 A ℓ(z)^p e^{-(r/32) D(z, c₀)}`.
Exercises: (i) premise satisfiability only. At the flat field the background is critical and the
bound is not exercised; the smallness of `q₂`, `e`, `ε`, `ε_J`, `t`, `μ` and `r`, the size of `ϱ`
and of the volume are regime-dependent. -/
theorem exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_rows_contourFrame_const_univ
    [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z)) [Nonempty ι] (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) (p : ℤ) (hp : (p - 1).natAbs ≤ 3) :
    ∃ ν₀ : ℕ, ∀ (N : ℕ) [NeZero N], ν₀ ≤ N → 12 * L + 2 ≤ N → ∀ (k : ℕ) (o : List ι),
      o.Nodup → (∀ μ, μ ∈ o) → ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      let T := multiscaleOneFormOperator univ L k (fun _ ↦ univ)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
              ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
          (cellKernelMatrix L k (fun _ ↦ univ) (fun c x ↦ contourFrame _ L N k F
            (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
            (layer k (fun _ ↦ univ) c) x
            (selfAdjoint.adjointColour b τ hτ hb)))
          (levelLineSumMatrix univ o L k (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) a +
        (0 : Matrix (((ι → ZMod (towerSize L N k)) × ι) × κ)
          (((ι → ZMod (towerSize L N k)) × ι) × κ) ℂ).submatrix Subtype.val Subtype.val
      ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ c₀ : ι → ZMod (towerSize L N k),
      (∀ (u s : (ι → ZMod (towerSize L N k)) × κ → ℂ) (A : ℝ),
      u = s + (fun w : (ι → ZMod (towerSize L N k)) × κ ↦
          (multiscaleLandauProjection univ L k (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
            (cellKernelMatrix L k (fun _ ↦ univ)
                (fun c z ↦ contourFrame _ L N k F
                    (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                      (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
              fun y ↦ ((multiscaleOperator L k (fun _ ↦ univ)
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                      ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                  (cellKernelMatrix L k (fun _ ↦ univ)
                      (fun c z ↦ contourFrame _ L N k F
                          (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                            (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb)))
                              a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ
                      (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) *
                    torusDiffMatrix
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)))ᴴ *ᵥ
                  (torusDiffMatrix
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) *ᵥ
                    ((multiscaleOperator L k (fun _ ↦ univ)
                        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                            ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                        (cellKernelMatrix L k (fun _ ↦ univ)
                            (fun c z ↦ contourFrame _ L N k F
                                (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                                  (layer k (fun _ ↦ univ) c) z
                                    (selfAdjoint.adjointColour b τ hτ hb))) a)⁻¹ *ᵥ
                      fun q : (ι → ZMod (towerSize L N k)) × κ ↦
                        (multiscaleLandauProjection univ L k (fun _ ↦ univ)
                            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                            (cellKernelMatrix L k (fun _ ↦ univ)
                                (fun c z ↦ contourFrame _ L N k F
                                    (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                                      (layer k (fun _ ↦ univ) c) z
                                        (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
                              fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
          (multiscaleLandauProjection univ L k (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
            (cellKernelMatrix L k (fun _ ↦ univ)
                (fun c z ↦ contourFrame _ L N k F
                    (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                      (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
              fun y ↦ ((multiscaleOperator L k (fun _ ↦ univ)
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                      ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                  (cellKernelMatrix L k (fun _ ↦ univ)
                      (fun c z ↦ contourFrame _ L N k F
                          (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                            (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb)))
                              a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ
                      (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) *
                    torusDiffMatrix
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)))ᴴ *ᵥ
                  fun l' ↦ (T⁻¹ *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ ↦
                    ((torusHessianMatrix b τ
                          (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) *
                        torusDiffMatrix
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                              ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) *ᵥ
                      ((multiscaleOperator L k (fun _ ↦ univ)
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                              ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                          (cellKernelMatrix L k (fun _ ↦ univ)
                              (fun c z ↦ contourFrame _ L N k F
                                  (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                                    (layer k (fun _ ↦ univ) c) z
                                      (selfAdjoint.adjointColour b τ hτ hb))) a)⁻¹ *ᵥ
                        fun q : (ι → ZMod (towerSize L N k)) × κ ↦
                          (multiscaleLandauProjection univ L k (fun _ ↦ univ)
                              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                                  ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                              (cellKernelMatrix L k (fun _ ↦ univ)
                                  (fun c z ↦ contourFrame _ L N k F
                                      (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                                        (layer k (fun _ ↦ univ) c) z
                                          (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
                                fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
                    ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k (fun _ ↦ univ) y ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) y c₀))) →
      ∀ z : ι → ZMod (towerSize L N k),
      ‖euclideanField u z‖ ≤ 2 * A * layerScale L k (fun _ ↦ univ) z ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) z c₀))) := by
  by_contra hne₀
  obtain ⟨Cρ, hCρdef⟩ : ∃ Cρ : ℝ, Cρ = 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖ :=
    ⟨_, rfl⟩
  have hCρ : 0 ≤ Cρ := by
    rw [hCρdef]
    positivity
  have hρ : ∀ u : unitary B, ‖(selfAdjoint.adjointColour b τ hτ hb u :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Cρ * ‖(u : B) - 1‖ := fun u ↦ by
    rw [hCρdef]
    exact selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb u
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) (selfAdjoint.adjointColour b τ hτ hb)
      hCρ hρ hL ha
  have hC : 0 ≤ Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    C₁, C₂, lam₀, ϱ₀, ε₂, ν₁, hK₀, -, hδ, -, hcK, hlam, hlamK, -, hεK, hK₀', -, hcK', hlam', hlamK',
    -, hεK', -, -, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_rows b hτ hτs hb proj hproj hγ hε₀ hC hCρ
      hρ hL ha p hp
  apply hne₀
  refine ⟨max ν₀ ν₁, fun N _ hN₀₁ h12N k o ho ho' F hF ↦ ?_⟩
  intro T
  by_contra hne
  have hN : ν₀ ≤ N := (le_max_left _ _).trans hN₀₁
  have hN₁ : ν₁ ≤ N := (le_max_right _ _).trans hN₀₁
  have hL1 : 1 ≤ L := by omega
  have hLn : L ^ k ∣ towerSize L N k := ⟨N, towerSize_eq k⟩
  have h4 : 4 ≤ N := by omega
  have h4L : 4 * L ^ k ≤ towerSize L N k := by
    rw [towerSize_eq]
    exact (Nat.mul_comm 4 (L ^ k)).le.trans (Nat.mul_le_mul_left _ h4)
  have hn : 12 * L ^ (k + 1) + 2 ≤ towerSize L N k := by
    have h1 : 1 ≤ L ^ k := Nat.one_le_pow _ _ (by omega)
    have h2 := Nat.mul_le_mul_left (L ^ k) h12N
    rw [towerSize_eq, pow_succ]
    nlinarith
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hd' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hd
  have hL1' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hlog : 0 < Real.log L := Real.log_pos hL1'
  have hm : 0 < min (min lam lam') (min lamK lamK') :=
    lt_min (lt_min hlam hlam') (lt_min hlamK hlamK')
  obtain ⟨ν, hν, hνl₀, hνK₀, hθ₂, hcond₂⟩ := Multiscale.exists_rate_of_one_add_le hd hL1'
    (lt_min hlam hlam') (lt_min hlamK hlamK')
    (ϱ := 1 + 16 * Fintype.card ι * Real.log L / min (min lam lam') (min lamK lamK')) le_rfl
  have hνl : 4 * ν ≤ lam := hνl₀.trans (min_le_left _ _)
  have hνl' : 4 * ν ≤ lam' := hνl₀.trans (min_le_right _ _)
  have hνK : 4 * ν ≤ lamK := hνK₀.trans (min_le_left _ _)
  have hνK' : 4 * ν ≤ lamK' := hνK₀.trans (min_le_right _ _)
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hK4 : (0 : ℝ) < (4 * K₀)⁻¹ := inv_pos.2 (by positivity)
  have hK4' : (0 : ℝ) < (4 * K₀')⁻¹ := inv_pos.2 (by positivity)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = Real.exp (2 * Fintype.card ι * ν) *
      (2 * Fintype.card ι + 2 / ν) := ⟨_, rfl⟩
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℝ, m₁ = (√(2 * a * (1 + (0 : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((ν + ν) * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + Fintype.card ι)) *
      ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card ι) L ν) := ⟨_, rfl⟩
  obtain ⟨m₁', hm₁'⟩ : ∃ m₁' : ℝ, m₁' = (√(2 * a * (1 + (0 : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((ν + ν) * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + Fintype.card ι)) *
      ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K' * layerSumConst (Fintype.card ι) L ν) := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by
    rw [hc₁]
    positivity
  have hm₁0 : 0 ≤ m₁ := by
    rw [hm₁]
    positivity
  have hm₁0' : 0 ≤ m₁' := by
    rw [hm₁']
    positivity
  have hC1 : 0 < 2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
      (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹) := by positivity
  have hC1' : 0 < 2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
      (Cρ * 0) + c₁ * (m₁' + (4 * K₀')⁻¹) := by positivity
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = min (min (1 / 2) (ν / 2)) (min ((4 * K₀)⁻¹ /
      (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
        (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹)))) ((4 * K₀')⁻¹ /
      (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
        (Cρ * 0) + c₁ * (m₁' + (4 * K₀')⁻¹))))) := ⟨_, rfl⟩
  have ht : 0 < t := by
    rw [ht_def]
    exact lt_min (lt_min (by norm_num) (half_pos hν))
      (lt_min (div_pos hK4 (by positivity)) (div_pos hK4' (by positivity)))
  have ht1 : t ≤ 1 / 2 := by
    rw [ht_def]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have htν : t ≤ ν / 2 := by
    rw [ht_def]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have htB : t ≤ (4 * K₀)⁻¹ / (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 +
      4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹))) := by
    rw [ht_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have htB' : t ≤ (4 * K₀')⁻¹ / (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 +
      4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * 0) + c₁ * (m₁' + (4 * K₀')⁻¹))) := by
    rw [ht_def]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have he₀ : (L : ℝ) * √(Fintype.card κ) * 0 *
      Real.exp (2 * ν * ((((Fintype.card ι + 1 : ℕ) : ℝ)) * L + 2 * Fintype.card ι)) *
        layerSumConst (Fintype.card ι) L ν ≤ (4 * K₀)⁻¹ := by
    rw [mul_zero, zero_mul, zero_mul]
    exact hK4.le
  have he₀' : (L : ℝ) * √(Fintype.card κ) * 0 *
      Real.exp (2 * ν * ((((Fintype.card ι + 1 : ℕ) : ℝ)) * L + 2 * Fintype.card ι)) *
        layerSumConst (Fintype.card ι) L ν ≤ (4 * K₀')⁻¹ := by
    rw [mul_zero, zero_mul, zero_mul]
    exact hK4'.le
  have hbud := conjugationBudget_le_of_le (Nat.cast_nonneg (Fintype.card ι))
    (sq_nonneg (L : ℝ)) hCρ hc₁0 le_rfl he₀ ht.le (ht1.trans (by norm_num)) hC1 htB
  have hbud' := conjugationBudget_le_of_le (Nat.cast_nonneg (Fintype.card ι))
    (sq_nonneg (L : ℝ)) hCρ hc₁0 le_rfl he₀' ht.le (ht1.trans (by norm_num)) hC1' htB'
  rw [hc₁, hm₁] at hbud
  rw [hc₁, hm₁'] at hbud'
  obtain ⟨μ, hμ_def⟩ : ∃ μ : ℝ, μ = min t (min (δ / 8) (256 * lam₀)) := ⟨_, rfl⟩
  have hμ : 0 < μ := by
    rw [hμ_def]
    exact lt_min ht (lt_min (by positivity) (by positivity))
  have hμt : μ ≤ t := by
    rw [hμ_def]
    exact min_le_left _ _
  have hμ8 : μ ≤ δ / 8 := by
    rw [hμ_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hμl : μ ≤ 256 * lam₀ := by
    rw [hμ_def]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hν' : 0 < t / 2 := half_pos ht
  have h4ν' : 0 < 4 * (t / 2) := by positivity
  have hκνpos := layerSumConst_pos (Fintype.card ι) L (by omega) hν
  have hκν'pos := layerSumConst_pos (Fintype.card ι) L (by omega) hν'
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ₁ : ℝ, δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * 0)) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * 0)))) := ⟨_, rfl⟩
  obtain ⟨δ₂, hδ₂⟩ : ∃ δ₂ : ℝ, δ₂ = 0 * √(2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
        Real.exp (ν * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2 *
        ((L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) := ⟨_, rfl⟩
  have hδ : δ₁ + δ₂ < 1 := by
    rw [hδ₁, hδ₂]
    norm_num
  have hδpos : 0 < 1 - (δ₁ + δ₂) := by linarith only [hδ]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * (((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * 0)) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2) := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    exact mul_pos two_pos (mul_pos (by positivity) (pow_pos (inv_pos.2 hδpos) 2))
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = √(2 * (1 + (0 : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((t / 2 + ν) * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + Fintype.card ι)) *
      ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) := ⟨_, rfl⟩
  have hy₀pos : 0 < y₀ := by
    rw [hy₀]
    positivity
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 2 * (4 * K₀') * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (t / 2) := ⟨_, rfl⟩
  have ha₀pos : 0 < a₀ := by
    rw [ha₀]
    positivity
  obtain ⟨tC, htC⟩ : ∃ tC : ℝ,
      tC = min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * c * (y₀ ^ 2 * a₀))) := ⟨_, rfl⟩
  have htCpos : 0 < tC := by
    rw [htC]
    exact lt_min (by positivity) (by positivity)
  obtain ⟨r₀, hr₀_def⟩ : ∃ r₀ : ℝ, r₀ = min (μ / 8) (tC / 2) := ⟨_, rfl⟩
  have hr₀ : 0 < r₀ := by
    rw [hr₀_def]
    exact lt_min (by positivity) (by positivity)
  obtain ⟨ϱ, hϱ_def⟩ : ∃ ϱ : ℝ, ϱ = max ϱ₀ (max ϱK (max ϱK' (max (1 + 16 * Fintype.card ι *
      Real.log L /
      min (min lam lam') (min lamK lamK')) (max (1 + 32 * Fintype.card ι * Real.log L / μ)
        (max (1 + 16 * Fintype.card ι * Real.log L / (4 * (t / 2)))
          (max (2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L)
            (max (2 * Fintype.card ι * ((L : ℝ) + 2) + 3)
              (max (4 * Fintype.card ι * (L : ℝ))
                (max (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L)
                  (max (1 + (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L / (tC / 2))
                    (1 + 256 * (Fintype.card ι + 1) * Real.log L / r₀))))))))))) := ⟨_, rfl⟩
  have hall : ϱ₀ ≤ ϱ ∧ ϱK ≤ ϱ ∧ ϱK' ≤ ϱ ∧
      1 + 16 * Fintype.card ι * Real.log L / min (min lam lam') (min lamK lamK') ≤ ϱ ∧
      1 + 32 * Fintype.card ι * Real.log L / μ ≤ ϱ ∧
      1 + 16 * Fintype.card ι * Real.log L / (4 * (t / 2)) ≤ ϱ ∧
      2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L ≤ ϱ ∧
      2 * Fintype.card ι * ((L : ℝ) + 2) + 3 ≤ ϱ ∧ 4 * Fintype.card ι * (L : ℝ) ≤ ϱ ∧
      2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L ≤ ϱ ∧
      1 + (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L / (tC / 2) ≤ ϱ ∧
      1 + 256 * (Fintype.card ι + 1) * Real.log L / r₀ ≤ ϱ := by
    rw [hϱ_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [le_max_iff, le_refl, true_or, or_true]
  obtain ⟨hϱ₀ϱ, hϱK1, hϱK3, hϱ₂, hϱμ32, hϱμ, hϱR, hϱ5, hϱA₂, hϱA₃, hϱθ, hϱr⟩ := hall
  have hϱA : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ := by linarith only [hϱ5]
  have hϱ₂1 : 0 < 16 * (Fintype.card ι : ℝ) * Real.log L / min (min lam lam') (min lamK lamK') :=
    div_pos (by positivity) hm
  have hθ : Real.log L / (ϱ - 1) ≤ ν :=
    (div_le_div_of_nonneg_left hlog.le (by linarith only [hϱ₂1]) (by linarith only [hϱ₂])).trans hθ₂
  have hcondν : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) :=
    hcond₂.trans (mul_le_mul_of_nonneg_left (by linarith only [hϱ₂]) (by positivity))
  have hdl : 0 ≤ Fintype.card ι * Real.log L / μ :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog.le) hμ.le
  have hϱμ16 : 1 + 16 * Fintype.card ι * Real.log L / μ ≤ ϱ := by
    have e16 : 16 * (Fintype.card ι : ℝ) * Real.log L / μ =
        16 * (Fintype.card ι * Real.log L / μ) := by ring
    have e32 : 32 * (Fintype.card ι : ℝ) * Real.log L / μ =
        32 * (Fintype.card ι * Real.log L / μ) := by ring
    rw [e16]
    rw [e32] at hϱμ32
    linarith only [hϱμ32, hdl]
  have hcond8 : 2 * Fintype.card ι * Real.log L ≤ μ / 8 / 2 * (ϱ - 1) := by
    have h1 : 32 * (Fintype.card ι : ℝ) * Real.log L / μ ≤ ϱ - 1 := by linarith only [hϱμ32]
    have h2 : 32 * (Fintype.card ι : ℝ) * Real.log L ≤ (ϱ - 1) * μ := (div_le_iff₀ hμ).1 h1
    linarith only [h2]
  obtain ⟨hθμ, hcondμ⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1' hμ hϱμ16
  have hcond' : 2 * Fintype.card ι * Real.log L ≤ t / 2 / 2 * (ϱ - 1) := by
    have h := (Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1' h4ν' hϱμ).2
    have e4 : 4 * (t / 2) / 4 / 2 = t / 2 / 2 := by ring
    rwa [e4] at h
  have hϱ1 : 0 < ϱ - 1 := by linarith only [hϱ₂, hϱ₂1]
  have hθC : |1 - (Fintype.card ι : ℝ) / 2| * (Real.log L / (ϱ - 1)) ≤ tC / 2 := by
    have hs : 0 < tC / 2 := half_pos htCpos
    have h1 : (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L ≤ tC / 2 * (ϱ - 1) := by
      have h2 := (div_le_iff₀ hs).1 (show (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L /
        (tC / 2) ≤ ϱ - 1 by linarith only [hϱθ])
      linarith only [h2]
    rw [mul_div_assoc', div_le_iff₀ hϱ1]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hlog.le).trans h1
  have hr8 : 256 * (Fintype.card ι + 1) * Real.log L ≤ (ϱ - 1) * r₀ :=
    (div_le_iff₀ hr₀).1 (by linarith only [hϱr])
  have hdlog : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog.le
  have hθH : 8 * (Real.log L / (ϱ - 1)) ≤ r₀ := by
    rw [mul_div_assoc', div_le_iff₀ hϱ1]
    linarith only [hr8, hdlog, hlog]
  have hcondH : 2 * Fintype.card ι * Real.log L ≤ r₀ / 2 / 2 * (ϱ - 1) := by
    linarith only [hr8, hlog, hdlog]
  have hθG : 8 * (Real.log L / (ϱ - 1)) ≤ r₀ / 4 := by
    rw [mul_div_assoc', div_le_iff₀ hϱ1]
    linarith only [hr8, hdlog, hlog]
  have hcondG : 2 * Fintype.card ι * Real.log L ≤ r₀ / 4 / 2 / 2 * (ϱ - 1) := by
    linarith only [hr8, hlog, hdlog]
  have h3θ : 3 * (Real.log L / (ϱ - 1)) ≤ r₀ / 64 := by
    rw [mul_div_assoc', div_le_iff₀ hϱ1]
    linarith only [hr8, hdlog, hlog]
  have h64 : 2 * Fintype.card ι * Real.log L ≤ r₀ / 64 / 2 * (ϱ - 1) := by
    linarith only [hr8, hlog, hdlog]
  obtain ⟨hgeom, hsep⟩ := isMultiscaleGeometry_const_univ_and_separated (ι := ι) hL1 hLn ϱ
  have h0 : ∀ b : (ι → ZMod (towerSize L N k)) × ι,
      euclideanField (0 : ((ι → ZMod (towerSize L N k)) × ι) × κ → ℂ) b = 0 := fun b ↦ by
    rw [euclideanField]
    exact WithLp.toLp_zero 2
  rw [htC] at hθC hr₀_def
  rw [hr₀_def] at hθH hcondH hθG hcondG h3θ h64
  have h1 : (fun l ↦ (MonoidHom.id (unitary B))
      ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) = 1 := rfl
  have hJ : ∀ l : LatticeLink (ι → ZMod (towerSize L N k)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k))) proj 1
        (fun l ↦ (MonoidHom.id (unitary B))
          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) l‖ ≤
        0 / layerScale L k (fun _ ↦ univ) l.site ^ 3 := fun l ↦ by
    rw [h1, current_one, norm_zero]
    exact div_nonneg le_rfl (pow_nonneg (layerScale_pos hL1 _).le 3)
  have hrl : min (μ / 8) (min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * c * (y₀ ^ 2 * a₀))) / 2)
      / 32 ≤ lam₀ := by
    have h := min_le_left (μ / 8)
      (min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * c * (y₀ ^ 2 * a₀))) / 2)
    linarith only [h, hμl]
  have hr32 : 0 < min (μ / 8) (min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * c * (y₀ ^ 2 * a₀))) / 2)
      / 32 := by
    rw [← hr₀_def]
    exact div_pos hr₀ (by norm_num)
  have hθz : ∀ X : ℝ, C₁ * 0 + C₂ * 0 ^ 2 * X ≤ 1 / 2 := fun X ↦ by norm_num
  refine hne ⟨_, hr32, fun c₀ ↦ ?_⟩
  have key := H N k k (fun _ ↦ univ) o hgeom le_rfl (Nat.zero_le _) h4L hN ho ho' ϱ hϱK1 hn hϱK3 hϱA
    hϱA₂ hϱA₃ hsep F hF 1 0 le_rfl hεK.le hεK'.le
    (fun p ↦ by simp [plaquetteHolonomy, squareHolonomy]) (Fintype.card ι + 1) hϱR ν hν hcondν
    ν hν hνl hνK hθ hνl' hνK' hcondν
    (levelLineSumMatrix univ o L k (fun _ ↦ univ)
      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) 0 1
    le_rfl zero_le_one
    (fun c b h ↦ levelLineSumMatrix_block_eq_zero_of_lt_dist o hgeom _ c b (by
      push_cast at h
      exact h))
    (fun c ↦ ⟨1, fun w ↦ by simp⟩) (fun c b ↦ norm_levelLineSumMatrix_block_le o _ c b) 0 0
    le_rfl isHermitian_zero
    (fun w b ↦ by
      rw [zero_mulVec, h0 b, norm_zero]
      exact mul_nonneg (div_nonneg le_rfl (sq_nonneg _))
        (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
    (by simpa using hK4.le) (by simpa using hK4'.le) t ht.le ht1 htν hbud hbud' μ hμ hμt
    (by linarith only [hμ8]) (by linarith only [hμt, htν]) hθμ hcondμ (by norm_num) hcond8 δ₁ δ₂
    hδ₁ hδ₂ hδ (t / 2) hν'
    (by linarith only []) hcond' c y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH hθG hcondG h3θ h64
    hN₁ hϱ₀ϱ hε₂.le 0 le_rfl hJ hrl c₀
  exact key.1 (hθz _)

end GaugeDefect

end LatticeGauge

/-- info:
'LatticeGauge.Multiscale.layerScale_zpow_mul_exp_le_of_add_single'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.layerScale_zpow_mul_exp_le_of_add_single

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_mulVec_le_of_entry_adjacent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_mulVec_le_of_entry_adjacent

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_conjTranspose_mulVec_le_of_entry_adjacent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_conjTranspose_mulVec_le_of_entry_adjacent

/-- info:
'LatticeGauge.Multiscale.layerScale_mul_norm_torusHessianMatrix_mul_torusDiffMatrix_apply_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.layerScale_mul_norm_torusHessianMatrix_mul_torusDiffMatrix_apply_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_mulVec_mulVec_le_of_cells_of_entry_adjacent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_mulVec_mulVec_le_of_cells_of_entry_adjacent

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_mulVec_mulVec_projection_le_of_cells_of_entry_adjacent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_mulVec_mulVec_projection_le_of_cells_of_entry_adjacent

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_gaugeDefect_zpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsUniformAveragingFrame.exists_norm_gaugeDefect_zpow_le

/-- info:
'LatticeGauge.exists_norm_gaugeDefect_zpow_le_contourFrame_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_gaugeDefect_zpow_le_contourFrame_const_univ

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_projection_conjTranspose_le_of_cells_adjacent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_projection_conjTranspose_le_of_cells_adjacent

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_gaugeDefect_conjTranspose_zpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsUniformAveragingFrame.exists_norm_gaugeDefect_conjTranspose_zpow_le

/-- info:
'LatticeGauge.exists_norm_gaugeDefect_conjTranspose_zpow_le_contourFrame_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_gaugeDefect_conjTranspose_zpow_le_contourFrame_const_univ

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_le_div_of_eq_add_of_contract'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_le_div_of_eq_add_of_contract

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_projection_conjTranspose_diff_projection_le_of_cells'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_projection_conjTranspose_diff_projection_le_of_cells

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_gaugeDefect_conjTranspose_diff_zpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_gaugeDefect_conjTranspose_diff_zpow_le

/-- info:
'LatticeGauge.exists_norm_gaugeDefect_conjTranspose_diff_zpow_le_contourFrame_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_gaugeDefect_conjTranspose_diff_zpow_le_contourFrame_const_univ

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_bondOn_mulVec_le_of_layerCorner'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_bondOn_mulVec_le_of_layerCorner

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_projection_conjTranspose_diff_sub_le_of_cells'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_projection_conjTranspose_diff_sub_le_of_cells

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_gaugeDefect_sub_zpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsUniformAveragingFrame.exists_norm_gaugeDefect_sub_zpow_le

/-- info:
'LatticeGauge.exists_norm_gaugeDefect_sub_zpow_le_contourFrame_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_gaugeDefect_sub_zpow_le_contourFrame_const_univ

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsUniformAveragingFrame.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub

/-- info:
'LatticeGauge.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_contourFrame_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_contourFrame_const_univ

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_gaugeDefect_sub_zpow_le_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsUniformAveragingFrame.exists_norm_gaugeDefect_sub_zpow_le_of_rows

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_rows

/-- info:
'LatticeGauge.exists_norm_gaugeDefect_sub_zpow_le_of_rows_contourFrame_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_gaugeDefect_sub_zpow_le_of_rows_contourFrame_const_univ

/-- info:
'LatticeGauge.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_rows_contourFrame_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_rows_contourFrame_const_univ
