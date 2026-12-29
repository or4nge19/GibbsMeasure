/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowCovariance
public import GibbsMeasure.Model.LatticeGauge.MultiscaleConstrainedMinimizerPointwise

/-!
# Pointwise kernels of the Green operator of the `1`-forms for a class of rows

On the torus `(ℤ/n)^ι` with a multiscale geometry, the pointwise bounds of a matrix on the colour
`1`-forms on the sources of one cell (for the Green operator `G = (G⁻¹(Q) + E)⁻¹` of a class of
rows `Q` and a Hermitian local part `E`:
`IsUniformAveragingFrame.exists_pointwise_inv_add_le_of_rows`) are summed over the cells.

* `layerScale_zpow_le_mul_exp_layerDist`: `ℓ(y)^p ≤ L^{|p|} ℓ(x)^p e^{|p| θ D(x, y)}` for every
  integer `p`, `θ = log L / (ϱ - 1)`.
* `norm_euclideanField_mulVec_le_of_cells_zpow`: the cell summation with scale weights: pointwise
  value and covariant gradient bounds of a matrix `A` on the sources of one cell give, for a
  source bounded by `B ℓ(z)^p e^{-r₁ D(r(z), c)}` (any integer `p`), the bounds
  `C L^{|p|} K B ℓ(x)^{p+2} e^{-r₂ D(r(x), c)}` and `… ℓ(x)^{p+1} …` (`norm_le_of_cells`).
* `norm_euclideanField_conjTranspose_mulVec_le_of_block`: a column of `Qᴴ` on one coarse label is
  bounded by the colour block of `Q`.
* `norm_euclideanField_mul_rowMean_mulVec_le_of_cells`: the density endpoints of `G Q_meanᴴ`,
  `Q_mean = m^{-d-1} Q`, for rows reading the ball of radius `R m_u` of their corners with colour
  blocks at most `K_Q m_u`, from the bounds of `G` on the sources of one cell.
* `norm_euclideanField_constrainedMinimizer_mul_mulVec_le_of_covariant_bounds`: for any `G` and any
  rows `Q`, the value and covariant gradient of the density kernel `H m` of the constrained
  minimiser `H = G Qᴴ (Q G Qᴴ)⁻¹` from those of `G Q_meanᴴ` and the blocks of `m (Q G Qᴴ)⁻¹ m`
  (`norm_le_of_density_mulVec_inv_lineCovariance`; the same convolution as the flat
  `norm_euclideanField_constrainedMinimizer_mul_mulVec_le_of_bounds`, there at the line sums with
  plain differences).
* `norm_toLp_rows_mulVec_le_of_decay`: the rows of `Q` (ball `R m_w`, blocks `K_Q m_w`) on a field
  bounded by `A ℓ(b)² e^{-δ D(r(b), c)}`: `‖(Q v)_w‖ ≤ d (2R + 1)^d K_Q L² e^{δ R_D} A m_w^{d+3}
  e^{-δ D(a_w, c)}` (`SimpleGraph.card_filter_dist_le_addCayley` for the bonds read by a row).
* `norm_le_of_density_mulVec_diagonal_inv_of_decay` (bookkeeping `le_of_correction_chain`): the
  read-out at one point of `H m` on `m⁻¹ B` for a coarse field `B` with
  `‖B(u)‖ ≤ P m_u^{d+3} e^{-ρ D(a_u, c)}`: `A P L² (2 d κ_{s/2}) w ℓ(y)² e^{-(s/4) D(y, c)}`.
* `norm_euclideanField_one_sub_mul_mul_mulVec_le_of_cells`: the constrained Green operator
  `G̃ = (1 - H Q) G` on the sources of one cell, from the one-cell bounds of `G`, the rows of `Q`
  and the density kernel `H m`: the one-cell bounds of `G` with the constant
  `C_G + C_H A_Q C_G L² (2 d κ_{σ/2})` and the rate `σ/4`.
* `norm_euclideanField_one_sub_constrainedMinimizer_mul_mulVec_le_of_cells`: the same for the
  constrained minimiser `H = G Qᴴ (Q G Qᴴ)⁻¹`, from the one-cell bounds of `G` and the blocks of
  `m (Q G Qᴴ)⁻¹ m` (the columns of `G Q_meanᴴ`, the density kernel of `H`, the correction).
* `IsUniformAveragingFrame.exists_norm_euclideanField_inv_mul_rowMean_mulVec_le_of_rows`: the
  class instance of the columns of `G Q_meanᴴ` for `G = (G⁻¹(Q) + E)⁻¹` (the frame-class theorem
  `IsUniformAveragingFrame.exists_pointwise_inv_add_le_of_rows` and the cell summation at the
  output rate `μ/8`);
  `exists_norm_euclideanField_inv_mul_rowMean_mulVec_le_of_rows_contourFrame_const_univ`: its
  hypotheses hold jointly at the print's frame, the constant domains, the trivial field,
  `Q(1)` and `E = 0`.
* `IsUniformAveragingFrame.exists_norm_constrainedMinimizer_mul_mulVec_le_of_rows`: the class
  instance of the value and covariant gradient of the density kernel `H m` of the constrained
  minimiser for `G = (G⁻¹(Q) + E)⁻¹`, combining the class instance above with the kernel form of
  the coarse inverse
  (`IsUniformAveragingFrame.exists_blockNorm_scale_inv_lineCovariance_scale_le_of_rows`) through the
  convolution; `exists_norm_constrainedMinimizer_mul_mulVec_le_of_rows_contourFrame_const_univ`: its
  hypotheses hold jointly at the same data (one rate and one budget rate for both constant sets,
  `N ≥ 12 L + 2`).
* `IsUniformAveragingFrame.exists_norm_constrainedGreen_mulVec_le_of_rows`: the class instance of
  the one-cell bounds of `G` and of `G̃ = (1 - H Q) G` for `G = (G⁻¹(Q) + E)⁻¹` and the
  constrained minimiser `H` (the frame-class theorem of `G`, the density kernel of `H` and
  `norm_euclideanField_one_sub_constrainedMinimizer_mul_mulVec_le_of_cells`);
  `exists_norm_constrainedGreen_mulVec_le_of_rows_contourFrame_const_univ`: its hypotheses hold
  jointly at the same data, with a larger separation.
* `IsUniformAveragingFrame.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows`: the
  weighted forms `G, G̃ : X_p → X_{p+2}`, `|p| ≤ 3`, at the class (the one-cell bounds of `G`
  and `G̃` and `norm_euclideanField_mulVec_le_of_cells_zpow`);
  `exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows_contourFrame_const_univ`: its
  hypotheses hold jointly at the same data, with a larger separation.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

attribute [local instance] instDecidableEqLevelBondRows

omit [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- **Integer powers of the scales of two sites**: on a multiscale geometry separated at `ϱ > 1`,
`ℓ(y)^p ≤ L^{|p|} ℓ(x)^p e^{|p| θ D(x, y)}`, `θ = log L / (ϱ - 1)`, for every integer `p`
(`layerScale_le_mul_exp_layerDist` from `x` to `y` for `p ≥ 0`, from `y` to `x` for `p < 0`). -/
theorem layerScale_zpow_le_mul_exp_layerDist (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (p : ℤ) (x y : ι → ZMod n) :
    layerScale L k Ω y ^ p ≤ (L : ℝ) ^ p.natAbs * layerScale L k Ω x ^ p *
      Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) * layerDist 𝕋 (L : ℝ) k Ω x y) := by
  have hL1 : 1 ≤ L := hgeom.one_le
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hx := layerScale_pos (k := k) (Ω := Ω) hL1 x
  have hy := layerScale_pos (k := k) (Ω := Ω) hL1 y
  have h1 : layerScale L k Ω y ≤ L * layerScale L k Ω x *
      Real.exp (Real.log L / (ϱ - 1) * layerDist 𝕋 (L : ℝ) k Ω x y) :=
    layerScale_le_mul_exp_layerDist hL1 hϱ hgeom.nested hsep x y
  have h2 : layerScale L k Ω x ≤ L * layerScale L k Ω y *
      Real.exp (Real.log L / (ϱ - 1) * layerDist 𝕋 (L : ℝ) k Ω x y) := by
    have h := layerScale_le_mul_exp_layerDist hL1 hϱ hgeom.nested hsep y x
    rwa [layerDist_comm hL0 y x] at h
  have hexp : ∀ m : ℕ, Real.exp (Real.log L / (ϱ - 1) * layerDist 𝕋 (L : ℝ) k Ω x y) ^ m =
      Real.exp (m * (Real.log L / (ϱ - 1)) * layerDist 𝕋 (L : ℝ) k Ω x y) := fun m ↦ by
    rw [← Real.exp_nat_mul, mul_assoc]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg p
  · rw [Int.natAbs_natCast, _root_.zpow_natCast, _root_.zpow_natCast, ← hexp m, ← mul_pow,
      ← mul_pow]
    exact pow_le_pow_left₀ hy.le h1 m
  · rw [Int.natAbs_neg, Int.natAbs_natCast, _root_.zpow_neg, _root_.zpow_neg,
      _root_.zpow_natCast, _root_.zpow_natCast, ← hexp m]
    have h3 : layerScale L k Ω x ^ m ≤ layerScale L k Ω y ^ m * ((L : ℝ) ^ m *
        Real.exp (Real.log L / (ϱ - 1) * layerDist 𝕋 (L : ℝ) k Ω x y) ^ m) := by
      rw [← mul_pow, ← mul_pow]
      exact (pow_le_pow_left₀ hx.le h2 m).trans_eq (by ring)
    rw [show (L : ℝ) ^ m * (layerScale L k Ω x ^ m)⁻¹ *
        Real.exp (Real.log L / (ϱ - 1) * layerDist 𝕋 (L : ℝ) k Ω x y) ^ m =
        (L : ℝ) ^ m * Real.exp (Real.log L / (ϱ - 1) * layerDist 𝕋 (L : ℝ) k Ω x y) ^ m /
          layerScale L k Ω x ^ m by ring,
      le_div_iff₀ (pow_pos hx m), inv_mul_le_iff₀ (pow_pos hy m)]
    exact h3


/-- **The cell summation of the pointwise bounds of a matrix on the `1`-forms, with scale weights**
(the step from the sources of one cell to the weighted spaces `X_p → X^S_{p+2}`): if a matrix `A`
on the colour `1`-forms of the torus sends every source on the cell of a corner `c'` with colour
vectors of norm at most `M` to a field with value at most `C M ℓ(x)² e^{-δ D(r(x), c')}` and
covariant gradient (of each component, at the field `U`) at most `C M ℓ(x) e^{-δ D(r(x), c')}`,
then a source with `‖f(z, ν)‖ ≤ B ℓ(z)^p e^{-r₁ D(r(z), c)}`, for any
integer `p`, is sent to a field with value at most `C L^{|p|} K B ℓ(x)^{p+2} e^{-r₂ D(r(x), c)}` and
covariant gradient at most `C L^{|p|} K B ℓ(x)^{p+1} e^{-r₂ D(r(x), c)}`, for every output rate
`0 ≤ r₂ ≤ r₁` with `∑_{corners c'} e^{-(δ - |p| θ - r₂) D(y, c')} ≤ K` at every `y`,
`θ = log L / (ϱ - 1)`: `norm_le_of_cells` after the weight `ℓ^p` of the source is moved into the
cell bound, the scale of the cell compared with the scale of the output point
(`layerScale_zpow_le_mul_exp_layerDist`). -/
theorem norm_euclideanField_mulVec_le_of_cells_zpow (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (A : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn (univ : Finset (ι → ZMod n)) κ)
      ℂ) {C δ : ℝ}
    (hA : ∀ c' : ι → ZMod n, layerCorner L k Ω c' = c' →
      ∀ f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c') → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod n) (ν' : ι),
      ‖euclideanField (fun b ↦ (A *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        C * M₀ * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix U *ᵥ
          fun s ↦ (A *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        C * M₀ * layerScale L k Ω x *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')))
    (p : ℤ) {r₁ r₂ K : ℝ} (hr₂ : 0 ≤ r₂) (hr : r₂ ≤ r₁)
    (hκ : ∀ y : ι → ZMod n,
      ∑ c' ∈ univ.filter (fun c' : ι → ZMod n ↦ layerCorner L k Ω c' = c'),
        Real.exp (-((δ - p.natAbs * (Real.log L / (ϱ - 1)) - r₂) *
          layerDist 𝕋 (L : ℝ) k Ω y c')) ≤ K)
    (c : ι → ZMod n) (f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) {B : ℝ}
    (hf : ∀ (z : ι → ZMod n) (ν : ι),
      ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
        B * layerScale L k Ω z ^ p *
          Real.exp (-(r₁ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (x : ι → ZMod n) (ν' : ι) :
    ‖euclideanField (fun b ↦ (A *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
      C * (L : ℝ) ^ p.natAbs * K * B * layerScale L k Ω x ^ (p + 2) *
        Real.exp (-(r₂ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
    ∀ μ' : ι, ‖euclideanField (torusDiffMatrix U *ᵥ
        fun s ↦ (A *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
      C * (L : ℝ) ^ p.natAbs * K * B * layerScale L k Ω x ^ (p + 1) *
        Real.exp (-(r₂ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  have hL1 : 1 ≤ L := hgeom.one_le
  have hℓ : ∀ z, 0 < layerScale L k Ω z := fun z ↦ layerScale_pos hL1 z
  have hℓp : ∀ z, 0 < layerScale L k Ω z ^ p := fun z ↦ zpow_pos (hℓ z) p
  -- the constant is nonnegative: the bound at the zero source on the cell of the corner of `x`
  have hC : 0 ≤ C := by
    have hc0 : layerCorner L k Ω (layerCorner L k Ω x) = layerCorner L k Ω x :=
      layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block x
    have hz : ∀ q : (ι → ZMod n) × ι, ‖euclideanField (fun b ↦
        (0 : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) ⟨b, Or.inl (mem_univ _)⟩) q‖ ≤ 1 :=
      fun q ↦ by
        have e : euclideanField (fun b ↦
            (0 : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) ⟨b, Or.inl (mem_univ _)⟩) q = 0 := by
          rw [euclideanField]
          exact WithLp.toLp_zero 2
        rw [e, _root_.norm_zero]
        exact zero_le_one
    have h := (hA (layerCorner L k Ω x) hc0 0 (fun i hi ↦ (hi rfl).elim) 1 hz x ν').1
    rw [mulVec_zero, mul_one] at h
    have h0 := (norm_nonneg _).trans h
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left h0 (Real.exp_pos _))
      (pow_pos (hℓ x) 2)
  have hcp : 0 ≤ C * (L : ℝ) ^ p.natAbs := mul_nonneg hC (pow_nonneg (Nat.cast_nonneg L) _)
  -- the scale of a cell against the scale of the output point
  have hcell : ∀ c' : ι → ZMod n, layerScale L k Ω c' ^ p ≤
      (L : ℝ) ^ p.natAbs * layerScale L k Ω x ^ p *
        Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) *
          layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c') := fun c' ↦ by
    have h := layerScale_zpow_le_mul_exp_layerDist hgeom hϱ hsep p (layerCorner L k Ω x) c'
    rwa [layerScale_layerCorner hgeom x] at h
  have hexpc : ∀ c' : ι → ZMod n,
      Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) *
          layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c') *
        Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) =
      Real.exp (-((δ - p.natAbs * (Real.log L / (ϱ - 1))) *
        layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) := fun c' ↦ by
    rw [← Real.exp_add]
    congr 1
    ring
  -- the weighted sources
  let W : ((ι → ZMod n) → ι → 𝔼) → BondOn (univ : Finset (ι → ZMod n)) κ → ℂ :=
    fun g i ↦ ((layerScale L k Ω i.1.1.1 ^ p : ℝ) : ℂ) * g i.1.1.1 i.1.1.2 i.1.2
  have hWadd : ∀ g h : (ι → ZMod n) → ι → 𝔼, W (g + h) = W g + W h := fun g h ↦ by
    funext i
    exact mul_add _ _ _
  have hWsupp : ∀ (c' : ι → ZMod n) (g : (ι → ZMod n) → ι → 𝔼),
      (∀ z, g z ≠ 0 → layerCorner L k Ω z = c') →
      ∀ i, W g i ≠ 0 → layerCorner L k Ω i.1.1.1 = c' := by
    intro c' g hg i hi
    refine hg i.1.1.1 fun h0 ↦ hi ?_
    change ((layerScale L k Ω i.1.1.1 ^ p : ℝ) : ℂ) * g i.1.1.1 i.1.1.2 i.1.2 = 0
    rw [h0]
    simp
  have hWbound : ∀ (c' : ι → ZMod n) (g : (ι → ZMod n) → ι → 𝔼) (M : ℝ),
      (∀ z, g z ≠ 0 → layerCorner L k Ω z = c') → (∀ z, ‖g z‖ ≤ M) →
      ∀ q : (ι → ZMod n) × ι,
        ‖euclideanField (fun b ↦ W g ⟨b, Or.inl (mem_univ _)⟩) q‖ ≤
          layerScale L k Ω c' ^ p * M := by
    intro c' g M hg hgM q
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hgM q.1)
    have he : euclideanField (fun b ↦ W g ⟨b, Or.inl (mem_univ _)⟩) q =
        ((layerScale L k Ω q.1 ^ p : ℝ) : ℂ) • g q.1 q.2 := by
      ext i
      rfl
    rw [he, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hℓp q.1).le]
    by_cases hq : layerCorner L k Ω q.1 = c'
    · have hs : layerScale L k Ω q.1 = layerScale L k Ω c' := by
        rw [← hq, layerScale_layerCorner hgeom]
      rw [hs]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (g q.1) q.2).trans (hgM q.1))
        (hℓp c').le
    · have h0 : g q.1 = 0 := by
        by_contra h
        exact hq (hg q.1 h)
      rw [h0, Pi.zero_apply, _root_.norm_zero, mul_zero]
      exact mul_nonneg (hℓp c').le hM0
  -- the source with the weight removed
  have hB0 : 0 ≤ B := by
    have h := (norm_nonneg _).trans (hf x ν')
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left h (Real.exp_pos _)) (hℓp x)
  let F : (ι → ZMod n) → ι → 𝔼 := fun z ν ↦ (((layerScale L k Ω z ^ p)⁻¹ : ℝ) : ℂ) •
    euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (z, ν)
  have hWF : W F = f := by
    funext i
    change ((layerScale L k Ω i.1.1.1 ^ p : ℝ) : ℂ) *
      ((((layerScale L k Ω i.1.1.1 ^ p)⁻¹ : ℝ) : ℂ) * f i) = f i
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (hℓp _).ne', Complex.ofReal_one,
      one_mul]
  have hF : ∀ z, ‖F z‖ ≤
      B * Real.exp (-(r₁ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro z
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hB0 (Real.exp_pos _).le)).2 fun ν ↦ ?_
    have hz := hℓp z
    change ‖(((layerScale L k Ω z ^ p)⁻¹ : ℝ) : ℂ) •
      euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (z, ν)‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hz.le)]
    refine (mul_le_mul_of_nonneg_left (hf z ν) (inv_nonneg.2 hz.le)).trans_eq ?_
    rw [mul_comm B, mul_assoc, inv_mul_cancel_left₀ hz.ne']
  refine ⟨?_, fun μ' ↦ ?_⟩
  · -- the value
    let Ψ : ((ι → ZMod n) → ι → 𝔼) →+ 𝔼 := AddMonoidHom.mk'
      (fun g ↦ euclideanField (fun b ↦ (A *ᵥ W g) ⟨b, Or.inl (mem_univ _)⟩) (x, ν'))
      (fun g h ↦ by
        rw [hWadd, mulVec_add]
        rfl)
    have hK : ∀ c', layerCorner L k Ω c' = c' → ∀ (g : (ι → ZMod n) → ι → 𝔼) (M : ℝ),
        (∀ z, g z ≠ 0 → layerCorner L k Ω z = c') → (∀ z, ‖g z‖ ≤ M) →
        ‖Ψ g‖ ≤ C * (L : ℝ) ^ p.natAbs *
          (layerScale L k Ω x ^ p * layerScale L k Ω x ^ 2) *
          Real.exp (-((δ - p.natAbs * (Real.log L / (ϱ - 1))) *
            layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M := by
      intro c' hc' g M hg hgM
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hgM c')
      have h1 := (hA c' hc' (W g) (hWsupp c' g hg) (layerScale L k Ω c' ^ p * M)
        (hWbound c' g M hg hgM) x ν').1
      calc ‖Ψ g‖ ≤ C * (layerScale L k Ω c' ^ p * M) * layerScale L k Ω x ^ 2 *
            Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) := h1
        _ ≤ C * (((L : ℝ) ^ p.natAbs * layerScale L k Ω x ^ p *
              Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) *
                layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M) *
            layerScale L k Ω x ^ 2 *
            Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hcell c') hM0) hC) (sq_nonneg _)) (Real.exp_pos _).le
        _ = _ := by
          rw [← hexpc c']
          ring
    have hval := norm_le_of_cells hgeom Ψ (mul_pos (hℓp x) (pow_pos (hℓ x) 2)).le hcp hK hr₂ hr
      (hκ _) c hF
    have hΨF : Ψ F = euclideanField (fun b ↦ (A *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν') := by
      change euclideanField (fun b ↦ (A *ᵥ W F) ⟨b, Or.inl (mem_univ _)⟩) (x, ν') = _
      rw [hWF]
    rw [hΨF] at hval
    rw [zpow_add₀ (hℓ x).ne', zpow_two, ← sq]
    exact hval.trans_eq (by ring)
  · -- the covariant gradient
    let Ψ : ((ι → ZMod n) → ι → 𝔼) →+ 𝔼 := AddMonoidHom.mk'
      (fun g ↦ euclideanField (torusDiffMatrix U *ᵥ
        fun s ↦ (A *ᵥ W g) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ'))
      (fun g h ↦ by
        have e : (fun s : (ι → ZMod n) × κ ↦
            (A *ᵥ W (g + h)) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) =
            (fun s ↦ (A *ᵥ W g) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) +
              (fun s ↦ (A *ᵥ W h) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) := by
          rw [hWadd, mulVec_add]
          rfl
        rw [e, mulVec_add, euclideanField_add])
    have hK : ∀ c', layerCorner L k Ω c' = c' → ∀ (g : (ι → ZMod n) → ι → 𝔼) (M : ℝ),
        (∀ z, g z ≠ 0 → layerCorner L k Ω z = c') → (∀ z, ‖g z‖ ≤ M) →
        ‖Ψ g‖ ≤ C * (L : ℝ) ^ p.natAbs *
          (layerScale L k Ω x ^ p * layerScale L k Ω x) *
          Real.exp (-((δ - p.natAbs * (Real.log L / (ϱ - 1))) *
            layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M := by
      intro c' hc' g M hg hgM
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hgM c')
      have h1 := (hA c' hc' (W g) (hWsupp c' g hg) (layerScale L k Ω c' ^ p * M)
        (hWbound c' g M hg hgM) x ν').2 μ'
      calc ‖Ψ g‖ ≤ C * (layerScale L k Ω c' ^ p * M) * layerScale L k Ω x *
            Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) := h1
        _ ≤ C * (((L : ℝ) ^ p.natAbs * layerScale L k Ω x ^ p *
              Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) *
                layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M) *
            layerScale L k Ω x *
            Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hcell c') hM0) hC) (hℓ x).le) (Real.exp_pos _).le
        _ = _ := by
          rw [← hexpc c']
          ring
    have hgrad := norm_le_of_cells hgeom Ψ (mul_pos (hℓp x) (hℓ x)).le hcp hK hr₂ hr
      (hκ _) c hF
    have hΨF : Ψ F = euclideanField (torusDiffMatrix U *ᵥ
        fun s ↦ (A *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ') := by
      change euclideanField (torusDiffMatrix U *ᵥ
        fun s ↦ (A *ᵥ W F) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ') = _
      rw [hWF]
    rw [hΨF] at hgrad
    rw [zpow_add₀ (hℓ x).ne', zpow_one]
    exact hgrad.trans_eq (by ring)

omit [Fintype ι] [LinearOrder ι] [NeZero n] in
/-- **A column of a matrix with bounded colour blocks**: if `g` lives on the rows of the coarse
label `c` and the colour block of `Q` at `c` and the bond `p` has norm at most `K`, then the colour
vector of `Qᴴ g` at `p` has norm at most `K ‖g‖` (`Matrix.sum_norm_mulVec_sq_le` for the conjugate
transpose of the block). -/
theorem norm_euclideanField_conjTranspose_mulVec_le_of_block {R : Type*} [Fintype R]
    (Q : Matrix (R × κ) (((ι → ZMod n) × ι) × κ) ℂ) (c : R) {g : R × κ → ℂ}
    (hg : ∀ r, g r ≠ 0 → r.1 = c) (p : (ι → ZMod n) × ι) {K : ℝ}
    (hK : ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (p, i'))‖ ≤ K) :
    ‖euclideanField (Qᴴ *ᵥ g) p‖ ≤ K * √(∑ r, ‖g r‖ ^ 2) := by
  classical
  have hg' : ∀ r' : R, r' ≠ c → ∀ i, g (r', i) = 0 := fun r' hr i ↦ by
    by_contra h
    exact hr (hg (r', i) h)
  have hcomp : ∀ i', (Qᴴ *ᵥ g) (p, i') =
      ((Matrix.of fun i i' : κ ↦ Q (c, i) (p, i'))ᴴ *ᵥ fun i ↦ g (c, i)) i' := fun i' ↦ by
    simp only [mulVec, dotProduct, conjTranspose_apply, of_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single c (fun r' _ hr ↦ by simp [hg' r' hr])
      (fun h ↦ absurd (mem_univ c) h)]
  have h2 : ∑ r, ‖g r‖ ^ 2 = ∑ i, ‖g (c, i)‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single c (fun r' _ hr ↦ by simp [hg' r' hr])
      (fun h ↦ absurd (mem_univ c) h)]
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  have hsq : ‖euclideanField (Qᴴ *ᵥ g) p‖ ^ 2 ≤ (K * √(∑ r, ‖g r‖ ^ 2)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have h1 := sum_norm_mulVec_sq_le (Matrix.of fun i i' : κ ↦ Q (c, i) (p, i'))ᴴ
      (fun i ↦ g (c, i))
    rw [l2_opNorm_conjTranspose] at h1
    calc ∑ i', ‖euclideanField (Qᴴ *ᵥ g) p i'‖ ^ 2 =
          ∑ i', ‖((Matrix.of fun i i' : κ ↦ Q (c, i) (p, i'))ᴴ *ᵥ fun i ↦ g (c, i)) i'‖ ^ 2 :=
        sum_congr rfl fun i' _ ↦ by rw [← hcomp i']; rfl
      _ ≤ ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (p, i'))‖ ^ 2 * ∑ i, ‖g (c, i)‖ ^ 2 := h1
      _ ≤ K ^ 2 * ∑ r, ‖g r‖ ^ 2 := by
        rw [h2]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hK 2)
          (sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg hK0 (Real.sqrt_nonneg _)) two_ne_zero).1 hsq

/-- **The density endpoints of `G Q_meanᴴ` for a class of rows** (reduction of the column bound
`|G Qᴴ e_{u,i}|(x) ≤ g₁ m_u ℓ(x)² e^{-r D}` for a class of rows at a background, in the mean-volume
normalisation, to the pointwise bounds of `G` on the sources of one cell): on a
multiscale geometry separated at `ϱ > 1` with `2 (R + 1) L ≤ ϱ`, let the rows `u` of `Q` read only
the bonds within graph distance `R m_u` of their corners and have colour blocks at most `K_Q m_u`,
`m_u = L^{j(u)}`, `Q_mean = m^{-d-1} Q`, and let a matrix `A` on the colour `1`-forms have the
pointwise value and covariant gradient bounds of `norm_euclideanField_mulVec_le_of_cells_zpow` on
the sources of one cell (constant `C`, rate `δ`). Then for a rate `0 ≤ r` with
`∑_{corners c'} e^{-(δ - r) D(y, c')} ≤ K` and every `g` living on one coarse bond `u`, the field
`A Q_meanᴴ g` has value at most `C K K_Q e^{r R_D} ℓ(x)² m_u^{-d} e^{-r D(r(x), a_u)} ‖g‖` and
covariant gradient at most the same with `ℓ(x)` in the place of `ℓ(x)²`, `R_D = (R + 1) L + d`,
`a_u` the anchor of `u`: the colour vectors of `Q_meanᴴ g` are at most `K_Q m_u^{-d} ‖g‖` and
vanish off the ball of the row (`norm_euclideanField_conjTranspose_mulVec_le_of_block`,
`layerScale_le_and_layerDist_anchor_layerCorner_le_of_dist_le`), then the cell summation at
`p = 0`. -/
theorem norm_euclideanField_mul_rowMean_mulVec_le_of_cells (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {R : ℕ} (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (A : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn (univ : Finset (ι → ZMod n)) κ)
      ℂ) {C δ : ℝ}
    (hA : ∀ c' : ι → ZMod n, layerCorner L k Ω c' = c' →
      ∀ f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c') → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod n) (ν' : ι),
      ‖euclideanField (fun b ↦ (A *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        C * M₀ * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix U *ᵥ
          fun s ↦ (A *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        C * M₀ * layerScale L k Ω x *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')))
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    {KQ : ℝ} (hKQ : 0 ≤ KQ)
    (hB1 : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (b : (ι → ZMod n) × ι),
      (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((𝕋).dist b.1 c.1.1.2 : ℝ) →
        (Matrix.of fun i i' : κ ↦ Q (c, i) (b, i')) = 0)
    (hB2b : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (b : (ι → ZMod n) × ι),
      ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (b, i'))‖ ≤ KQ * (L : ℝ) ^ (c.1.1.1 : ℕ))
    {r K : ℝ} (hr : 0 ≤ r)
    (hκ : ∀ y : ι → ZMod n,
      ∑ c' ∈ univ.filter (fun c' : ι → ZMod n ↦ layerCorner L k Ω c' = c'),
        Real.exp (-((δ - r) * layerDist 𝕋 (L : ℝ) k Ω y c')) ≤ K)
    (u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
    {g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ} (hg : ∀ r', g r' ≠ 0 → r'.1 = u)
    (x : ι → ZMod n) (ν' : ι) :
    ‖euclideanField (fun b ↦ ((A * ((diagonal (fun r' : LevelBond univ L k Ω × κ ↦
        (((((L : ℝ) ^ (r'.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) * Q).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ) *ᵥ g)
        ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
      C * K * (KQ * Real.exp (r * (((R : ℝ) + 1) * L + Fintype.card ι))) *
        layerScale L k Ω x ^ 2 * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
            else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) *
        √(∑ r', ‖g r'‖ ^ 2) ∧
    ∀ μ' : ι, ‖euclideanField (torusDiffMatrix U *ᵥ
        fun s ↦ ((A * ((diagonal (fun r' : LevelBond univ L k Ω × κ ↦
          (((((L : ℝ) ^ (r'.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) * Q).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ) *ᵥ g)
          ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
      C * K * (KQ * Real.exp (r * (((R : ℝ) + 1) * L + Fintype.card ι))) *
        layerScale L k Ω x * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
            else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) *
        √(∑ r', ‖g r'‖ ^ 2) := by
  have hL1 : 1 ≤ L := hgeom.one_le
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hm : (0 : ℝ) < (L : ℝ) ^ (u.1.1.1 : ℕ) := pow_pos (by exact_mod_cast hL1) _
  have hG0 : 0 ≤ √(∑ r', ‖g r'‖ ^ 2) := Real.sqrt_nonneg _
  -- the mean-volume normalisation on one coarse bond
  have hdg : diagonal (fun r' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      (((((L : ℝ) ^ (r'.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *ᵥ g =
      (((((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ) • g := by
    funext r'
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hr' : g r' = 0
    · simp [hr']
    · rw [hg r' hr']
  have hQm : ∀ q : (ι → ZMod n) × ι,
      euclideanField ((diagonal (fun r' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (((((L : ℝ) ^ (r'.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) * Q)ᴴ *ᵥ g) q =
      (((((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ) •
        euclideanField (Qᴴ *ᵥ g) q := by
    intro q
    rw [conjTranspose_lineMean_eq, ← mulVec_mulVec, hdg, mulVec_smul]
    ext i
    simp [euclideanField]
  -- the column of `Qᴴ` on the ball of the row
  have hcol : ∀ q : (ι → ZMod n) × ι, ‖euclideanField (Qᴴ *ᵥ g) q‖ ≤
      KQ * (L : ℝ) ^ (u.1.1.1 : ℕ) * Real.exp (r * (((R : ℝ) + 1) * L + Fintype.card ι)) *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω q.1)
          (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
            else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) *
        √(∑ r', ‖g r'‖ ^ 2) := by
    intro q
    have hpos : 0 ≤ KQ * (L : ℝ) ^ (u.1.1.1 : ℕ) := mul_nonneg hKQ hm.le
    by_cases hq : (R : ℝ) * (L : ℝ) ^ (u.1.1.1 : ℕ) < ((𝕋).dist q.1 u.1.1.2 : ℝ)
    · have h0 := norm_euclideanField_conjTranspose_mulVec_le_of_block Q u hg q (K := 0)
        (le_of_eq (by rw [hB1 u q hq, _root_.norm_zero]))
      rw [zero_mul] at h0
      exact h0.trans (mul_nonneg (mul_nonneg (mul_nonneg hpos (Real.exp_pos _).le)
        (Real.exp_pos _).le) hG0)
    · have hgeo := (layerScale_le_and_layerDist_anchor_layerCorner_le_of_dist_le hgeom hsep hR u
        (not_lt.1 hq)).2
      rw [layerDist_comm hL0] at hgeo
      have h1 := norm_euclideanField_conjTranspose_mulVec_le_of_block Q u hg q (hB2b u q)
      have he : 1 ≤ Real.exp (r * (((R : ℝ) + 1) * L + Fintype.card ι)) *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω q.1)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have := mul_le_mul_of_nonneg_left hgeo hr
        linarith
      calc ‖euclideanField (Qᴴ *ᵥ g) q‖
          ≤ KQ * (L : ℝ) ^ (u.1.1.1 : ℕ) * √(∑ r', ‖g r'‖ ^ 2) := h1
        _ ≤ KQ * (L : ℝ) ^ (u.1.1.1 : ℕ) * √(∑ r', ‖g r'‖ ^ 2) *
            (Real.exp (r * (((R : ℝ) + 1) * L + Fintype.card ι)) *
              Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω q.1)
                (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
                  else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n))))) :=
          le_mul_of_one_le_right (mul_nonneg hpos hG0) he
        _ = _ := by ring
  -- the source of the cell summation
  have hkey : (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ *
      (L : ℝ) ^ (u.1.1.1 : ℕ) = (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ := by
    rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hm.ne', mul_one]
  have hsrc : ∀ (z : ι → ZMod n) (ν : ι),
      ‖euclideanField (fun b ↦ ((((diagonal (fun r' : LevelBond univ L k Ω × κ ↦
          (((((L : ℝ) ^ (r'.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) * Q).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ) *ᵥ g)
          ⟨b, Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
        KQ * Real.exp (r * (((R : ℝ) + 1) * L + Fintype.card ι)) *
          (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * √(∑ r', ‖g r'‖ ^ 2) *
          layerScale L k Ω z ^ (0 : ℤ) *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) := by
    intro z ν
    rw [zpow_zero, mul_one]
    change ‖euclideanField ((diagonal (fun r' : LevelBond univ L k Ω × κ ↦
        (((((L : ℝ) ^ (r'.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) * Q)ᴴ *ᵥ g)
      (z, ν)‖ ≤ _
    rw [hQm (z, ν), norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (hcol (z, ν)) (by positivity)).trans_eq ?_
    calc (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ *
          (KQ * (L : ℝ) ^ (u.1.1.1 : ℕ) * Real.exp (r * (((R : ℝ) + 1) * L + Fintype.card ι)) *
            Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z)
              (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
                else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) *
            √(∑ r', ‖g r'‖ ^ 2))
        = KQ * Real.exp (r * (((R : ℝ) + 1) * L + Fintype.card ι)) *
            ((((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ *
              (L : ℝ) ^ (u.1.1.1 : ℕ)) * √(∑ r', ‖g r'‖ ^ 2) *
            Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z)
              (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
                else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) := by
          ring
      _ = _ := by rw [hkey]
  have hmain := norm_euclideanField_mulVec_le_of_cells_zpow hgeom hϱ hsep U A hA 0 hr le_rfl
    (fun y ↦ by simpa only [Int.natAbs_zero, Nat.cast_zero, zero_mul, sub_zero] using hκ y)
    _ _ hsrc x ν'
  rw [Int.natAbs_zero, pow_zero, mul_one, zero_add, zero_add, zpow_ofNat, zpow_one] at hmain
  rw [← mulVec_mulVec]
  exact ⟨hmain.1.trans_eq (by ring), fun μ' ↦ (hmain.2 μ').trans_eq (by ring)⟩

/-- **The density kernel of the constrained minimiser for any rows: value and covariant gradient**
(one geometry; the convolution of the density endpoints of `G Q_meanᴴ` with the blocks of the
normalised coarse inverse): for any `G` on the colour `1`-forms of the torus and any matrix `Q` of
averages indexed by the bonds of the levels, `Q_mean = m^{-d-1} Q`, `m_c = L^{j(c)}`, if the field
`G Q_meanᴴ g` of every `g` living on one coarse bond `u` has value at most
`A₀ ℓ(x)² m_u^{-d} e^{-δ D(r(x), a_u)} ‖g‖` and covariant gradient (at the field `U`) at most
`A₀ ℓ(x) m_u^{-d} e^{-δ D(r(x), a_u)} ‖g‖` (`a_u` the anchor of `u`), and the colour blocks of
`m (Q G Qᴴ)⁻¹ m` are at most `B m_c⁻² m_{c'}^{-d} e^{-ρ D(a_c, a_{c'})}`, then under
`8 θ ≤ r = min δ ρ` and the counting condition at `r/2` the density kernel `H m` of the constrained
minimiser `H = G Qᴴ (Q G Qᴴ)⁻¹` has value at most `A₀ B L² (2 d κ_{r/2}) m_c^{-d}
e^{-(r/4) D(r(x), a_c)} ‖g‖` and covariant gradient at most the same with `ℓ(x)⁻¹`, for `g` living
on the coarse bond `c` (`constrainedMinimizer_mul_diagonal_eq`,
`norm_le_of_density_mulVec_inv_lineCovariance` for the two read-outs). -/
theorem norm_euclideanField_constrainedMinimizer_mul_mulVec_le_of_covariant_bounds
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn (univ : Finset (ι → ZMod n)) κ)
      ℂ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    {A₀ B δ ρ : ℝ} (hA₀ : 0 ≤ A₀) (hB : 0 ≤ B) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hθ : 8 * (Real.log L / (ϱ - 1)) ≤ min δ ρ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ min δ ρ / 2 / 2 * (ϱ - 1))
    (hG : ∀ (u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
      (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ), (∀ r', g r' ≠ 0 → r'.1 = u) →
      ∀ (x : ι → ZMod n) (ν' : ι),
      ‖euclideanField (fun b ↦ ((G * ((diagonal (fun r' : LevelBond univ L k Ω × κ ↦
          (((((L : ℝ) ^ (r'.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) * Q).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ) *ᵥ g)
          ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        A₀ * layerScale L k Ω x ^ 2 * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) *
          √(∑ r', ‖g r'‖ ^ 2) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix U *ᵥ
          fun s ↦ ((G * ((diagonal (fun r' : LevelBond univ L k Ω × κ ↦
            (((((L : ℝ) ^ (r'.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) * Q).submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ) *ᵥ g)
            ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        A₀ * layerScale L k Ω x * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) *
          √(∑ r', ‖g r'‖ ^ 2))
    (hC : ∀ c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      blockNorm Prod.fst Prod.fst
        (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) *
          (Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) * G *
            (Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ)⁻¹ *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) c c' ≤
        B * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ * (((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(ρ * layerDist 𝕋 (L : ℝ) k Ω
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
            (if layer k Ω c'.1.1.2 = c'.1.1.1 then c'.1.1.2
              else c'.1.1.2 + (L ^ (c'.1.1.1 : ℕ)) • (Pi.single c'.1.2 1 : ι → ZMod n)))))
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
    {g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ} (hg : ∀ r, g r ≠ 0 → r.1 = c)
    (x : ι → ZMod n) (ν' : ι) :
    ‖euclideanField (fun b ↦ ((constrainedMinimizer G
        (Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
      A₀ * B * (L : ℝ) ^ 2 *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (min δ ρ / 2)) *
        (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(min δ ρ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2) ∧
    ∀ μ' : ι, ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ ((constrainedMinimizer G
        (Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
          ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
      A₀ * B * (L : ℝ) ^ 2 *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (min δ ρ / 2)) *
        (layerScale L k Ω x)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(min δ ρ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2) := by
  have hL : 0 < L := hgeom.one_le
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hL x
  have hcorner := layerScale_layerCorner hgeom x
  have hm : ∀ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ,
      (L : ℝ) ^ (r.1.1.1.1 : ℕ) ≠ 0 := fun r ↦ (pow_pos (by exact_mod_cast hL) _).ne'
  set M := G * ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
    (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
      Q).submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ with hM
  have hsub : (diagonal (fun r : LevelBond univ L k Ω × κ ↦
      (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
        Q).submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) =
      diagonal (fun r : LevelBond univ L k Ω × κ ↦
        (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
        Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) := by
    rw [submatrix_mul _ _ _ _ _ Function.bijective_id, submatrix_id_id]
  have hv := constrainedMinimizer_mul_diagonal_eq G
    (Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) _ hm
    (Fintype.card ι)
  rw [← hsub, ← hM] at hv
  rw [hv, ← mulVec_mulVec g (M * _), ← mulVec_mulVec _ M]
  have hadd : ∀ (z : ι → ZMod n) (g₁ g₂ : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ),
      euclideanField (fun b ↦ (M *ᵥ (g₁ + g₂)) ⟨b, Or.inl (mem_univ _)⟩) (z, ν') =
        euclideanField (fun b ↦ (M *ᵥ g₁) ⟨b, Or.inl (mem_univ _)⟩) (z, ν') +
          euclideanField (fun b ↦ (M *ᵥ g₂) ⟨b, Or.inl (mem_univ _)⟩) (z, ν') :=
    fun z g₁ g₂ ↦ by rw [mulVec_add]; rfl
  have hrs : ∀ u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      layerScale L k Ω (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
        else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)) =
        (L : ℝ) ^ (u.1.1.1 : ℕ) := fun u ↦ by
    rw [layerScale, (layer_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 u.1.1.1.2) u.2).1]
  have hrc := fun u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
    layerCorner_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 u.1.1.1.2) u.2
  have hfib := card_filter_anchor_eq_le (S := (univ : Finset (ι → ZMod n))) hgeom
  have hℓ2 : layerScale L k Ω x ^ 2 ≠ 0 := (pow_pos hℓ 2).ne'
  have hℓ1 : layerScale L k Ω x * (layerScale L k Ω x ^ 2)⁻¹ = (layerScale L k Ω x)⁻¹ := by
    have := hℓ.ne'
    field_simp
  refine ⟨(norm_le_of_density_mulVec_inv_lineCovariance hgeom hϱ hsep
    (fun g' ↦ euclideanField (fun b ↦ (M *ᵥ g') ⟨b, Or.inl (mem_univ _)⟩) (x, ν'))
    (hadd x) _ hrs hrc hfib hA₀ hB (sq_nonneg _) hδ hρ hθ hcond (layerCorner L k Ω x)
    (fun u g' hg' ↦ (hG u g' hg' x ν').1) _ hC c hg).trans_eq ?_, fun μ' ↦
    (norm_le_of_density_mulVec_inv_lineCovariance hgeom hϱ hsep
    (fun g' ↦ euclideanField (torusDiffMatrix U *ᵥ
      fun s ↦ (M *ᵥ g') ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ'))
    (fun g₁ g₂ ↦ by
      have e : (fun s : (ι → ZMod n) × κ ↦
          (M *ᵥ (g₁ + g₂)) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) =
          (fun s ↦ (M *ᵥ g₁) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) +
            (fun s ↦ (M *ᵥ g₂) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) := by
        rw [mulVec_add]
        rfl
      rw [e, mulVec_add, euclideanField_add])
    _ hrs hrc hfib hA₀ hB hℓ.le hδ hρ hθ hcond
    (layerCorner L k Ω x) (fun u g' hg' ↦ (hG u g' hg' x ν').2 μ') _ hC c hg).trans_eq ?_⟩
  · rw [hcorner, mul_inv_cancel_right₀ hℓ2]
  · rw [hcorner, mul_assoc _ (layerScale L k Ω x), hℓ1]

/-- **The rows of a class on a field that decays from a corner** (one geometry; the bound of the
rows of `Q` on `G f` used for the correction `G - H Q G`): on a multiscale geometry separated at `ϱ`
with `2 (R + 1) L ≤ ϱ`, if the rows `w` of `Q` read only the bonds within graph distance `R m_w` of
their corners and have colour blocks at most `K_Q m_w`, `m_w = L^{j(w)}`, and a field has
`‖v(b)‖ ≤ A ℓ(b)² e^{-δ D(r(b), c)}` at every bond, `δ ≥ 0`, then the colour vector of `Q v` at `w`
has norm at most `d (2 R + 1)^d K_Q L² e^{δ R_D} A m_w^{d+3} e^{-δ D(a_w, c)}`,
`R_D = (R + 1) L + d`, `a_w` the anchor of `w`: the row reads at most `d (2 R m_w + 1)^d` bonds
(`card_filter_dist_le_addCayley`), each with `ℓ(b) ≤ L m_w` and `D(a_w, r(b)) ≤ R_D`
(`layerScale_le_and_layerDist_anchor_layerCorner_le_of_dist_le`). -/
theorem norm_toLp_rows_mulVec_le_of_decay (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {R : ℕ} (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    {KQ : ℝ} (hKQ : 0 ≤ KQ)
    (hB1 : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (b : (ι → ZMod n) × ι),
      (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((𝕋).dist b.1 c.1.1.2 : ℝ) →
        (Matrix.of fun i i' : κ ↦ Q (c, i) (b, i')) = 0)
    (hB2b : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (b : (ι → ZMod n) × ι),
      ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (b, i'))‖ ≤ KQ * (L : ℝ) ^ (c.1.1.1 : ℕ))
    {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ) (c : ι → ZMod n) (v : ((ι → ZMod n) × ι) × κ → ℂ)
    (hv : ∀ b : (ι → ZMod n) × ι, ‖euclideanField v b‖ ≤ A * layerScale L k Ω b.1 ^ 2 *
      Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω b.1) c)))
    (w : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) :
    ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (w, i) : 𝔼)‖ ≤
      Fintype.card ι * (2 * R + 1) ^ Fintype.card ι * KQ * (L : ℝ) ^ 2 *
        Real.exp (δ * (((R : ℝ) + 1) * L + Fintype.card ι)) * A *
        ((L : ℝ) ^ (w.1.1.1 : ℕ)) ^ (Fintype.card ι + 3) *
        Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω
          (if layer k Ω w.1.1.2 = w.1.1.1 then w.1.1.2
            else w.1.1.2 + (L ^ (w.1.1.1 : ℕ)) • (Pi.single w.1.2 1 : ι → ZMod n)) c)) := by
  classical
  have hL1 : 1 ≤ L := hgeom.one_le
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hm1 : (1 : ℝ) ≤ (L : ℝ) ^ (w.1.1.1 : ℕ) := one_le_pow₀ (by exact_mod_cast hL1)
  obtain ⟨a, ha⟩ : ∃ a : ι → ZMod n, a = (if layer k Ω w.1.1.2 = w.1.1.1 then w.1.1.2
      else w.1.1.2 + (L ^ (w.1.1.1 : ℕ)) • (Pi.single w.1.2 1 : ι → ZMod n)) := ⟨_, rfl⟩
  rw [← ha]
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = KQ * (L : ℝ) ^ (w.1.1.1 : ℕ) *
      (A * ((L : ℝ) ^ (w.1.1.1 : ℕ) * L) ^ 2 *
        (Real.exp (δ * (((R : ℝ) + 1) * L + Fintype.card ι)) *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω a c)))) := ⟨_, rfl⟩
  -- one bond of the row
  have hbond : ∀ b : (ι → ZMod n) × ι,
      ‖(WithLp.toLp 2 ((Matrix.of fun i i' : κ ↦ Q (w, i) (b, i')) *ᵥ
        fun i' ↦ v (b, i')) : 𝔼)‖ ≤
        if ((𝕋).dist b.1 w.1.1.2 : ℝ) ≤ (R : ℝ) * (L : ℝ) ^ (w.1.1.1 : ℕ) then P else 0 := by
    intro b
    have hop : ‖(WithLp.toLp 2 ((Matrix.of fun i i' : κ ↦ Q (w, i) (b, i')) *ᵥ
        fun i' ↦ v (b, i')) : 𝔼)‖ ≤ ‖(Matrix.of fun i i' : κ ↦ Q (w, i) (b, i'))‖ *
          ‖euclideanField v b‖ := by
      have h1 := sum_norm_mulVec_sq_le (Matrix.of fun i i' : κ ↦ Q (w, i) (b, i'))
        (fun i' ↦ v (b, i'))
      have hsq : ‖(WithLp.toLp 2 ((Matrix.of fun i i' : κ ↦ Q (w, i) (b, i')) *ᵥ
          fun i' ↦ v (b, i')) : 𝔼)‖ ^ 2 ≤ (‖(Matrix.of fun i i' : κ ↦ Q (w, i) (b, i'))‖ *
            ‖euclideanField v b‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
        exact h1
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        two_ne_zero).1 hsq
    split_ifs with hb
    · have hgeo := layerScale_le_and_layerDist_anchor_layerCorner_le_of_dist_le hgeom hsep hR w hb
      have hgeo2 : layerDist 𝕋 (L : ℝ) k Ω a (layerCorner L k Ω b.1) ≤
          ((R : ℝ) + 1) * L + Fintype.card ι := by
        rw [ha]
        exact hgeo.2
      have hℓ : layerScale L k Ω b.1 ^ 2 ≤ ((L : ℝ) ^ (w.1.1.1 : ℕ) * L) ^ 2 :=
        pow_le_pow_left₀ (layerScale_pos hL1 b.1).le hgeo.1 2
      have htri := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 a
        (layerCorner L k Ω b.1) c
      have hexp : Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω b.1) c)) ≤
          Real.exp (δ * (((R : ℝ) + 1) * L + Fintype.card ι)) *
            Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω a c)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 := mul_le_mul_of_nonneg_left hgeo2 hδ
        have h2 := mul_le_mul_of_nonneg_left htri hδ
        linarith only [h1, h2]
      rw [hP]
      refine hop.trans (mul_le_mul (hB2b w b) ((hv b).trans ?_) (norm_nonneg _)
        (mul_nonneg hKQ (by positivity)))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hℓ hA) hexp (Real.exp_pos _).le (by positivity)
    · have h0 : ‖(Matrix.of fun i i' : κ ↦ Q (w, i) (b, i'))‖ = 0 := by
        rw [hB1 w b (not_le.1 hb), _root_.norm_zero]
      exact hop.trans (by rw [h0, zero_mul])
  -- the sum over the bonds read by the row
  have hfun : (fun i ↦ (Q *ᵥ v) (w, i)) = ∑ b : (ι → ZMod n) × ι,
      ((Matrix.of fun i i' : κ ↦ Q (w, i) (b, i')) *ᵥ fun i' ↦ v (b, i')) := by
    funext i
    rw [Finset.sum_apply]
    simp only [mulVec, dotProduct, of_apply]
    exact Fintype.sum_prod_type (fun x : ((ι → ZMod n) × ι) × κ ↦ Q (w, i) x * v x)
  have hnorm : ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (w, i) : 𝔼)‖ ≤ ∑ b : (ι → ZMod n) × ι,
      (if ((𝕋).dist b.1 w.1.1.2 : ℝ) ≤ (R : ℝ) * (L : ℝ) ^ (w.1.1.1 : ℕ) then P else 0) := by
    rw [hfun, WithLp.toLp_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ hbond b)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hnorm
  -- the number of bonds read by the row
  have hsub : (univ.filter fun b : (ι → ZMod n) × ι ↦
      ((𝕋).dist b.1 w.1.1.2 : ℝ) ≤ (R : ℝ) * (L : ℝ) ^ (w.1.1.1 : ℕ)) ⊆
      (univ.filter fun z : ι → ZMod n ↦ (𝕋).dist w.1.1.2 z ≤ R * L ^ (w.1.1.1 : ℕ)) ×ˢ
        (univ : Finset ι) := by
    intro b hb
    rw [Finset.mem_filter] at hb
    refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
    rw [SimpleGraph.dist_comm]
    exact_mod_cast hb.2
  have hball :=
    SimpleGraph.card_filter_dist_le_addCayley torus_connected w.1.1.2 (R * L ^ (w.1.1.1 : ℕ))
  have h1 : (univ.filter fun b : (ι → ZMod n) × ι ↦
      ((𝕋).dist b.1 w.1.1.2 : ℝ) ≤ (R : ℝ) * (L : ℝ) ^ (w.1.1.1 : ℕ)).card ≤
      (2 * (R * L ^ (w.1.1.1 : ℕ)) + 1) ^ Fintype.card ι * Fintype.card ι := by
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product, Finset.card_univ]
    exact Nat.mul_le_mul_right _ hball
  have h2 : ((2 * (R * L ^ (w.1.1.1 : ℕ)) + 1 : ℕ) : ℝ) ≤
      (2 * R + 1) * (L : ℝ) ^ (w.1.1.1 : ℕ) := by
    push_cast
    linarith only [hm1]
  have hcard : ((univ.filter fun b : (ι → ZMod n) × ι ↦
      ((𝕋).dist b.1 w.1.1.2 : ℝ) ≤ (R : ℝ) * (L : ℝ) ^ (w.1.1.1 : ℕ)).card : ℝ) ≤
      (2 * R + 1) ^ Fintype.card ι * ((L : ℝ) ^ (w.1.1.1 : ℕ)) ^ Fintype.card ι *
        Fintype.card ι := by
    calc ((univ.filter fun b : (ι → ZMod n) × ι ↦
          ((𝕋).dist b.1 w.1.1.2 : ℝ) ≤ (R : ℝ) * (L : ℝ) ^ (w.1.1.1 : ℕ)).card : ℝ)
        ≤ (((2 * (R * L ^ (w.1.1.1 : ℕ)) + 1) ^ Fintype.card ι * Fintype.card ι : ℕ) : ℝ) := by
          exact_mod_cast h1
      _ = ((2 * (R * L ^ (w.1.1.1 : ℕ)) + 1 : ℕ) : ℝ) ^ Fintype.card ι * Fintype.card ι := by
          push_cast
          ring
      _ ≤ ((2 * R + 1) * (L : ℝ) ^ (w.1.1.1 : ℕ)) ^ Fintype.card ι * Fintype.card ι := by
          gcongr
      _ = (2 * R + 1) ^ Fintype.card ι * ((L : ℝ) ^ (w.1.1.1 : ℕ)) ^ Fintype.card ι *
          Fintype.card ι := by
          rw [mul_pow]
  have hP0 : 0 ≤ P := by
    rw [hP]
    positivity
  calc ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (w, i) : 𝔼)‖
      ≤ ((univ.filter fun b : (ι → ZMod n) × ι ↦
          ((𝕋).dist b.1 w.1.1.2 : ℝ) ≤ (R : ℝ) * (L : ℝ) ^ (w.1.1.1 : ℕ)).card : ℝ) * P := hnorm
    _ ≤ (2 * R + 1) ^ Fintype.card ι * ((L : ℝ) ^ (w.1.1.1 : ℕ)) ^ Fintype.card ι *
          Fintype.card ι * P :=
        mul_le_mul_of_nonneg_right hcard hP0
    _ = _ := by
        rw [hP]
        ring
omit [Fintype ι] [LinearOrder ι] [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- **The bookkeeping of one term of the correction `H Q G`**: from `S ≤ P m^{d+3} e^{-ρ D₂}`,
`m ≤ L ℓ e^{θ D₁}` with `m > 0`, `8 θ ≤ s`, `s ≤ δ`, `s ≤ ρ`, `D₁, D₂ ≥ 0` and `D₃ ≤ D₁ + D₂`
(`A, w, P, s ≥ 0`), `A w m^{-d} e^{-δ D₁} m⁻¹ S ≤ A P L² w ℓ² e^{-(s/4) D₃} e^{-(s/2) D₁}`. -/
theorem le_of_correction_chain {A w P L ℓ m θ δ ρ s D₁ D₂ D₃ S : ℝ} (d : ℕ) (hA : 0 ≤ A)
    (hw : 0 ≤ w) (hP : 0 ≤ P) (hm : 0 < m) (hs : 0 ≤ s) (hsδ : s ≤ δ) (hsρ : s ≤ ρ)
    (hθ : 8 * θ ≤ s) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (htri : D₃ ≤ D₁ + D₂)
    (hsc : m ≤ L * ℓ * Real.exp (θ * D₁))
    (hS : S ≤ P * m ^ (d + 3) * Real.exp (-(ρ * D₂))) :
    A * w * (m ^ d)⁻¹ * Real.exp (-(δ * D₁)) * m⁻¹ * S ≤
      A * P * L ^ 2 * w * ℓ ^ 2 * Real.exp (-(s / 4 * D₃)) * Real.exp (-(s / 2 * D₁)) := by
  have hmd : 0 < m ^ d := pow_pos hm d
  have hc : 0 ≤ A * w * (m ^ d)⁻¹ * Real.exp (-(δ * D₁)) * m⁻¹ := by positivity
  have hexp : Real.exp (θ * D₁) * Real.exp (θ * D₁) * Real.exp (-(δ * D₁)) *
      Real.exp (-(ρ * D₂)) ≤ Real.exp (-(s / 4 * D₃)) * Real.exp (-(s / 2 * D₁)) := by
    simp only [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have a1 := mul_le_mul_of_nonneg_right hsδ hD₁
    have a2 := mul_le_mul_of_nonneg_right hsρ hD₂
    have a3 := mul_le_mul_of_nonneg_right hθ hD₁
    have a4 := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ s / 4)
    have a5 := mul_nonneg hs hD₂
    nlinarith only [a1, a2, a3, a4, a5]
  have hm2 : m ^ 2 ≤ (L * ℓ * Real.exp (θ * D₁)) ^ 2 := pow_le_pow_left₀ hm.le hsc 2
  have hE : 0 ≤ Real.exp (-(δ * D₁)) * Real.exp (-(ρ * D₂)) := by positivity
  have hAwP : 0 ≤ A * w * P := by positivity
  calc A * w * (m ^ d)⁻¹ * Real.exp (-(δ * D₁)) * m⁻¹ * S
      ≤ A * w * (m ^ d)⁻¹ * Real.exp (-(δ * D₁)) * m⁻¹ *
          (P * m ^ (d + 3) * Real.exp (-(ρ * D₂))) := mul_le_mul_of_nonneg_left hS hc
    _ = A * w * P * ((m ^ d)⁻¹ * m ^ d) * (m⁻¹ * m) * m ^ 2 *
          (Real.exp (-(δ * D₁)) * Real.exp (-(ρ * D₂))) := by ring
    _ = A * w * P * m ^ 2 * (Real.exp (-(δ * D₁)) * Real.exp (-(ρ * D₂))) := by
        rw [inv_mul_cancel₀ hmd.ne', inv_mul_cancel₀ hm.ne']
        ring
    _ ≤ A * w * P * (L * ℓ * Real.exp (θ * D₁)) ^ 2 *
          (Real.exp (-(δ * D₁)) * Real.exp (-(ρ * D₂))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm2 hAwP) hE
    _ = A * P * L ^ 2 * w * ℓ ^ 2 * (Real.exp (θ * D₁) * Real.exp (θ * D₁) *
          Real.exp (-(δ * D₁)) * Real.exp (-(ρ * D₂))) := by ring
    _ ≤ A * P * L ^ 2 * w * ℓ ^ 2 * (Real.exp (-(s / 4 * D₃)) * Real.exp (-(s / 2 * D₁))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = A * P * L ^ 2 * w * ℓ ^ 2 * Real.exp (-(s / 4 * D₃)) * Real.exp (-(s / 2 * D₁)) := by
        ring

/-- **The correction `H Q G` read at one point** (one geometry; the convolution of the density
kernel of `H` with a coarse field decaying from a corner): under the separation `ϱ > 1`,
`θ = log L / (ϱ - 1)`, for labels `r` of the coarse bonds in the corners with scale
`ℓ(r(u)) = m_u` and at most `2 d` bonds per corner, if the additive read-out `Ψ` of coarse colour
vectors is at most `A w m_u^{-d} e^{-δ D(y, r(u))} ‖g‖` on every `g` living on one coarse bond `u`
and the coarse field `B` has colour vectors `‖B(u)‖ ≤ P m_u^{d+3} e^{-ρ D(r(u), c)}`, then for
`8 θ ≤ s`, `0 < s ≤ min δ ρ` and the counting condition at `s/2`,
`‖Ψ(m⁻¹ B)‖ ≤ A P L² (2 d κ_{s/2}) w ℓ(y)² e^{-(s/4) D(y, c)}`: the sum over the coarse bonds of
the single-bond bounds (`norm_le_sum_mul_of_rows_diagonal_mulVec`), the scale
`m_u ≤ L ℓ(y) e^{θ D(y, r(u))}` (`layerScale_le_mul_exp_layerDist`), the exponents
(`le_of_correction_chain`) and the count `sum_exp_neg_layerDist_anchor_le`. -/
theorem norm_le_of_density_mulVec_diagonal_inv_of_decay (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {V : Type*} [SeminormedAddCommGroup V]
    (Ψ : (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) → V)
    (hΨ : ∀ g₁ g₂, Ψ (g₁ + g₂) = Ψ g₁ + Ψ g₂)
    (r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ι → ZMod n)
    (hrs : ∀ u, layerScale L k Ω (r u) = (L : ℝ) ^ (u.1.1.1 : ℕ))
    (hrc : ∀ u, layerCorner L k Ω (r u) = r u)
    (hfib : ∀ z, (univ.filter fun c ↦ r c = z).card ≤ 2 * Fintype.card ι)
    {A P w δ ρ s : ℝ} (hA : 0 ≤ A) (hP : 0 ≤ P) (hw : 0 ≤ w) (hs : 0 < s) (hsδ : s ≤ δ)
    (hsρ : s ≤ ρ) (hθ : 8 * (Real.log L / (ϱ - 1)) ≤ s)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ s / 2 / 2 * (ϱ - 1)) (y c : ι → ZMod n)
    (hΨb : ∀ u (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ),
      (∀ r', g r' ≠ 0 → r'.1 = u) →
      ‖Ψ g‖ ≤ A * w * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω y (r u))) * √(∑ r', ‖g r'‖ ^ 2))
    (B : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ)
    (hB : ∀ u, √(∑ i, ‖B (u, i)‖ ^ 2) ≤
      P * ((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι + 3) *
        Real.exp (-(ρ * layerDist 𝕋 (L : ℝ) k Ω (r u) c))) :
    ‖Ψ (diagonal (fun u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        ((((L : ℝ) ^ (u.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ)) *ᵥ B)‖ ≤
      A * P * (L : ℝ) ^ 2 *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (s / 2)) * w *
        layerScale L k Ω y ^ 2 * Real.exp (-(s / 4 * layerDist 𝕋 (L : ℝ) k Ω y c)) := by
  have hL : 0 < L := hgeom.one_le
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hL y
  have hsc : ∀ u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      0 ≤ ((L : ℝ) ^ (u.1.1.1 : ℕ))⁻¹ := fun u ↦ by positivity
  refine (norm_le_sum_mul_of_rows_diagonal_mulVec Ψ hΨ _ hΨb _ hsc B).trans ?_
  have hterm : ∀ u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      A * w * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω y (r u))) * ((L : ℝ) ^ (u.1.1.1 : ℕ))⁻¹ *
          √(∑ i, ‖B (u, i)‖ ^ 2) ≤
        A * P * (L : ℝ) ^ 2 * w * layerScale L k Ω y ^ 2 *
          Real.exp (-(s / 4 * layerDist 𝕋 (L : ℝ) k Ω y c)) *
          Real.exp (-(s / 2 * layerDist 𝕋 (L : ℝ) k Ω y (r u))) := fun u ↦ by
    have hsc' := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep y (r u)
    rw [hrs u] at hsc'
    exact le_of_correction_chain (Fintype.card ι) hA hw hP (pow_pos (by exact_mod_cast hL) _)
      hs.le hsδ hsρ hθ (layerDist_nonneg hL0 _ _) (layerDist_nonneg hL0 _ _)
      (layerDist_triangle torus_connected hL0 y (r u) c) hsc' (hB u)
  refine (sum_le_sum fun u _ ↦ hterm u).trans ?_
  rw [← mul_sum]
  have hsum := sum_exp_neg_layerDist_anchor_le hgeom hϱ hsep (half_pos hs) hcond r hrc hfib y
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  ring

/-- **The constrained Green operator `G̃ = (1 - H Q) G` on the sources of one cell** (one geometry;
the correction of `G` by a matrix `H` from the coarse bonds to the bonds, e.g. the constrained
minimiser): on a multiscale geometry separated at `ϱ > 1` with `2 (R + 1) L ≤ ϱ`, let `G` have the
pointwise value and covariant gradient bounds of `norm_euclideanField_mulVec_le_of_cells_zpow` on
the sources of one cell (constant `C_G`, rate `δ_G`), let the rows `u` of `Q` read only the bonds
within graph distance `R m_u` of their corners with colour blocks at most `K_Q m_u`,
`m_u = L^{j(u)}`, and let the density kernel `H m` have value at most
`C_H m_u^{-d} e^{-ρ_H D(r(x), a_u)} ‖g‖` and covariant gradient at most the same with `ℓ(x)⁻¹`,
for every `g` living on one coarse bond `u` (`a_u` its anchor). Then for `8 θ ≤ σ`,
`0 < σ ≤ min ρ_H δ_G` and the counting condition at `σ/2`, `G̃ = (1 - H Q) G` has the one-cell
bounds of `G` with the constant `C_G + C_H A_Q C_G L² (2 d κ_{σ/2})`,
`A_Q = d (2 R + 1)^d K_Q L² e^{δ_G R_D}`, `R_D = (R + 1) L + d`, and the rate `σ/4`:
`G̃ f = G f - (H m)(m⁻¹ Q G f)` (`mulVec_eq_mul_diagonal_mulVec_diagonal`), the rows of `Q` on
`G f` (`norm_toLp_rows_mulVec_le_of_decay`) and the convolution
`norm_le_of_density_mulVec_diagonal_inv_of_decay`. -/
theorem norm_euclideanField_one_sub_mul_mul_mulVec_le_of_cells
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {R : ℕ} (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn (univ : Finset (ι → ZMod n)) κ)
      ℂ) {CG δG : ℝ} (hCG : 0 ≤ CG)
    (hG : ∀ c' : ι → ZMod n, layerCorner L k Ω c' = c' →
      ∀ f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c') → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod n) (ν' : ι),
      ‖euclideanField (fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        CG * M₀ * layerScale L k Ω x ^ 2 *
          Real.exp (-(δG * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix U *ᵥ
          fun s ↦ (G *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        CG * M₀ * layerScale L k Ω x *
          Real.exp (-(δG * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')))
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    {KQ : ℝ} (hKQ : 0 ≤ KQ)
    (hB1 : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (b : (ι → ZMod n) × ι),
      (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((𝕋).dist b.1 c.1.1.2 : ℝ) →
        (Matrix.of fun i i' : κ ↦ Q (c, i) (b, i')) = 0)
    (hB2b : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (b : (ι → ZMod n) × ι),
      ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (b, i'))‖ ≤ KQ * (L : ℝ) ^ (c.1.1.1 : ℕ))
    (H : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ) {CH ρH : ℝ} (hCH : 0 ≤ CH)
    (hH : ∀ (u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
      (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ), (∀ r, g r ≠ 0 → r.1 = u) →
      ∀ (x : ι → ZMod n) (ν' : ι),
      ‖euclideanField (fun b ↦ ((H * diagonal (fun r : LevelBond univ L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        CH * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(ρH * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) *
          √(∑ r, ‖g r‖ ^ 2) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix U *ᵥ
          fun s ↦ ((H * diagonal (fun r : LevelBond univ L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
            ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        CH * (layerScale L k Ω x)⁻¹ * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(ρH * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) *
          √(∑ r, ‖g r‖ ^ 2))
    {σ : ℝ} (hσ : 0 < σ) (hσH : σ ≤ ρH) (hσG : σ ≤ δG)
    (hθ : 8 * (Real.log L / (ϱ - 1)) ≤ σ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 / 2 * (ϱ - 1))
    (c' : ι → ZMod n) (hc' : layerCorner L k Ω c' = c')
    (f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ)
    (hf : ∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c') (M₀ : ℝ)
    (hM : ∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀)
    (x : ι → ZMod n) (ν' : ι) :
    ‖euclideanField (fun b ↦ (((1 - H * Q.submatrix id
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) * G) *ᵥ f)
        ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
      (CG + CH * (Fintype.card ι * (2 * R + 1) ^ Fintype.card ι * KQ * (L : ℝ) ^ 2 *
          Real.exp (δG * (((R : ℝ) + 1) * L + Fintype.card ι))) * CG * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (σ / 2))) * M₀ *
        layerScale L k Ω x ^ 2 *
        Real.exp (-(σ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) ∧
    ∀ μ' : ι, ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ (((1 - H * Q.submatrix id
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) * G) *ᵥ f)
        ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
      (CG + CH * (Fintype.card ι * (2 * R + 1) ^ Fintype.card ι * KQ * (L : ℝ) ^ 2 *
          Real.exp (δG * (((R : ℝ) + 1) * L + Fintype.card ι))) * CG * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (σ / 2))) * M₀ *
        layerScale L k Ω x *
        Real.exp (-(σ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) := by
  have hL : 0 < L := hgeom.one_le
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hL x
  have hcorner := layerScale_layerCorner hgeom x
  have hM0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM (x, ν'))
  have hδG : 0 ≤ δG := hσ.le.trans hσG
  have hm : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, (L : ℝ) ^ (c.1.1.1 : ℕ) ≠ 0 :=
    fun c ↦ (pow_pos (by exact_mod_cast hL) _).ne'
  -- the rows of `Q` on the field `G f`
  have hrow : ∀ w : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      √(∑ i, ‖(Q *ᵥ fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (w, i)‖ ^ 2) ≤
        Fintype.card ι * (2 * R + 1) ^ Fintype.card ι * KQ * (L : ℝ) ^ 2 *
          Real.exp (δG * (((R : ℝ) + 1) * L + Fintype.card ι)) * (CG * M₀) *
          ((L : ℝ) ^ (w.1.1.1 : ℕ)) ^ (Fintype.card ι + 3) *
          Real.exp (-(δG * layerDist 𝕋 (L : ℝ) k Ω
            (if layer k Ω w.1.1.2 = w.1.1.1 then w.1.1.2
              else w.1.1.2 + (L ^ (w.1.1.1 : ℕ)) • (Pi.single w.1.2 1 : ι → ZMod n)) c')) :=
    fun w ↦ by
      have h := norm_toLp_rows_mulVec_le_of_decay hgeom hsep hR Q hKQ hB1 hB2b
        (mul_nonneg hCG hM0) hδG c' (fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩)
        (fun b ↦ (hG c' hc' f hf M₀ hM b.1 b.2).1) w
      rw [EuclideanSpace.norm_eq] at h
      exact h
  have hsplit : ((1 - H * Q.submatrix id
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) * G) *ᵥ f =
      G *ᵥ f - (H * diagonal (fun r : LevelBond univ L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
        (diagonal (fun r : LevelBond univ L k Ω × κ ↦
          ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ)) *ᵥ
          (Q *ᵥ fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩)) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec, ← mulVec_mulVec f (H * _) G,
      ← mulVec_mulVec _ H, submatrix_id_bondOn_univ_mulVec,
      mulVec_eq_mul_diagonal_mulVec_diagonal H hm]
  have hrs : ∀ u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      layerScale L k Ω (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
        else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)) =
        (L : ℝ) ^ (u.1.1.1 : ℕ) := fun u ↦ by
    rw [layerScale, (layer_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 u.1.1.1.2) u.2).1]
  have hrc := fun u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
    layerCorner_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 u.1.1.1.2) u.2
  have hfib := card_filter_anchor_eq_le (S := (univ : Finset (ι → ZMod n))) hgeom
  have hP : 0 ≤ Fintype.card ι * (2 * R + 1) ^ Fintype.card ι * KQ * (L : ℝ) ^ 2 *
      Real.exp (δG * (((R : ℝ) + 1) * L + Fintype.card ι)) * (CG * M₀) := by positivity
  have hD₃ := layerDist_nonneg (G := 𝕋) (k := k) (Ω := Ω) hL0 (layerCorner L k Ω x) c'
  have hexpG : Real.exp (-(δG * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) ≤
      Real.exp (-(σ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hD₃))
  have hℓ1 : (layerScale L k Ω x)⁻¹ * layerScale L k Ω x ^ 2 = layerScale L k Ω x := by
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hℓ.ne', one_mul]
  have hGf := hG c' hc' f hf M₀ hM x ν'
  rw [hsplit]
  generalize H * diagonal (fun r : LevelBond univ L k Ω × κ ↦
    (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) = Hm at hH ⊢
  generalize G *ᵥ f = Gf at hGf hrow ⊢
  have hsub : ∀ (u u' : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) (p : (ι → ZMod n) × ι),
      euclideanField (fun b ↦ (u - u') ⟨b, Or.inl (mem_univ _)⟩) p =
        euclideanField (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) p -
          euclideanField (fun b ↦ u' ⟨b, Or.inl (mem_univ _)⟩) p := fun u u' p ↦
    euclideanField_sub (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩)
      (fun b ↦ u' ⟨b, Or.inl (mem_univ _)⟩) p
  have hsubD : ∀ (u u' : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) (μ' : ι),
      euclideanField (torusDiffMatrix U *ᵥ
        fun s ↦ (u - u') ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ') =
        euclideanField (torusDiffMatrix U *ᵥ
          fun s ↦ u ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ') -
        euclideanField (torusDiffMatrix U *ᵥ
          fun s ↦ u' ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ') := fun u u' μ' ↦ by
    have e : (fun s : (ι → ZMod n) × κ ↦ (u - u') ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) =
        (fun s ↦ u ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) -
          fun s ↦ u' ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩ := rfl
    rw [e, mulVec_sub, euclideanField_sub]
  refine ⟨?_, fun μ' ↦ ?_⟩
  · rw [hsub]
    refine (norm_sub_le _ _).trans ?_
    have h2 := norm_le_of_density_mulVec_diagonal_inv_of_decay hgeom hϱ hsep
      (fun g ↦ euclideanField (fun b ↦ (Hm *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩) (x, ν'))
      (fun g₁ g₂ ↦ by rw [mulVec_add]; rfl) _ hrs hrc hfib hCH hP zero_le_one hσ hσH hσG hθ
      hcond (layerCorner L k Ω x) c' (fun u g hg ↦ (hH u g hg x ν').1.trans_eq (by ring))
      (Q *ᵥ fun b ↦ Gf ⟨b, Or.inl (mem_univ _)⟩) hrow
    rw [hcorner] at h2
    refine (add_le_add (hGf.1.trans (mul_le_mul_of_nonneg_left hexpG (by positivity)))
      h2).trans_eq ?_
    ring
  · rw [hsubD]
    refine (norm_sub_le _ _).trans ?_
    have h2 := norm_le_of_density_mulVec_diagonal_inv_of_decay hgeom hϱ hsep
      (fun g ↦ euclideanField (torusDiffMatrix U *ᵥ
        fun s ↦ (Hm *ᵥ g) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ'))
      (fun g₁ g₂ ↦ by
        have e : (fun s : (ι → ZMod n) × κ ↦
            (Hm *ᵥ (g₁ + g₂)) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) =
            (fun s ↦ (Hm *ᵥ g₁) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) +
              (fun s ↦ (Hm *ᵥ g₂) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) := by
          rw [mulVec_add]
          rfl
        rw [e, mulVec_add, euclideanField_add])
      _ hrs hrc hfib hCH hP (inv_nonneg.2 hℓ.le) hσ hσH hσG hθ hcond (layerCorner L k Ω x) c'
      (fun u g hg ↦ (hH u g hg x ν').2 μ') (Q *ᵥ fun b ↦ Gf ⟨b, Or.inl (mem_univ _)⟩) hrow
    rw [hcorner, mul_assoc _ (layerScale L k Ω x)⁻¹ (layerScale L k Ω x ^ 2), hℓ1] at h2
    refine (add_le_add ((hGf.2 μ').trans (mul_le_mul_of_nonneg_left hexpG (by positivity)))
      h2).trans_eq ?_
    ring

/-- **`G̃ = (1 - H Q) G` for the constrained minimiser `H = G Qᴴ (Q G Qᴴ)⁻¹` on the sources of one
cell** (one geometry): from the one-cell bounds of `G` (constant `C`, rate `δ`), the rows of `Q`
(ball `R m_u`, blocks `K_Q m_u`), the counting `∑_{corners} e^{-(δ - r) D} ≤ K` at the column rate
`r > 0` and the blocks `≤ B m_c⁻² m_{c'}^{-d} e^{-ρ D(a_c, a_{c'})}` of `m (Q G Qᴴ)⁻¹ m`, for
`8 θ ≤ min r ρ` with the counting condition at `min r ρ / 2` and `0 < σ ≤ min (min r ρ / 4) δ`,
`8 θ ≤ σ` with the counting condition at `σ/2`: `G̃` has the one-cell bounds of `G` with the
constant `C + C_H A_Q C L² (2 d κ_{σ/2})`, `C_H = C K K_Q e^{r R_D} B L² (2 d κ_{min r ρ / 2})`,
`A_Q = d (2 R + 1)^d K_Q L² e^{δ R_D}`, and the rate `σ/4`. The columns of `G Q_meanᴴ`
(`norm_euclideanField_mul_rowMean_mulVec_le_of_cells`), the density kernel of `H`
(`norm_euclideanField_constrainedMinimizer_mul_mulVec_le_of_covariant_bounds`) and the correction
(`norm_euclideanField_one_sub_mul_mul_mulVec_le_of_cells`). -/
theorem norm_euclideanField_one_sub_constrainedMinimizer_mul_mulVec_le_of_cells
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {R : ℕ} (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn (univ : Finset (ι → ZMod n)) κ)
      ℂ) {C δ : ℝ} (hC : 0 ≤ C)
    (hA : ∀ c' : ι → ZMod n, layerCorner L k Ω c' = c' →
      ∀ f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c') → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod n) (ν' : ι),
      ‖euclideanField (fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        C * M₀ * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix U *ᵥ
          fun s ↦ (G *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        C * M₀ * layerScale L k Ω x *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')))
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    {KQ : ℝ} (hKQ : 0 ≤ KQ)
    (hB1 : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (b : (ι → ZMod n) × ι),
      (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((𝕋).dist b.1 c.1.1.2 : ℝ) →
        (Matrix.of fun i i' : κ ↦ Q (c, i) (b, i')) = 0)
    (hB2b : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (b : (ι → ZMod n) × ι),
      ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (b, i'))‖ ≤ KQ * (L : ℝ) ^ (c.1.1.1 : ℕ))
    {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hκ : ∀ y : ι → ZMod n,
      ∑ c' ∈ univ.filter (fun c' : ι → ZMod n ↦ layerCorner L k Ω c' = c'),
        Real.exp (-((δ - r) * layerDist 𝕋 (L : ℝ) k Ω y c')) ≤ K)
    {B ρ : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ) (hθ : 8 * (Real.log L / (ϱ - 1)) ≤ min r ρ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ min r ρ / 2 / 2 * (ϱ - 1))
    (hCm : ∀ c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      blockNorm Prod.fst Prod.fst
        (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) *
          (Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) * G *
            (Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ)⁻¹ *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) c c' ≤
        B * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ * (((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(ρ * layerDist 𝕋 (L : ℝ) k Ω
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
            (if layer k Ω c'.1.1.2 = c'.1.1.1 then c'.1.1.2
              else c'.1.1.2 + (L ^ (c'.1.1.1 : ℕ)) • (Pi.single c'.1.2 1 : ι → ZMod n)))))
    {σ : ℝ} (hσ : 0 < σ) (hσH : σ ≤ min r ρ / 4) (hσG : σ ≤ δ)
    (hθσ : 8 * (Real.log L / (ϱ - 1)) ≤ σ)
    (hcondσ : 2 * Fintype.card ι * Real.log L ≤ σ / 2 / 2 * (ϱ - 1))
    (c' : ι → ZMod n) (hc' : layerCorner L k Ω c' = c')
    (f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ)
    (hf : ∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c') (M₀ : ℝ)
    (hM : ∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀)
    (x : ι → ZMod n) (ν' : ι) :
    ‖euclideanField (fun b ↦ (((1 - constrainedMinimizer G (Q.submatrix id
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) * Q.submatrix id
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) * G) *ᵥ f)
        ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
      (C + C * K * (KQ * Real.exp (r * (((R : ℝ) + 1) * L + Fintype.card ι))) * B * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (min r ρ / 2)) *
          (Fintype.card ι * (2 * R + 1) ^ Fintype.card ι * KQ * (L : ℝ) ^ 2 *
            Real.exp (δ * (((R : ℝ) + 1) * L + Fintype.card ι))) * C * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (σ / 2))) * M₀ *
        layerScale L k Ω x ^ 2 *
        Real.exp (-(σ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) ∧
    ∀ μ' : ι, ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ (((1 - constrainedMinimizer G
        (Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
        Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) * G) *ᵥ f)
        ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
      (C + C * K * (KQ * Real.exp (r * (((R : ℝ) + 1) * L + Fintype.card ι))) * B * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (min r ρ / 2)) *
          (Fintype.card ι * (2 * R + 1) ^ Fintype.card ι * KQ * (L : ℝ) ^ 2 *
            Real.exp (δ * (((R : ℝ) + 1) * L + Fintype.card ι))) * C * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (σ / 2))) * M₀ *
        layerScale L k Ω x *
        Real.exp (-(σ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) := by
  have hA₀ : 0 ≤ C * K * (KQ * Real.exp (r * (((R : ℝ) + 1) * L + Fintype.card ι))) := by
    positivity
  have hκ₂ := layerSumConst_nonneg (Fintype.card ι) L (min r ρ / 2)
  exact norm_euclideanField_one_sub_mul_mul_mulVec_le_of_cells hgeom hϱ hsep hR U G hC hA Q hKQ
    hB1 hB2b (constrainedMinimizer G (Q.submatrix id
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))) (by positivity)
    (fun u g hg x' ν'' ↦ norm_euclideanField_constrainedMinimizer_mul_mulVec_le_of_covariant_bounds
      hgeom hϱ hsep U G Q hA₀ hB hr hρ hθ hcond
      (fun u' g' hg' x'' ν''' ↦ norm_euclideanField_mul_rowMean_mulVec_le_of_cells hgeom hϱ hsep hR
        U G hA Q hKQ hB1 hB2b hr.le hκ u' hg' x'' ν''') hCm u hg x' ν'')
    hσ hσH hσG hθσ hcondσ c' hc' f hf M₀ hM x ν'

end LatticeGauge.Multiscale

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

attribute [local instance] instDecidableEqLevelBondRows

/-- **The columns of `G Q_meanᴴ` for every uniformly averaging frame family, a class of rows and a
Hermitian part in the sup form** (REDUCTION, to the hypotheses on the rows `Q` and on `E` and the
regime of `IsUniformAveragingFrame.exists_pointwise_inv_add_le_of_rows`, of the column bound used
for the kernel of the constrained minimiser in T. Bałaban, CMP 99 (1985), 389, (3.133); AGAINST
THE PRINT, FIRST: the torus in the place of the domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`;
the plaquettes only): for every `g` living on one coarse bond `u`, the field `G Q_meanᴴ g`,
`G = (G⁻¹(Q) + E)⁻¹`, `Q_mean = m^{-d-1} Q`, `m_u = L^{j(u)}`, has value at most
`C_G κ_{μ/8} K_Q e^{(μ/8) R_D} ℓ(x)² m_u^{-d} e^{-(μ/8) D(r(x), a_u)} ‖g‖` and covariant
gradient at most the same with `ℓ(x)` in the place of `ℓ(x)²`; here `C_G = 2 c_p κ_{μ/4} F₀` is
the constant of the pointwise bounds of `G` on the sources of one cell, `R_D = (R + 1) L + d` and
`a_u` is the anchor of `u`. In the sum normalisation:
`|G Qᴴ e_{u,i}|(x) ≤ C_G κ_{μ/8} K_Q e^{(μ/8) R_D} m_u ℓ(x)² e^{-(μ/8) D(r(x), a_u)}`. Proof: the
frame-class theorem and the cell summation
`Multiscale.norm_euclideanField_mul_rowMean_mulVec_le_of_cells` at the output rate `μ/8`. The one
premise beyond the frame-class theorem is the counting condition at `μ/8`; it is
regime-dependent, like the separation, the counting conditions, the smallness of `ε`, `q₂` and
`e`, the budget at `t` and the rate conditions at `μ`. -/
theorem IsUniformAveragingFrame.exists_norm_euclideanField_inv_mul_rowMean_mulVec_le_of_rows
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ K₀ c_p δ c_g c_K lam lamK ϱK εK : ℝ, ∃ ν₀ : ℕ, 0 < K₀ ∧ 0 ≤ c_p ∧ 0 < δ ∧ 0 ≤ c_g ∧
    0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱK ∧ 0 < εK ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (o : List ι), IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N →
      4 * L ^ k ≤ towerSize L N K → ν₀ ≤ N → o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱK ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εK →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ R : ℕ, 2 * ((R : ℝ) + 1) * L ≤ ϱ → ∀ σ : ℝ, 0 < σ →
      2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      ∀ (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (q₂ KQ : ℝ), 0 ≤ KQ →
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
                (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l))) *ᵥ v) (c, i))‖ ^ 2 ≤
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
      ∀ μ : ℝ, 0 < μ → μ ≤ t → 8 * μ ≤ δ → 2 * μ ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
      c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) *
        Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
          Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * e) *
            Real.exp (μ / 4 * ((R : ℝ) * L + 2 * Fintype.card ι))) ≤ 1 / 2 →
      2 * Fintype.card ι * Real.log L ≤ μ / 8 / 2 * (ϱ - 1) →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l)))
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
      IsUnit T ∧
      ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
        (∀ r', g r' ≠ 0 → r'.1 = u) → ∀ (x : ι → ZMod (towerSize L N K)) (ν' : ι),
      ‖euclideanField (fun b ↦ ((T⁻¹ * ((diagonal (fun r' : LevelBond univ L k Ω × κ ↦
          (((((L : ℝ) ^ (r'.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) * Q).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))ᴴ) *ᵥ g)
          ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ *
          layerSumConst (Fintype.card ι) L (μ / 8) *
          (KQ * Real.exp (μ / 8 * (((R : ℝ) + 1) * L + Fintype.card ι))) *
          layerScale L k Ω x ^ 2 *
          (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(μ / 8 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
          √(∑ r', ‖g r'‖ ^ 2) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          fun s ↦ ((T⁻¹ * ((diagonal (fun r' : LevelBond univ L k Ω × κ ↦
          (((((L : ℝ) ^ (r'.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) * Q).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))ᴴ) *ᵥ g)
            ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ *
          layerSumConst (Fintype.card ι) L (μ / 8) *
          (KQ * Real.exp (μ / 8 * (((R : ℝ) + 1) * L + Fintype.card ι))) *
          layerScale L k Ω x *
          (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(μ / 8 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
          √(∑ r', ‖g r'‖ ^ 2) := by
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, hϱK,
    hεK, H⟩ := hΦ.exists_pointwise_inv_add_le_of_rows hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, hϱK,
    hεK, fun N K _ k Ω o hgeom hkK hM' h4L hN ho ho' ϱ hϱ hsep F hF U ε hε hεε hU R hR σ hσ hcond
      ν hν hνl hνK hθ hcondν Q q₂ KQ hKQ hB1 hB2a hB2b E e he hH hE1 hβe t ht ht1 htν hbud μ hμ
      hμt hμδ hμν hθμ hcondμ hsmall hcond8 ↦ ?_⟩
  have h := H N K k Ω o hgeom hkK hM' h4L hN ho ho' ϱ hϱ hsep F hF U ε hε hεε hU R hR σ hσ hcond
    ν hν hνl hνK hθ hcondν Q q₂ KQ hKQ hB1 hB2a hB2b E e he hH hE1 hβe t ht ht1 htν hbud μ hμ
    hμt hμδ hμν hθμ hcondμ hsmall
  have hϱ1 : 1 < ϱ := hϱK.trans_le hϱ
  intro T F₀
  refine ⟨h.1, fun u g hg x ν' ↦ ?_⟩
  exact norm_euclideanField_mul_rowMean_mulVec_le_of_cells hgeom hϱ1 hsep hR
    (fun l ↦ ρ (φ (U l))) T⁻¹ (C := 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀)
    (fun c' hc' f hf M₀ hM x' ν'' ↦ ⟨((h.2 c' hc' f hf M₀ hM x' ν'').1).trans_eq (by ring),
      fun μ' ↦ ((h.2 c' hc' f hf M₀ hM x' ν'').2 μ').trans_eq (by ring)⟩)
    Q hKQ hB1 hB2b (r := μ / 8) (by linarith)
    (fun y ↦ sum_exp_neg_layerDist_corner_le hgeom hϱ1 hsep (by linarith) (by linarith) hcond8 y)
    u hg x ν'

/-- **Witness of the hypotheses of
`IsUniformAveragingFrame.exists_norm_euclideanField_inv_mul_rowMean_mulVec_le_of_rows`, jointly**:
at the data of `exists_pointwise_inv_add_le_of_rows_contourFrame_const_univ` (the frame family of
the print's average, the constant domains, the trivial gauge field with `ε = 0`, the rows `Q(1)` at
`R = d + 1`, `q₂ = 0`, `K_Q = 1`, `E = 0`, `e = 0`, the rates `σ = ν`, `t` and `μ = min t (δ/8)` of
that witness), with the separation `ϱ = max ϱ_K (max (1 + 16 d log L / min λ λ_K)
(max (1 + 32 d log L / μ) (2 (d + 2) L)))`, all the hypotheses hold together, the counting
condition at `μ/8` included (`2 d log L ≤ (μ/16)(ϱ - 1)` from `ϱ - 1 ≥ 32 d log L / μ`), for
every depth `k`, ordering `o` and contour family `F`; the conclusion's first conjunct is stated.
Exercises: (i) premise satisfiability only. The smallness of `q₂`, `e`, `ε`, `t` and `μ` and the
size of `ϱ` are regime-dependent. -/
theorem exists_norm_euclideanField_inv_mul_rowMean_mulVec_le_of_rows_contourFrame_const_univ
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) {Cρ : ℝ}
    (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ν₀ : ℕ, ∀ (N : ℕ) [NeZero N], ν₀ ≤ N → 4 ≤ N → ∀ (k : ℕ) (o : List ι), o.Nodup →
      (∀ μ, μ ∈ o) → ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      IsUnit (multiscaleOneFormOperator univ L k (fun _ ↦ univ)
          (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
          (cellKernelMatrix L k (fun _ ↦ univ) (fun c x ↦ contourFrame _ L N k F
            (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
            (layer k (fun _ ↦ univ) c) x ρ))
          (levelLineSumMatrix univ o L k (fun _ ↦ univ)
            (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) a +
        (0 : Matrix (((ι → ZMod (towerSize L N k)) × ι) × κ)
          (((ι → ZMod (towerSize L N k)) × ι) × κ) ℂ).submatrix Subtype.val Subtype.val) := by
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) ρ hCρ hρ hL ha
  have hC : 0 ≤ Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, hK₀, -, hδ, -, hcK, hlam, hlamK, -, hεK,
    H⟩ := hΦ.exists_norm_euclideanField_inv_mul_rowMean_mulVec_le_of_rows hγ hε₀ hC hCρ hρ hL ha
  refine ⟨ν₀, fun N _ hN h4 k o ho ho' F hF ↦ ?_⟩
  have hL1 : 1 ≤ L := by omega
  have hLn : L ^ k ∣ towerSize L N k := ⟨N, towerSize_eq k⟩
  have h4L : 4 * L ^ k ≤ towerSize L N k := by
    rw [towerSize_eq]
    exact (Nat.mul_comm 4 (L ^ k)).le.trans (Nat.mul_le_mul_left _ h4)
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hd' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hd
  have hL1' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hlog : 0 < Real.log L := Real.log_pos hL1'
  have hm : 0 < min lam lamK := lt_min hlam hlamK
  obtain ⟨ν, hν, hνl, hνK, hθ₂, hcond₂⟩ := Multiscale.exists_rate_of_one_add_le hd hL1' hlam
    hlamK (ϱ := 1 + 16 * Fintype.card ι * Real.log L / min lam lamK) le_rfl
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hK4 : (0 : ℝ) < (4 * K₀)⁻¹ := inv_pos.2 (by positivity)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = Real.exp (2 * Fintype.card ι * ν) *
      (2 * Fintype.card ι + 2 / ν) := ⟨_, rfl⟩
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℝ, m₁ = (√(2 * a * (1 + (0 : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((ν + ν) * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + Fintype.card ι)) *
      ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card ι) L ν) := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by
    rw [hc₁]
    positivity
  have hm₁0 : 0 ≤ m₁ := by
    rw [hm₁]
    positivity
  have hC1 : 0 < 2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
      (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹) := by positivity
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = min (min (1 / 2) (ν / 2)) ((4 * K₀)⁻¹ /
      (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
        (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹)))) := ⟨_, rfl⟩
  have ht : 0 < t := by
    rw [ht_def]
    exact lt_min (lt_min (by norm_num) (half_pos hν)) (div_pos hK4 (by positivity))
  have ht1 : t ≤ 1 / 2 := by
    rw [ht_def]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have htν : t ≤ ν / 2 := by
    rw [ht_def]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have htB : t ≤ (4 * K₀)⁻¹ / (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 +
      4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹))) := by
    rw [ht_def]
    exact min_le_right _ _
  have he₀ : (L : ℝ) * √(Fintype.card κ) * 0 *
      Real.exp (2 * ν * ((((Fintype.card ι + 1 : ℕ) : ℝ)) * L + 2 * Fintype.card ι)) *
        layerSumConst (Fintype.card ι) L ν ≤ (4 * K₀)⁻¹ := by
    rw [mul_zero, zero_mul, zero_mul]
    exact hK4.le
  have hbud := conjugationBudget_le_of_le (Nat.cast_nonneg (Fintype.card ι))
    (sq_nonneg (L : ℝ)) hCρ hc₁0 le_rfl he₀ ht.le (ht1.trans (by norm_num)) hC1 htB
  rw [hc₁, hm₁] at hbud
  obtain ⟨μ, hμ_def⟩ : ∃ μ : ℝ, μ = min t (δ / 8) := ⟨_, rfl⟩
  have hμ : 0 < μ := by
    rw [hμ_def]
    exact lt_min ht (by positivity)
  have hμt : μ ≤ t := by
    rw [hμ_def]
    exact min_le_left _ _
  have hμ8 : μ ≤ δ / 8 := by
    rw [hμ_def]
    exact min_le_right _ _
  obtain ⟨ϱ, hϱ_def⟩ : ∃ ϱ : ℝ, ϱ = max ϱK (max (1 + 16 * Fintype.card ι * Real.log L /
      min lam lamK) (max (1 + 32 * Fintype.card ι * Real.log L / μ)
        (2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L))) := ⟨_, rfl⟩
  have hϱK' : ϱK ≤ ϱ := by
    rw [hϱ_def]
    exact le_max_left _ _
  have hϱ₂ : 1 + 16 * Fintype.card ι * Real.log L / min lam lamK ≤ ϱ := by
    rw [hϱ_def]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hϱμ32 : 1 + 32 * Fintype.card ι * Real.log L / μ ≤ ϱ := by
    rw [hϱ_def]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hdl : 0 ≤ Fintype.card ι * Real.log L / μ :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog.le) hμ.le
  have hϱμ : 1 + 16 * Fintype.card ι * Real.log L / μ ≤ ϱ := by
    have e16 : 16 * (Fintype.card ι : ℝ) * Real.log L / μ =
        16 * (Fintype.card ι * Real.log L / μ) := by ring
    have e32 : 32 * (Fintype.card ι : ℝ) * Real.log L / μ =
        32 * (Fintype.card ι * Real.log L / μ) := by ring
    rw [e16]
    rw [e32] at hϱμ32
    linarith
  have hcond8 : 2 * Fintype.card ι * Real.log L ≤ μ / 8 / 2 * (ϱ - 1) := by
    have h1 : 32 * (Fintype.card ι : ℝ) * Real.log L / μ ≤ ϱ - 1 := by linarith
    have h2 : 32 * (Fintype.card ι : ℝ) * Real.log L ≤ (ϱ - 1) * μ := (div_le_iff₀ hμ).1 h1
    linarith
  have hϱR : 2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L ≤ ϱ := by
    rw [hϱ_def]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hϱ₂1 : 0 < 16 * (Fintype.card ι : ℝ) * Real.log L / min lam lamK :=
    div_pos (by positivity) hm
  have hθ : Real.log L / (ϱ - 1) ≤ ν :=
    (div_le_div_of_nonneg_left hlog.le (by linarith) (by linarith)).trans hθ₂
  have hcondν : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) :=
    hcond₂.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  obtain ⟨hθμ, hcondμ⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1' hμ hϱμ
  obtain ⟨hgeom, hsep⟩ := isMultiscaleGeometry_const_univ_and_separated (ι := ι) hL1 hLn ϱ
  have h0 : ∀ b : (ι → ZMod (towerSize L N k)) × ι,
      euclideanField (0 : ((ι → ZMod (towerSize L N k)) × ι) × κ → ℂ) b = 0 := fun b ↦ by
    rw [euclideanField]
    exact WithLp.toLp_zero 2
  exact (H N k k (fun _ ↦ univ) o hgeom le_rfl (Nat.zero_le _) h4L hN ho ho' ϱ hϱK' hsep F hF 1
    0 le_rfl hεK.le (fun p ↦ by simp [plaquetteHolonomy, squareHolonomy]) (Fintype.card ι + 1)
    hϱR ν hν hcondν ν hν hνl hνK hθ hcondν
    (levelLineSumMatrix univ o L k (fun _ ↦ univ)
      (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) 0 1
    zero_le_one
    (fun c b h ↦ levelLineSumMatrix_block_eq_zero_of_lt_dist o hgeom _ c b (by
      push_cast at h
      exact h))
    (fun c ↦ ⟨1, fun w ↦ by simp⟩) (fun c b ↦ norm_levelLineSumMatrix_block_le o _ c b) 0 0
    le_rfl isHermitian_zero
    (fun w b ↦ by
      rw [zero_mulVec, h0 b, norm_zero]
      exact mul_nonneg (div_nonneg le_rfl (sq_nonneg _))
        (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
    (by simpa using hK4.le) t ht.le ht1 htν hbud μ hμ hμt (by linarith) (by linarith) hθμ hcondμ
    (by norm_num) hcond8).1


/-- **The density kernel of the constrained minimiser for every uniformly averaging frame family,
a class of rows and a Hermitian part in the sup form: value and covariant gradient** (REDUCTION of
the first two entries of T. Bałaban, CMP 99 (1985), 389, (3.133), for `H = G Q* (Q G Q*)⁻¹`,
`G = (G⁻¹(Q) + E)⁻¹`, to the hypotheses on the rows `Q` and on `E` and the regime of the two
frame-class theorems it combines; AGAINST THE PRINT, FIRST: the torus in the place of the domain
`Ω₀` with Dirichlet conditions on `Ω₀ᶜ`; the plaquettes only; the print's own normalisation is not
used: the statement is for the density kernel `H m`, `m_c = L^{j(c)}`): for every `g` living on one
coarse bond `u`, `‖(H m g)(x, ν)‖ ≤ A₀ B L² (2 d κ_{r/2}) m_u^{-d} e^{-(r/4) D(r(x), a_u)} ‖g‖` and
the covariant gradient is at most the same with `ℓ(x)⁻¹`, where `A₀ = 2 c_p κ_{μ/4} F₀ κ_{μ/8}
K_Q e^{(μ/8) R_D}` is the constant of the columns of `G Q_meanᴴ`
(`IsUniformAveragingFrame.exists_norm_euclideanField_inv_mul_rowMean_mulVec_le_of_rows`),
`B = 2 c L^{|1 - d/2|}` and `t_C / 2` the constant and the rate of the blocks of
`m (Q G Q*)⁻¹ m`
(`IsUniformAveragingFrame.exists_blockNorm_scale_inv_lineCovariance_scale_le_of_rows`, whose
constants are primed here), `r = min (μ/8) (t_C/2)`, and `a_u` is the anchor of `u`. Proof:
`Multiscale.norm_euclideanField_constrainedMinimizer_mul_mulVec_le_of_covariant_bounds`. Premises
beyond the two theorems: `8 θ ≤ r` and the counting condition at `r/2` (regime-dependent, with the
separation, the counting conditions, the smallness of `ε`, `q₂`, `e`, the two budgets at `t`,
`δ₁ + δ₂ < 1`, the rate conditions and the volume). -/
theorem IsUniformAveragingFrame.exists_norm_constrainedMinimizer_mul_mulVec_le_of_rows
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ K₀ c_p δ c_g c_K lam lamK ϱK εK : ℝ, ∃ ν₀ : ℕ,
    ∃ K₀' c_g' c_K' lam' lamK' ϱK' εK' : ℝ, 0 < K₀ ∧ 0 ≤ c_p ∧ 0 < δ ∧ 0 ≤ c_g ∧
    0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱK ∧ 0 < εK ∧ 0 < K₀' ∧ 0 ≤ c_g' ∧ 0 ≤ c_K' ∧
    0 < lam' ∧ 0 < lamK' ∧ 1 < ϱK' ∧ 0 < εK' ∧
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
                (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l))) *ᵥ v) (c, i))‖ ^ 2 ≤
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
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l)))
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
      IsUnit T ∧
      ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
        (∀ r, g r ≠ 0 → r.1 = u) → ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ : ι),
      ‖euclideanField (fun b ↦ ((constrainedMinimizer T⁻¹
          (Q.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
          ⟨b, Or.inl (mem_univ _)⟩) (x, ν₁)‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ *
          layerSumConst (Fintype.card ι) L (μ / 8) *
          (KQ * Real.exp (μ / 8 * (((R : ℝ) + 1) * L + Fintype.card ι))) *
          (2 * cC * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
            (min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 2)) *
          (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 4 *
            layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
          √(∑ r, ‖g r‖ ^ 2) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          fun s ↦ ((constrainedMinimizer T⁻¹
          (Q.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
            ⟨((s.1, ν₁), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ *
          layerSumConst (Fintype.card ι) L (μ / 8) *
          (KQ * Real.exp (μ / 8 * (((R : ℝ) + 1) * L + Fintype.card ι))) *
          (2 * cC * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
            (min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 2)) *
          (layerScale L k Ω x)⁻¹ *
          (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 4 *
            layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
          √(∑ r, ‖g r‖ ^ 2) := by
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, hϱK,
    hεK, H1⟩ :=
    hΦ.exists_norm_euclideanField_inv_mul_rowMean_mulVec_le_of_rows hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨K₀', c_g', c_K', lam', lamK', ϱK', εK', hK₀', hcg', hcK', hlam', hlamK', hϱK', hεK',
    H3⟩ := hΦ.exists_blockNorm_scale_inv_lineCovariance_scale_le_of_rows hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, hϱK, hεK, hK₀', hcg', hcK', hlam', hlamK', hϱK', hεK',
    fun N K _ k Ω o hgeom hkK hM' h4L hN ho ho' ϱ hϱ h12 hϱ' hϱA hϱA₂ hϱA₃ hsep F hF U ε hε hεε
      hεε' hU R hR σ hσ hcond ν hν hνl hνK hθ hνl' hνK' hcondν Q q₂ KQ hq₂ hKQ hB1 hB2a hB2b E e
      he hH hE1 hβe hβe' t ht ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂
      hδ₁ hδ₂ hδ ν' hν' hν't hcond' cC y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH ↦ ?_⟩
  have h1 := H1 N K k Ω o hgeom hkK hM' h4L hN ho ho' ϱ hϱ hsep F hF U ε hε hεε hU R hR σ hσ hcond
    ν hν hνl hνK hθ hcondν Q q₂ KQ hKQ hB1 hB2a hB2b E e he hH hE1 hβe t ht ht1 htν hbud μ hμ
    hμt hμδ hμν hθμ hcondμ hsmall hcond8
  have h3 := H3 N K k Ω o hgeom hkK hM' h12 ho ho' ϱ hϱ' hϱA hϱA₂ hϱA₃ hsep F hF U ε hε hεε' hU R
    hR σ hσ hcond ν hν hνl' hνK' hθ hcondν Q q₂ hq₂ hB1 hB2a E e he hH hE1 hβe' t ht ht1 htν hbud'
    δ₁ δ₂ hδ₁ hδ₂ hδ ν' hν' hν't hcond' cC y₀ a₀ hc hy₀ ha₀ hθC
  have hϱ1 : 1 < ϱ := hϱK.trans_le hϱ
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hθ0 : 0 < Real.log L / (ϱ - 1) := div_pos (Real.log_pos hL1) (by linarith)
  have hρ0 : 0 < min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2 :=
    lt_of_lt_of_le (by linarith) (hθH.trans (min_le_right _ _))
  have hcC : 0 ≤ cC := by
    rw [hc]
    positivity
  have hκσ := layerSumConst_nonneg (Fintype.card ι) L σ
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hκμ := layerSumConst_nonneg (Fintype.card ι) L μ
  have hκμ2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
  have hκμ4 := layerSumConst_nonneg (Fintype.card ι) L (μ / 4)
  have hκμ8 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8)
  intro T F₀
  have hF₀ : 0 ≤ F₀ := by
    simp only [F₀]
    positivity
  refine ⟨h1.1, fun u g hg x ν₁ ↦ ?_⟩
  exact norm_euclideanField_constrainedMinimizer_mul_mulVec_le_of_covariant_bounds hgeom hϱ1 hsep
    (fun l ↦ ρ (φ (U l))) T⁻¹ Q (by positivity) (by positivity) (by linarith) hρ0 hθH hcondH
    h1.2 h3 u hg x ν₁

/-- **Witness of the hypotheses of
`IsUniformAveragingFrame.exists_norm_constrainedMinimizer_mul_mulVec_le_of_rows`,
jointly**: at the data of the witnesses of the two frame-class theorems it combines (the frame
family of the print's average, `N ≥ ν₀` with `N ≥ 12 L + 2`, the constant domains, the trivial gauge
field with `ε = 0`, the rows `Q(1)` at `R = d + 1`, `q₂ = 0`, `K_Q = 1`, `E = 0`, `e = 0`,
`δ₁ = δ₂ = 0`, `σ = ν`), with one rate `ν` for both pairs of rate bounds (at
`1 + 16 d log L / min (min λ λ') (min λ_K λ_K')`), one budget rate `t` below both budgets
(`conjugationBudget_le_of_le` twice), `μ = min t (δ/8)`, `ν' = t/2`, the constants `c`, `y₀`,
`a₀` of the kernel theorem, `r = min (μ/8) (t_C/2)` and a separation `ϱ` above every threshold
(among them `1 + 32 d log L / μ`, `1 + (|1 - d/2| + 1) log L / (t_C/2)` and
`1 + 8 (d + 1) log L / r`), all the hypotheses hold together, for every depth `k`, ordering `o`
and contour family `F`; the conclusion's first conjunct is stated.
Exercises: (i) premise satisfiability only. The smallness of `q₂`, `e`, `ε`, `t`, `μ` and `r`,
the size of `ϱ` and of the volume are regime-dependent. -/
theorem exists_norm_constrainedMinimizer_mul_mulVec_le_of_rows_contourFrame_const_univ
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) {Cρ : ℝ}
    (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ν₀ : ℕ, ∀ (N : ℕ) [NeZero N], ν₀ ≤ N → 12 * L + 2 ≤ N → ∀ (k : ℕ) (o : List ι),
      o.Nodup → (∀ μ, μ ∈ o) → ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      IsUnit (multiscaleOneFormOperator univ L k (fun _ ↦ univ)
          (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
          (cellKernelMatrix L k (fun _ ↦ univ) (fun c x ↦ contourFrame _ L N k F
            (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
            (layer k (fun _ ↦ univ) c) x ρ))
          (levelLineSumMatrix univ o L k (fun _ ↦ univ)
            (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) a +
        (0 : Matrix (((ι → ZMod (towerSize L N k)) × ι) × κ)
          (((ι → ZMod (towerSize L N k)) × ι) × κ) ℂ).submatrix Subtype.val Subtype.val) := by
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) ρ hCρ hρ hL ha
  have hC : 0 ≤ Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    hK₀, -, hδ, -, hcK, hlam, hlamK, -, hεK, hK₀', -, hcK', hlam', hlamK', -, hεK', H⟩ :=
    hΦ.exists_norm_constrainedMinimizer_mul_mulVec_le_of_rows hγ hε₀ hC hCρ hρ
      hL ha
  refine ⟨ν₀, fun N _ hN h12N k o ho ho' F hF ↦ ?_⟩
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
  obtain ⟨μ, hμ_def⟩ : ∃ μ : ℝ, μ = min t (δ / 8) := ⟨_, rfl⟩
  have hμ : 0 < μ := by
    rw [hμ_def]
    exact lt_min ht (by positivity)
  have hμt : μ ≤ t := by
    rw [hμ_def]
    exact min_le_left _ _
  have hμ8 : μ ≤ δ / 8 := by
    rw [hμ_def]
    exact min_le_right _ _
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
  obtain ⟨ϱ, hϱ_def⟩ : ∃ ϱ : ℝ, ϱ = max ϱK (max ϱK' (max (1 + 16 * Fintype.card ι * Real.log L /
      min (min lam lam') (min lamK lamK')) (max (1 + 32 * Fintype.card ι * Real.log L / μ)
        (max (1 + 16 * Fintype.card ι * Real.log L / (4 * (t / 2)))
          (max (2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L)
            (max (2 * Fintype.card ι * ((L : ℝ) + 2) + 3)
              (max (4 * Fintype.card ι * (L : ℝ))
                (max (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L)
                  (max (1 + (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L / (tC / 2))
                    (1 + 8 * (Fintype.card ι + 1) * Real.log L / r₀)))))))))) := ⟨_, rfl⟩
  have hall : ϱK ≤ ϱ ∧ ϱK' ≤ ϱ ∧
      1 + 16 * Fintype.card ι * Real.log L / min (min lam lam') (min lamK lamK') ≤ ϱ ∧
      1 + 32 * Fintype.card ι * Real.log L / μ ≤ ϱ ∧
      1 + 16 * Fintype.card ι * Real.log L / (4 * (t / 2)) ≤ ϱ ∧
      2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L ≤ ϱ ∧
      2 * Fintype.card ι * ((L : ℝ) + 2) + 3 ≤ ϱ ∧ 4 * Fintype.card ι * (L : ℝ) ≤ ϱ ∧
      2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L ≤ ϱ ∧
      1 + (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L / (tC / 2) ≤ ϱ ∧
      1 + 8 * (Fintype.card ι + 1) * Real.log L / r₀ ≤ ϱ := by
    rw [hϱ_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [le_max_iff, le_refl, true_or, or_true]
  obtain ⟨hϱK1, hϱK3, hϱ₂, hϱμ32, hϱμ, hϱR, hϱ5, hϱA₂, hϱA₃, hϱθ, hϱr⟩ := hall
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
  have hr8 : 8 * (Fintype.card ι + 1) * Real.log L ≤ (ϱ - 1) * r₀ :=
    (div_le_iff₀ hr₀).1 (by linarith only [hϱr])
  have hdlog : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog.le
  have hθH : 8 * (Real.log L / (ϱ - 1)) ≤ r₀ := by
    rw [mul_div_assoc', div_le_iff₀ hϱ1]
    linarith only [hr8, hdlog]
  have hcondH : 2 * Fintype.card ι * Real.log L ≤ r₀ / 2 / 2 * (ϱ - 1) := by
    linarith only [hr8, hlog]
  obtain ⟨hgeom, hsep⟩ := isMultiscaleGeometry_const_univ_and_separated (ι := ι) hL1 hLn ϱ
  have h0 : ∀ b : (ι → ZMod (towerSize L N k)) × ι,
      euclideanField (0 : ((ι → ZMod (towerSize L N k)) × ι) × κ → ℂ) b = 0 := fun b ↦ by
    rw [euclideanField]
    exact WithLp.toLp_zero 2
  rw [htC] at hθC hr₀_def
  rw [hr₀_def] at hθH hcondH
  exact (H N k k (fun _ ↦ univ) o hgeom le_rfl (Nat.zero_le _) h4L hN ho ho' ϱ hϱK1 hn hϱK3 hϱA
    hϱA₂ hϱA₃ hsep F hF 1 0 le_rfl hεK.le hεK'.le
    (fun p ↦ by simp [plaquetteHolonomy, squareHolonomy]) (Fintype.card ι + 1) hϱR ν hν hcondν
    ν hν hνl hνK hθ hνl' hνK' hcondν
    (levelLineSumMatrix univ o L k (fun _ ↦ univ)
      (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) 0 1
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
    (by linarith only []) hcond' c y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH).1


/-- **The constrained Green operator `G̃ = (1 - H Q) G` on the sources of one cell for every
uniformly averaging frame family, a class of rows and a Hermitian part in the sup form** (REDUCTION,
to the hypotheses on the rows `Q` and on `E` and the regime of the two frame-class theorems it
combines, of one-cell bounds for `G̃ = (1 - H Q) G = G - G Q* (Q G Q*)⁻¹ Q G`, the form of
T. Bałaban, CMP 99 (1985), 389, (3.143), with `H = G Q* (Q G Q*)⁻¹`, `G = (G⁻¹(Q) + E)⁻¹`;
AGAINST THE PRINT, FIRST: the torus in the place of the domain `Ω₀` with Dirichlet conditions on
`Ω₀ᶜ`; the plaquettes only): the one-cell bounds of `G` itself (constant `C_G`, rate `μ/4`, as in
`IsUniformAveragingFrame.exists_pointwise_inv_add_le_of_rows`, with the same constants), and for
every source `f` on the cell of a corner `c'` with
colour vectors at most `M`, `‖(G̃ f)(x, ν)‖ ≤ C_G̃ M ℓ(x)² e^{-(r/16) D(r(x), c')}` and the
covariant gradient is at most `C_G̃ M ℓ(x) e^{-(r/16) D(r(x), c')}`, where
`C_G̃ = C_G + C_H A_Q C_G L² (2 d κ_{r/8})`, `C_G = 2 c_p κ_{μ/4} F₀` is the constant of the
one-cell bounds of `G` (`IsUniformAveragingFrame.exists_pointwise_inv_add_le_of_rows`, rate `μ/4`),
`C_H` is the constant of the density kernel `H m`
(`IsUniformAveragingFrame.exists_norm_constrainedMinimizer_mul_mulVec_le_of_rows`, rate `r/4`),
`A_Q = d (2 R + 1)^d K_Q L² e^{(μ/4) R_D}`, `r = min (μ/8) (t_C/2)`. Proof: the two frame-class
theorems and `Multiscale.norm_euclideanField_one_sub_constrainedMinimizer_mul_mulVec_le_of_cells`
(column rate `μ/8`, correction at the rate `r/4`). Premises
beyond those of the density kernel: `8 θ ≤ r/4` and the counting condition at `r/8`
(regime-dependent, like the separation, the counting conditions, the smallness of `ε`, `q₂`, `e`,
the two budgets at `t`, `δ₁ + δ₂ < 1`, the rate conditions and the volume). -/
theorem IsUniformAveragingFrame.exists_norm_constrainedGreen_mulVec_le_of_rows
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ K₀ c_p δ c_g c_K lam lamK ϱK εK : ℝ, ∃ ν₀ : ℕ,
    ∃ K₀' c_g' c_K' lam' lamK' ϱK' εK' : ℝ, 0 < K₀ ∧ 0 ≤ c_p ∧ 0 < δ ∧ 0 ≤ c_g ∧
    0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱK ∧ 0 < εK ∧ 0 < K₀' ∧ 0 ≤ c_g' ∧ 0 ≤ c_K' ∧
    0 < lam' ∧ 0 < lamK' ∧ 1 < ϱK' ∧ 0 < εK' ∧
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
                (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l))) *ᵥ v) (c, i))‖ ^ 2 ≤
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
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l)))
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
      IsUnit T ∧
      (∀ c₂ : ι → ZMod (towerSize L N K), layerCorner L k Ω c₂ = c₂ →
      ∀ f₂ : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f₂ i ≠ 0 → layerCorner L k Ω i.1.1.1 = c₂) → ∀ M₂ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f₂ ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₂) →
      ∀ (x₂ : ι → ZMod (towerSize L N K)) (ν₂ : ι),
      ‖euclideanField (fun b ↦ (T⁻¹ *ᵥ f₂) ⟨b, Or.inl (mem_univ _)⟩) (x₂, ν₂)‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ * M₂ * layerScale L k Ω x₂ ^ 2 *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x₂) c₂)) ∧
      ∀ μ₂ : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f₂) ⟨((s.1, ν₂), s.2), Or.inl (mem_univ _)⟩) (x₂, μ₂)‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ * M₂ * layerScale L k Ω x₂ *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x₂) c₂))) ∧
      ∀ c' : ι → ZMod (towerSize L N K), layerCorner L k Ω c' = c' →
      ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c') → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ : ι),
      ‖euclideanField (fun b ↦ (((1 - constrainedMinimizer T⁻¹
          (Q.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          Q.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) * T⁻¹) *ᵥ f)
          ⟨b, Or.inl (mem_univ _)⟩) (x, ν₁)‖ ≤
        (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ +
          2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ *
          layerSumConst (Fintype.card ι) L (μ / 8) *
          (KQ * Real.exp (μ / 8 * (((R : ℝ) + 1) * L + Fintype.card ι))) *
          (2 * cC * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
            (min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 2)) *
          (Fintype.card ι * (2 * R + 1) ^ Fintype.card ι * KQ * (L : ℝ) ^ 2 *
            Real.exp (μ / 4 * (((R : ℝ) + 1) * L + Fintype.card ι))) *
          (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
            (min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 4 / 2))) * M₀ *
          layerScale L k Ω x ^ 2 *
          Real.exp (-(min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 4 / 4 *
            layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c')) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          fun s ↦ (((1 - constrainedMinimizer T⁻¹
          (Q.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          Q.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) * T⁻¹) *ᵥ f)
            ⟨((s.1, ν₁), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ +
          2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ *
          layerSumConst (Fintype.card ι) L (μ / 8) *
          (KQ * Real.exp (μ / 8 * (((R : ℝ) + 1) * L + Fintype.card ι))) *
          (2 * cC * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
            (min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 2)) *
          (Fintype.card ι * (2 * R + 1) ^ Fintype.card ι * KQ * (L : ℝ) ^ 2 *
            Real.exp (μ / 4 * (((R : ℝ) + 1) * L + Fintype.card ι))) *
          (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
            (min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 4 / 2))) * M₀ *
          layerScale L k Ω x *
          Real.exp (-(min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 4 / 4 *
            layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c')) := by
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, hϱK,
    hεK, H1⟩ := hΦ.exists_pointwise_inv_add_le_of_rows hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨K₀', c_g', c_K', lam', lamK', ϱK', εK', hK₀', hcg', hcK', hlam', hlamK', hϱK', hεK',
    H3⟩ := hΦ.exists_blockNorm_scale_inv_lineCovariance_scale_le_of_rows hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, hϱK, hεK, hK₀', hcg', hcK', hlam', hlamK', hϱK', hεK',
    fun N K _ k Ω o hgeom hkK hM' h4L hN ho ho' ϱ hϱ h12 hϱ' hϱA hϱA₂ hϱA₃ hsep F hF U ε hε hεε
      hεε' hU R hR σ hσ hcond ν hν hνl hνK hθ hνl' hνK' hcondν Q q₂ KQ hq₂ hKQ hB1 hB2a hB2b E e
      he hH hE1 hβe hβe' t ht ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂
      hδ₁ hδ₂ hδ ν' hν' hν't hcond' cC y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH hθG hcondG ↦ ?_⟩
  have h1 := H1 N K k Ω o hgeom hkK hM' h4L hN ho ho' ϱ hϱ hsep F hF U ε hε hεε hU R hR σ hσ hcond
    ν hν hνl hνK hθ hcondν Q q₂ KQ hKQ hB1 hB2a hB2b E e he hH hE1 hβe t ht ht1 htν hbud μ hμ
    hμt hμδ hμν hθμ hcondμ hsmall
  have h3 := H3 N K k Ω o hgeom hkK hM' h12 ho ho' ϱ hϱ' hϱA hϱA₂ hϱA₃ hsep F hF U ε hε hεε' hU R
    hR σ hσ hcond ν hν hνl' hνK' hθ hcondν Q q₂ hq₂ hB1 hB2a E e he hH hE1 hβe' t ht ht1 htν hbud'
    δ₁ δ₂ hδ₁ hδ₂ hδ ν' hν' hν't hcond' cC y₀ a₀ hc hy₀ ha₀ hθC
  have hϱ1 : 1 < ϱ := hϱK.trans_le hϱ
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hθ0 : 0 < Real.log L / (ϱ - 1) := div_pos (Real.log_pos hL1) (by linarith)
  have hρ0 : 0 < min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2 :=
    lt_of_lt_of_le (by linarith) (hθH.trans (min_le_right _ _))
  have hσ0 : 0 < min (μ / 8)
      (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 4 :=
    lt_of_lt_of_le (by linarith) hθG
  have hσG : min (μ / 8)
      (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 4 ≤ μ / 4 := by
    have hm8 : min (μ / 8)
        (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) ≤ μ / 8 :=
      min_le_left _ _
    linarith
  have hcC : 0 ≤ cC := by
    rw [hc]
    positivity
  have hκσ := layerSumConst_nonneg (Fintype.card ι) L σ
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hκμ := layerSumConst_nonneg (Fintype.card ι) L μ
  have hκμ2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
  have hκμ4 := layerSumConst_nonneg (Fintype.card ι) L (μ / 4)
  have hκμ8 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8)
  have hκH := layerSumConst_nonneg (Fintype.card ι) L
    (min (μ / 8) (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 2)
  intro T F₀
  have hF₀ : 0 ≤ F₀ := by
    simp only [F₀]
    positivity
  have hG' : ∀ c₂ : ι → ZMod (towerSize L N K), layerCorner L k Ω c₂ = c₂ →
      ∀ f₂ : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f₂ i ≠ 0 → layerCorner L k Ω i.1.1.1 = c₂) → ∀ M₂ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f₂ ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₂) →
      ∀ (x₂ : ι → ZMod (towerSize L N K)) (ν₂ : ι),
      ‖euclideanField (fun b ↦ (T⁻¹ *ᵥ f₂) ⟨b, Or.inl (mem_univ _)⟩) (x₂, ν₂)‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ * M₂ * layerScale L k Ω x₂ ^ 2 *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x₂) c₂)) ∧
      ∀ μ₂ : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f₂) ⟨((s.1, ν₂), s.2), Or.inl (mem_univ _)⟩) (x₂, μ₂)‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ * M₂ * layerScale L k Ω x₂ *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x₂) c₂)) :=
    fun c₂ hc₂ f₂ hf₂ M₂ hM₂ x₂ ν₂ ↦ ⟨((h1.2 c₂ hc₂ f₂ hf₂ M₂ hM₂ x₂ ν₂).1).trans_eq (by ring),
      fun μ₂ ↦ ((h1.2 c₂ hc₂ f₂ hf₂ M₂ hM₂ x₂ ν₂).2 μ₂).trans_eq (by ring)⟩
  refine ⟨h1.1, hG', fun c' hc' f hf M₀ hM x ν₁ ↦ ?_⟩
  exact norm_euclideanField_one_sub_constrainedMinimizer_mul_mulVec_le_of_cells hgeom hϱ1 hsep hR
    (fun l ↦ ρ (φ (U l))) T⁻¹ (by positivity) hG' Q hKQ hB1 hB2b (r := μ / 8) (by linarith)
    hκμ8 (fun y ↦ sum_exp_neg_layerDist_corner_le hgeom hϱ1 hsep (by linarith) (by linarith)
      hcond8 y) (by positivity) hρ0 hθH hcondH h3 hσ0 le_rfl hσG hθG hcondG c' hc' f hf M₀ hM x ν₁

/-- **Witness of the hypotheses of
`IsUniformAveragingFrame.exists_norm_constrainedGreen_mulVec_le_of_rows`, jointly**: at the data of
the witness of the density kernel of the constrained minimiser (the frame family of the print's
average, `N ≥ ν₀` with `N ≥ 12 L + 2`, the constant domains, the trivial gauge field with `ε = 0`,
the rows `Q(1)` at `R = d + 1`, `q₂ = 0`, `K_Q = 1`, `E = 0`, `e = 0`, `δ₁ = δ₂ = 0`, `σ = ν`,
one rate `ν` for both pairs of rate bounds, one budget rate `t`, `μ = min t (δ/8)`, `ν' = t/2`,
`r = min (μ/8) (t_C/2)`), with the separation term `1 + 8 (d + 1) log L / r` raised to
`1 + 32 (d + 1) log L / r` (for `8 θ ≤ r/4` and the counting condition at `r/8`), all the
hypotheses hold together, for every depth `k`, ordering `o` and contour family `F`; the
conclusion's first conjunct is stated.
Exercises: (i) premise satisfiability only. The smallness of `q₂`, `e`, `ε`, `t`, `μ` and `r`,
the size of `ϱ` and of the volume are regime-dependent. -/
theorem exists_norm_constrainedGreen_mulVec_le_of_rows_contourFrame_const_univ
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) {Cρ : ℝ}
    (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ν₀ : ℕ, ∀ (N : ℕ) [NeZero N], ν₀ ≤ N → 12 * L + 2 ≤ N → ∀ (k : ℕ) (o : List ι),
      o.Nodup → (∀ μ, μ ∈ o) → ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      IsUnit (multiscaleOneFormOperator univ L k (fun _ ↦ univ)
          (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
          (cellKernelMatrix L k (fun _ ↦ univ) (fun c x ↦ contourFrame _ L N k F
            (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
            (layer k (fun _ ↦ univ) c) x ρ))
          (levelLineSumMatrix univ o L k (fun _ ↦ univ)
            (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) a +
        (0 : Matrix (((ι → ZMod (towerSize L N k)) × ι) × κ)
          (((ι → ZMod (towerSize L N k)) × ι) × κ) ℂ).submatrix Subtype.val Subtype.val) := by
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) ρ hCρ hρ hL ha
  have hC : 0 ≤ Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    hK₀, -, hδ, -, hcK, hlam, hlamK, -, hεK, hK₀', -, hcK', hlam', hlamK', -, hεK', H⟩ :=
    hΦ.exists_norm_constrainedGreen_mulVec_le_of_rows hγ hε₀ hC hCρ hρ hL ha
  refine ⟨ν₀, fun N _ hN h12N k o ho ho' F hF ↦ ?_⟩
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
  obtain ⟨μ, hμ_def⟩ : ∃ μ : ℝ, μ = min t (δ / 8) := ⟨_, rfl⟩
  have hμ : 0 < μ := by
    rw [hμ_def]
    exact lt_min ht (by positivity)
  have hμt : μ ≤ t := by
    rw [hμ_def]
    exact min_le_left _ _
  have hμ8 : μ ≤ δ / 8 := by
    rw [hμ_def]
    exact min_le_right _ _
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
  obtain ⟨ϱ, hϱ_def⟩ : ∃ ϱ : ℝ, ϱ = max ϱK (max ϱK' (max (1 + 16 * Fintype.card ι * Real.log L /
      min (min lam lam') (min lamK lamK')) (max (1 + 32 * Fintype.card ι * Real.log L / μ)
        (max (1 + 16 * Fintype.card ι * Real.log L / (4 * (t / 2)))
          (max (2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L)
            (max (2 * Fintype.card ι * ((L : ℝ) + 2) + 3)
              (max (4 * Fintype.card ι * (L : ℝ))
                (max (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L)
                  (max (1 + (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L / (tC / 2))
                    (1 + 32 * (Fintype.card ι + 1) * Real.log L / r₀)))))))))) := ⟨_, rfl⟩
  have hall : ϱK ≤ ϱ ∧ ϱK' ≤ ϱ ∧
      1 + 16 * Fintype.card ι * Real.log L / min (min lam lam') (min lamK lamK') ≤ ϱ ∧
      1 + 32 * Fintype.card ι * Real.log L / μ ≤ ϱ ∧
      1 + 16 * Fintype.card ι * Real.log L / (4 * (t / 2)) ≤ ϱ ∧
      2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L ≤ ϱ ∧
      2 * Fintype.card ι * ((L : ℝ) + 2) + 3 ≤ ϱ ∧ 4 * Fintype.card ι * (L : ℝ) ≤ ϱ ∧
      2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L ≤ ϱ ∧
      1 + (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L / (tC / 2) ≤ ϱ ∧
      1 + 32 * (Fintype.card ι + 1) * Real.log L / r₀ ≤ ϱ := by
    rw [hϱ_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [le_max_iff, le_refl, true_or, or_true]
  obtain ⟨hϱK1, hϱK3, hϱ₂, hϱμ32, hϱμ, hϱR, hϱ5, hϱA₂, hϱA₃, hϱθ, hϱr⟩ := hall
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
  have hr8 : 32 * (Fintype.card ι + 1) * Real.log L ≤ (ϱ - 1) * r₀ :=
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
  obtain ⟨hgeom, hsep⟩ := isMultiscaleGeometry_const_univ_and_separated (ι := ι) hL1 hLn ϱ
  have h0 : ∀ b : (ι → ZMod (towerSize L N k)) × ι,
      euclideanField (0 : ((ι → ZMod (towerSize L N k)) × ι) × κ → ℂ) b = 0 := fun b ↦ by
    rw [euclideanField]
    exact WithLp.toLp_zero 2
  rw [htC] at hθC hr₀_def
  rw [hr₀_def] at hθH hcondH hθG hcondG
  exact (H N k k (fun _ ↦ univ) o hgeom le_rfl (Nat.zero_le _) h4L hN ho ho' ϱ hϱK1 hn hϱK3 hϱA
    hϱA₂ hϱA₃ hsep F hF 1 0 le_rfl hεK.le hεK'.le
    (fun p ↦ by simp [plaquetteHolonomy, squareHolonomy]) (Fintype.card ι + 1) hϱR ν hν hcondν
    ν hν hνl hνK hθ hνl' hνK' hcondν
    (levelLineSumMatrix univ o L k (fun _ ↦ univ)
      (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) 0 1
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
    (by linarith only []) hcond' c y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH hθG hcondG).1

/-- **The weighted bounds of `G` and of `G̃ = (1 - H Q) G` for every uniformly averaging frame
family, a class of rows and a Hermitian part in the sup form** (REDUCTION, to the hypotheses of
`IsUniformAveragingFrame.exists_norm_constrainedGreen_mulVec_le_of_rows` and two more regime
conditions, of the maps `G : X_p → X_{p+2}`, `G̃ : X_p → X_{p+2}`, `|p| ≤ 3`, in the cell-weighted
sup norms; AGAINST THE PRINT, FIRST: the torus in the place of the domain `Ω₀` with Dirichlet
conditions on `Ω₀ᶜ`; the plaquettes only): for every source with colour vectors
`‖f(z, ν)‖ ≤ B ℓ(z)^p e^{-r₁ D(r(z), c)}`, `r₁ ≥ r/32`, the fields `G f` and `G̃ f` have values at
most `C L^{|p|} κ_{r/64} B ℓ(x)^{p+2} e^{-(r/32) D(r(x), c)}` and covariant gradients at most the
same with `ℓ(x)^{p+1}`, with `C = C_G` for `G` and `C = C_G̃` for `G̃` (the constants of the
one-cell bounds, `IsUniformAveragingFrame.exists_pointwise_inv_add_le_of_rows` and
`IsUniformAveragingFrame.exists_norm_constrainedGreen_mulVec_le_of_rows`),
`r = min (μ/8) (t_C/2)`. Proof: the class theorem of the one-cell bounds of `G` and `G̃` (one set
of constants) and the cell summation with scale weights
`Multiscale.norm_euclideanField_mulVec_le_of_cells_zpow` (counting at `r/64`). Premises beyond
those of the one-cell bounds of `G̃`: `3 θ ≤ r/64` and the counting condition at `r/64`
(regime-dependent, like the separation and the other rate conditions). -/
theorem IsUniformAveragingFrame.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ K₀ c_p δ c_g c_K lam lamK ϱK εK : ℝ, ∃ ν₀ : ℕ,
    ∃ K₀' c_g' c_K' lam' lamK' ϱK' εK' : ℝ, 0 < K₀ ∧ 0 ≤ c_p ∧ 0 < δ ∧ 0 ≤ c_g ∧
    0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱK ∧ 0 < εK ∧ 0 < K₀' ∧ 0 ≤ c_g' ∧ 0 ≤ c_K' ∧
    0 < lam' ∧ 0 < lamK' ∧ 1 < ϱK' ∧ 0 < εK' ∧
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
                (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l))) *ᵥ v) (c, i))‖ ^ 2 ≤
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
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l)))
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
      IsUnit T ∧
      ∀ p : ℤ, p.natAbs ≤ 3 → ∀ (c : ι → ZMod (towerSize L N K))
        (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (B r₁ : ℝ),
      min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 32 ≤ r₁ →
      (∀ (z : ι → ZMod (towerSize L N K)) (ν₂ : ι),
        ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (z, ν₂)‖ ≤
          B * layerScale L k Ω z ^ p *
            Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω z) c))) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ : ι),
      (‖euclideanField (fun b ↦ (T⁻¹ *ᵥ f)
          ⟨b, Or.inl (mem_univ _)⟩) (x, ν₁)‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ *
          (L : ℝ) ^ p.natAbs *
          layerSumConst (Fintype.card ι) L
          (min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 64) * B *
          layerScale L k Ω x ^ (p + 2) *
          Real.exp (-(min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 32 *
            layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f)
            ⟨((s.1, ν₁), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ *
          (L : ℝ) ^ p.natAbs *
          layerSumConst (Fintype.card ι) L
          (min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 64) * B *
          layerScale L k Ω x ^ (p + 1) *
          Real.exp (-(min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 32 *
            layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c))) ∧
      (‖euclideanField (fun b ↦ (((1 - constrainedMinimizer T⁻¹
          (Q.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          Q.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) * T⁻¹) *ᵥ f)
          ⟨b, Or.inl (mem_univ _)⟩) (x, ν₁)‖ ≤
        (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ +
          2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ *
          layerSumConst (Fintype.card ι) L (μ / 8) *
          (KQ * Real.exp (μ / 8 * (((R : ℝ) + 1) * L + Fintype.card ι))) *
          (2 * cC * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
            (min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 2)) *
          (Fintype.card ι * (2 * R + 1) ^ Fintype.card ι * KQ * (L : ℝ) ^ 2 *
            Real.exp (μ / 4 * (((R : ℝ) + 1) * L + Fintype.card ι))) *
          (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
            (min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 4 / 2))) *
          (L : ℝ) ^ p.natAbs *
          layerSumConst (Fintype.card ι) L
          (min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 64) * B *
          layerScale L k Ω x ^ (p + 2) *
          Real.exp (-(min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 32 *
            layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          fun s ↦ (((1 - constrainedMinimizer T⁻¹
          (Q.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          Q.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) * T⁻¹) *ᵥ f)
            ⟨((s.1, ν₁), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ +
          2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ *
          layerSumConst (Fintype.card ι) L (μ / 8) *
          (KQ * Real.exp (μ / 8 * (((R : ℝ) + 1) * L + Fintype.card ι))) *
          (2 * cC * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
            (min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 2)) *
          (Fintype.card ι * (2 * R + 1) ^ Fintype.card ι * KQ * (L : ℝ) ^ 2 *
            Real.exp (μ / 4 * (((R : ℝ) + 1) * L + Fintype.card ι))) *
          (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
            (min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 4 / 2))) *
          (L : ℝ) ^ p.natAbs *
          layerSumConst (Fintype.card ι) L
          (min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 64) * B *
          layerScale L k Ω x ^ (p + 1) *
          Real.exp (-(min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 32 *
            layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c))) := by
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, hϱK, hεK, hK₀', hcg', hcK', hlam', hlamK', hϱK', hεK',
    H5⟩ := hΦ.exists_norm_constrainedGreen_mulVec_le_of_rows hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, hϱK, hεK, hK₀', hcg', hcK', hlam', hlamK', hϱK', hεK',
    fun N K _ k Ω o hgeom hkK hM' h4L hN ho ho' ϱ hϱ h12 hϱ' hϱA hϱA₂ hϱA₃ hsep F hF U ε hε hεε
      hεε' hU R hR σ hσ hcond ν hν hνl hνK hθ hνl' hνK' hcondν Q q₂ KQ hq₂ hKQ hB1 hB2a hB2b E e he
      hH hE1 hβe hβe' t ht ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂ hδ₁
      hδ₂ hδ ν' hν' hν't hcond' cC y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH hθG hcondG h3θ h64 ↦ ?_⟩
  have h5 := H5 N K k Ω o hgeom hkK hM' h4L hN ho ho' ϱ hϱ h12 hϱ' hϱA hϱA₂ hϱA₃ hsep F hF U ε hε
    hεε hεε' hU R hR σ hσ hcond ν hν hνl hνK hθ hνl' hνK' hcondν Q q₂ KQ hq₂ hKQ hB1 hB2a hB2b E e
    he hH hE1 hβe hβe' t ht ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂ hδ₁
    hδ₂ hδ ν' hν' hν't hcond' cC y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH hθG hcondG
  have hϱ1 : 1 < ϱ := hϱK.trans_le hϱ
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hθ0 : 0 < Real.log L / (ϱ - 1) := div_pos (Real.log_pos hL1) (by linarith only [hϱ1])
  have hm8 : min (μ / 8)
      (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) ≤ μ / 8 :=
    min_le_left _ _
  have hν64 : 0 < min (μ / 8)
      (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 64 :=
    lt_of_lt_of_le (by linarith only [hθ0]) h3θ
  intro T F₀
  refine ⟨h5.1, fun p hp c f B r₁ hr₁ hf x ν₁ ↦ ?_⟩
  have hp3 : (p.natAbs : ℝ) ≤ 3 := by exact_mod_cast hp
  have hpθ : p.natAbs * (Real.log L / (ϱ - 1)) ≤ 3 * (Real.log L / (ϱ - 1)) :=
    mul_le_mul_of_nonneg_right hp3 hθ0.le
  have hνG : min (μ / 8)
      (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 64 ≤
      μ / 4 - p.natAbs * (Real.log L / (ϱ - 1)) - min (μ / 8)
        (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 32 := by
    linarith only [hpθ, h3θ, hm8, hμ]
  have hνGt : min (μ / 8)
      (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 64 ≤
      min (μ / 8) (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 4 / 4 -
        p.natAbs * (Real.log L / (ϱ - 1)) - min (μ / 8)
        (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 32 := by
    linarith only [hpθ, h3θ]
  have hr32 : 0 ≤ min (μ / 8)
      (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 32 := by
    linarith only [hν64]
  exact ⟨norm_euclideanField_mulVec_le_of_cells_zpow hgeom hϱ1 hsep (fun l ↦ ρ (φ (U l))) T⁻¹
    h5.2.1 p hr32 hr₁ (fun y ↦ sum_exp_neg_layerDist_corner_le hgeom hϱ1 hsep hν64 hνG h64 y) c f
    hf x ν₁,
    norm_euclideanField_mulVec_le_of_cells_zpow hgeom hϱ1 hsep (fun l ↦ ρ (φ (U l))) _ h5.2.2
    p hr32 hr₁ (fun y ↦ sum_exp_neg_layerDist_corner_le hgeom hϱ1 hsep hν64 hνGt h64 y) c f hf x ν₁⟩

/-- **Witness of the hypotheses of
`IsUniformAveragingFrame.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows`, jointly**:
at the data of the witness of the one-cell bounds of `G̃`
(`exists_norm_constrainedGreen_mulVec_le_of_rows_contourFrame_const_univ`), with the separation term
`1 + 32 (d + 1) log L / r` raised to `1 + 256 (d + 1) log L / r` (for `3 θ ≤ r/64` and the
counting condition at `r/64`), all the hypotheses hold together, for every depth `k`, ordering `o`
and contour family `F`; the conclusion's first conjunct is stated. The conclusion's own premises
hold at `p = 0`, `r₁ = r/32`.
Exercises: (i) premise satisfiability only. The smallness of `q₂`, `e`, `ε`, `t`, `μ` and `r`,
the size of `ϱ` and of the volume are regime-dependent. -/
theorem exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows_contourFrame_const_univ
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) {Cρ : ℝ}
    (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ν₀ : ℕ, ∀ (N : ℕ) [NeZero N], ν₀ ≤ N → 12 * L + 2 ≤ N → ∀ (k : ℕ) (o : List ι),
      o.Nodup → (∀ μ, μ ∈ o) → ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      IsUnit (multiscaleOneFormOperator univ L k (fun _ ↦ univ)
          (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
          (cellKernelMatrix L k (fun _ ↦ univ) (fun c x ↦ contourFrame _ L N k F
            (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
            (layer k (fun _ ↦ univ) c) x ρ))
          (levelLineSumMatrix univ o L k (fun _ ↦ univ)
            (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) a +
        (0 : Matrix (((ι → ZMod (towerSize L N k)) × ι) × κ)
          (((ι → ZMod (towerSize L N k)) × ι) × κ) ℂ).submatrix Subtype.val Subtype.val) := by
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) ρ hCρ hρ hL ha
  have hC : 0 ≤ Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    hK₀, -, hδ, -, hcK, hlam, hlamK, -, hεK, hK₀', -, hcK', hlam', hlamK', -, hεK', H⟩ :=
    hΦ.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows hγ hε₀ hC hCρ hρ hL ha
  refine ⟨ν₀, fun N _ hN h12N k o ho ho' F hF ↦ ?_⟩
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
  obtain ⟨μ, hμ_def⟩ : ∃ μ : ℝ, μ = min t (δ / 8) := ⟨_, rfl⟩
  have hμ : 0 < μ := by
    rw [hμ_def]
    exact lt_min ht (by positivity)
  have hμt : μ ≤ t := by
    rw [hμ_def]
    exact min_le_left _ _
  have hμ8 : μ ≤ δ / 8 := by
    rw [hμ_def]
    exact min_le_right _ _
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
  obtain ⟨ϱ, hϱ_def⟩ : ∃ ϱ : ℝ, ϱ = max ϱK (max ϱK' (max (1 + 16 * Fintype.card ι * Real.log L /
      min (min lam lam') (min lamK lamK')) (max (1 + 32 * Fintype.card ι * Real.log L / μ)
        (max (1 + 16 * Fintype.card ι * Real.log L / (4 * (t / 2)))
          (max (2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L)
            (max (2 * Fintype.card ι * ((L : ℝ) + 2) + 3)
              (max (4 * Fintype.card ι * (L : ℝ))
                (max (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L)
                  (max (1 + (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L / (tC / 2))
                    (1 + 256 * (Fintype.card ι + 1) * Real.log L / r₀)))))))))) := ⟨_, rfl⟩
  have hall : ϱK ≤ ϱ ∧ ϱK' ≤ ϱ ∧
      1 + 16 * Fintype.card ι * Real.log L / min (min lam lam') (min lamK lamK') ≤ ϱ ∧
      1 + 32 * Fintype.card ι * Real.log L / μ ≤ ϱ ∧
      1 + 16 * Fintype.card ι * Real.log L / (4 * (t / 2)) ≤ ϱ ∧
      2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L ≤ ϱ ∧
      2 * Fintype.card ι * ((L : ℝ) + 2) + 3 ≤ ϱ ∧ 4 * Fintype.card ι * (L : ℝ) ≤ ϱ ∧
      2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L ≤ ϱ ∧
      1 + (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L / (tC / 2) ≤ ϱ ∧
      1 + 256 * (Fintype.card ι + 1) * Real.log L / r₀ ≤ ϱ := by
    rw [hϱ_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [le_max_iff, le_refl, true_or, or_true]
  obtain ⟨hϱK1, hϱK3, hϱ₂, hϱμ32, hϱμ, hϱR, hϱ5, hϱA₂, hϱA₃, hϱθ, hϱr⟩ := hall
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
  exact (H N k k (fun _ ↦ univ) o hgeom le_rfl (Nat.zero_le _) h4L hN ho ho' ϱ hϱK1 hn hϱK3 hϱA
    hϱA₂ hϱA₃ hsep F hF 1 0 le_rfl hεK.le hεK'.le
    (fun p ↦ by simp [plaquetteHolonomy, squareHolonomy]) (Fintype.card ι + 1) hϱR ν hν hcondν
    ν hν hνl hνK hθ hνl' hνK' hcondν
    (levelLineSumMatrix univ o L k (fun _ ↦ univ)
      (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) 0 1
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
    (by linarith only []) hcond' c y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH hθG hcondG h3θ h64).1
end LatticeGauge

/-- info:
'LatticeGauge.Multiscale.layerScale_zpow_le_mul_exp_layerDist'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.layerScale_zpow_le_mul_exp_layerDist

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_mulVec_le_of_cells_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_mulVec_le_of_cells_zpow

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_conjTranspose_mulVec_le_of_block'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_conjTranspose_mulVec_le_of_block

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_mul_rowMean_mulVec_le_of_cells'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_mul_rowMean_mulVec_le_of_cells

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_constrainedMinimizer_mul_mulVec_le_of_covariant_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_constrainedMinimizer_mul_mulVec_le_of_covariant_bounds

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_euclideanField_inv_mul_rowMean_mulVec_le_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_euclideanField_inv_mul_rowMean_mulVec_le_of_rows

/-- info:
'LatticeGauge.exists_norm_euclideanField_inv_mul_rowMean_mulVec_le_of_rows_contourFrame_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_euclideanField_inv_mul_rowMean_mulVec_le_of_rows_contourFrame_const_univ

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_constrainedMinimizer_mul_mulVec_le_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_constrainedMinimizer_mul_mulVec_le_of_rows

/-- info:
'LatticeGauge.exists_norm_constrainedMinimizer_mul_mulVec_le_of_rows_contourFrame_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_constrainedMinimizer_mul_mulVec_le_of_rows_contourFrame_const_univ

/-- info:
'LatticeGauge.Multiscale.norm_toLp_rows_mulVec_le_of_decay'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_toLp_rows_mulVec_le_of_decay

/-- info:
'LatticeGauge.Multiscale.le_of_correction_chain'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.le_of_correction_chain

/-- info:
'LatticeGauge.Multiscale.norm_le_of_density_mulVec_diagonal_inv_of_decay'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_le_of_density_mulVec_diagonal_inv_of_decay

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_one_sub_mul_mul_mulVec_le_of_cells'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_one_sub_mul_mul_mulVec_le_of_cells

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_constrainedGreen_mulVec_le_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsUniformAveragingFrame.exists_norm_constrainedGreen_mulVec_le_of_rows

/-- info:
'LatticeGauge.exists_norm_constrainedGreen_mulVec_le_of_rows_contourFrame_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_constrainedGreen_mulVec_le_of_rows_contourFrame_const_univ

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_one_sub_constrainedMinimizer_mul_mulVec_le_of_cells'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_one_sub_constrainedMinimizer_mul_mulVec_le_of_cells

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows

/-- info:
'LatticeGauge.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows_contourFrame_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows_contourFrame_const_univ
