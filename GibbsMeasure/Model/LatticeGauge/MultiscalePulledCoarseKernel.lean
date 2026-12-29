/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledLineCovarianceCurved
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerCurved

/-!
# The coarse kernel of the pulled form at the print's objects, uniform in the plaquette constant

T. Bałaban, CMP 99 (1985), 389. The bounds of `MultiscalePulledLineCovarianceCurved` at the print's
objects carry the numeric regime of their class theorems as hypotheses. Here the regime is
discharged inside the proofs: the rate and the constants are chosen before the plaquette constant
and the constant of the current, and the statements keep only the hypotheses on the objects (the
geometry, the separation, the volume, small plaquettes and a small current).

* `torusDist_site_le_two_of_plaquette_meets_singleton`, `norm_current_le_of_plaquette_layerScale`,
  `norm_current_le_of_plaquette_layerScale_pow`: the current by the plaquettes through its link at
  the scale of the link, `‖J(l)‖ ≤ 2 d ‖π‖ L² ε ℓ(l)⁻²`, and in the weight `ℓ⁻³` of the class of
  rows at the factor `L^k` of the depth.
* `exists_curved_plaquette_current_depth_one`: a curved background of depth `1` whose plaquette and
  current constants are both below any given threshold.
* `exists_pos_forall_add_mul_sq_mul_le_half`, `exists_pos_currentSmallness_le`,
  `le_mul_mul_of_rate_eq_of_le`: the numeric steps (the smallness of the current uniformly in the
  energy constant, the column constant at the rate `μ / 8`).
* `exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub`: the a priori bound of the solution
  operator of the pulled form at the print's objects, at every rate `μ ≤ μ₀`, uniformly in
  `ε, ε_J ≤ ε_*`.
* `exists_rate_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le`: the columns `𝒲ᴴ H_m e_c` at
  the print's objects, at every rate `μ ≤ μ₀`, uniformly in `ε ≤ ε_*`, with the constant `C_B ε_J`.
* `pullbackGauge_coarse_sub_flat_witness`: the hypotheses of the reduction
  `exists_norm_pullbackGauge_coarse_sub_apply_le_of_gaugeDefect` hold together at the flat field,
  its two bounds supplied by the two theorems above at one rate.
* `exists_norm_pullbackGauge_coarse_sub_apply_le_of_plaquette`: the entries of the correction
  `(Qb G Qbᴴ)⁻¹ - (Qb T⁻¹ Qbᴴ)⁻¹` of the coarse kernel at the print's objects, with the rate and the
  constants chosen before the plaquette constant and the current constant.
* `pullbackGauge_coarse_sub_le_flat_witness`: the hypotheses of the theorem above hold together at
  the flat field.
* `l2_blockNorm_diagonal_mul_mul_diagonal_le_add`, `add_card_mul_card_mul_le`: the block norm of a
  scaled matrix from a nearby one and the entries of the difference; the weights of the sum.
* `submatrix_mul_inv_oneFormOperator_add_mul_conjTranspose_eq`: the coarse form
  through the operator of the class of rows on the bonds is `Qb T⁻¹ Qbᴴ` on the links.
* `exists_blockNorm_scale_inv_pullbackGauge_coarse_le_of_plaquette`: the colour blocks of
  `m (Qb G Qbᴴ)⁻¹ m` of the pulled form in the weights of (3.132), with the rate and the constant
  chosen before the plaquette constant and the current constant (value part).
* `blockNorm_scale_inv_pullbackGauge_coarse_le_flat_witness`: the hypotheses of the theorem above
  hold together at the flat field.
* `pullbackGauge_coarse_sub_le_curved_witness`,
  `blockNorm_scale_inv_pullbackGauge_coarse_le_curved_witness`,
  `le_two_mul_of_eq_add_gaugeDefect_sub_curved_witness`,
  `gaugeDefect_conjTranspose_constrainedMinimizer_le_curved_witness`: the hypotheses of the four
  bounds at the print's objects hold together at a curved background of depth `1` (the `2 × 2`
  matrices), with the current bounded by the plaquettes.

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions
(p. 417), here all links of the torus; the hypothesis on the background is the plaquettes only, in
the place of (3.35), with the smallness of the current as in the class of rows; the averages of the
`1`-forms are a READING of `Q_j(U)` of (3.15).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.111)–(3.132), pp. 417–422.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- **A smallness threshold for a quadratic in a small constant**: for `C₁, C₂ ≥ 0` and every `X`
there is `e > 0` with `C₁ x + C₂ x² X ≤ 1/2` for every `0 ≤ x ≤ e` (the shape of the smallness of
the current in the class theorems): `e = min 1 (1 / (2 (C₁ + C₂ |X| + 1)))`, and `x² X ≤ x |X|`
on `[0, 1]`. -/
theorem exists_pos_forall_add_mul_sq_mul_le_half {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (X : ℝ) : ∃ e : ℝ, 0 < e ∧ ∀ x : ℝ, 0 ≤ x → x ≤ e → C₁ * x + C₂ * x ^ 2 * X ≤ 1 / 2 := by
  have hD : 0 < 2 * (C₁ + C₂ * |X| + 1) := by positivity
  refine ⟨min 1 (1 / (2 * (C₁ + C₂ * |X| + 1))), lt_min one_pos (by positivity),
    fun x hx0 hx ↦ ?_⟩
  have hx1 : x ≤ 1 := hx.trans (min_le_left _ _)
  have h3 : x * (2 * (C₁ + C₂ * |X| + 1)) ≤ 1 :=
    (le_div_iff₀ hD).1 (hx.trans (min_le_right _ _))
  have hsq : x ^ 2 ≤ x := pow_le_of_le_one hx0 hx1 two_ne_zero
  have h4 : C₂ * x ^ 2 * X ≤ C₂ * x * |X| :=
    calc C₂ * x ^ 2 * X ≤ C₂ * x ^ 2 * |X| :=
          mul_le_mul_of_nonneg_left (le_abs_self X) (mul_nonneg hC₂ (sq_nonneg x))
      _ ≤ C₂ * x * |X| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC₂) (abs_nonneg X)
  have e : x * (2 * (C₁ + C₂ * |X| + 1)) = 2 * (C₁ * x) + 2 * (C₂ * x * |X|) + 2 * x := by ring
  rw [e] at h3
  linarith

/-- **The smallness of the current at the rate `μ / 8`, uniformly in the energy `c ≤ c_*`**: for
nonnegative factors there is `ε_J* > 0` such that
`C₁ ε_J + C₂ ε_J² e^{(r/32 + r/32) e} C_G̃ ≤ 1/2` for every `0 ≤ ε_J ≤ ε_J*`, every `c ≤ c_*` and
`r = μ / 8`, with `C_G̃ = (A + A k₈ Q (2 c L_p) L₂ (d' κ(r/2)) U A L₂ (d' κ(r/8))) L_m κ(r/64)` (the
shape of the smallness of the current of
`IsUniformAveragingFrame.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_rows`, `c` its energy
constant): `exists_pos_forall_add_mul_sq_mul_le_half` at `c_*`, and `C_G̃` is monotone in `c`. -/
theorem exists_pos_currentSmallness_le (κf : ℝ → ℝ) {C₁ C₂ e μ A k8 Q cs Lp L2 dd U Lm : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hA : 0 ≤ A) (hk8 : 0 ≤ k8) (hQ : 0 ≤ Q) (hLp : 0 ≤ Lp)
    (hL2 : 0 ≤ L2) (hd1 : 0 ≤ dd * κf (μ / 8 / 2)) (hU : 0 ≤ U)
    (hd2 : 0 ≤ dd * κf (μ / 8 / 4 / 2)) (hLm : 0 ≤ Lm) (hk64 : 0 ≤ κf (μ / 8 / 64)) :
    ∃ εJs : ℝ, 0 < εJs ∧ ∀ εJ c r : ℝ, 0 ≤ εJ → εJ ≤ εJs → c ≤ cs → r = μ / 8 →
      C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r / 32 + r / 32) * e) *
        ((A + A * k8 * Q * (2 * c * Lp) * L2 * (dd * κf (r / 2)) * U * A * L2 *
          (dd * κf (r / 4 / 2))) * Lm * κf (r / 64))) ≤ 1 / 2 := by
  obtain ⟨εJs, hεJs, H⟩ := exists_pos_forall_add_mul_sq_mul_le_half hC₁ hC₂
    (Real.exp ((μ / 8 / 32 + μ / 8 / 32) * e) *
      ((A + A * k8 * Q * (2 * cs * Lp) * L2 * (dd * κf (μ / 8 / 2)) * U * A * L2 *
        (dd * κf (μ / 8 / 4 / 2))) * Lm * κf (μ / 8 / 64)))
  refine ⟨εJs, hεJs, fun εJ c r hεJ0 hεJ hc hr ↦ ?_⟩
  subst hr
  refine le_trans ?_ (H εJ hεJ0 hεJ)
  gcongr

/-- **The bound of a column at the rate `μ / 8` and the energy `c ≤ c_*`**: a bound
`n ≤ C_W ε_J (P (2 c L_p) L₂ (d' κ(r/2)) e^{(r/4) e} m) s X` with `r = μ / 8` and `c ≤ c_*` gives
`n ≤ C_B ε_J m s X` with `C_B = C_W P (2 c_* L_p) L₂ (d' κ(μ/16)) e^{(μ/32) e}` (the shape of the
column bound of
`IsUniformAveragingFrame.exists_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le`, `c` its
energy constant, `r` its rate). -/
theorem le_mul_mul_of_rate_eq_of_le (κf : ℝ → ℝ) {n CW εJ P c cs Lp L2 dd r μ e md s X : ℝ}
    (hr : r = μ / 8) (hc : c ≤ cs) (hCW : 0 ≤ CW) (hεJ : 0 ≤ εJ) (hP : 0 ≤ P) (hLp : 0 ≤ Lp)
    (hL2 : 0 ≤ L2) (hdd : 0 ≤ dd * κf (μ / 8 / 2)) (hmd : 0 ≤ md) (hs : 0 ≤ s) (hX : 0 ≤ X)
    (h : n ≤ CW * εJ * (P * (2 * c * Lp) * L2 * (dd * κf (r / 2)) * Real.exp (r / 4 * e) * md) *
      s * X) :
    n ≤ CW * (P * (2 * cs * Lp) * L2 * (dd * κf (μ / 8 / 2)) * Real.exp (μ / 8 / 4 * e)) * εJ *
      md * s * X := by
  subst hr
  calc n ≤ CW * εJ * (P * (2 * c * Lp) * L2 * (dd * κf (μ / 8 / 2)) *
        Real.exp (μ / 8 / 4 * e) * md) * s * X := h
    _ ≤ CW * εJ * (P * (2 * cs * Lp) * L2 * (dd * κf (μ / 8 / 2)) *
        Real.exp (μ / 8 / 4 * e) * md) * s * X := by gcongr
    _ = CW * (P * (2 * cs * Lp) * L2 * (dd * κf (μ / 8 / 2)) * Real.exp (μ / 8 / 4 * e)) * εJ *
        md * s * X := by ring

open scoped Matrix.Norms.L2Operator in
/-- **The block norm of a scaled matrix from a nearby one and the entries of the difference**: for
`m ≥ 0`, if the block `(c₁, c₂)` of `diag(m) B diag(m)` has operator norm at most `B_U` and every
entry of `A - B` in that block obeys `m_i m_j ‖(A - B)_{ij}‖ ≤ B_X`, then the block of
`diag(m) A diag(m)` has operator norm at most `B_U + #γ (#γ B_X)` (`Matrix.l2_blockNorm_add_le` and
`Matrix.l2_blockNorm_le_sum_norm`; the block has `#γ` rows and `#γ` columns). -/
theorem l2_blockNorm_diagonal_mul_mul_diagonal_le_add {β γ : Type*} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] {A B : Matrix (β × γ) (β × γ) ℂ} (m : β × γ → ℝ)
    (hm : ∀ r, 0 ≤ m r) {c₁ c₂ : β} {BU : ℝ} (BX : ℝ)
    (hU : blockNorm Prod.fst Prod.fst (diagonal (fun r ↦ ((m r : ℝ) : ℂ)) * B *
      diagonal (fun r ↦ ((m r : ℝ) : ℂ))) c₁ c₂ ≤ BU)
    (hX : ∀ i j : β × γ, i.1 = c₁ → j.1 = c₂ → m i * m j * ‖(A - B) i j‖ ≤ BX) :
    blockNorm Prod.fst Prod.fst (diagonal (fun r ↦ ((m r : ℝ) : ℂ)) * A *
      diagonal (fun r ↦ ((m r : ℝ) : ℂ))) c₁ c₂ ≤ BU + Fintype.card γ * (Fintype.card γ * BX) := by
  have hcard : ∀ c : β, (univ.filter fun i : β × γ ↦ i.1 = c).card = Fintype.card γ := fun c ↦ by
    rw [← Finset.card_univ (α := γ)]
    exact Finset.card_bij (fun i _ ↦ i.2) (fun _ _ ↦ mem_univ _)
      (fun i hi j hj h ↦ Prod.ext ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm) h)
      (fun y _ ↦ ⟨(c, y), mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩)
  have hsplit : diagonal (fun r ↦ ((m r : ℝ) : ℂ)) * A * diagonal (fun r ↦ ((m r : ℝ) : ℂ)) =
      diagonal (fun r ↦ ((m r : ℝ) : ℂ)) * B * diagonal (fun r ↦ ((m r : ℝ) : ℂ)) +
        diagonal (fun r ↦ ((m r : ℝ) : ℂ)) * (A - B) * diagonal (fun r ↦ ((m r : ℝ) : ℂ)) := by
    rw [← add_mul, ← mul_add, add_sub_cancel]
  rw [hsplit]
  refine (Matrix.l2_blockNorm_add_le _ _ _ _ _ _).trans (add_le_add hU ?_)
  refine (Matrix.l2_blockNorm_le_sum_norm _ _ _ _ _).trans ?_
  calc ∑ i ∈ univ.filter (fun i : β × γ ↦ i.1 = c₁), ∑ j ∈ univ.filter (fun j : β × γ ↦ j.1 = c₂),
        ‖(diagonal (fun r ↦ ((m r : ℝ) : ℂ)) * (A - B) * diagonal (fun r ↦ ((m r : ℝ) : ℂ))) i j‖
      ≤ ∑ i ∈ univ.filter (fun i : β × γ ↦ i.1 = c₁),
          ∑ j ∈ univ.filter (fun j : β × γ ↦ j.1 = c₂), BX := by
        refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
        simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (hm i), abs_of_nonneg (hm j)]
        calc m i * ‖(A - B) i j‖ * m j = m i * m j * ‖(A - B) i j‖ := by ring
          _ ≤ BX := hX i j (mem_filter.1 hi).2 (mem_filter.1 hj).2
    _ = Fintype.card γ * (Fintype.card γ * BX) := by
        rw [Finset.sum_const, Finset.sum_const, hcard, hcard, nsmul_eq_mul, nsmul_eq_mul]

/-- **The sum of a coarse kernel and a correction in the weights `m₁⁻² m₂^{-d}`**: for `x > 0`,
`L_p ≥ 1`, `M ≥ 0`, `E₀, E₁ ≤ E`, `E₁ ≥ 0` and `0 ≤ ε_J ≤ ε₀`,
`C₀ L_p x⁻² M E₀ + κ (κ (C₇ ε_J² x^{-d} M x^{d-2} E₁)) ≤ (C₀ + κ (κ (C₇ ε₀²))) L_p x⁻² M E`
(`x^{-d} x^{d-2} = x⁻²`). -/
theorem add_card_mul_card_mul_le {C₀ C₇ Lp x M E₀ E₁ E εJ ε₀ κ : ℝ} (d : ℕ) (hC₀ : 0 ≤ C₀)
    (hC₇ : 0 ≤ C₇) (hLp : 1 ≤ Lp) (hx : 0 < x) (hM : 0 ≤ M) (hE₀ : E₀ ≤ E) (hE₁ : E₁ ≤ E)
    (hE₁0 : 0 ≤ E₁) (hεJ : 0 ≤ εJ) (hεJ₀ : εJ ≤ ε₀) (hκ : 0 ≤ κ) :
    C₀ * Lp * (x ^ 2)⁻¹ * M * E₀ + κ * (κ * (C₇ * εJ ^ 2 * (x ^ d)⁻¹ * M * x ^ ((d : ℤ) - 2)
        * E₁)) ≤
      (C₀ + κ * (κ * (C₇ * ε₀ ^ 2))) * Lp * (x ^ 2)⁻¹ * M * E := by
  have hx0 : x ≠ 0 := hx.ne'
  have hxd : x ^ d ≠ 0 := pow_ne_zero _ hx0
  have hE : 0 ≤ E := hE₁0.trans hE₁
  have hz : (x ^ d)⁻¹ * M * x ^ ((d : ℤ) - 2) = (x ^ 2)⁻¹ * M := by
    rw [zpow_sub₀ hx0, zpow_natCast, div_eq_mul_inv, zpow_two]
    calc (x ^ d)⁻¹ * M * (x ^ d * (x * x)⁻¹) = ((x ^ d)⁻¹ * x ^ d) * M * (x * x)⁻¹ := by ring
      _ = (x ^ 2)⁻¹ * M := by rw [inv_mul_cancel₀ hxd, one_mul, sq, mul_comm]
  have h1 : C₀ * Lp * (x ^ 2)⁻¹ * M * E₀ ≤ C₀ * Lp * (x ^ 2)⁻¹ * M * E :=
    mul_le_mul_of_nonneg_left hE₀ (by positivity)
  have h2 : C₇ * εJ ^ 2 * (x ^ d)⁻¹ * M * x ^ ((d : ℤ) - 2) * E₁ ≤
      C₇ * ε₀ ^ 2 * Lp * (x ^ 2)⁻¹ * M * E := by
    have e : C₇ * εJ ^ 2 * (x ^ d)⁻¹ * M * x ^ ((d : ℤ) - 2) * E₁ =
        C₇ * εJ ^ 2 * ((x ^ d)⁻¹ * M * x ^ ((d : ℤ) - 2)) * E₁ := by ring
    rw [e, hz]
    calc C₇ * εJ ^ 2 * ((x ^ 2)⁻¹ * M) * E₁ ≤ C₇ * ε₀ ^ 2 * ((x ^ 2)⁻¹ * M) * E := by gcongr
      _ ≤ Lp * (C₇ * ε₀ ^ 2 * ((x ^ 2)⁻¹ * M) * E) := le_mul_of_one_le_left (by positivity) hLp
      _ = C₇ * ε₀ ^ 2 * Lp * (x ^ 2)⁻¹ * M * E := by ring
  calc C₀ * Lp * (x ^ 2)⁻¹ * M * E₀ +
        κ * (κ * (C₇ * εJ ^ 2 * (x ^ d)⁻¹ * M * x ^ ((d : ℤ) - 2) * E₁))
      ≤ C₀ * Lp * (x ^ 2)⁻¹ * M * E + κ * (κ * (C₇ * ε₀ ^ 2 * Lp * (x ^ 2)⁻¹ * M * E)) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hκ) hκ)
    _ = (C₀ + κ * (κ * (C₇ * ε₀ ^ 2))) * Lp * (x ^ 2)⁻¹ * M * E := by ring

section Current

/-- **A plaquette with a corner at `x` has its site within distance `2` of `x`** (the plaquette
analogue of `torusDist_site_le_one_of_meets_singleton` for bonds). -/
theorem torusDist_site_le_two_of_plaquette_meets_singleton {n : ℕ} [NeZero n]
    {p : LatticePlaquette (ι → ZMod n) ι} {x : ι → ZMod n}
    (h : p.Meets (Pi.single · 1) {x}) : torusDist p.site x ≤ 2 := by
  have h1 (y : ι → ZMod n) (α : ι) : torusDist y (y + Pi.single α 1) ≤ 1 :=
    torusDist_add_single_le y α
  rcases h with h | h | h | h <;> simp only [Set.mem_singleton_iff] at h <;> subst h
  · rw [torusDist_self]
    norm_num
  · exact (h1 _ _).trans (by norm_num)
  · exact (h1 _ _).trans (by norm_num)
  · have h2 := torusDist_triangle p.site (p.site + Pi.single p.dir1 1)
      (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1)
    linarith [h1 p.site p.dir1, h1 (p.site + Pi.single p.dir1 1) p.dir2]

/-- **The current is bounded by the plaquettes at the scale of its link**: for nested domains
separated at `ϱ ≥ 4 L` and a background whose plaquettes are within `ε ℓ(p)⁻²` of `1`, the current
at unit spacing is at most `2 d ‖π‖ L² ε ℓ(l)⁻²` (`norm_current_le_of_meets` at
`δ = L² ε ℓ(l)⁻²`: a plaquette through the link has its site within distance `2` of the link's,
so `ℓ(l) ≤ L ℓ(p)` by `layerScale_le_mul_of_torusDist_le_two`). -/
theorem norm_current_le_of_plaquette_layerScale {n : ℕ} [NeZero n] {A : Type*} [CStarAlgebra A]
    {L k : ℕ} (hL : 1 ≤ L) {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ) (proj : A →L[ℂ] A) (W : LatticeLink (ι → ZMod n) ι → unitary A)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        ε / layerScale L k Ω p.site ^ 2)
    (l : LatticeLink (ι → ZMod n) ι) :
    ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) proj 1 W l‖ ≤
      2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ 2 * ε / layerScale L k Ω l.site ^ 2 := by
  have hL0 : 0 < L := by omega
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hL0 l.site
  have hδ : 0 ≤ (L : ℝ) ^ 2 * ε / layerScale L k Ω l.site ^ 2 := by positivity
  refine (norm_current_le_of_meets (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) proj one_pos hδ W l
    fun p h₁ _ ↦ ?_).trans_eq (by ring)
  have hp := layerScale_pos (k := k) (Ω := Ω) hL0 p.site
  have hle : layerScale L k Ω l.site ≤ L * layerScale L k Ω p.site :=
    layerScale_le_mul_of_torusDist_le_two hL hΩ hsep hϱ
      (by rw [torusDist_comm]; exact torusDist_site_le_two_of_plaquette_meets_singleton h₁)
  refine (hW p).trans ((div_le_div_iff₀ (pow_pos hp 2) (pow_pos hℓ 2)).2 ?_)
  calc ε * layerScale L k Ω l.site ^ 2 ≤ ε * ((L : ℝ) * layerScale L k Ω p.site) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ.le hle 2) hε
    _ = (L : ℝ) ^ 2 * ε * layerScale L k Ω p.site ^ 2 := by ring

/-- **The current in the weight `ℓ⁻³` of the class of rows, from the plaquettes, at the factor
`L^k`**: under the hypotheses of `norm_current_le_of_plaquette_layerScale`, on a geometry of depth
`k` the current is at most `2 d ‖π‖ L^{k+2} ε ℓ(l)⁻³` (`ℓ(l) ≤ L^k`). The plaquettes give the
current's weight `ℓ⁻²`; the weight `ℓ⁻³` of the class costs one factor `ℓ(l) ≤ L^k`, so the
constant `ε_J = 2 d ‖π‖ L^{k+2} ε` grows with the depth; at depth `1` it is `2 d ‖π‖ L³ ε`. -/
theorem norm_current_le_of_plaquette_layerScale_pow {n : ℕ} [NeZero n] {A : Type*}
    [CStarAlgebra A] {L k : ℕ} (hL : 1 ≤ L) {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ) (proj : A →L[ℂ] A) (W : LatticeLink (ι → ZMod n) ι → unitary A)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        ε / layerScale L k Ω p.site ^ 2)
    (l : LatticeLink (ι → ZMod n) ι) :
    ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) proj 1 W l‖ ≤
      2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (k + 2) * ε / layerScale L k Ω l.site ^ 3 := by
  have hL0 : 0 < L := by omega
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hL0 l.site
  have hk : layerScale L k Ω l.site ≤ (L : ℝ) ^ k :=
    pow_le_pow_right₀ (by exact_mod_cast hL) (layer_le k Ω l.site)
  refine (norm_current_le_of_plaquette_layerScale hL hΩ hsep hϱ proj W hε hW l).trans ?_
  rw [div_le_div_iff₀ (pow_pos hℓ 2) (pow_pos hℓ 3)]
  have h0 : 0 ≤ 2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ 2 * ε := by positivity
  calc 2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ 2 * ε * layerScale L k Ω l.site ^ 3
      = 2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ 2 * ε * layerScale L k Ω l.site *
          layerScale L k Ω l.site ^ 2 := by ring
    _ ≤ 2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ 2 * ε * (L : ℝ) ^ k *
          layerScale L k Ω l.site ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk h0) (by positivity)
    _ = 2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (k + 2) * ε * layerScale L k Ω l.site ^ 2 := by
        ring

open scoped Matrix.Norms.L2Operator in
/-- **A curved background of depth `1` with small plaquettes and a small current**: for directions
`μ₀ < ν₀`, every base `ν₁ + 1`, every `ε_* > 0` and every `π`, on the tower of depth `K = 1` the
data of `towerLevelLineSum_rows_of_plaquette_witness` at `ε' = ε_* / (2 d ‖π‖ L³ + 1)` (a
multiscale geometry of depth `1` with a coarse bond, separated at every `ϱ`, a background `W` of
`2 × 2` unitaries with plaquettes within `ε' ℓ(p)⁻²` of `1`, not `1` in the plane `(μ₀, ν₀)` at
any site) have current at most `ε_J ℓ(l)⁻³`, `ε_J = 2 d ‖π‖ L³ ε' ≤ ε_*`
(`norm_current_le_of_plaquette_layerScale_pow` at `k = 1`, `ϱ = 4 L`). -/
theorem exists_curved_plaquette_current_depth_one {L : ℕ} [NeZero L] {μ₀ ν₀ : ι}
    (hμν : μ₀ < ν₀) (ν₁ : ℕ) {εs : ℝ} (hεs : 0 < εs)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ (Ω : ℕ → Finset (ι → ZMod (towerSize L (ν₁ + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (ν₁ + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ : ℝ),
      IsMultiscaleGeometry L 1 Ω ∧
      (∀ ϱ : ℝ, ∀ j, 1 ≤ j → j < 1 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L (ν₁ + 1) 1)))).dist x y : ℝ)) ∧
      0 < ε ∧ ε ≤ εs ∧ 0 ≤ εJ ∧ εJ ≤ εs ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (ν₁ + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          ε / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (ν₁ + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (ν₁ + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (ν₁ + 1) 1))) L 1 Ω) := by
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hc0 : 0 ≤ 2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) := by positivity
  have hc1 : 0 < 2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1 := by linarith
  have hε' : 0 < εs / (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1) := div_pos hεs hc1
  obtain ⟨Ω, W, -, hgeom, hsep, -, -, hW, -, -, hcurv, hne, -⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := Unit) (L := L) hμν ν₁ hε' one_pos
  refine ⟨Ω, W, εs / (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1),
    2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) *
      (εs / (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1)), hgeom, hsep, hε',
    div_le_self hεs.le (by linarith), mul_nonneg hc0 hε'.le, ?_, hW,
    fun l ↦ norm_current_le_of_plaquette_layerScale_pow hL1 hgeom.nested (hsep (4 * L)) le_rfl
      proj W hε'.le hW l, hcurv, hne⟩
  calc 2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) *
        (εs / (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1)) ≤
      (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1) *
        (εs / (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) hε'.le
    _ = εs := mul_div_cancel₀ εs hc1.ne'

end Current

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

open scoped Matrix.Norms.L2Operator in
/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the
place of (3.35); `L ≥ 3`; the current is bounded by `ε_J ℓ⁻³` as in the class of rows, with the
same threshold as the plaquette constant.

**The a priori bound of the solution operator of the pulled form at the print's objects, with the
rate and the constants chosen before the plaquette constant**: for `L ≥ 3` and `a > 0` there is
`μ₀ > 0` such that for every rate `0 < μ ≤ μ₀` there are `ε_* > 0`, `ϱ_*` and `ν_*`, depending on
`d`, `L`, `a`, `μ` and the colour algebra with `b`, `τ`, `proj`, bound before the volume, the
depth, the geometry, the separation and the background, such that on every multiscale geometry
`(k, Ω)` of the tower torus with `k ≤ K`, `N ≥ ν_*`, separated at `ϱ ≥ ϱ_*`, at every background
`W` with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²` and current at most `ε_J ℓ⁻³`, `0 ≤ ε, ε_J ≤ ε_*`, with `Qb` the
print's averages on the bonds of the levels: every solution of `u = s + Θ u` (the functional form
of `exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_plaquette`) with
`‖s(y)‖ ≤ A ℓ(y)⁻¹ e^{-(μ/256) D(y, c₀)}` has `‖u(z)‖ ≤ 2 A ℓ(z)⁻¹ e^{-(μ/256) D(z, c₀)}` (the bound
of `N = (1 - Θ)⁻¹` of the print, pp. 418–419). Proof: that theorem, with its regime discharged
here: one rate `ν` for its two sets of constants (`exists_rate_forall_log_div_sub_one_le`), `q₂` and
the first budgets (`exists_pos_rowsBudget_smallness`), one decay rate `t` for both sets
(`exists_pos_decayRate_smallness`, `decayBudget_le_of_le`), the energy `c(ε) ≤ c_*`
(`exists_forall_rowsRightInverseEnergy_le`), `μ ≤ 4 t_*` so that the rate of the class is `μ / 8`
for every `ε ≤ ε_*` (`min_div_four_mul_mul_le_of_le`), the bootstrap smallness
(`exists_pos_bootstrapSmallness_local_le`), the smallness of the current
(`exists_pos_currentSmallness_le`) and the rate conditions from a large separation. -/
theorem exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ → ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A' : ℝ),
        u = s + (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ (torusDiffMatrix (fun l ↦ 𝒜
                                  (W l)) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l))
                                      (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                          contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦ ((multiscaleLandauProjection univ L k Ω
                (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                    contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
            ⟨w, mem_univ _⟩ -
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
            fun l' ↦ (((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜
                (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k
                    Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))
                    * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L
                        N K))) κ → _)))
                            * (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                    contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                ((torusHessianMatrix b τᵣ W
                    * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜
                        (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                            contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L N
                                K)) × κ ↦
                  ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k
                      Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun
                          y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
        (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L k Ω y ^ (-1 : ℤ) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        ∀ z, ‖euclideanField u z‖ ≤ 2 * A' * layerScale L k Ω z ^ (-1 : ℤ) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  refine (exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_plaquette b τ htr hb (ι := ι) hL ha
    proj hproj).elim fun Cρ h ↦ h.elim fun KQ h ↦ h.elim fun cH hX ↦ ?_
  have hCρ := hX.1
  have hKQ := hX.2.1
  have hcH := hX.2.2.1
  refine hX.2.2.2.elim fun K₀ h ↦ h.elim fun c_p h ↦ h.elim fun δ h ↦ h.elim fun c_g h ↦
    h.elim fun c_K h ↦ h.elim fun lam h ↦ h.elim fun lamK h ↦ h.elim fun K₀' h ↦
    h.elim fun c_g' h ↦ h.elim fun c_K' h ↦ h.elim fun lam' h ↦ h.elim fun lamK' h ↦
    h.elim fun C₁ h ↦ h.elim fun C₂ h ↦ h.elim fun lam₀ hY ↦ ?_
  have hK₀ := hY.1
  have hcp := hY.2.1
  have hδ := hY.2.2.1
  have hcg := hY.2.2.2.1
  have hcK := hY.2.2.2.2.1
  have hlam := hY.2.2.2.2.2.1
  have hlamK := hY.2.2.2.2.2.2.1
  have hK₀' := hY.2.2.2.2.2.2.2.1
  have hcg' := hY.2.2.2.2.2.2.2.2.1
  have hcK' := hY.2.2.2.2.2.2.2.2.2.1
  have hlam' := hY.2.2.2.2.2.2.2.2.2.2.1
  have hlamK' := hY.2.2.2.2.2.2.2.2.2.2.2.1
  have hC₁ := hY.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hC₂ := hY.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlam₀ := hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have H := hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨ν, ϱν, hν, hνl, hνK, hϱν1, Hν⟩ :=
    exists_rate_forall_log_div_sub_one_le hd hL1 (lt_min hlam hlam') (lt_min hlamK hlamK')
  have hK4 : 0 < min (4 * K₀)⁻¹ (4 * K₀')⁻¹ :=
    lt_min (inv_pos.2 (by positivity)) (inv_pos.2 (by positivity))
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hκν' := layerSumConst_pos (Fintype.card ι) L (by omega) hν
  obtain ⟨qr, ε₅, hqr, hε₅, HR⟩ := exists_pos_rowsRightInverse_smallness (Fintype.card ι) L
    (2 * (Fintype.card ι + 1) * L) ν Cρ
  obtain ⟨q₂, ε₃, B₀, hq₂, hq₂r, hε₃, hB₀, HQ⟩ := exists_pos_rowsBudget_smallness ha.le
    (X := 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
      Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)
    (by positivity) (γ := (L : ℝ) * √(Fintype.card κ)) (by positivity) hK4 hcH (le_refl (0 : ℝ))
    hqr
  refine (H q₂ hq₂).elim fun εP h ↦ h.elim fun ϱP h ↦ h.elim fun νP hZ ↦ ?_
  have hεP := hZ.1
  have H' := hZ.2
  have hεc : 0 < min (min εP ε₃) ε₅ := lt_min (lt_min hεP hε₃) hε₅
  have hYB : 0 ≤ (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hYB' : 0 ≤ (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K' * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hP : 0 ≤ Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν) := by positivity
  obtain ⟨t, ht0, ht1, htν, HB⟩ := exists_pos_decayRate_smallness (Fintype.card ι)
    (M := min ((4 * K₀)⁻¹ / 4) ((4 * K₀')⁻¹ / 4)) (ε₀ := min (min εP ε₃) ε₅)
    (e₀ := cH * min (min εP ε₃) ε₅) (β := 4 * Fintype.card ι * (L : ℝ) ^ 2) (C := Cρ)
    (P := Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))
    (Y := (√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) +
        (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K' * layerSumConst (Fintype.card ι) L ν)))
    (γ := (L : ℝ) * √(Fintype.card κ))
    (δ := Real.exp (2 * ν * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L +
      2 * Fintype.card ι)))
    (δ' := layerSumConst (Fintype.card ι) L ν) hν
    (lt_min (div_pos (inv_pos.2 (by positivity)) four_pos)
      (div_pos (inv_pos.2 (by positivity)) four_pos))
    hεc.le (mul_nonneg hcH hεc.le) (by positivity) hCρ hP (by positivity) (by positivity)
    (by positivity) hκν
  have hR := HR _ hεc.le (min_le_right _ _)
  obtain ⟨cs, Hcs⟩ := exists_forall_rowsRightInverseEnergy_le (Fintype.card ι) L hCρ ha hq₂.le
    (Real.sqrt_nonneg _) (lt_of_le_of_lt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hq₂r (Real.sqrt_nonneg _))) hR)
  have hcs : 0 < cs := (Hcs 0 le_rfl hεc.le).2.1.trans_le (Hcs 0 le_rfl hεc.le).2.2
  have hκt := layerSumConst_pos (Fintype.card ι) L (by omega) (half_pos ht0)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((t / 2 + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        Fintype.card ι)) * ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) :=
    ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 2 * (4 * K₀') * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (t / 2) := ⟨_, rfl⟩
  have hy₀0 : 0 < y₀ := by
    rw [hy₀]
    positivity
  have ha₀0 : 0 < a₀ := by
    rw [ha₀]
    positivity
  have hZ0 : 0 < y₀ ^ 2 * a₀ := by positivity
  have htS : 0 < min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) :=
    lt_min (by positivity) (div_pos (by positivity) (by positivity))
  refine ⟨min t (min (δ / 8) (min (ν / 2) (min (4 * min (t / 2 / 2)
      (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀)))) (256 * lam₀)))),
    lt_min ht0 (lt_min (by positivity) (lt_min (half_pos hν) (lt_min (by positivity)
      (by positivity)))), fun μ hμ hμ₀ ↦ ?_⟩
  have hμt : μ ≤ t := hμ₀.trans (min_le_left _ _)
  have hμδ : μ ≤ δ / 8 := hμ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμν : μ ≤ ν / 2 :=
    hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hμS : μ ≤ 4 * min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) :=
    hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hμl : μ ≤ 256 * lam₀ := hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hμ8 : 0 < μ / 8 := div_pos hμ (by norm_num)
  have hκμ := layerSumConst_nonneg (Fintype.card ι) L (μ / 4)
  have hκμ1 := layerSumConst_nonneg (Fintype.card ι) L μ
  have hκμ2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
  have hκμ8 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8)
  have hA : 0 ≤ 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (1 + √(Fintype.card ι)
      * (2 / (4 * K₀)⁻¹ *
          Real.exp (2 * Fintype.card ι * t)) *
          (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) *
              √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
              Real.exp (2 * μ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                  + Fintype.card ι)) *
              (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
                Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                    + Fintype.card ι))) +
            c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι
              + 2))) := by positivity
  have hU : 0 ≤ (Fintype.card ι * (2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)
      + 1) ^ Fintype.card ι
              * KQ * (L : ℝ) ^ 2 *
            Real.exp (μ / 4 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                + Fintype.card ι))) := by positivity
  have hQ : 0 ≤ KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
      Fintype.card ι)) := mul_nonneg hKQ (Real.exp_pos _).le
  have hLp : 0 ≤ (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| :=
    Real.rpow_nonneg (Nat.cast_nonneg L) _
  have hd1 : 0 ≤ 2 * (Fintype.card ι : ℝ) * layerSumConst (Fintype.card ι) L (μ / 8 / 2) :=
    mul_nonneg (by positivity) (layerSumConst_nonneg _ _ _)
  have hd2 : 0 ≤ 2 * (Fintype.card ι : ℝ) * layerSumConst (Fintype.card ι) L (μ / 8 / 4 / 2) :=
    mul_nonneg (by positivity) (layerSumConst_nonneg _ _ _)
  have hLm : 0 ≤ (L : ℝ) ^ ((-1 : ℤ) - 1).natAbs := pow_nonneg (Nat.cast_nonneg L) _
  obtain ⟨εJs, hεJs, HJ⟩ := exists_pos_currentSmallness_le (layerSumConst (Fintype.card ι) L)
    (e := (Fintype.card ι : ℝ)) (cs := cs) hC₁ hC₂ hA hκμ8 hQ hLp (sq_nonneg (L : ℝ)) hd1 hU hd2
    hLm (layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 64))
  obtain ⟨ε₄, B₄, hε₄, hB₄, HS⟩ := exists_pos_bootstrapSmallness_local_le hcp hκμ
    (Nat.cast_nonneg (Fintype.card ι)) (sq_nonneg (L : ℝ)) hCρ
    (Nat.cast_nonneg (Fintype.card κ)) (Real.sqrt_nonneg (Fintype.card κ)) hcH (le_refl (0 : ℝ))
    (x := μ / 4 * (2 * Fintype.card ι + 2))
    (y := μ / 4 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L + 2 * Fintype.card ι))
  refine ⟨min (min (min εP ε₃) ε₅) (min ε₄ εJs),
    max (max (max ϱP ϱν) (max (1 + 16 * Fintype.card ι * Real.log L / μ)
        (1 + 4 * Fintype.card ι * Real.log L / (μ / 8))))
      (max (max (max (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 2))
          (1 + 4 * Fintype.card ι * Real.log L / (t / 2)))
        (max (1 + 2 * |1 - (Fintype.card ι : ℝ) / 2| * Real.log L /
            min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))))
          (1 + 2 * 8 * Real.log L / (μ / 4))))
        (max (max (1 + 2 * 8 * Real.log L / (μ / 16))
            (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 4 / 2)))
          (max (1 + 2 * 3 * Real.log L / (μ / 8 / 32))
            (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 64))))),
    νP, lt_min hεc (lt_min hε₄ hεJs),
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ0 hεJs' hJ Qb hQb ↦ ?_⟩
  simp only [max_le_iff] at hϱ
  obtain ⟨⟨⟨hϱP, hϱν⟩, hϱμ, hϱ8⟩, ⟨⟨hϱH, hϱ'⟩, hϱS, hϱ8θ⟩, ⟨hϱ8G, hϱG⟩, hϱ3, hϱ64⟩ := hϱ
  have hε' : ε ≤ min (min εP ε₃) ε₅ := hεs.trans (min_le_left _ _)
  have hεP' : ε ≤ εP := hε'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₃' : ε ≤ ε₃ := hε'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε₄' : ε ≤ ε₄ := hεs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεJ' : εJ ≤ εJs := hεJs'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hϱ1 : 1 < ϱ := hϱν1.trans_le hϱν
  obtain ⟨hθ, hcondν⟩ := Hν ϱ hϱν
  obtain ⟨hθμ, hcondμ⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1 hμ hϱμ
  have hcond8 := counting_le_of_one_add_le (Fintype.card ι) hμ8 hϱ8
  have hcH8 := counting_le_of_one_add_le (Fintype.card ι) (half_pos hμ8) hϱH
  have hcond' := counting_le_of_one_add_le (Fintype.card ι) (half_pos ht0) hϱ'
  have hθS := mul_log_div_sub_one_le_half_of_one_add_le htS hϱ1 hϱS
  have h8a : 8 * (Real.log L / (ϱ - 1)) ≤ μ / 8 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ four_pos) hϱ1 hϱ8θ).trans_eq
      (by ring)
  have h8G : 8 * (Real.log L / (ϱ - 1)) ≤ μ / 8 / 4 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ (by norm_num)) hϱ1 hϱ8G).trans_eq
      (by ring)
  have hcG := counting_le_of_one_add_le (Fintype.card ι)
    (div_pos (div_pos hμ8 four_pos) two_pos) hϱG
  have h3 : 3 * (Real.log L / (ϱ - 1)) ≤ μ / 8 / 64 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ8 (by norm_num)) hϱ1 hϱ3).trans_eq
      (by ring)
  have hc64 := counting_le_of_one_add_le (Fintype.card ι) (div_pos hμ8 (by norm_num)) hϱ64
  have hHc := Hcs ε hε0 hε'
  have hst := min_div_four_mul_mul_le_of_le (half_pos ht0).le hHc.2.1 hHc.2.2 hZ0
  have hμ8C := (show μ / 8 ≤ min (t / 2 / 2) (Real.exp 1 * (t / 2) /
      (4 * cs * (y₀ ^ 2 * a₀))) / 2 by linarith only [hμS]).trans
    (div_le_div_of_nonneg_right hst (by norm_num))
  have hrH := min_eq_left hμ8C
  have key := H' N K k Ω hgeom hkK hN ϱ hϱP hsep W ε hε0 hεP' hW ν hν
    (hνl.trans (min_le_left _ _)) (hνK.trans (min_le_left _ _)) (hνl.trans (min_le_right _ _))
    (hνK.trans (min_le_right _ _)) hθ hcondν
    (by simpa only [zero_mul, add_zero] using
      (HQ ε 0 hε0 hε₃' le_rfl hB₀.le).trans (min_le_left _ _))
    (by simpa only [zero_mul, add_zero] using
      (HQ ε 0 hε0 hε₃' le_rfl hB₀.le).trans (min_le_right _ _))
    t ht0 ht1 htν
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_right hYB') _)
      (min_le_left _ _) (HB ε (cH * ε) hε0 hε' (mul_nonneg hcH hε0)
        (mul_le_mul_of_nonneg_left hε' hcH)))
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_left hYB) _)
      (min_le_right _ _) (HB ε (cH * ε) hε0 hε' (mul_nonneg hcH hε0)
        (mul_le_mul_of_nonneg_left hε' hcH)))
    μ hμ hμt (by linarith only [hμδ]) (by linarith only [hμν]) hθμ hcondμ
    (by simpa only [zero_mul, add_zero] using HS ε 0 hε0 hε₄' le_rfl hB₄.le) hcond8
    _ _ rfl rfl hHc.1 hcond' _ y₀ a₀ rfl hy₀ ha₀
    (hθS.trans (div_le_div_of_nonneg_right hst (by norm_num))) (le_min h8a (h8a.trans hμ8C))
    (by rw [hrH]; exact hcH8) (by rw [hrH]; exact h8G) (by rw [hrH]; exact hcG)
    (by rw [hrH]; exact h3) (by rw [hrH]; exact hc64) εJ hεJ0 hJ
    (by rw [hrH]; linarith only [hμl]) (HJ εJ _ _ hεJ0 hεJ' hHc.2.2 hrH) Qb hQb
  exact hrH ▸ key

open scoped Matrix.Norms.L2Operator in
/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the
place of (3.35); `L ≥ 3`; the current is bounded by `ε_J ℓ⁻³` as in the class of rows.

**The columns of the adjoint gauge defect on the density kernel at the print's objects, with the
rate and the constants chosen before the plaquette constant**: for `L ≥ 3` and `a > 0` there is
`μ₀ > 0` such that for every rate `0 < μ ≤ μ₀` there are `C_B ≥ 0`, `ε_* > 0`, `ϱ_*` and `ν_*`,
depending on `d`, `L`, `a`, `μ` and the colour algebra with `b`, `τ`, `proj`, bound before the
volume, the depth, the geometry, the separation and the background, such that on every multiscale
geometry `(k, Ω)` of the tower torus with `k ≤ K`, `N ≥ ν_*`, separated at `ϱ ≥ ϱ_*`, at every
background `W` with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, and current at most `ε_J ℓ⁻³`, with
`Qb` the print's averages on the bonds of the levels, for every bond-colour `c` and site `z`:
`‖(𝒲ᴴ H_m e_c)(z)‖ ≤ C_B ε_J (L^{j(c)})^{-d} ℓ(z)⁻¹ e^{-(μ/256) D(z, a_c)}`,
`H_m = H(T_c⁻¹) diag(L^{j})`, `T_c = G⁻¹(Qb) + Δ'`, `a_c` the anchor of the bond of `c` (the columns
read by the coarse kernel (3.132) of the print). Proof:
`exists_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le_of_plaquette` with its regime
discharged here as in `exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub` (`μ ≤ 4 t_*`: the rate
of the class is `μ / 8` for every `ε ≤ ε_*`), and its constant at `c(ε) ≤ c_*` and the rate `μ / 8`
(`le_mul_mul_of_rate_eq_of_le`). -/
theorem exists_rate_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ → ∃ CB εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ CB ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ (c₁ : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L
          k Ω × κ) (z : ι → ZMod (towerSize L N K)),
        ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ fun b' ↦
            ((constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c
                    z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix
                  id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              diagonal (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                  (((L : ℝ) ^ (c.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
                Pi.single c₁ 1) ⟨b', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) z‖ ≤
          CB * εJ * (((L : ℝ) ^ (c₁.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            layerScale L k Ω z ^ (-1 : ℤ) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z
              (if layer k Ω c₁.1.1.1.2 = c₁.1.1.1.1 then c₁.1.1.1.2
                else c₁.1.1.1.2 + (L ^ (c₁.1.1.1.1 : ℕ)) •
                  (Pi.single c₁.1.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1n : 1 ≤ L := by omega
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  refine (exists_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le_of_plaquette b τ htr hb
    (ι := ι) hL ha proj hproj).elim fun Cρ h ↦ h.elim fun KQ h ↦ h.elim fun cH hX ↦ ?_
  have hCρ := hX.1
  have hKQ := hX.2.1
  have hcH := hX.2.2.1
  refine hX.2.2.2.elim fun K₃ h ↦ h.elim fun c_p₃ h ↦ h.elim fun δ₃ h ↦ h.elim fun c_g₃ h ↦
    h.elim fun c_K₃ h ↦ h.elim fun lam₃ h ↦ h.elim fun lamK₃ h ↦ h.elim fun K₃' h ↦
    h.elim fun c_g₃' h ↦ h.elim fun c_K₃' h ↦ h.elim fun lam₃' h ↦ h.elim fun lamK₃' h ↦
    h.elim fun CW h ↦ h.elim fun lamW hY ↦ ?_
  have hK₃ := hY.1
  have hcp := hY.2.1
  have hδ₃ := hY.2.2.1
  have hcg := hY.2.2.2.1
  have hcK := hY.2.2.2.2.1
  have hlam := hY.2.2.2.2.2.1
  have hlamK := hY.2.2.2.2.2.2.1
  have hK₃' := hY.2.2.2.2.2.2.2.1
  have hcg' := hY.2.2.2.2.2.2.2.2.1
  have hcK' := hY.2.2.2.2.2.2.2.2.2.1
  have hlam' := hY.2.2.2.2.2.2.2.2.2.2.1
  have hlamK' := hY.2.2.2.2.2.2.2.2.2.2.2.1
  have hCW := hY.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlamW := hY.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have H := hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨ν, ϱν, hν, hνl, hνK, hϱν1, Hν⟩ :=
    exists_rate_forall_log_div_sub_one_le hd hL1 (lt_min hlam hlam') (lt_min hlamK hlamK')
  have hK4 : 0 < min (4 * K₃)⁻¹ (4 * K₃')⁻¹ :=
    lt_min (inv_pos.2 (by positivity)) (inv_pos.2 (by positivity))
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hκν' := layerSumConst_pos (Fintype.card ι) L hL1n hν
  obtain ⟨qr, ε₅, hqr, hε₅, HR⟩ := exists_pos_rowsRightInverse_smallness (Fintype.card ι) L
    (2 * (Fintype.card ι + 1) * L) ν Cρ
  obtain ⟨q₂, ε₃, B₀, hq₂, hq₂r, hε₃, hB₀, HQ⟩ := exists_pos_rowsBudget_smallness ha.le
    (X := 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
      Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)
    (by positivity) (γ := (L : ℝ) * √(Fintype.card κ)) (by positivity) hK4 hcH (le_refl (0 : ℝ))
    hqr
  refine (H q₂ hq₂).elim fun εP h ↦ h.elim fun ϱP h ↦ h.elim fun νP hZ ↦ ?_
  have hεP := hZ.1
  have H' := hZ.2
  have hεc : 0 < min (min εP ε₃) ε₅ := lt_min (lt_min hεP hε₃) hε₅
  have hYB : 0 ≤ (c_g₃ * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K₃ * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hYB' : 0 ≤ (c_g₃' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K₃' * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hP : 0 ≤ Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν) := by positivity
  obtain ⟨t, ht0, ht1, htν, HB⟩ := exists_pos_decayRate_smallness (Fintype.card ι)
    (M := min ((4 * K₃)⁻¹ / 4) ((4 * K₃')⁻¹ / 4)) (ε₀ := min (min εP ε₃) ε₅)
    (e₀ := cH * min (min εP ε₃) ε₅) (β := 4 * Fintype.card ι * (L : ℝ) ^ 2) (C := Cρ)
    (P := Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))
    (Y := (√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      ((c_g₃ * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K₃ * layerSumConst (Fintype.card ι) L ν) +
        (c_g₃' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K₃' * layerSumConst (Fintype.card ι) L ν)))
    (γ := (L : ℝ) * √(Fintype.card κ))
    (δ := Real.exp (2 * ν * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L +
      2 * Fintype.card ι)))
    (δ' := layerSumConst (Fintype.card ι) L ν) hν
    (lt_min (div_pos (inv_pos.2 (by positivity)) four_pos)
      (div_pos (inv_pos.2 (by positivity)) four_pos))
    hεc.le (mul_nonneg hcH hεc.le) (by positivity) hCρ hP (by positivity) (by positivity)
    (by positivity) hκν
  have hR := HR _ hεc.le (min_le_right _ _)
  obtain ⟨cs, Hcs⟩ := exists_forall_rowsRightInverseEnergy_le (Fintype.card ι) L hCρ ha hq₂.le
    (Real.sqrt_nonneg _) (lt_of_le_of_lt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hq₂r (Real.sqrt_nonneg _))) hR)
  have hcs : 0 < cs := (Hcs 0 le_rfl hεc.le).2.1.trans_le (Hcs 0 le_rfl hεc.le).2.2
  have hκt := layerSumConst_pos (Fintype.card ι) L hL1n (half_pos ht0)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((t / 2 + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        Fintype.card ι)) * ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) :=
    ⟨_, rfl⟩
  obtain ⟨a₃, ha₃⟩ : ∃ a₃ : ℝ, a₃ = 2 * (4 * K₃') * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (t / 2) := ⟨_, rfl⟩
  have hy₀0 : 0 < y₀ := by
    rw [hy₀]
    positivity
  have ha₃0 : 0 < a₃ := by
    rw [ha₃]
    positivity
  have hZ0 : 0 < y₀ ^ 2 * a₃ := by positivity
  have htS : 0 < min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₃))) :=
    lt_min (by positivity) (div_pos (by positivity) (by positivity))
  refine ⟨min t (min (δ₃ / 8) (min (ν / 2) (min (4 * min (t / 2 / 2)
      (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₃)))) (256 * lamW)))),
    lt_min ht0 (lt_min (by positivity) (lt_min (half_pos hν) (lt_min (by positivity)
      (by positivity)))), fun μ hμ hμ₀ ↦ ?_⟩
  have hμt : μ ≤ t := hμ₀.trans (min_le_left _ _)
  have hμδ : μ ≤ δ₃ / 8 := hμ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμν : μ ≤ ν / 2 :=
    hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hμS : μ ≤ 4 * min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₃))) :=
    hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hμW : μ ≤ 256 * lamW := hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hμ8 : 0 < μ / 8 := div_pos hμ (by norm_num)
  have hκμ := layerSumConst_nonneg (Fintype.card ι) L (μ / 4)
  have hκμ1 := layerSumConst_nonneg (Fintype.card ι) L μ
  have hκμ2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
  have hκμ8 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8)
  have hPn : 0 ≤ 2 * c_p₃ * layerSumConst (Fintype.card ι) L (μ / 4) * (1 + √(Fintype.card ι)
      * (2 / (4 * K₃)⁻¹ *
          Real.exp (2 * Fintype.card ι * t)) *
          (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) *
              √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
              Real.exp (2 * μ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                  + Fintype.card ι)) *
              (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
                Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                    + Fintype.card ι))) +
            c_p₃ * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K₃ * layerSumConst (Fintype.card ι) L ν) *
            (c_g₃ * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
        layerSumConst (Fintype.card ι) L (μ / 8) *
        (KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          Fintype.card ι))) := by positivity
  have hLp : 0 ≤ (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| :=
    Real.rpow_nonneg (Nat.cast_nonneg L) _
  have hdd : 0 ≤ 2 * (Fintype.card ι : ℝ) * layerSumConst (Fintype.card ι) L (μ / 8 / 2) :=
    mul_nonneg (by positivity) (layerSumConst_nonneg _ _ _)
  obtain ⟨ε₄, B₄, hε₄, hB₄, HS⟩ := exists_pos_bootstrapSmallness_local_le hcp hκμ
    (Nat.cast_nonneg (Fintype.card ι)) (sq_nonneg (L : ℝ)) hCρ
    (Nat.cast_nonneg (Fintype.card κ)) (Real.sqrt_nonneg (Fintype.card κ)) hcH (le_refl (0 : ℝ))
    (x := μ / 4 * (2 * Fintype.card ι + 2))
    (y := μ / 4 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L + 2 * Fintype.card ι))
  refine ⟨CW * (2 * c_p₃ * layerSumConst (Fintype.card ι) L (μ / 4) * (1 + √(Fintype.card ι)
      * (2 / (4 * K₃)⁻¹ *
          Real.exp (2 * Fintype.card ι * t)) *
          (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) *
              √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
              Real.exp (2 * μ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                  + Fintype.card ι)) *
              (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
                Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                    + Fintype.card ι))) +
            c_p₃ * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K₃ * layerSumConst (Fintype.card ι) L ν) *
            (c_g₃ * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
        layerSumConst (Fintype.card ι) L (μ / 8) *
        (KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          Fintype.card ι))) * (2 * cs * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
      (2 * (Fintype.card ι : ℝ) * layerSumConst (Fintype.card ι) L (μ / 8 / 2)) *
      Real.exp (μ / 8 / 4 * Fintype.card ι)), min (min (min εP ε₃) ε₅) ε₄,
    max (max (max ϱP ϱν) (max (1 + 16 * Fintype.card ι * Real.log L / μ)
        (1 + 4 * Fintype.card ι * Real.log L / (μ / 8))))
      (max (max (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 2))
          (1 + 4 * Fintype.card ι * Real.log L / (t / 2)))
        (max (1 + 2 * |1 - (Fintype.card ι : ℝ) / 2| * Real.log L /
            min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₃))))
          (1 + 2 * 8 * Real.log L / (μ / 4)))),
    νP, mul_nonneg hCW (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hPn
      (mul_nonneg (mul_nonneg two_pos.le hcs.le) hLp)) (sq_nonneg _)) hdd) (Real.exp_pos _).le),
    lt_min hεc hε₄,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ0 hJ Qb hQb c₁ z ↦ ?_⟩
  simp only [max_le_iff] at hϱ
  obtain ⟨⟨⟨hϱP, hϱν⟩, hϱμ, hϱ8⟩, ⟨hϱH, hϱ'⟩, hϱS, hϱ8θ⟩ := hϱ
  have hε' : ε ≤ min (min εP ε₃) ε₅ := hεs.trans (min_le_left _ _)
  have hεP' : ε ≤ εP := hε'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₃' : ε ≤ ε₃ := hε'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε₄' : ε ≤ ε₄ := hεs.trans (min_le_right _ _)
  have hϱ1 : 1 < ϱ := hϱν1.trans_le hϱν
  obtain ⟨hθ, hcondν⟩ := Hν ϱ hϱν
  obtain ⟨hθμ, hcondμ⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1 hμ hϱμ
  have hcond8 := counting_le_of_one_add_le (Fintype.card ι) hμ8 hϱ8
  have hcH8 := counting_le_of_one_add_le (Fintype.card ι) (half_pos hμ8) hϱH
  have hcond' := counting_le_of_one_add_le (Fintype.card ι) (half_pos ht0) hϱ'
  have hθS := mul_log_div_sub_one_le_half_of_one_add_le htS hϱ1 hϱS
  have h8a : 8 * (Real.log L / (ϱ - 1)) ≤ μ / 8 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ four_pos) hϱ1 hϱ8θ).trans_eq
      (by ring)
  have hHc := Hcs ε hε0 hε'
  have hst := min_div_four_mul_mul_le_of_le (half_pos ht0).le hHc.2.1 hHc.2.2 hZ0
  have hμ8C := (show μ / 8 ≤ min (t / 2 / 2) (Real.exp 1 * (t / 2) /
      (4 * cs * (y₀ ^ 2 * a₃))) / 2 by linarith only [hμS]).trans
    (div_le_div_of_nonneg_right hst (by norm_num))
  have hrH := min_eq_left hμ8C
  have key := H' N K k Ω hgeom hkK hN ϱ hϱP hsep W ε hε0 hεP' hW ν hν
    (hνl.trans (min_le_left _ _)) (hνK.trans (min_le_left _ _)) (hνl.trans (min_le_right _ _))
    (hνK.trans (min_le_right _ _)) hθ hcondν
    (by simpa only [zero_mul, add_zero] using
      (HQ ε 0 hε0 hε₃' le_rfl hB₀.le).trans (min_le_left _ _))
    (by simpa only [zero_mul, add_zero] using
      (HQ ε 0 hε0 hε₃' le_rfl hB₀.le).trans (min_le_right _ _))
    t ht0 ht1 htν
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_right hYB') _)
      (min_le_left _ _) (HB ε (cH * ε) hε0 hε' (mul_nonneg hcH hε0)
        (mul_le_mul_of_nonneg_left hε' hcH)))
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_left hYB) _)
      (min_le_right _ _) (HB ε (cH * ε) hε0 hε' (mul_nonneg hcH hε0)
        (mul_le_mul_of_nonneg_left hε' hcH)))
    μ hμ hμt (by linarith only [hμδ]) (by linarith only [hμν]) hθμ hcondμ
    (by simpa only [zero_mul, add_zero] using HS ε 0 hε0 hε₄' le_rfl hB₄.le) hcond8
    _ _ rfl rfl hHc.1 hcond' _ y₀ a₃ rfl hy₀ ha₃
    (hθS.trans (div_le_div_of_nonneg_right hst (by norm_num))) (le_min h8a (h8a.trans hμ8C))
    (by rw [hrH]; exact hcH8) εJ hεJ0 hJ (by rw [hrH]; linarith only [hμW]) Qb hQb
    (μ / 8 / 32) (le_of_eq (by rw [hrH])) c₁ z
  exact le_mul_mul_of_rate_eq_of_le (layerSumConst (Fintype.card ι) L) hrH hHc.2.2 hCW hεJ0 hPn
    hLp (sq_nonneg _) hdd (inv_nonneg.2 (pow_nonneg (pow_nonneg (Nat.cast_nonneg L) _) _))
    (zpow_nonneg (layerScale_pos hL1n _).le _) (Real.exp_pos _).le key

open scoped Matrix.Norms.L2Operator in
/-- Said first: a WITNESS. The tower has depth `K ≥ k`, every domain of the geometry is the whole
torus, the background is the flat field `W = 1`, `ε = 0` and `ε_J = 0`; the averages are the print's
at the contour family (T. Bałaban, CMP 99 (1985), 389, (3.15), read as the carrier's); all links of
the torus in the place of a domain with Dirichlet conditions (p. 417).

**The hypotheses of `exists_norm_pullbackGauge_coarse_sub_apply_le_of_gaugeDefect` hold together at
the flat field, its two bounds supplied at one rate**: for `L ≥ 3` and `a > 0` there is `ν₀` such
that on every tower torus with `N ≥ ν₀` and every depth `k ≤ K`, at the geometry whose domains are
the whole torus and the flat field, at one separation `ϱ` and the rate `λ = μ/256`,
`μ = min μ₁ μ₂`: the a priori bound of the solutions of `u = s + Θ u`
(`exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub`, whose proof compiles the numeric regime
of `exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_plaquette` for every `ε, ε_J ≤ ε_*`), the
columns (`exists_rate_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le`, likewise for
`exists_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le_of_plaquette`) and the remaining
hypotheses (the geometry, the separation, the plaquettes, the rate conditions at `λ`, the volume)
hold at once, and the conclusion there is: the coarse forms through `G` and through `T⁻¹` agree,
`(Qb G Qbᴴ)⁻¹ = (Qb T⁻¹ Qbᴴ)⁻¹`.

Exercises: (i) premise satisfiability, jointly, at one background and one regime point; the
smallness of the rates and the size of the separation and of the volume are regime-dependent and
are compiled (in the two bounds and here). NOT (ii) and NOT (iii): at the flat field `ε_J = 0`, the
columns vanish and the bound says that the correction vanishes; a curved background needs a bound
of its current by its plaquettes, which the carrier does not have (its bounds of the current are
gauge invariance, scaling and the expansions of `twistField` and `expField`), so a curved instance
is not compiled. -/
theorem pullbackGauge_coarse_sub_flat_witness [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ ν₀ : ℕ, ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N → ∀ k : ℕ, k ≤ K →
      ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), Ω = (fun _ ↦ univ) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, W = 1 →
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
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      (Qb * (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ *
        Qbᴴ)⁻¹ = (Qb * T⁻¹ * Qbᴴ)⁻¹ := by
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1n : 1 ≤ L := by omega
  refine (exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub b τ htr hb (ι := ι) hL ha proj
    hproj).elim fun μ₁ h₁ ↦ ?_
  refine (exists_rate_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le b τ htr hb (ι := ι) hL
    ha proj hproj).elim fun μ₂ h₂ ↦ ?_
  refine (exists_norm_pullbackGauge_coarse_sub_apply_le_of_gaugeDefect b τ htr hb (ι := ι)
    (κ := κ) hL ha).elim fun ϱL h ↦ h.elim fun εL h ↦ h.elim fun νL hT ↦ ?_
  have hμ : 0 < min μ₁ μ₂ := lt_min h₁.1 h₂.1
  refine (h₁.2 (min μ₁ μ₂) hμ (min_le_left _ _)).elim fun ε₁ h ↦ h.elim fun ϱ₁ h ↦
    h.elim fun ν₁ H₁ ↦ ?_
  refine (h₂.2 (min μ₁ μ₂) hμ (min_le_right _ _)).elim fun CB h ↦ h.elim fun ε₂ h ↦
    h.elim fun ϱ₂ h ↦ h.elim fun ν₂ H₂ ↦ ?_
  have hlam : 0 < min μ₁ μ₂ / 8 / 32 := by positivity
  obtain ⟨ϱ, hϱ₁, hϱ₂, hϱL, hϱ2, hϱθ, hϱc⟩ : ∃ ϱ : ℝ, ϱ₁ ≤ ϱ ∧ ϱ₂ ≤ ϱ ∧ ϱL ≤ ϱ ∧ 2 ≤ ϱ ∧
      1 + 2 * ((2 * (-1 : ℤ) + Fintype.card ι).natAbs : ℝ)
          * Real.log L / (min μ₁ μ₂ / 8 / 32) ≤ ϱ ∧ 1 + 4 * Fintype.card ι
              * Real.log L / (min μ₁ μ₂ / 8 / 32 / 2) ≤ ϱ :=
    ⟨max ϱ₁ (max ϱ₂ (max ϱL (max 2 (max (1 + 2 * ((2 * (-1 : ℤ) + Fintype.card ι).natAbs : ℝ)
        * Real.log L / (min μ₁ μ₂ / 8 / 32)) (1 + 4 * Fintype.card ι
            * Real.log L / (min μ₁ μ₂ / 8 / 32 / 2)))))), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _),
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _),
      ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _),
      ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _)⟩
  have hϱ1 : 1 < ϱ := by linarith only [hϱ2]
  have hθ74 := mul_log_div_sub_one_le_half_of_one_add_le hlam hϱ1 hϱθ
  have hc74 := counting_le_of_one_add_le (Fintype.card ι) (half_pos hlam) hϱc
  refine ⟨max (max ν₁ ν₂) νL, fun N K _ hN k hkK Ω hΩ W hW1 Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P
    hP T hT' ↦ ?_⟩
  subst hΩ hW1 hWb hQ' hD hRℓ hP hT'
  have hLn : L ^ k ∣ towerSize L N K := by
    rw [towerSize_eq]
    exact Dvd.dvd.mul_right (pow_dvd_pow L hkK) N
  have hgeom := isMultiscaleGeometry_const_univ (ι := ι) hL1n hLn
  have hsep : ∀ j, 1 ≤ j → j < k →
      ∀ x ∉ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) j,
      ∀ y ∈ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) (j + 1),
        ϱ * (L : ℝ) ^ j < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y :=
    fun _ _ _ x hx ↦ absurd (mem_univ x) hx
  have hW0 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) p : unitary A) : A) - 1‖ ≤
        0 / layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) p.site ^ 2 :=
    fun p ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy]
  have hJ0 : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) l‖ ≤
        0 / layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) l.site ^ 3 :=
    fun l ↦ by
      rw [current_one, norm_zero]
      exact div_nonneg le_rfl (pow_nonneg (layerScale_pos hL1n _).le 3)
  have hN' : max ν₁ ν₂ ≤ N := (le_max_left _ _).trans hN
  have hapr := H₁.2 N K k (fun _ ↦ univ) hgeom hkK ((le_max_left _ _).trans hN') ϱ hϱ₁ hsep 1 0
    le_rfl H₁.1.le hW0 0 le_rfl H₁.1.le hJ0 Qb hQb
  have hcol := H₂.2.2 N K k (fun _ ↦ univ) hgeom hkK ((le_max_right _ _).trans hN') ϱ hϱ₂ hsep 1 0
    le_rfl H₂.2.1.le hW0 0 le_rfl hJ0 Qb hQb
  have key := hT.2 N K ((le_max_right _ _).trans hN) k (fun _ ↦ univ) hkK hgeom ϱ hϱL hϱ1 hsep 1
    (fun p ↦ (hW0 p).trans (div_le_div_of_nonneg_right hT.1.le (sq_nonneg _))) Qb hQb _ rfl _ rfl
    _ rfl _ rfl _ rfl _ rfl (-1) (min μ₁ μ₂ / 8 / 32) hlam hθ74 hc74
    (fun c₁ ↦ (if layer k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) c₁.1.1.1.2 =
        c₁.1.1.1.1 then c₁.1.1.1.2
              else c₁.1.1.1.2 + (L ^ (c₁.1.1.1.1 : ℕ)) •
                (Pi.single c₁.1.1.2 1 : ι → ZMod (towerSize L N K)))) (fun c₁ ↦ CB * 0
                    * (((L : ℝ) ^ (c₁.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) hapr hcol
  refine sub_eq_zero.1 (Matrix.ext fun c c' ↦ ?_)
  have h0 := (key c c').trans_eq (show _ = (0 : ℝ) by ring)
  have hn := le_of_mul_le_mul_left (h0.trans_eq (mul_zero _).symm)
    (mul_pos (pow_pos (Nat.cast_pos.2 (by omega)) _) (pow_pos (Nat.cast_pos.2 (by omega)) _) :
      (0 : ℝ) < (L : ℝ) ^ (c.1.1.1.1 : ℕ) * (L : ℝ) ^ (c'.1.1.1.1 : ℕ))
  exact norm_le_zero_iff.1 hn

open scoped Matrix.Norms.L2Operator in
/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the
place of (3.35); `L ≥ 3`; the current is bounded by `ε_J ℓ⁻³` as in the class of rows, with the
same threshold as the plaquette constant.

**The entries of the correction of the coarse kernel of the pulled form at the print's objects,
with the rate and the constants chosen before the plaquette constant** (the coarse form
`(Q G Q*)⁻¹` of `G⁻¹ = Δ_π + D R D* + Q* a Q`, below (3.122) and (3.126), p. 420, whose kernel
(3.132), p. 422, bounds): for `L ≥ 3` and `a > 0` there are `C ≥ 0`, a rate `λ > 0`, `ε_* > 0`,
`ϱ_*` and `ν_*`, depending on `d`, `L`, `a` and the colour algebra with `b`, `τ`, `proj`, bound
before the volume, the depth, the geometry, the separation and the background, such that on every
multiscale geometry `(k, Ω)` of the tower torus with `k ≤ K`, `N ≥ ν_*`, separated at `ϱ ≥ ϱ_*`, at
every background `W` with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²` and current at most `ε_J ℓ⁻³`,
`0 ≤ ε, ε_J ≤ ε_*`, with `Qb`, `Wb`, `Q'`, `D`, `R`, `P`, `T` the print's objects of
`exists_pullbackGauge_coarse_eq_of_plaquette`, for all bond-colours `c`, `c'` with anchors `a_c`,
`a_{c'}`: `L^{j(c)} L^{j(c')} ‖((Qb G Qbᴴ)⁻¹ - (Qb T⁻¹ Qbᴴ)⁻¹)(c, c')‖ ≤
C ε_J² (L^{j(c)})^{-d} (L^{j(c')})^{-d} ℓ(a_c)^{d-2} e^{-λ D(a_c, a_{c'})}`. Proof:
`exists_norm_pullbackGauge_coarse_sub_apply_le_of_gaugeDefect` at `p = -1` and the rate `μ/256`,
`μ = min μ₁ μ₂`, its a priori bound from `exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub`
(rates `μ ≤ μ₁`) and its columns from
`exists_rate_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le` (rates `μ ≤ μ₂`, constant
`C_B ε_J`), each with its regime discharged; `λ = μ/512`,
`C = 2 C_B² e^{2dμ/256} L^{|d-2|} κ_{μ/512}`. -/
theorem exists_norm_pullbackGauge_coarse_sub_apply_le_of_plaquette [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C lam : ℝ, 0 ≤ C ∧ 0 < lam ∧ ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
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
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      ∀ c c' : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
        (L : ℝ) ^ (c.1.1.1.1 : ℕ) * (L : ℝ) ^ (c'.1.1.1.1 : ℕ) *
          ‖((Qb * (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
              Qbᴴ * Wb * Qb)⁻¹ * Qbᴴ)⁻¹ - (Qb * T⁻¹ * Qbᴴ)⁻¹) c c'‖ ≤
        C * εJ ^ 2 * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          (((L : ℝ) ^ (c'.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          layerScale L k Ω
            (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
              else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
                (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))) ^ ((Fintype.card ι : ℤ) - 2) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
              else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
                (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K)))
            (if layer k Ω c'.1.1.1.2 = c'.1.1.1.1 then c'.1.1.1.2
              else c'.1.1.1.2 + (L ^ (c'.1.1.1.1 : ℕ)) •
                (Pi.single c'.1.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1n : 1 ≤ L := by omega
  refine (exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub b τ htr hb (ι := ι) hL ha proj
    hproj).elim fun μ₁ h₁ ↦ ?_
  refine (exists_rate_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le b τ htr hb (ι := ι) hL
    ha proj hproj).elim fun μ₂ h₂ ↦ ?_
  refine (exists_norm_pullbackGauge_coarse_sub_apply_le_of_gaugeDefect b τ htr hb (ι := ι)
    (κ := κ) hL ha).elim fun ϱL h ↦ h.elim fun εL h ↦ h.elim fun νL hT ↦ ?_
  have hμ : 0 < min μ₁ μ₂ := lt_min h₁.1 h₂.1
  refine (h₁.2 (min μ₁ μ₂) hμ (min_le_left _ _)).elim fun ε₁ h ↦ h.elim fun ϱ₁ h ↦
    h.elim fun ν₁ H₁ ↦ ?_
  refine (h₂.2 (min μ₁ μ₂) hμ (min_le_right _ _)).elim fun CB h ↦ h.elim fun ε₂ h ↦
    h.elim fun ϱ₂ h ↦ h.elim fun ν₂ H₂ ↦ ?_
  have hlam : 0 < min μ₁ μ₂ / 8 / 32 := by positivity
  have hCB := H₂.1
  have hκ := layerSumConst_nonneg (Fintype.card ι) L (min μ₁ μ₂ / 8 / 32 / 2)
  refine ⟨CB * (2 * CB) * (Real.exp (2 * Fintype.card ι * (min μ₁ μ₂ / 8 / 32)) *
      (L : ℝ) ^ (2 * (-1 : ℤ) + Fintype.card ι).natAbs *
      layerSumConst (Fintype.card ι) L (min μ₁ μ₂ / 8 / 32 / 2)), min μ₁ μ₂ / 8 / 32 / 2,
    by positivity, half_pos hlam, min (min ε₁ ε₂) εL,
    max (max (max ϱ₁ ϱ₂) (max ϱL 2)) (max (1 + 2 * ((2 * (-1 : ℤ) + Fintype.card ι).natAbs : ℝ)
        * Real.log L / (min μ₁ μ₂ / 8 / 32)) (1 + 4 * Fintype.card ι
            * Real.log L / (min μ₁ μ₂ / 8 / 32 / 2))),
    max (max ν₁ ν₂) νL, lt_min (lt_min H₁.1 H₂.2.1) hT.1,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ0 hεJs hJ Qb hQb Wb hWb Q' hQ' D
      hD Rℓ hRℓ P hP T hT' c c' ↦ ?_⟩
  simp only [max_le_iff] at hϱ hN
  obtain ⟨⟨⟨hϱ₁, hϱ₂⟩, hϱL, hϱ2⟩, hϱθ, hϱc⟩ := hϱ
  obtain ⟨⟨hN₁, hN₂⟩, hNL⟩ := hN
  have hε₁ : ε ≤ ε₁ := hεs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₂ : ε ≤ ε₂ := hεs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεL : ε ≤ εL := hεs.trans (min_le_right _ _)
  have hεJ₁ : εJ ≤ ε₁ := hεJs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hϱ1 : 1 < ϱ := by linarith only [hϱ2]
  have hθ74 := mul_log_div_sub_one_le_half_of_one_add_le hlam hϱ1 hϱθ
  have hc74 := counting_le_of_one_add_le (Fintype.card ι) (half_pos hlam) hϱc
  have hapr := H₁.2 N K k Ω hgeom hkK hN₁ ϱ hϱ₁ hsep W ε hε0 hε₁ hW εJ hεJ0 hεJ₁ hJ Qb hQb
  have hcol := H₂.2.2 N K k Ω hgeom hkK hN₂ ϱ hϱ₂ hsep W ε hε0 hε₂ hW εJ hεJ0 hJ Qb hQb
  subst hWb hQ' hD hRℓ hP hT'
  have key := hT.2 N K hNL k Ω hkK hgeom ϱ hϱL hϱ1 hsep W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right hεL (sq_nonneg _))) Qb hQb _ rfl _ rfl _
    rfl _ rfl _ rfl _ rfl (-1) (min μ₁ μ₂ / 8 / 32) hlam hθ74 hc74 (fun c₁ ↦ (if layer k Ω
        c₁.1.1.1.2 = c₁.1.1.1.1 then c₁.1.1.1.2
              else c₁.1.1.1.2 + (L ^ (c₁.1.1.1.1 : ℕ)) •
                (Pi.single c₁.1.1.2 1 : ι → ZMod (towerSize L N K))))
    (fun c₁ ↦ CB * εJ * (((L : ℝ) ^ (c₁.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) hapr hcol c c'
  refine key.trans_eq ?_
  rw [show (2 * (-1 : ℤ) + Fintype.card ι) = (Fintype.card ι : ℤ) - 2 by ring]
  ring

open scoped Matrix.Norms.L2Operator in
/-- Said first: a WITNESS, with the data of `pullbackGauge_coarse_sub_flat_witness` (the whole torus
as every domain, the flat field, `ε = ε_J = 0`, the print's averages at the contour family).

**The hypotheses of `exists_norm_pullbackGauge_coarse_sub_apply_le_of_plaquette` hold together at
the flat field**: for `L ≥ 3` and `a > 0` there is `ν₀` such that on every tower torus with
`N ≥ ν₀` and every depth `k ≤ K`, at the geometry whose domains are the whole torus, the flat field
and `ε = ε_J = 0`, the hypotheses of that theorem hold at its separation `ϱ_*`, and its bound gives
`(Qb G Qbᴴ)⁻¹ = (Qb T⁻¹ Qbᴴ)⁻¹`.

Exercises: (i) premise satisfiability, jointly, at one background; the hypotheses of that theorem
are on the objects only (the geometry, the separation, the volume, the plaquettes, the current):
its constants are existential, the numeric regime is compiled in its proof, and the joint witness
of the reductions it composes is `pullbackGauge_coarse_sub_flat_witness`. NOT (ii) and NOT (iii),
for the reason given there (no bound of the current of a curved field by its plaquettes). -/
theorem pullbackGauge_coarse_sub_le_flat_witness [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ ν₀ : ℕ, ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N → ∀ k : ℕ, k ≤ K →
      ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), Ω = (fun _ ↦ univ) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, W = 1 →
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
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      (Qb * (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ *
        Qbᴴ)⁻¹ = (Qb * T⁻¹ * Qbᴴ)⁻¹ := by
  have hL1n : 1 ≤ L := by omega
  refine (exists_norm_pullbackGauge_coarse_sub_apply_le_of_plaquette b τ htr hb (ι := ι) hL ha
    proj hproj).elim fun C h ↦ h.elim fun lam h ↦ ?_
  refine h.2.2.elim fun εs h ↦ h.elim fun ϱs h ↦ h.elim fun νs H ↦ ?_
  refine ⟨νs, fun N K _ hN k hkK Ω hΩ W hW1 Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP T hT' ↦ ?_⟩
  subst hΩ hW1
  have hLn : L ^ k ∣ towerSize L N K := by
    rw [towerSize_eq]
    exact Dvd.dvd.mul_right (pow_dvd_pow L hkK) N
  have hgeom := isMultiscaleGeometry_const_univ (ι := ι) hL1n hLn
  have hsep : ∀ j, 1 ≤ j → j < k →
      ∀ x ∉ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) j,
      ∀ y ∈ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) (j + 1),
        ϱs * (L : ℝ) ^ j < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y :=
    fun _ _ _ x hx ↦ absurd (mem_univ x) hx
  have hW0 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) p : unitary A) : A) - 1‖ ≤
        0 / layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) p.site ^ 2 :=
    fun p ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy]
  have hJ0 : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) l‖ ≤
        0 / layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) l.site ^ 3 :=
    fun l ↦ by
      rw [current_one, norm_zero]
      exact div_nonneg le_rfl (pow_nonneg (layerScale_pos hL1n _).le 3)
  have key := H.2 N K k (fun _ ↦ univ) hgeom hkK hN ϱs le_rfl hsep 1 0 le_rfl H.1.le hW0 0 le_rfl
    H.1.le hJ0 Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP T hT'
  refine sub_eq_zero.1 (Matrix.ext fun c c' ↦ ?_)
  have h0 := (key c c').trans_eq (show _ = (0 : ℝ) by ring)
  have hn := le_of_mul_le_mul_left (h0.trans_eq (mul_zero _).symm)
    (mul_pos (pow_pos (Nat.cast_pos.2 (by omega)) _) (pow_pos (Nat.cast_pos.2 (by omega)) _) :
      (0 : ℝ) < (L : ℝ) ^ (c.1.1.1.1 : ℕ) * (L : ℝ) ^ (c'.1.1.1.1 : ℕ))
  exact norm_le_zero_iff.1 hn

/-- **The coarse form through the operator of the class of rows is the coarse form through `T⁻¹`**
(the print's `Q G₀ Q*` with `G₀ = T⁻¹`, T. Bałaban, CMP 99 (1985), 389, (3.126), on all links of
the torus): with `T_c = G⁻¹(Qb) + Δ'` on the bonds of the torus (`Δ' = H - ½ Cᴴ C`,
`hessianCurlDefect`) and `T = Δ + D R Dᴴ + Qbᴴ Wb Qb` on its links,
`Qb T_c⁻¹ Qbᴴ = Qb T⁻¹ Qbᴴ`, `Qb` read on the bonds through the subtype of the bonds of `univ`.
Proof: `T_c = T` reindexed (`multiscaleOneFormOperator_add_submatrix_eq`),
    `Matrix.inv_submatrix_equiv`,
`Matrix.submatrix_mul_equiv`. -/
theorem submatrix_mul_inv_oneFormOperator_add_mul_conjTranspose_eq {n : ℕ}
    [NeZero n] {L k : ℕ} (Ω : ℕ → Finset (ι → ZMod n)) (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Qb : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (a : ℝ) :
    Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *
        (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l)) Q' Qb a +
          (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ *
        (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ =
      Qb * (torusHessianMatrix b τᵣ W +
        (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _) *
          multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a *
          ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _))ᴴ +
        Qbᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qb)⁻¹ * Qbᴴ := by
  let e : BondOn (univ : Finset (ι → ZMod n)) κ ≃ ((ι → ZMod n) × ι) × κ :=
    Equiv.subtypeUnivEquiv fun b : ((ι → ZMod n) × ι) × κ ↦
      (Or.inl (mem_univ b.1.1) : b.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
        b.1.1 + Pi.single b.1.2 1 ∈ (univ : Finset (ι → ZMod n)))
  have hTc : multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l)) Q' Qb a +
      (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val =
      (torusHessianMatrix b τᵣ W +
        (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _) *
          multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a *
          ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _))ᴴ +
        Qbᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qb).submatrix e e :=
    multiscaleOneFormOperator_add_submatrix_eq L k Ω (fun l ↦ 𝒜 (W l)) Q' Qb a
      (torusHessianMatrix b τᵣ W)
  have hQ : Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) =
      Qb.submatrix id e := rfl
  rw [hTc, inv_submatrix_equiv, hQ, conjTranspose_submatrix Qb id e, submatrix_mul_equiv,
    submatrix_mul_equiv, submatrix_id_id]

open scoped Matrix.Norms.L2Operator in
/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the
place of (3.35); `L ≥ 3`; the current is bounded by `ε_J ℓ⁻³` as in the class of rows, with the
same threshold as the plaquette constant; the VALUE part of the kernel only.

**The coarse kernel of the pulled form at the print's objects in the weights of (3.132), with the
rate and the constant chosen before the plaquette constant**: for `L ≥ 3` and `a > 0` there are
`C ≥ 0`, a rate `δ > 0`, `ε_* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`, `a` and the colour
algebra with `b`, `τ`, `proj`, bound before the volume, the depth, the geometry, the separation and
the background, such that on every multiscale geometry `(k, Ω)` of the tower torus with `k ≤ K`,
`N ≥ ν_*`, separated at `ϱ ≥ ϱ_*`, at every background `W` with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²` and
current at most `ε_J ℓ⁻³`, `0 ≤ ε, ε_J ≤ ε_*`, with `Qb`, `Wb`, `Q'`, `D`, `R`, `P`, `T` the print's
objects of `exists_pullbackGauge_coarse_eq_of_plaquette`, the colour blocks of
`m (Qb G Qbᴴ)⁻¹ m` (`G⁻¹ = Δ_π + D R Dᴴ + Qbᴴ Wb Qb` the pulled form, `m = L^{lev}`) between the
coarse bonds `c₁`, `c₂` are at most `C L^{|1 - d/2|} m_{c₁}⁻² m_{c₂}^{-d} e^{-δ D(r(c₁), r(c₂))}`,
`r` the anchor of a coarse bond (the weights `(L^j)^{-2} (L^{j'})^{-d}` of (3.132), p. 422). Proof:
`(Qb G Qbᴴ)⁻¹ = (Qb T⁻¹ Qbᴴ)⁻¹ + ((Qb G Qbᴴ)⁻¹ - (Qb T⁻¹ Qbᴴ)⁻¹)`; the first block from
`exists_blockNorm_scale_inv_lineCovariance_hessianCurlDefect_sub_le` at the multiplier `0`, read
through `submatrix_mul_inv_oneFormOperator_add_mul_conjTranspose_eq`; the entries
of the second from `exists_norm_pullbackGauge_coarse_sub_apply_le_of_plaquette`, the anchor of a
bond in the layer of the bond (`layer_anchor_of_isLevelBond`), summed over the colours
(`l2_blockNorm_diagonal_mul_mul_diagonal_le_add`); `δ = min δ₀ λ`. -/
theorem exists_blockNorm_scale_inv_pullbackGauge_coarse_le_of_plaquette [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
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
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      ∀ c₁ c₂ : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        blockNorm Prod.fst Prod.fst
          (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) *
            (Qb * (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
              Qbᴴ * Wb * Qb)⁻¹ * Qbᴴ)⁻¹ *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) c₁ c₂ ≤
          C * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| * (((L : ℝ) ^ (c₁.1.1.1 : ℕ)) ^ 2)⁻¹ *
            (((L : ℝ) ^ (c₂.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              (if layer k Ω c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
              else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) •
                (Pi.single c₁.1.2 1 : ι → ZMod (towerSize L N K)))
              (if layer k Ω c₂.1.1.2 = c₂.1.1.1 then c₂.1.1.2
              else c₂.1.1.2 + (L ^ (c₂.1.1.1 : ℕ)) •
                (Pi.single c₂.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  have hL1n : 1 ≤ L := by omega
  refine (exists_blockNorm_scale_inv_lineCovariance_hessianCurlDefect_sub_le b τ htr hb (ι := ι)
    hL ha).elim fun C₀ h ↦ h.elim fun δ₀ h ↦ ?_
  have hC₀ := h.1
  have hδ₀ := h.2.1
  refine h.2.2.elim fun Bs h ↦ h.elim fun εU h ↦ h.elim fun ϱU h ↦ h.elim fun νU HU ↦ ?_
  refine (exists_norm_pullbackGauge_coarse_sub_apply_le_of_plaquette b τ htr hb (ι := ι) hL ha
    proj hproj).elim fun C₇ h ↦ h.elim fun lam h ↦ ?_
  have hC₇ := h.1
  have hlam := h.2.1
  refine h.2.2.elim fun ε₇ h ↦ h.elim fun ϱ₇ h ↦ h.elim fun ν₇ H₇ ↦ ?_
  have hLp1 : 1 ≤ (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| :=
    Real.one_le_rpow (by exact_mod_cast hL1n) (abs_nonneg _)
  refine ⟨C₀ + Fintype.card κ * (Fintype.card κ * (C₇ * min εU ε₇ ^ 2)), min δ₀ lam,
    by positivity, lt_min hδ₀ hlam, min εU ε₇, max ϱU ϱ₇, max νU ν₇, lt_min HU.2.1 H₇.1,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ0 hεJs hJ Qb hQb Wb hWb Q' hQ' D
      hD Rℓ hRℓ P hP T hT' c₁ c₂ ↦ ?_⟩
  have hεU : ε ≤ εU := hεs.trans (min_le_left _ _)
  have hε₇ : ε ≤ ε₇ := hεs.trans (min_le_right _ _)
  have hεJ₇ : εJ ≤ ε₇ := hεJs.trans (min_le_right _ _)
  have hcor := H₇.2 N K k Ω hgeom hkK ((le_max_right _ _).trans hN) ϱ ((le_max_right _ _).trans hϱ)
    hsep W ε hε0 hε₇ hW εJ hεJ0 hεJ₇ hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP T hT'
  have hun := HU.2.2 N K k Ω hgeom hkK ((le_max_left _ _).trans hN) ϱ ((le_max_left _ _).trans hϱ)
    hsep W ε hε0 hεU hW Qb hQb (fun _ _ ↦ 0) 0 le_rfl HU.1.le (fun c i ↦ by simp)
    (fun c i ↦ by simp) 0 (by ext p q; simp) c₁ c₂
  subst hWb hQ' hD hRℓ hP hT'
  rw [sub_zero, submatrix_mul_inv_oneFormOperator_add_mul_conjTranspose_eq b τ htr
    hb Ω W] at hun
  refine (l2_blockNorm_diagonal_mul_mul_diagonal_le_add (fun r : LevelBond (univ : Finset (ι →
      ZMod (towerSize L N K))) L k Ω × κ ↦ (L : ℝ) ^ (r.1.1.1.1 : ℕ))
    (fun r ↦ by positivity)
    (C₇ * εJ ^ 2 * (((L : ℝ) ^ (c₁.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
      (((L : ℝ) ^ (c₂.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
      layerScale L k Ω (if layer k Ω c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
              else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) •
                (Pi.single c₁.1.2 1 : ι → ZMod (towerSize L N K))) ^ ((Fintype.card ι : ℤ) - 2) *
      Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
        (if layer k Ω c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
              else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) •
                (Pi.single c₁.1.2 1 : ι → ZMod (towerSize L N K)))
        (if layer k Ω c₂.1.1.2 = c₂.1.1.1 then c₂.1.1.2
              else c₂.1.1.2 + (L ^ (c₂.1.1.1 : ℕ)) •
                (Pi.single c₂.1.2 1 : ι → ZMod (towerSize L N K)))))) hun (fun i j hi hj ↦
                    ?_)).trans ?_
  · subst hi hj
    exact hcor i j
  · have hℓ : layerScale L k Ω (if layer k Ω c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
              else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) •
                (Pi.single c₁.1.2 1 : ι → ZMod (towerSize L N K))) = (L : ℝ) ^ (c₁.1.1.1 : ℕ) := by
      unfold layerScale
      rw [(layer_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 c₁.1.1.1.2) c₁.2).1]
    rw [hℓ]
    exact add_card_mul_card_mul_le (Fintype.card ι) hC₀ hC₇ hLp1
      (pow_pos (Nat.cast_pos.2 (by omega)) _) (inv_nonneg.2 (by positivity))
      (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (layerDist_nonneg (Nat.cast_nonneg L) _ _))))
      (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (layerDist_nonneg (Nat.cast_nonneg L) _ _))))
      (Real.exp_pos _).le hεJ0 hεJs (Nat.cast_nonneg _)

open scoped Matrix.Norms.L2Operator in
/-- Said first: a WITNESS, with the data of `pullbackGauge_coarse_sub_flat_witness` (the whole torus
as every domain, the flat field, `ε = ε_J = 0`, the print's averages at the contour family).

**The hypotheses of `exists_blockNorm_scale_inv_pullbackGauge_coarse_le_of_plaquette` hold together
at the flat field**: for `L ≥ 3` and `a > 0` there are `C ≥ 0`, `δ > 0` and `ν₀` such that on
every tower torus with `N ≥ ν₀` and every depth `k ≤ K`, at the geometry whose domains are the
whole torus, the flat field and `ε = ε_J = 0`, the colour blocks of `m (Qb G Qbᴴ)⁻¹ m` obey the
bound of that theorem.

Exercises: (i) premise satisfiability, jointly, at one background; the hypotheses of that theorem
are on the objects only, its constants are existential and the numeric regime is compiled in the
proofs of the theorems it composes. NOT (ii) and NOT (iii): flat; a curved instance needs a bound of
the current of a curved field by its plaquettes, which the carrier does not have. -/
theorem blockNorm_scale_inv_pullbackGauge_coarse_le_flat_witness [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∃ ν₀ : ℕ, ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N → ∀ k : ℕ, k ≤ K →
      ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), Ω = (fun _ ↦ univ) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, W = 1 →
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
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      ∀ c₁ c₂ : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        blockNorm Prod.fst Prod.fst
          (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) *
            (Qb * (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
              Qbᴴ * Wb * Qb)⁻¹ * Qbᴴ)⁻¹ *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) c₁ c₂ ≤
          C * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| * (((L : ℝ) ^ (c₁.1.1.1 : ℕ)) ^ 2)⁻¹ *
            (((L : ℝ) ^ (c₂.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              (if layer k Ω c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
              else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) •
                (Pi.single c₁.1.2 1 : ι → ZMod (towerSize L N K)))
              (if layer k Ω c₂.1.1.2 = c₂.1.1.1 then c₂.1.1.2
              else c₂.1.1.2 + (L ^ (c₂.1.1.1 : ℕ)) •
                (Pi.single c₂.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  have hL1n : 1 ≤ L := by omega
  refine (exists_blockNorm_scale_inv_pullbackGauge_coarse_le_of_plaquette b τ htr hb (ι := ι) hL ha
    proj hproj).elim fun C h ↦ h.elim fun δ hC ↦ ?_
  refine hC.2.2.elim fun εs h ↦ h.elim fun ϱs h ↦ h.elim fun νs H ↦ ?_
  refine ⟨C, δ, hC.1, hC.2.1, νs, fun N K _ hN k hkK Ω hΩ W hW1 Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P
    hP T hT' c₁ c₂ ↦ ?_⟩
  subst hΩ hW1
  have hLn : L ^ k ∣ towerSize L N K := by
    rw [towerSize_eq]
    exact Dvd.dvd.mul_right (pow_dvd_pow L hkK) N
  have hgeom := isMultiscaleGeometry_const_univ (ι := ι) hL1n hLn
  have hsep : ∀ j, 1 ≤ j → j < k →
      ∀ x ∉ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) j,
      ∀ y ∈ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) (j + 1),
        ϱs * (L : ℝ) ^ j < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y :=
    fun _ _ _ x hx ↦ absurd (mem_univ x) hx
  have hW0 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) p : unitary A) : A) - 1‖ ≤
        0 / layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) p.site ^ 2 :=
    fun p ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy]
  have hJ0 : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) l‖ ≤
        0 / layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) l.site ^ 3 :=
    fun l ↦ by
      rw [current_one, norm_zero]
      exact div_nonneg le_rfl (pow_nonneg (layerScale_pos hL1n _).le 3)
  exact H.2 N K k (fun _ ↦ univ) hgeom hkK hN ϱs le_rfl hsep 1 0 le_rfl H.1.le hW0 0 le_rfl H.1.le
    hJ0 Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP T hT' c₁ c₂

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

/-- Said first: a WITNESS, at the colour algebra of the complex `2 × 2` matrices (any `b`, `τ` with
the theorem's hypotheses and any `π` with the trace property of the current); depth `K = k = 1`;
the data of `exists_curved_plaquette_current_depth_one` at the theorem's `ε_*`: the background of
`towerLevelLineSum_rows_of_plaquette_witness` at `ε' = ε_* / (2 d ‖π‖ L³ + 1)`, its current
bounded by its plaquettes (`norm_current_le_of_plaquette_layerScale_pow`) with
`ε_J = 2 d ‖π‖ L³ ε' ≤ ε_*`.

**The hypotheses of `exists_norm_pullbackGauge_coarse_sub_apply_le_of_plaquette` hold together at
a curved background, and its conclusion holds there**: for `L ≥ 3`, directions `μ₀ < ν₀` and
`a > 0`, with the theorem's `C` and `λ`, there are a base `N + 1`, a geometry `Ω` of depth `1` with
a coarse bond, a background `W` of `2 × 2` unitaries whose plaquette in the plane `(μ₀, ν₀)` is not
`1` at any site, `ε > 0` and `ε_J ≥ 0`, the plaquettes within `ε ℓ(p)⁻²` of `1` and the current at
most `ε_J ℓ⁻³`, such that the bound of the entries of the correction
`(Qb G Qbᴴ)⁻¹ - (Qb T⁻¹ Qbᴴ)⁻¹` of the coarse kernel holds at every pair of bond-colours. The
theorem is applied at `N = ν_*`, `ϱ = ϱ_*` and `ε, ε_J ≤ ε_*`.

Exercises: (i) premise satisfiability of the theorem, jointly, at one curved background; the
theorem's hypotheses are on the objects only, its numeric regime is compiled in its proof;
(iii) non-degeneracy: the curvature, `ε > 0` and a coarse bond are stated in the same example.
Not (ii). NOT shown: `ε_J > 0` (it is `2 d ‖π‖ L³ ε'`, zero at `π = 0`), a nonzero correction,
or a lower bound. -/
theorem pullbackGauge_coarse_sub_le_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C lam : ℝ, 0 ≤ C ∧ 0 < lam ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩,
                p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ((ι → ZMod (towerSize L (N + 1) 1)) ×
          κ) ℂ,
      Q' = cellKernelMatrix L 1 Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))}
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ P : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      P = D * (multiscaleOperatorOn univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ T : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      ∀ c c' : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ,
        (L : ℝ) ^ (c.1.1.1.1 : ℕ) * (L : ℝ) ^ (c'.1.1.1.1 : ℕ) *
          ‖((Qb * (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
              Qbᴴ * Wb * Qb)⁻¹ * Qbᴴ)⁻¹ - (Qb * T⁻¹ * Qbᴴ)⁻¹) c c'‖ ≤
        C * εJ ^ 2 * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          (((L : ℝ) ^ (c'.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          layerScale L 1 Ω
            (if layer 1 Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
              else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
                (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L (N + 1) 1))) ^ ((Fintype.card ι : ℤ)
                    - 2) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
            (if layer 1 Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
              else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
                (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L (N + 1) 1)))
            (if layer 1 Ω c'.1.1.1.2 = c'.1.1.1.1 then c'.1.1.1.2
              else c'.1.1.1.2 + (L ^ (c'.1.1.1.1 : ℕ)) •
                (Pi.single c'.1.1.2 1 : ι → ZMod (towerSize L (N + 1) 1))))) := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_norm_pullbackGauge_coarse_sub_apply_le_of_plaquette b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun C h ↦ h.elim fun lam h ↦ ?_
  refine h.2.2.elim fun εs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs H ↦ ?_
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs, hJ0, hJs, hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs H.1 proj
  exact ⟨C, lam, h.1, h.2.1, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    H.2 (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le hεs hW εJ hJ0
      hJs hJ⟩

/-- Said first: a WITNESS, with the data of `pullbackGauge_coarse_sub_le_curved_witness` (the
`2 × 2` matrices, depth `K = k = 1`, the curved background of
`exists_curved_plaquette_current_depth_one` at the theorem's `ε_*`); the VALUE part of the kernel
only, as in the theorem.

**The hypotheses of `exists_blockNorm_scale_inv_pullbackGauge_coarse_le_of_plaquette` hold together
at a curved background, and its conclusion holds there**: for `L ≥ 3`, directions `μ₀ < ν₀` and
`a > 0`, with the theorem's `C` and `δ`, there are a base `N + 1`, a geometry `Ω` of depth `1` with
a coarse bond, a background `W` of `2 × 2` unitaries whose plaquette in the plane `(μ₀, ν₀)` is not
`1` at any site, `ε > 0` and `ε_J ≥ 0`, the plaquettes within `ε ℓ(p)⁻²` of `1` and the current at
most `ε_J ℓ⁻³`, such that the colour blocks of `m (Qb G Qbᴴ)⁻¹ m` between any two coarse bonds obey
the bound of the theorem. The theorem is applied at `N = ν_*`, `ϱ = ϱ_*` and `ε, ε_J ≤ ε_*`.

Exercises: (i) premise satisfiability of the theorem, jointly, at one curved background; the
theorem's hypotheses are on the objects only, its numeric regime is compiled in its proof;
(iii) non-degeneracy: the curvature, `ε > 0` and a coarse bond are stated in the same example.
Not (ii). NOT shown: `ε_J > 0`, a nonzero block, or a lower bound. -/
theorem blockNorm_scale_inv_pullbackGauge_coarse_le_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩,
                p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ((ι → ZMod (towerSize L (N + 1) 1)) ×
          κ) ℂ,
      Q' = cellKernelMatrix L 1 Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))}
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ P : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      P = D * (multiscaleOperatorOn univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ T : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      ∀ c₁ c₂ : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω,
        blockNorm Prod.fst Prod.fst
          (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω ×
              κ ↦
              (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) *
            (Qb * (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
              Qbᴴ * Wb * Qb)⁻¹ * Qbᴴ)⁻¹ *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω ×
                κ ↦
                (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) c₁ c₂ ≤
          C * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| * (((L : ℝ) ^ (c₁.1.1.1 : ℕ)) ^ 2)⁻¹ *
            (((L : ℝ) ^ (c₂.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
              (if layer 1 Ω c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
              else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) •
                (Pi.single c₁.1.2 1 : ι → ZMod (towerSize L (N + 1) 1)))
              (if layer 1 Ω c₂.1.1.2 = c₂.1.1.1 then c₂.1.1.2
              else c₂.1.1.2 + (L ^ (c₂.1.1.1 : ℕ)) •
                (Pi.single c₂.1.2 1 : ι → ZMod (towerSize L (N + 1) 1))))) := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_blockNorm_scale_inv_pullbackGauge_coarse_le_of_plaquette b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun C h ↦ h.elim fun δ h ↦ ?_
  refine h.2.2.elim fun εs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs H ↦ ?_
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs, hJ0, hJs, hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs H.1 proj
  exact ⟨C, δ, h.1, h.2.1, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    H.2 (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le hεs hW εJ hJ0
      hJs hJ⟩

/-- Said first: a WITNESS, with the data of `pullbackGauge_coarse_sub_le_curved_witness` (the
`2 × 2` matrices, depth `K = k = 1`, the curved background of
`exists_curved_plaquette_current_depth_one` at the theorem's `ε_*`), at the theorem's largest rate
`μ = μ₀`.

**The hypotheses of `exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub` hold together at a
curved background, and its conclusion holds there**: for `L ≥ 3`, directions `μ₀ < ν₀` and `a > 0`
there are a rate `μ > 0` of the theorem, a base `N + 1`, a geometry `Ω` of depth `1` with a coarse
bond, a background `W` of `2 × 2` unitaries whose plaquette in the plane `(μ₀, ν₀)` is not `1` at
any site, `ε > 0` and `ε_J ≥ 0`, the plaquettes within `ε ℓ(p)⁻²` of `1` and the current at most
`ε_J ℓ⁻³`, such that every solution of `u = s + Θ u` with `‖s(y)‖ ≤ A ℓ(y)⁻¹ e^{-(μ/256) D(y, c₀)}`
has `‖u(z)‖ ≤ 2 A ℓ(z)⁻¹ e^{-(μ/256) D(z, c₀)}`. The theorem is applied at `N = ν_*`, `ϱ = ϱ_*`
and `ε, ε_J ≤ ε_*`, where its smallness of the current is a regime condition on `ε_J`.

Exercises: (i) premise satisfiability of the theorem, jointly, at one curved background; the
theorem's hypotheses are on the objects only, its numeric regime is compiled in its proof;
(iii) non-degeneracy: the curvature, `ε > 0` and a coarse bond are stated in the same example.
Not (ii). NOT shown: `ε_J > 0`, `Θ ≠ 0` at this background, or a solution `u ≠ 0`. -/
theorem le_two_mul_of_eq_add_gaugeDefect_sub_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ : ℝ, 0 < μ ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩,
                p.2) :
              ℝ) : ℂ))) →
      ∀ (c₀ : ι → ZMod (towerSize L (N + 1) 1)) (u s : (ι → ZMod (towerSize L (N + 1) 1)) × κ → ℂ)
          (A' : ℝ),
        u = s + (fun w : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦
          ((multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c
              z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦
                      gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ (torusDiffMatrix (fun l ↦ 𝒜
                                  (W l)) *ᵥ ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l))
                                      (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N +
                                          1) 1
                                          contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ
            fun q : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦ ((multiscaleLandauProjection univ L 1 Ω
                (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1
                    contourFamily 1 Ω W c z 𝒜)) a) *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
            ⟨w, mem_univ _⟩ -
          ((multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c
              z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦
                      gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
            fun l' ↦ (((1 - constrainedMinimizer (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜
                (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1
                    contourFamily 1
                    Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _))
                    * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L
                        (N + 1) 1))) κ → _)))
                            * (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
                                (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1
                                    contourFamily 1 Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ ↦
                ((torusHessianMatrix b τᵣ W
                    * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜
                        (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1
                            contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L (N
                                + 1) 1)) × κ ↦
                  ((multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1
                      Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)
                          *ᵥ fun
                          y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
        (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L 1 Ω y ^ (-1 : ℤ) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀))) →
        ∀ z, ‖euclideanField u z‖ ≤ 2 * A' * layerScale L 1 Ω z ^ (-1 : ℤ) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω z c₀)) := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub b τ htr hb (ι := ι) (κ := κ) hL
    ha proj hproj).elim fun μ h ↦ ?_
  refine (h.2 μ h.1 le_rfl).elim fun εs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs H ↦ ?_
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs, hJ0, hJs, hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs H.1 proj
  exact ⟨μ, h.1, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    H.2 (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le hεs hW εJ hJ0
      hJs hJ⟩

/-- Said first: a WITNESS, with the data of `pullbackGauge_coarse_sub_le_curved_witness` (the
`2 × 2` matrices, depth `K = k = 1`, the curved background of
`exists_curved_plaquette_current_depth_one` at the theorem's `ε_*`), at the theorem's largest rate
`μ = μ₀`.

**The hypotheses of `exists_rate_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le` hold
together at a curved background, and its conclusion holds there**: for `L ≥ 3`, directions
`μ₀ < ν₀` and `a > 0` there are a rate `μ > 0` of the theorem with its constant `C_B`, a base
`N + 1`, a geometry `Ω` of depth `1` with a coarse bond, a background `W` of `2 × 2` unitaries
whose plaquette in the plane `(μ₀, ν₀)` is not `1` at any site, `ε > 0` and `ε_J ≥ 0`, the
plaquettes within `ε ℓ(p)⁻²` of `1` and the current at most `ε_J ℓ⁻³`, such that the columns
`𝒲ᴴ H_m e_c` obey the bound of the theorem at every bond-colour `c` and site `z`. The theorem is
applied at `N = ν_*`, `ϱ = ϱ_*` and `ε ≤ ε_*` (it asks no smallness of `ε_J`).

Exercises: (i) premise satisfiability of the theorem, jointly, at one curved background; the
theorem's hypotheses are on the objects only, its numeric regime is compiled in its proof;
(iii) non-degeneracy: the curvature, `ε > 0` and a coarse bond are stated in the same example.
Not (ii). NOT shown: `ε_J > 0`, a nonzero column, or a lower bound. -/
theorem gaugeDefect_conjTranspose_constrainedMinimizer_le_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ CB : ℝ, 0 < μ ∧ 0 ≤ CB ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩,
                p.2) :
              ℝ) : ℂ))) →
      ∀ (c₁ : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L
          1 Ω × κ) (z : ι → ZMod (towerSize L (N + 1) 1)),
        ‖euclideanField (fun w : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦
          ((multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c
              z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦
                      gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ fun b' ↦
            ((constrainedMinimizer (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1
                    Ω W c
                    z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix
                  id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ →
                      _)) *
              diagonal (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω
                  × κ ↦
                  (((L : ℝ) ^ (c.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
                Pi.single c₁ 1) ⟨b', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) z‖ ≤
          CB * εJ * (((L : ℝ) ^ (c₁.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            layerScale L 1 Ω z ^ (-1 : ℤ) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω z
              (if layer 1 Ω c₁.1.1.1.2 = c₁.1.1.1.1 then c₁.1.1.1.2
                else c₁.1.1.1.2 + (L ^ (c₁.1.1.1.1 : ℕ)) •
                  (Pi.single c₁.1.1.2 1 : ι → ZMod (towerSize L (N + 1) 1))))) := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_rate_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun μ h ↦ ?_
  refine (h.2 μ h.1 le_rfl).elim fun CB h' ↦ h'.elim fun εs h' ↦ h'.elim fun ϱs h' ↦
    h'.elim fun νs H ↦ ?_
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs, hJ0, -, hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs H.2.1 proj
  exact ⟨μ, CB, h.1, H.1, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    H.2.2 (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le hεs hW εJ
      hJ0 hJ⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_pos_forall_add_mul_sq_mul_le_half'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_pos_forall_add_mul_sq_mul_le_half

/-- info:
'LatticeGauge.Multiscale.exists_pos_currentSmallness_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_pos_currentSmallness_le

/-- info:
'LatticeGauge.Multiscale.le_mul_mul_of_rate_eq_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.le_mul_mul_of_rate_eq_of_le

/-- info:
'LatticeGauge.Multiscale.exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub

/-- info:
'LatticeGauge.Multiscale.exists_rate_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_rate_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le

/-- info:
'LatticeGauge.Multiscale.pullbackGauge_coarse_sub_flat_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.pullbackGauge_coarse_sub_flat_witness

/-- info:
'LatticeGauge.Multiscale.exists_norm_pullbackGauge_coarse_sub_apply_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_pullbackGauge_coarse_sub_apply_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.pullbackGauge_coarse_sub_le_flat_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.pullbackGauge_coarse_sub_le_flat_witness

/-- info:
'LatticeGauge.Multiscale.l2_blockNorm_diagonal_mul_mul_diagonal_le_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.l2_blockNorm_diagonal_mul_mul_diagonal_le_add

/-- info:
'LatticeGauge.Multiscale.add_card_mul_card_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.add_card_mul_card_mul_le

/-- info:
'LatticeGauge.Multiscale.submatrix_mul_inv_oneFormOperator_add_mul_conjTranspose_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.submatrix_mul_inv_oneFormOperator_add_mul_conjTranspose_eq

/-- info:
'LatticeGauge.Multiscale.exists_blockNorm_scale_inv_pullbackGauge_coarse_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_blockNorm_scale_inv_pullbackGauge_coarse_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.blockNorm_scale_inv_pullbackGauge_coarse_le_flat_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.blockNorm_scale_inv_pullbackGauge_coarse_le_flat_witness

/-- info:
'LatticeGauge.Multiscale.torusDist_site_le_two_of_plaquette_meets_singleton'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.torusDist_site_le_two_of_plaquette_meets_singleton

/-- info:
'LatticeGauge.Multiscale.norm_current_le_of_plaquette_layerScale'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_current_le_of_plaquette_layerScale

/-- info:
'LatticeGauge.Multiscale.norm_current_le_of_plaquette_layerScale_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_current_le_of_plaquette_layerScale_pow

/-- info:
'LatticeGauge.Multiscale.exists_curved_plaquette_current_depth_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_curved_plaquette_current_depth_one

/-- info:
'LatticeGauge.Multiscale.pullbackGauge_coarse_sub_le_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.pullbackGauge_coarse_sub_le_curved_witness

/-- info:
'LatticeGauge.Multiscale.blockNorm_scale_inv_pullbackGauge_coarse_le_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.blockNorm_scale_inv_pullbackGauge_coarse_le_curved_witness

/-- info:
'LatticeGauge.Multiscale.le_two_mul_of_eq_add_gaugeDefect_sub_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.le_two_mul_of_eq_add_gaugeDefect_sub_curved_witness

/-- info:
'LatticeGauge.Multiscale.gaugeDefect_conjTranspose_constrainedMinimizer_le_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.gaugeDefect_conjTranspose_constrainedMinimizer_le_curved_witness
