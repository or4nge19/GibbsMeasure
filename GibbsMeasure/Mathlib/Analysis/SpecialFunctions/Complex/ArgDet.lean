/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# The argument of a determinant near the identity

* `Complex.abs_arg_le_arcsin_of_norm_sub_one_le`: the disk `‖z - 1‖ ≤ r ≤ 1` lies in the sector
  `|arg z| ≤ arcsin r`;
* `Complex.abs_arg_multiset_prod_le`: if every factor has `|arg z| ≤ θ`, then
  `|arg ∏ s| ≤ #s θ` (the arguments add while `#s θ < π`; beyond, `|arg| ≤ π`);
* `ContinuousLinearMap.norm_sub_one_le_of_hasEigenvalue`: over a nontrivially normed field, an
  eigenvalue `μ` of `T` has `‖μ - 1‖ ≤ ‖T - 1‖`;
* `ContinuousLinearMap.abs_arg_det_le_of_norm_sub_one_le`: on a complex normed space of finite
  dimension `d`, `‖T - 1‖ ≤ r ≤ 1` gives `|arg det T| ≤ d arcsin r` (the determinant is the
  product of the eigenvalues, `Module.End.det_eq_prod_roots_charpoly_of_splits`);
* `ContinuousLinearMap.arg_det_ne_pi_of_norm_sub_one_le`: if moreover `d arcsin r < π`, `det T` is
  off the negative real axis.

The hypotheses are forced: `r ≤ 1` fails at `z = 1 - r` (and at `T = (1 - r) • 1`, `d = 1`) for
`r > 1`, where `arcsin r = π/2`; `d arcsin r < π` fails at `T = e^{iπ/3} • 1` on `ℂ³`, `r = 1`,
`det T = -1`.

## Searches

Mathlib `d13f23b7`: `Complex.arg_mul_eq_add_arg_iff`, `Complex.arg_of_re_nonneg`,
`Complex.abs_arg_le_pi_div_two_iff`, `Module.End.det_eq_prod_roots_charpoly_of_splits`,
`Module.End.hasEigenvalue_iff_isRoot_charpoly`, `spectrum.norm_le_norm_of_mem`; no bound on the
argument of a product, of a point of a disk about `1`, or of a determinant near the identity.
-/

@[expose] public section

namespace Complex

/-- **The disk `‖z - 1‖ ≤ r ≤ 1` lies in the sector `|arg z| ≤ arcsin r`**: `arg 0 = 0`; for
`z = 1 + w ≠ 0`, `re z ≥ 0` and `(im z)² ≤ r² ‖z‖²` is `(re w + r²)² + (1 - r²)(r² - ‖w‖²) ≥ 0`.
(`r ≤ 1` is needed: for `r > 1`, `z = 1 - r < 0` has `arg z = π > arcsin r`.) -/
theorem abs_arg_le_arcsin_of_norm_sub_one_le {z : ℂ} {r : ℝ} (hz : ‖z - 1‖ ≤ r) (hr : r ≤ 1) :
    |arg z| ≤ Real.arcsin r := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hz
  rcases eq_or_ne z 0 with rfl | hz0
  · simpa using Real.arcsin_nonneg.2 hr0
  have hw : ‖z - 1‖ ^ 2 = (z.re - 1) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    simp only [sub_re, one_re, sub_im, one_im, sub_zero]
    ring
  have hsq : (z.re - 1) ^ 2 + z.im ^ 2 ≤ r ^ 2 := by
    rw [← hw]
    exact pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hx : |z.re - 1| ≤ r := by
    have h := abs_re_le_norm (z - 1)
    rw [sub_re, one_re] at h
    exact h.trans hz
  have hre : 0 ≤ z.re := by linarith [(abs_le.1 hx).1]
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hnz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    ring
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith
  have h2 : 0 ≤ r ^ 2 - (z.re - 1) ^ 2 - z.im ^ 2 := by linarith
  have key : z.im ^ 2 ≤ (r * ‖z‖) ^ 2 := by
    rw [mul_pow, hnz]
    nlinarith [sq_nonneg (z.re - 1 + r ^ 2), mul_nonneg h1r h2]
  have him : |z.im| ≤ r * ‖z‖ := abs_le_of_sq_le_sq key (mul_nonneg hr0 hn.le)
  have hq : |z.im / ‖z‖| ≤ r := by
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
    exact him
  obtain ⟨hq₁, hq₂⟩ := abs_le.1 hq
  rw [arg_of_re_nonneg hre, abs_le]
  exact ⟨by rw [← Real.arcsin_neg]; exact Real.arcsin_le_arcsin hq₁, Real.arcsin_le_arcsin hq₂⟩

/-- **The argument of a product of factors in a sector**: if every `z ∈ s` has `|arg z| ≤ θ`,
then `|arg ∏ s| ≤ #s θ`: while `#s θ < π` the arguments of nonzero factors add
(`arg_mul_eq_add_arg_iff`) and a zero factor gives `arg 0 = 0`; beyond, `|arg| ≤ π ≤ #s θ`. -/
theorem abs_arg_multiset_prod_le {s : Multiset ℂ} {θ : ℝ} (hs : ∀ z ∈ s, |arg z| ≤ θ) :
    |arg s.prod| ≤ Multiset.card s * θ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have hθ0 : 0 ≤ θ := (abs_nonneg _).trans ha
    have hp := ih fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz)
    have hc0 : (0 : ℝ) ≤ ((Multiset.card s : ℝ) + 1) * θ := mul_nonneg (by positivity) hθ0
    rw [Multiset.card_cons, Nat.cast_succ, Multiset.prod_cons]
    by_cases hθ : ((Multiset.card s : ℝ) + 1) * θ < Real.pi
    · rcases eq_or_ne a 0 with rfl | ha0
      · rw [zero_mul, arg_zero, abs_zero]
        exact hc0
      rcases eq_or_ne s.prod 0 with hp0 | hp0
      · rw [hp0, mul_zero, arg_zero, abs_zero]
        exact hc0
      have hsum : |arg a + arg s.prod| ≤ ((Multiset.card s : ℝ) + 1) * θ :=
        calc |arg a + arg s.prod| ≤ |arg a| + |arg s.prod| := abs_add_le _ _
          _ ≤ θ + Multiset.card s * θ := add_le_add ha hp
          _ = ((Multiset.card s : ℝ) + 1) * θ := by ring
      have hlt := abs_lt.1 (hsum.trans_lt hθ)
      rw [arg_mul ha0 hp0 ⟨hlt.1, hlt.2.le⟩]
      exact hsum
    · exact (abs_arg_le_pi _).trans (not_lt.1 hθ)

end Complex

namespace ContinuousLinearMap

/-- **An eigenvalue lies in the disk of radius `‖T - 1‖` about `1`** (over any nontrivially normed
field, where the operator norm is defined): `(T - 1) v = (μ - 1) v` at an eigenvector `v`. -/
theorem norm_sub_one_le_of_hasEigenvalue {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {T : E →L[𝕜] E} {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue (T : E →ₗ[𝕜] E) μ) : ‖μ - 1‖ ≤ ‖T - 1‖ := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 (Module.End.hasEigenvector_iff.1 hv).2
  have hTv : T v = μ • v := hv.apply_eq_smul
  have h : (T - 1) v = (μ - 1) • v := by
    rw [_root_.sub_apply, one_apply_eq_self, hTv, sub_smul, one_smul]
  refine le_of_mul_le_mul_right ?_ hv0
  calc ‖μ - 1‖ * ‖v‖ = ‖(T - 1) v‖ := by rw [h, norm_smul]
    _ ≤ ‖T - 1‖ * ‖v‖ := le_opNorm _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The argument of a determinant near the identity**: on a complex normed space of finite
dimension `d`, if `‖T - 1‖ ≤ r ≤ 1`, then `|arg det T| ≤ d arcsin r`; the eigenvalues lie in the
disk `‖μ - 1‖ ≤ r` (`norm_sub_one_le_of_hasEigenvalue`), hence in the sector `|arg μ| ≤ arcsin r`
(`Complex.abs_arg_le_arcsin_of_norm_sub_one_le`), and `det T` is their product with multiplicity
(`Module.End.det_eq_prod_roots_charpoly_of_splits`, `Complex.abs_arg_multiset_prod_le`).
(`r ≤ 1` is needed: at `d = 1`, `T = (1 - r) • 1` with `r > 1` has `arg det T = π`.) -/
theorem abs_arg_det_le_of_norm_sub_one_le [FiniteDimensional ℂ E] {T : E →L[ℂ] E} {r : ℝ}
    (hT : ‖T - 1‖ ≤ r) (hr : r ≤ 1) :
    |Complex.arg (LinearMap.det (T : E →ₗ[ℂ] E))| ≤ Module.finrank ℂ E * Real.arcsin r := by
  have hs : (LinearMap.charpoly (T : E →ₗ[ℂ] E)).Splits := IsAlgClosed.splits _
  have hcard : Multiset.card (LinearMap.charpoly (T : E →ₗ[ℂ] E)).roots =
      Module.finrank ℂ E := by
    rw [← hs.natDegree_eq_card_roots, LinearMap.charpoly_natDegree]
  rw [Module.End.det_eq_prod_roots_charpoly_of_splits hs, ← hcard]
  refine Complex.abs_arg_multiset_prod_le fun μ hμ ↦ ?_
  have hroot := (Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).1 hμ
  have hev := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ μ).2 hroot
  exact Complex.abs_arg_le_arcsin_of_norm_sub_one_le
    ((norm_sub_one_le_of_hasEigenvalue hev).trans hT) hr

/-- **A determinant near the identity is off the negative real axis** (the branch cut of `Log`):
`arg det T ≠ π` if `‖T - 1‖ ≤ r ≤ 1` and `d arcsin r < π` (`abs_arg_det_le_of_norm_sub_one_le`).
(`d arcsin r < π` is needed: `T = e^{iπ/3} • 1` on `ℂ³` has `‖T - 1‖ = 1` and `det T = -1`.) -/
theorem arg_det_ne_pi_of_norm_sub_one_le [FiniteDimensional ℂ E] {T : E →L[ℂ] E} {r : ℝ}
    (hT : ‖T - 1‖ ≤ r) (hr : r ≤ 1)
    (hπ : (Module.finrank ℂ E : ℝ) * Real.arcsin r < Real.pi) :
    Complex.arg (LinearMap.det (T : E →ₗ[ℂ] E)) ≠ Real.pi := fun h ↦ by
  have := abs_arg_det_le_of_norm_sub_one_le hT hr
  rw [h, abs_of_pos Real.pi_pos] at this
  linarith

end ContinuousLinearMap
