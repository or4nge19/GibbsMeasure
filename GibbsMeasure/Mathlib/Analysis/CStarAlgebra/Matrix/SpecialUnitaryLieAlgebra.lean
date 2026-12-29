/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.LieAlgebra
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryTrace
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.DetExp
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.Polar
public import Mathlib.Analysis.Matrix.Order

/-!
# The Lie algebra of `SU(n)` and its complexification

`SU(n)` sits in the unitary group of the C⋆-algebra `Mₙ(ℂ)` (`L²` operator norm) as the range of
`Matrix.specialUnitaryGroup.toUnitary`, a closed subgroup (`Matrix.isClosed_range_toUnitary`).
Its objects of `Mathlib/Analysis/CStarAlgebra/Unitary/LieAlgebra.lean` are the classical ones:

* `Matrix.mem_lieAlgebra_range_toUnitary_iff`: `𝔰𝔲(n)` is the skew traceless matrices
  (`det (exp x) = exp (tr x)`, `Matrix.det_exp`);
* `Matrix.mem_complexLieAlgebra_range_toUnitary_iff`,
  `Matrix.toSubmodule_complexLieAlgebra_range_toUnitary`: `𝔰𝔲(n)^c = 𝔰𝔩(n, ℂ)`, the traceless
  matrices (`z = (z - z⋆) / 2 + i (-i (z + z⋆) / 2)`);
* `Matrix.complexification_range_toUnitary_eq`: `SU(n)^c = SL(n, ℂ)`: `≤` because the generators
  have determinant `1` (`Matrix.complexification_range_toUnitary_le`), `≥` by the polar
  decomposition `g = u exp h` (`IsUnit.exists_mem_unitary_eq_mul_exp`), where `det g = 1` forces
  `det u = 1` and `tr h = 0` (`Matrix.range_toGL_le_complexification`).

Searched: Mathlib at the pin (`LinearAlgebra/UnitaryGroup`, `Algebra/Lie/Classical`,
`Analysis/CStarAlgebra/Matrix`): no Lie algebra of `SU(n)` as a subgroup of `U(n)`.
-/

@[expose] public section

open NormedSpace Complex
open scoped Real Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A unitary matrix is in `SU(n)` iff its determinant is `1`. -/
theorem mem_range_toUnitary_iff {u : unitary (Matrix n n ℂ)} :
    u ∈ (specialUnitaryGroup.toUnitary (n := n)).range ↔ (u : Matrix n n ℂ).det = 1 := by
  constructor
  · rintro ⟨v, rfl⟩
    exact (mem_specialUnitaryGroup_iff.1 v.2).2
  · intro h
    exact ⟨⟨u, mem_specialUnitaryGroup_iff.2 ⟨u.2, h⟩⟩, rfl⟩

/-- **`SU(n)` is closed in `U(n)`**. -/
theorem isClosed_range_toUnitary :
    IsClosed ((specialUnitaryGroup.toUnitary (n := n)).range : Set (unitary (Matrix n n ℂ))) := by
  have e : ((specialUnitaryGroup.toUnitary (n := n)).range : Set (unitary (Matrix n n ℂ))) =
      (fun u : unitary (Matrix n n ℂ) ↦ (u : Matrix n n ℂ).det) ⁻¹' {1} :=
    Set.ext fun _ ↦ mem_range_toUnitary_iff
  rw [e]
  exact isClosed_singleton.preimage (continuous_subtype_val.matrix_det)

/-- **The Lie algebra of `SU(n)`**: `x ∈ 𝔰𝔲(n)` iff `x` is skew (`x⋆ = -x`) and traceless. -/
theorem mem_lieAlgebra_range_toUnitary_iff {x : Matrix n n ℂ} :
    x ∈ Unitary.lieAlgebra _ (isClosed_range_toUnitary (n := n)) ↔
      star x = -x ∧ x.trace = 0 := by
  constructor
  · intro hx
    refine ⟨Unitary.star_eq_neg_of_mem_lieAlgebra hx, ?_⟩
    set t : ℝ := π / (Fintype.card n * ‖x‖ + 1)
    have ht : 0 < t := by positivity
    obtain ⟨g, hg, hgx⟩ := Unitary.mem_lieAlgebra.1 hx t
    have hY : I • ((-I * t) • x) = t • x := by
      rw [smul_smul, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul, Complex.coe_smul]
    have hdet : (NormedSpace.exp (I • ((-I * t) • x))).det = 1 := by
      rw [hY, ← hgx]
      exact mem_range_toUnitary_iff.1 hg
    have hs : Fintype.card n * ‖(-I * t) • x‖ < 2 * π := by
      rw [norm_smul, norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht]
      have h1 : 0 < Fintype.card n * ‖x‖ + 1 := by positivity
      have h2 : Fintype.card n * (t * ‖x‖) = π * (Fintype.card n * ‖x‖) /
          (Fintype.card n * ‖x‖ + 1) := by
        simp only [t]
        ring
      rw [h2, div_lt_iff₀ h1]
      nlinarith [Real.pi_pos, norm_nonneg x, (Nat.cast_nonneg (Fintype.card n) : (0 : ℝ) ≤ _)]
    have h0 := trace_eq_zero_of_det_exp_eq_one hdet hs
    rw [trace_smul, smul_eq_mul, mul_eq_zero] at h0
    exact h0.resolve_left (mul_ne_zero (neg_ne_zero.2 I_ne_zero) (ofReal_ne_zero.2 ht.ne'))
  · rintro ⟨hs, ht⟩
    refine Unitary.mem_lieAlgebra.2 fun t ↦ ?_
    obtain ⟨g, -, hg⟩ := Unitary.mem_lieAlgebra.1 (Unitary.mem_lieAlgebra_top_iff.2 hs) t
    refine ⟨g, mem_range_toUnitary_iff.2 ?_, hg⟩
    rw [hg, det_exp_l2Op, trace_smul, ht, smul_zero, Complex.exp_zero]

/-- **The complexified Lie algebra of `SU(n)` is `𝔰𝔩(n, ℂ)`**: `z ∈ 𝔰𝔲(n)^c` iff `tr z = 0`. -/
theorem mem_complexLieAlgebra_range_toUnitary_iff {z : Matrix n n ℂ} :
    z ∈ Unitary.complexLieAlgebra _ (isClosed_range_toUnitary (n := n)) ↔ z.trace = 0 := by
  rw [Unitary.mem_complexLieAlgebra_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [trace_add, trace_smul, (mem_lieAlgebra_range_toUnitary_iff.1 ha).2,
      (mem_lieAlgebra_range_toUnitary_iff.1 hb).2, smul_zero, add_zero]
  · intro hz
    have hz' : (star z).trace = 0 := by
      rw [star_eq_conjTranspose, trace_conjTranspose, hz, star_zero]
    refine ⟨(2 : ℂ)⁻¹ • (z - star z), mem_lieAlgebra_range_toUnitary_iff.2 ⟨?_, ?_⟩,
      (-I / 2) • (z + star z), mem_lieAlgebra_range_toUnitary_iff.2 ⟨?_, ?_⟩, ?_⟩
    · rw [star_smul, star_sub, star_star, star_inv₀, star_ofNat, ← smul_neg, neg_sub]
    · rw [trace_smul, trace_sub, hz, hz', sub_zero, smul_zero]
    · rw [star_smul, star_add, star_star, add_comm, ← neg_smul]
      congr 1
      norm_num [Complex.ext_iff]
    · rw [trace_smul, trace_add, hz, hz', add_zero, smul_zero]
    · rw [smul_smul, ← mul_div_assoc, mul_neg, I_mul_I, neg_neg, one_div, ← smul_add,
        sub_add_add_cancel, ← two_smul ℂ z, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- `𝔰𝔲(n)^c = 𝔰𝔩(n, ℂ)` as subspaces: the kernel of the trace. -/
theorem toSubmodule_complexLieAlgebra_range_toUnitary :
    (Unitary.complexLieAlgebra _ (isClosed_range_toUnitary (n := n))).toSubmodule =
      LinearMap.ker (traceLinearMap n ℂ ℂ) :=
  Submodule.ext fun _ ↦ mem_complexLieAlgebra_range_toUnitary_iff

/-- **`SU(n)^c ≤ SL(n, ℂ)`**: the generators `SU(n)` and `exp 𝔰𝔩(n, ℂ)` have determinant `1`. -/
theorem complexification_range_toUnitary_le :
    Unitary.complexification _ (isClosed_range_toUnitary (n := n)) ≤
      (SpecialLinearGroup.toGL (n := n) (R := ℂ)).range := by
  have hmem : ∀ u : (Matrix n n ℂ)ˣ, (u : Matrix n n ℂ).det = 1 →
      u ∈ (SpecialLinearGroup.toGL (n := n) (R := ℂ)).range :=
    fun u h ↦ ⟨⟨u, h⟩, Units.ext rfl⟩
  refine Subgroup.closure_le _ |>.2 fun u hu ↦ hmem u ?_
  rcases hu with ⟨g, hg, rfl⟩ | ⟨z, hz, rfl⟩
  · exact mem_range_toUnitary_iff.1 hg
  · change (NormedSpace.exp z).det = 1
    rw [det_exp_l2Op, mem_complexLieAlgebra_range_toUnitary_iff.1 hz, Complex.exp_zero]

open scoped MatrixOrder in
/-- **`SL(n, ℂ) ≤ SU(n)^c`**: by the polar decomposition `g = u exp h`, `u` unitary, `h` Hermitian
(`IsUnit.exists_mem_unitary_eq_mul_exp`); `1 = det g = det u exp (tr h)` with `|det u| = 1` and
`tr h` real forces `tr h = 0` and `det u = 1`, so `u ∈ SU(n)` and `h ∈ 𝔰𝔩(n, ℂ)`. -/
theorem range_toGL_le_complexification :
    (SpecialLinearGroup.toGL (n := n) (R := ℂ)).range ≤
      Unitary.complexification _ (isClosed_range_toUnitary (n := n)) := by
  rintro _ ⟨g, rfl⟩
  obtain ⟨u, hu, h, hh, hgu⟩ :=
    (SpecialLinearGroup.toGL g).isUnit.exists_mem_unitary_eq_mul_exp
  have hg1 : ((SpecialLinearGroup.toGL g : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1 := g.2
  rw [hgu, det_mul, det_exp_l2Op] at hg1
  have hc : star h.trace = h.trace := by
    rw [← trace_conjTranspose, ← star_eq_conjTranspose, hh.star_eq]
  have hd : star u.det * u.det = 1 := by
    rw [← det_conjTranspose, ← star_eq_conjTranspose, ← det_mul,
      Unitary.star_mul_self_of_mem hu, det_one]
  have hre : h.trace = (h.trace.re : ℂ) := (Complex.conj_eq_iff_re.1 hc).symm
  rw [hre, ← Complex.ofReal_exp] at hg1
  have hs := congrArg star hg1
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, map_one] at hs
  have he : ((Real.exp h.trace.re * Real.exp h.trace.re : ℝ) : ℂ) = 1 := by
    calc ((Real.exp h.trace.re * Real.exp h.trace.re : ℝ) : ℂ) =
          (star u.det * u.det) * ((Real.exp h.trace.re : ℂ) * Real.exp h.trace.re) := by
            rw [hd, one_mul, Complex.ofReal_mul]
      _ = (starRingEnd ℂ u.det * Real.exp h.trace.re) * (u.det * Real.exp h.trace.re) := by
            rw [Complex.star_def]; ring
      _ = 1 := by rw [hs, hg1, one_mul]
  have hr : h.trace.re = 0 := by
    rw [← Real.exp_add, Complex.ofReal_eq_one, Real.exp_eq_one_iff] at he
    linarith
  have htr : h.trace = 0 := by rw [hre, hr, Complex.ofReal_zero]
  rw [hr, Real.exp_zero, Complex.ofReal_one, mul_one] at hg1
  have h1 := Unitary.toUnits_mem_complexification (g := ⟨u, hu⟩)
    (hG := isClosed_range_toUnitary (n := n)) (mem_range_toUnitary_iff.2 hg1)
  have h2 := Unitary.exp_mem_complexification (hG := isClosed_range_toUnitary (n := n))
    (mem_complexLieAlgebra_range_toUnitary_iff.2 htr)
  have e : SpecialLinearGroup.toGL g =
      Unitary.toUnits ⟨u, hu⟩ * (Subgroup.isUnit_exp_real h).unit :=
    Units.ext (by rw [Units.val_mul, IsUnit.unit_spec]; exact hgu)
  rw [e]
  exact mul_mem h1 h2

/-- **`SU(n)^c = SL(n, ℂ)`**: the complexification of `SU(n)` (`Unitary.complexification`) is the
special linear group (`complexification_range_toUnitary_le`, `range_toGL_le_complexification`). -/
theorem complexification_range_toUnitary_eq :
    Unitary.complexification _ (isClosed_range_toUnitary (n := n)) =
      (SpecialLinearGroup.toGL (n := n) (R := ℂ)).range :=
  le_antisymm complexification_range_toUnitary_le range_toGL_le_complexification

end Matrix
