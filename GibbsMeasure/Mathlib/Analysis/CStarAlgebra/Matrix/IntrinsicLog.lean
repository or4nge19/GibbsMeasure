/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryFinTwo
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# The intrinsic logarithm of `SU(n)`, and the principal argument of `SU(2)`

**The intrinsic-logarithm domain** `Matrix.intrinsicLogDomain n`: the traceless self-adjoint
`n × n` matrices `Y` whose largest and smallest eigenvalues differ by less than `2π`. The
intrinsic logarithm of `G = SU(n)` is the inverse of `Y ↦ exp (i Y)` on this set, defined on its
image (`theorem_0_complete_account_raw_I.tex` at 5d883a6, L823–826).

**For `G = SU(2)`** (the group of YM4, `YM4_sketch_500.tex` L240) the principal argument
`Unitary.argSelfAdjoint` (`(1/i) log` with the principal branch of `log`,
`neg_I_smul_cfc_log_coe_unitary`) is that inverse, and its domain is `SU(2) ∖ {-1}`:
* `Matrix.trace_sub_mem_spectrum_fin_two`: the spectrum of a `2 × 2` matrix is invariant under
  `z ↦ tr M - z` (the two roots of the characteristic polynomial);
* `Matrix.mem_intrinsicLogDomain_fin_two_iff`: a traceless self-adjoint `2 × 2` matrix has
  eigenvalues `± ‖Y‖`, so it lies in the domain iff `‖Y‖ < π`;
* `Matrix.specialUnitaryGroup.trace_argSelfAdjoint_eq_zero_fin_two`: the principal argument of
  `g ∈ SU(2)`, `g ≠ -1`, is traceless (`exp (i tr arg g) = det g = 1` and `|tr arg g| < 2π`),
  so it lies in the domain (`argSelfAdjoint_mem_intrinsicLogDomain_fin_two`);
* `Matrix.specialUnitaryGroup.invOn_argSelfAdjoint_fin_two` and
  `Matrix.specialUnitaryGroup.bijOn_expUnitary_fin_two`: `Y ↦ exp (i Y)` maps the domain
  bijectively onto `SU(2) ∖ {-1}` (as unitaries), with inverse the principal argument. So the
  intrinsic logarithm of `SU(2)` is defined exactly on the `g ≠ -1`, which are the `g` with
  spectrum in the slit plane (`Matrix.specialUnitaryGroup.spectrum_subset_slitPlane_iff_fin_two`),
  and it is the principal one there.

Staged for `Mathlib.Analysis.CStarAlgebra.Unitary.Connected` (the `SU(2)` facts) and
`Mathlib.LinearAlgebra.Matrix.Charpoly` (the `2 × 2` spectrum).
-/

@[expose] public section

open Complex Set
open scoped Real Matrix.Norms.L2Operator

namespace Matrix

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- **The intrinsic-logarithm domain** ([CA] I:L823–826): the traceless self-adjoint matrices
whose largest and smallest eigenvalues differ by less than `2π`. The intrinsic logarithm of
`SU(n)` is the inverse of `Y ↦ exp (i Y)` on this set. -/
def intrinsicLogDomain : Set (selfAdjoint (Matrix n n ℂ)) :=
  {Y | (Y : Matrix n n ℂ).trace = 0 ∧ ∀ a ∈ spectrum ℝ (Y : Matrix n n ℂ),
    ∀ b ∈ spectrum ℝ (Y : Matrix n n ℂ), a - b < 2 * π}

/-- `0` lies in the intrinsic-logarithm domain. -/
theorem zero_mem_intrinsicLogDomain : (0 : selfAdjoint (Matrix n n ℂ)) ∈ intrinsicLogDomain n := by
  refine ⟨trace_zero n ℂ, fun a ha b hb ↦ ?_⟩
  have h (c : ℝ) (hc : c ∈ spectrum ℝ ((0 : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)) :
      c = 0 := by
    rcases isEmpty_or_nonempty n with hn | hn
    · simp [spectrum.of_subsingleton] at hc
    · simpa [spectrum.zero_eq] using hc
  have := Real.pi_pos
  linarith [h a ha, h b hb]

variable {n}

/-- **The spectrum of a `2 × 2` matrix is invariant under `z ↦ tr M - z`**: `z` and `tr M - z`
are the two roots of `z² - (tr M) z + det M`. -/
theorem trace_sub_mem_spectrum_fin_two {R : Type*} [CommRing R] {M : Matrix (Fin 2) (Fin 2) R}
    {z : R} (hz : z ∈ spectrum R M) : M.trace - z ∈ spectrum R M := by
  rw [spectrum.mem_iff, isUnit_iff_isUnit_det, det_fin_two] at hz ⊢
  simp only [Algebra.algebraMap_eq_smul_one, trace_fin_two, Matrix.sub_apply, Matrix.smul_apply,
    one_apply_eq,
    one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
    smul_eq_mul, mul_one, mul_zero, zero_sub, neg_mul_neg] at hz ⊢
  convert hz using 2
  ring

/-- **The intrinsic-logarithm domain of `SU(2)`**: a traceless self-adjoint `2 × 2` matrix has
the eigenvalues `‖Y‖` and `-‖Y‖`, so it lies in the domain iff `‖Y‖ < π`. -/
theorem mem_intrinsicLogDomain_fin_two_iff {Y : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)} :
    Y ∈ intrinsicLogDomain (Fin 2) ↔ (Y : Matrix (Fin 2) (Fin 2) ℂ).trace = 0 ∧ ‖Y‖ < π := by
  refine ⟨fun ⟨htr, h⟩ ↦ ⟨htr, ?_⟩, fun ⟨htr, h⟩ ↦ ⟨htr, fun a ha b hb ↦ ?_⟩⟩
  · have hneg (c : ℝ) (hc : c ∈ spectrum ℝ (Y : Matrix (Fin 2) (Fin 2) ℂ)) :
        -c ∈ spectrum ℝ (Y : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [← spectrum.algebraMap_mem_iff ℂ] at hc ⊢
      have := trace_sub_mem_spectrum_fin_two hc
      rwa [htr, zero_sub, ← map_neg] at this
    have hY : ‖(Y : Matrix (Fin 2) (Fin 2) ℂ)‖ = ‖Y‖ := rfl
    rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum (Y : Matrix (Fin 2) (Fin 2) ℂ) Y.2 with
      hc | hc
    · have := h _ hc _ (hneg _ hc)
      linarith
    · have := h _ (hneg _ hc) _ hc
      linarith
  · have hn (c : ℝ) (hc : c ∈ spectrum ℝ (Y : Matrix (Fin 2) (Fin 2) ℂ)) : |c| < π :=
      (by simpa using spectrum.norm_le_norm_of_mem hc : |c| ≤ ‖Y‖).trans_lt h
    linarith [(abs_lt.1 (hn a ha)).2, (abs_lt.1 (hn b hb)).1]

namespace specialUnitaryGroup

variable {u : unitary (Matrix (Fin 2) (Fin 2) ℂ)}

/-- A special unitary `2 × 2` matrix other than `-1` is within `2` of `1`. -/
theorem norm_sub_one_lt_two_fin_two (hu : (u : Matrix (Fin 2) (Fin 2) ℂ) ∈
    specialUnitaryGroup (Fin 2) ℂ) (h1 : (u : Matrix (Fin 2) (Fin 2) ℂ) ≠ -1) :
    ‖(u : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ < 2 :=
  (Unitary.spectrum_subset_slitPlane_iff_norm_lt_two u.2).1
    ((spectrum_subset_slitPlane_iff_fin_two ⟨_, hu⟩).2 h1)

/-- The principal argument of `g ∈ SU(2)`, `g ≠ -1`, has norm less than `π`. -/
theorem norm_argSelfAdjoint_lt_pi_fin_two (hu : (u : Matrix (Fin 2) (Fin 2) ℂ) ∈
    specialUnitaryGroup (Fin 2) ℂ) (h1 : (u : Matrix (Fin 2) (Fin 2) ℂ) ≠ -1) :
    ‖Unitary.argSelfAdjoint u‖ < π := by
  have h2 := norm_sub_one_lt_two_fin_two hu h1
  rw [Unitary.norm_argSelfAdjoint h2, Real.arccos_lt_pi]
  nlinarith [norm_nonneg ((u : Matrix (Fin 2) (Fin 2) ℂ) - 1)]

/-- **The principal argument of `g ∈ SU(2)`, `g ≠ -1`, is traceless**: `exp (i tr arg g) =
det g = 1`, and `tr arg g` is the sum of the two eigenvalues of `arg g`, each of modulus at most
`‖arg g‖ < π`. -/
theorem trace_argSelfAdjoint_eq_zero_fin_two (hu : (u : Matrix (Fin 2) (Fin 2) ℂ) ∈
    specialUnitaryGroup (Fin 2) ℂ) (h1 : (u : Matrix (Fin 2) (Fin 2) ℂ) ≠ -1) :
    (Unitary.argSelfAdjoint u : Matrix (Fin 2) (Fin 2) ℂ).trace = 0 := by
  set X := Unitary.argSelfAdjoint u
  have hX := norm_argSelfAdjoint_lt_pi_fin_two hu h1
  obtain ⟨a, ha⟩ := spectrum.nonempty (X : Matrix (Fin 2) (Fin 2) ℂ)
  have hb := trace_sub_mem_spectrum_fin_two ha
  have hnorm : ‖(X : Matrix (Fin 2) (Fin 2) ℂ).trace‖ < 2 * π := by
    have h₁ : ‖a‖ ≤ ‖X‖ := spectrum.norm_le_norm_of_mem ha
    have h₂ : ‖(X : Matrix (Fin 2) (Fin 2) ℂ).trace - a‖ ≤ ‖X‖ := spectrum.norm_le_norm_of_mem hb
    calc ‖(X : Matrix (Fin 2) (Fin 2) ℂ).trace‖
        = ‖a + ((X : Matrix (Fin 2) (Fin 2) ℂ).trace - a)‖ := by rw [add_sub_cancel]
      _ ≤ ‖a‖ + ‖(X : Matrix (Fin 2) (Fin 2) ℂ).trace - a‖ := norm_add_le _ _
      _ < 2 * π := by linarith
  have hexp : NormedSpace.exp (I • (X : Matrix (Fin 2) (Fin 2) ℂ)) = u := by
    have := congrArg Subtype.val (expUnitary_argSelfAdjoint (norm_sub_one_lt_two_fin_two hu h1))
    rwa [selfAdjoint.expUnitary_coe] at this
  have hdet : Complex.exp (I * (X : Matrix (Fin 2) (Fin 2) ℂ).trace) = 1 := by
    have h := (mem_specialUnitaryGroup_iff.1 hu).2
    rwa [← hexp, det_exp, ← Complex.exp_eq_exp_ℂ, trace_smul, smul_eq_mul] at h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 hdet
  have htr : (X : Matrix (Fin 2) (Fin 2) ℂ).trace = k * (2 * π) := by
    have h : I * ((X : Matrix (Fin 2) (Fin 2) ℂ).trace - k * (2 * π)) = 0 := by
      rw [mul_sub, hk]
      ring
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left I_ne_zero)
  rw [htr] at hnorm ⊢
  have hk0 : k = 0 := by
    rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos] at hnorm
    have : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    exact_mod_cast abs_lt.1 this |>.elim (fun h₁ h₂ ↦ by
      have : -1 < k := by exact_mod_cast h₁
      have : k < 1 := by exact_mod_cast h₂
      omega)
  simp [hk0]

/-- **The principal argument of `g ∈ SU(2)`, `g ≠ -1`, lies in the intrinsic-logarithm
domain.** -/
theorem argSelfAdjoint_mem_intrinsicLogDomain_fin_two (hu : (u : Matrix (Fin 2) (Fin 2) ℂ) ∈
    specialUnitaryGroup (Fin 2) ℂ) (h1 : (u : Matrix (Fin 2) (Fin 2) ℂ) ≠ -1) :
    Unitary.argSelfAdjoint u ∈ intrinsicLogDomain (Fin 2) :=
  mem_intrinsicLogDomain_fin_two_iff.2
    ⟨trace_argSelfAdjoint_eq_zero_fin_two hu h1, norm_argSelfAdjoint_lt_pi_fin_two hu h1⟩

/-- `exp (i Y)` of `Y` in the intrinsic-logarithm domain of `SU(2)` is special unitary and not
`-1`: `‖exp (i Y) - 1‖² = 2 (1 - cos ‖Y‖) < 4 = ‖-1 - 1‖²`. -/
theorem expUnitary_mem_fin_two {Y : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)}
    (hY : Y ∈ intrinsicLogDomain (Fin 2)) :
    ((selfAdjoint.expUnitary Y : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) ∈ specialUnitaryGroup (Fin 2) ℂ ∧
      ((selfAdjoint.expUnitary Y : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) ≠ -1 := by
  obtain ⟨htr, hY⟩ := mem_intrinsicLogDomain_fin_two_iff.1 hY
  refine ⟨mem_specialUnitaryGroup_iff.2 ⟨(selfAdjoint.expUnitary Y).2, ?_⟩, fun h ↦ ?_⟩
  · rw [selfAdjoint.expUnitary_coe, det_exp, trace_smul, htr, smul_zero, NormedSpace.exp_zero]
  have hsq := selfAdjoint.norm_sq_expUnitary_sub_one hY.le
  rw [h, show (-1 : Matrix (Fin 2) (Fin 2) ℂ) - 1 = -((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) by
    rw [two_smul]; abel, norm_neg, norm_smul, CStarRing.norm_one, mul_one,
    Complex.norm_ofNat] at hsq
  have hcos : -1 < Real.cos ‖Y‖ := by
    rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (norm_nonneg _) le_rfl hY
  norm_num at hsq
  change (4 : ℝ) = 2 * (1 - Real.cos ‖Y‖) at hsq
  linarith

/-- **The principal argument is the intrinsic logarithm of `SU(2)`**: `Y ↦ exp (i Y)` on the
intrinsic-logarithm domain and the principal argument on `SU(2) ∖ {-1}` are inverse to each
other. -/
theorem invOn_argSelfAdjoint_fin_two :
    InvOn Unitary.argSelfAdjoint selfAdjoint.expUnitary (intrinsicLogDomain (Fin 2))
      {u : unitary (Matrix (Fin 2) (Fin 2) ℂ) | (u : Matrix (Fin 2) (Fin 2) ℂ) ∈
        specialUnitaryGroup (Fin 2) ℂ ∧ (u : Matrix (Fin 2) (Fin 2) ℂ) ≠ -1} :=
  ⟨fun _ hY ↦ argSelfAdjoint_expUnitary (mem_intrinsicLogDomain_fin_two_iff.1 hY).2,
    fun _ hu ↦ expUnitary_argSelfAdjoint (norm_sub_one_lt_two_fin_two hu.1 hu.2)⟩

/-- **The domain of the intrinsic logarithm of `SU(2)` is `SU(2) ∖ {-1}`**: `Y ↦ exp (i Y)` maps
the intrinsic-logarithm domain bijectively onto the special unitaries other than `-1`, with
inverse the principal argument (`invOn_argSelfAdjoint_fin_two`). -/
theorem bijOn_expUnitary_fin_two :
    BijOn selfAdjoint.expUnitary (intrinsicLogDomain (Fin 2))
      {u : unitary (Matrix (Fin 2) (Fin 2) ℂ) | (u : Matrix (Fin 2) (Fin 2) ℂ) ∈
        specialUnitaryGroup (Fin 2) ℂ ∧ (u : Matrix (Fin 2) (Fin 2) ℂ) ≠ -1} :=
  invOn_argSelfAdjoint_fin_two.bijOn (fun _ hY ↦ expUnitary_mem_fin_two hY) fun _ hu ↦
    argSelfAdjoint_mem_intrinsicLogDomain_fin_two hu.1 hu.2

end specialUnitaryGroup

end Matrix
