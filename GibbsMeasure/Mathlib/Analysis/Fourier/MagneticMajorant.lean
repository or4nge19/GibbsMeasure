/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticNaturalNorm
public import Mathlib.Analysis.Complex.Liouville

/-!
# Symbol jets of analytic families of finite-range kernels

A reduced kernel `k : ℤ^ι → Matrix n n ℂ` supported in a finite set `S` has the symbol
`symbOn S k κ = ∑_{v ∈ S} e^{-iκ·v} k(v)` (`MagneticKernel.symbOn`); a partial derivative of the
symbol multiplies `k(v)` by `-i v_a`. For a family `k(z)` analytic in a complex parameter `z` on
the disc of radius `R`, with a majorant `‖k(z, v)‖ ≤ K̄(v)` on its boundary, the Taylor
coefficients `k_j(v) = (j!)⁻¹ ∂_z^j k(0, v)` obey Cauchy's estimate `‖k_j(v)‖ ≤ K̄(v) R^{-j}`. This
file owns the passage from such an analytic majorant to two-sided bounds on the jet
`(symb k₀, symb k₁, symb k₂)` of the truncated magnetic symbol calculus.

## Main results

* `MagneticKernel.norm_symbOn_le`, `MagneticKernel.norm_pderiv_symbOn_le`,
  `MagneticKernel.norm_pderiv_pderiv_symbOn_le`: **moment bounds** of a finite-range symbol,
  `‖∂^α symbOn S k κ‖ ≤ ∑_{v ∈ S} |v^α| ‖k(v)‖` for `|α| ≤ 2`;
  `MagneticKernel.sandwichBound_symbOn`: for every `N`, the symbol and its partial derivatives of
  order at most `N` are bounded by `∑_{v ∈ S} (1 + |v|₁)^N ‖k(v)‖`, `|v|₁ = ∑_a |v_a|`.
* `MagneticKernel.contDiff_symbOn`, `MagneticKernel.isPeriodic_symbOn`: the symbol is smooth and
  `2π`-periodic.
* `Complex.norm_inv_factorial_smul_iteratedDeriv_le_of_forall_mem_sphere_norm_le`: **Cauchy's
  estimate for Taylor coefficients**, `‖(j!)⁻¹ g^{(j)}(c)‖ ≤ C / R^j`.
* `MagneticKernel.taylorJet`: the jet of the symbols of the Taylor coefficients of degree
  `0, 1, 2` at `z = 0` of a family of reduced kernels; `MagneticKernel.sandwichBounded_taylorJet`:
  **an analytic majorant bounds the jet**: it is bounded between `1` and `1` at field strength
  `R⁻¹` with constant `∑_{v ∈ S} (1 + |v|₁)² K̄(v)`; `MagneticKernel.smooth_taylorJet`,
  `MagneticKernel.periodic_taylorJet`.
* `MagneticSymbol.Jet.SandwichBounded.mono`: bounded jets stay bounded under increasing the field
  strength `F ≥ 0` and the constant.

This is the Cauchy-estimate step of [CA] §10.6 Lemma (analyticity in the flux and a uniform
majorant), where `z` scales a complex flux `z f` and `R = c_L / |f|`, so that the field strength
of the jet is `|f| / c_L`. The analyticity and the majorant (T. Bałaban, CMP 98 (1985), (139),
(143)) are the hypotheses of `sandwichBounded_taylorJet`; they are not proved in this file.

Searched: Mathlib at the pin has Cauchy's estimate for `iteratedDeriv`
(`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`) but not its coefficient form; the
tree (`GibbsMeasure/Mathlib/Analysis/Analytic/TaylorRemainder.lean`) uses the coefficient form
inside a proof only. The periodicity of a monomial symbol is also proved in
`GibbsMeasure/Mathlib/Analysis/Fourier/FiniteAbelian/Bloch.lean`
(`MagneticKernel.monoSymbol_add_single_two_pi`), which this file does not import.

## References

* [CA] *Theorem 0: complete account*, §10.6, Lemma (analyticity in the flux and a uniform
  majorant), Cauchy estimates.
-/

@[expose] public section

open Complex Finset Metric
open scoped ContDiff Nat

/-! ### Cauchy's estimate for Taylor coefficients -/

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Cauchy's estimate for Taylor coefficients**: if `f` is complex differentiable on the open
disc of radius `R > 0` about `c`, continuous on its closure, and bounded by `C` on the boundary
circle, then its `j`-th Taylor coefficient at `c` is at most `C / R ^ j`. -/
theorem norm_inv_factorial_smul_iteratedDeriv_le_of_forall_mem_sphere_norm_le {c : ℂ}
    {R C : ℝ} {f : ℂ → E} (j : ℕ) (hR : 0 < R) (hf : DiffContOnCl ℂ f (ball c R))
    (hC : ∀ z ∈ sphere c R, ‖f z‖ ≤ C) :
    ‖(j ! : ℂ)⁻¹ • iteratedDeriv j f c‖ ≤ C / R ^ j := by
  have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR hf hC
  have hfac : (0 : ℝ) < j ! := by exact_mod_cast j.factorial_pos
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc (j ! : ℝ)⁻¹ * ‖iteratedDeriv j f c‖ ≤ (j ! : ℝ)⁻¹ * (j ! * C / R ^ j) := by gcongr
    _ = C / R ^ j := by field_simp

/-- The factor `-i m` of a partial derivative of `e^{-iκ·v}` has modulus `|m|`. -/
theorem norm_neg_intCast_mul_I (m : ℤ) : ‖-(m : ℂ) * I‖ = |(m : ℝ)| := by
  rw [norm_mul, norm_neg, norm_I, mul_one, Complex.norm_intCast]

end Complex

/-! ### Monotonicity in the field strength -/

namespace MagneticSymbol

variable {ι : Type*} [DecidableEq ι] {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  {l r : (ι → ℝ) → A} {F F' C C' : ℝ} {t : Jet ι A}

/-- **A bounded jet stays bounded at a larger field strength and with a larger constant**:
the degree-`j` coefficient bound `C F^j` grows with `F ≥ 0` and `C`. -/
theorem Jet.SandwichBounded.mono (h : t.SandwichBounded l r F C) (hF : 0 ≤ F) (hFF' : F ≤ F')
    (hCC' : C ≤ C') : t.SandwichBounded l r F' C' := by
  have hC : 0 ≤ C := h.1.nonneg
  refine ⟨h.1.mono hCC', h.2.1.mono ?_, h.2.2.mono ?_⟩
  · exact mul_le_mul hCC' hFF' hF (hC.trans hCC')
  · exact mul_le_mul hCC' (pow_le_pow_left₀ hF hFF' 2) (sq_nonneg F) (hC.trans hCC')

end MagneticSymbol

namespace MagneticKernel

open MagneticSymbol
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Moment bounds of a finite-range symbol -/

section Moments

omit [DecidableEq ι] in
/-- The symbol of a monomial has the norm of its matrix: `‖e^{-iκ·v} A‖ = ‖A‖`. -/
theorem norm_monoSymbol (v : ι → ℤ) (A : Matrix n n ℂ) (κ : ι → ℝ) :
    ‖monoSymbol v A κ‖ = ‖A‖ := by
  rw [monoSymbol, norm_smul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]

omit [DecidableEq ι] in
/-- `‖∑_{v ∈ S} e^{-iκ·v} k(v)‖ ≤ ∑_{v ∈ S} ‖k(v)‖`. -/
theorem norm_symbOn_le (S : Finset (ι → ℤ)) (k : (ι → ℤ) → Matrix n n ℂ) (κ : ι → ℝ) :
    ‖symbOn S k κ‖ ≤ ∑ v ∈ S, ‖k v‖ :=
  (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun v _ ↦ norm_monoSymbol v (k v) κ)

/-- The first moment bound: `‖∂_a symbOn S k κ‖ ≤ ∑_{v ∈ S} |v_a| ‖k(v)‖`. -/
theorem norm_pderiv_symbOn_le (S : Finset (ι → ℤ)) (k : (ι → ℤ) → Matrix n n ℂ) (a : ι)
    (κ : ι → ℝ) : ‖pderiv a (symbOn S k) κ‖ ≤ ∑ v ∈ S, |(v a : ℝ)| * ‖k v‖ := by
  rw [pderiv_symbOn]
  refine (norm_symbOn_le S _ κ).trans_eq (Finset.sum_congr rfl fun v _ ↦ ?_)
  rw [norm_smul, norm_neg_intCast_mul_I]

/-- The second moment bound: `‖∂_c ∂_a symbOn S k κ‖ ≤ ∑_{v ∈ S} |v_a| |v_c| ‖k(v)‖`. -/
theorem norm_pderiv_pderiv_symbOn_le (S : Finset (ι → ℤ)) (k : (ι → ℤ) → Matrix n n ℂ)
    (a c : ι) (κ : ι → ℝ) :
    ‖pderiv c (pderiv a (symbOn S k)) κ‖ ≤ ∑ v ∈ S, |(v a : ℝ)| * |(v c : ℝ)| * ‖k v‖ := by
  rw [pderiv_symbOn, pderiv_symbOn]
  refine (norm_symbOn_le S _ κ).trans_eq (Finset.sum_congr rfl fun v _ ↦ ?_)
  rw [norm_smul, norm_smul, norm_neg_intCast_mul_I, norm_neg_intCast_mul_I]
  ring

omit [DecidableEq ι] in
/-- The symbol of a monomial is smooth. -/
theorem contDiff_monoSymbol (v : ι → ℤ) (A : Matrix n n ℂ) : ContDiff ℝ ∞ (monoSymbol v A) := by
  have hd : ContDiff ℝ ∞ fun κ : ι → ℝ ↦ dotInt κ v := by
    unfold dotInt
    fun_prop
  exact ((Complex.ofRealCLM.contDiff.comp hd).neg.mul contDiff_const).cexp.smul contDiff_const

omit [DecidableEq ι] in
/-- The symbol of a finite family of monomials is smooth. -/
theorem contDiff_symbOn (S : Finset (ι → ℤ)) (k : (ι → ℤ) → Matrix n n ℂ) :
    ContDiff ℝ ∞ (symbOn S k) := by
  change ContDiff ℝ ∞ fun κ ↦ ∑ v ∈ S, monoSymbol v (k v) κ
  exact ContDiff.sum fun v _ ↦ contDiff_monoSymbol v (k v)

omit [Fintype n] [DecidableEq n] in
/-- The symbol of a finite family of monomials is `2π`-periodic in each coordinate. -/
theorem isPeriodic_symbOn (S : Finset (ι → ℤ)) (k : (ι → ℤ) → Matrix n n ℂ) :
    IsPeriodic (symbOn S k) := by
  intro a κ
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hd : dotInt (κ + Pi.single a (2 * Real.pi)) v = dotInt κ v + 2 * Real.pi * v a := by
    simp only [dotInt, Pi.add_apply, add_mul, sum_add_distrib, Pi.single_apply, ite_mul,
      zero_mul, sum_ite_eq', mem_univ, ite_true]
  rw [monoSymbol, monoSymbol, hd]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-v a, by push_cast; ring⟩

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
/-- `1 ≤ 1 + |v|₁`. -/
theorem one_le_one_add_sum_abs (v : ι → ℤ) : 1 ≤ 1 + ∑ a, |(v a : ℝ)| :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- **The moment bound of a finite-range symbol**: the symbol and its partial derivatives of order
at most `N` are bounded by `∑_{v ∈ S} (1 + |v|₁)^N ‖k(v)‖`. -/
theorem sandwichBound_symbOn (S : Finset (ι → ℤ)) (k : (ι → ℤ) → Matrix n n ℂ) (N : ℕ) :
    SandwichBound 1 1 N (∑ v ∈ S, (1 + ∑ a, |(v a : ℝ)|) ^ N * ‖k v‖) (symbOn S k) := by
  induction N generalizing k with
  | zero =>
    intro κ
    simpa using norm_symbOn_le S k κ
  | succ N ih =>
    refine ⟨fun κ ↦ ?_, fun a ↦ ?_⟩
    · simp only [Pi.one_apply, one_mul, mul_one]
      refine (norm_symbOn_le S k κ).trans (Finset.sum_le_sum fun v _ ↦ ?_)
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (one_le_one_add_sum_abs v))
    · rw [pderiv_symbOn]
      refine (ih _).mono (Finset.sum_le_sum fun v _ ↦ ?_)
      have hva : |(v a : ℝ)| ≤ 1 + ∑ b, |(v b : ℝ)| :=
        (Finset.single_le_sum (fun b _ ↦ abs_nonneg ((v b : ℤ) : ℝ)) (Finset.mem_univ a)).trans
          (le_add_of_nonneg_left zero_le_one)
      rw [norm_smul, norm_neg_intCast_mul_I, pow_succ, mul_assoc]
      gcongr

/-- The moment bound with a majorant: if `‖k(v)‖ ≤ K̄(v)` on `S`, the symbol and its partial
derivatives of order at most `N` are bounded by `∑_{v ∈ S} (1 + |v|₁)^N K̄(v)`. -/
theorem sandwichBound_symbOn_of_norm_le {S : Finset (ι → ℤ)} {k : (ι → ℤ) → Matrix n n ℂ}
    {K : (ι → ℤ) → ℝ} (hk : ∀ v ∈ S, ‖k v‖ ≤ K v) (N : ℕ) :
    SandwichBound 1 1 N (∑ v ∈ S, (1 + ∑ a, |(v a : ℝ)|) ^ N * K v) (symbOn S k) :=
  (sandwichBound_symbOn S k N).mono (Finset.sum_le_sum fun v hv ↦
    mul_le_mul_of_nonneg_left (hk v hv) (by positivity))

end Moments

/-! ### The Taylor jet of an analytic family of reduced kernels -/

section Taylor

/-- The `j`-th Taylor coefficient at `0` of `z ↦ k z v`: `(j!)⁻¹ ∂_z^j k(0, v)`. -/
noncomputable def taylorCoeff (k : ℂ → (ι → ℤ) → Matrix n n ℂ) (j : ℕ) (v : ι → ℤ) :
    Matrix n n ℂ :=
  (j ! : ℂ)⁻¹ • iteratedDeriv j (fun z ↦ k z v) 0

/-- **The Taylor jet** of a family `k(z)` of reduced kernels on `S`: the symbols of its Taylor
coefficients of degree `0`, `1`, `2` at `z = 0`. -/
noncomputable def taylorJet (S : Finset (ι → ℤ)) (k : ℂ → (ι → ℤ) → Matrix n n ℂ) :
    Jet ι (Matrix n n ℂ) :=
  ⟨symbOn S (taylorCoeff k 0), symbOn S (taylorCoeff k 1), symbOn S (taylorCoeff k 2)⟩

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem taylorCoeff_zero (k : ℂ → (ι → ℤ) → Matrix n n ℂ) (v : ι → ℤ) :
    taylorCoeff k 0 v = k 0 v := by
  simp [taylorCoeff]

omit [DecidableEq ι] in
/-- The degree-zero coefficient of the Taylor jet is the symbol at `z = 0`. -/
theorem taylorJet_c₀ (S : Finset (ι → ℤ)) (k : ℂ → (ι → ℤ) → Matrix n n ℂ) :
    (taylorJet S k).c₀ = symbOn S (k 0) := by
  change symbOn S (taylorCoeff k 0) = symbOn S (k 0)
  congr 1
  funext v
  exact taylorCoeff_zero k v

omit [Fintype ι] [DecidableEq ι] in
/-- **Cauchy's estimate for the Taylor coefficients of a reduced kernel**:
`‖k_j(v)‖ ≤ K̄ / R^j` if `‖k(z, v)‖ ≤ K̄` on the circle of radius `R`. -/
theorem norm_taylorCoeff_le {k : ℂ → (ι → ℤ) → Matrix n n ℂ} {v : ι → ℤ} {R K : ℝ}
    (hR : 0 < R) (hk : DiffContOnCl ℂ (fun z ↦ k z v) (ball 0 R))
    (hK : ∀ z ∈ sphere (0 : ℂ) R, ‖k z v‖ ≤ K) (j : ℕ) :
    ‖taylorCoeff k j v‖ ≤ K / R ^ j :=
  Complex.norm_inv_factorial_smul_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR hk hK

omit [DecidableEq ι] in
/-- The Taylor jet is smooth. -/
theorem smooth_taylorJet (S : Finset (ι → ℤ)) (k : ℂ → (ι → ℤ) → Matrix n n ℂ) :
    (taylorJet S k).Smooth :=
  ⟨contDiff_symbOn _ _, contDiff_symbOn _ _, contDiff_symbOn _ _⟩

/-- The Taylor jet is `2π`-periodic in each coordinate. -/
theorem periodic_taylorJet (S : Finset (ι → ℤ)) (k : ℂ → (ι → ℤ) → Matrix n n ℂ) :
    (taylorJet S k).Periodic :=
  ⟨isPeriodic_symbOn _ _, isPeriodic_symbOn _ _, isPeriodic_symbOn _ _⟩

/-- **An analytic majorant bounds the Taylor jet.** Let `z ↦ k(z, v)` be complex differentiable
on the open disc of radius `R > 0` and continuous on its closure, with `‖k(z, v)‖ ≤ K̄(v)` on the
boundary circle, for `v ∈ S`. Then the Taylor jet is bounded between `1` and `1` at field
strength `R⁻¹` with constant `∑_{v ∈ S} (1 + |v|₁)² K̄(v)`: the degree-`j` coefficient and its
partial derivatives of order at most `2 - j` are bounded by that constant times `R^{-j}`. -/
theorem sandwichBounded_taylorJet {S : Finset (ι → ℤ)} {k : ℂ → (ι → ℤ) → Matrix n n ℂ}
    {R : ℝ} (hR : 0 < R) {K : (ι → ℤ) → ℝ}
    (hk : ∀ v ∈ S, DiffContOnCl ℂ (fun z ↦ k z v) (ball 0 R))
    (hK : ∀ v ∈ S, ∀ z ∈ sphere (0 : ℂ) R, ‖k z v‖ ≤ K v) :
    (taylorJet S k).SandwichBounded 1 1 R⁻¹ (∑ v ∈ S, (1 + ∑ a, |(v a : ℝ)|) ^ 2 * K v) := by
  have hK0 (v : ι → ℤ) (hv : v ∈ S) : 0 ≤ K v :=
    (norm_nonneg _).trans (hK v hv R (by simp [abs_of_pos hR]))
  have hc (j : ℕ) : SandwichBound 1 1 (2 - j)
      ((∑ v ∈ S, (1 + ∑ a, |(v a : ℝ)|) ^ 2 * K v) * R⁻¹ ^ j) (symbOn S (taylorCoeff k j)) := by
    refine (sandwichBound_symbOn_of_norm_le (K := fun v ↦ K v / R ^ j)
      (fun v hv ↦ norm_taylorCoeff_le hR (hk v hv) (hK v hv) j) (2 - j)).mono ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    rw [div_eq_mul_inv, ← inv_pow, ← mul_assoc]
    have := hK0 v hv
    gcongr
    · exact one_le_one_add_sum_abs v
    · exact Nat.sub_le 2 j
  have h₀ := hc 0
  have h₁ := hc 1
  rw [pow_zero, mul_one] at h₀
  rw [pow_one] at h₁
  exact ⟨h₀, h₁, hc 2⟩

end Taylor

end MagneticKernel
