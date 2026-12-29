/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Algebra.Star.Pointwise

/-!
# Characters and trigonometric polynomials of a real random field

A *real random field* on an index set `S` (the plaquettes of a lattice, say) is a law on the
configuration space `S → ℝ` with the product topology. A finitely supported real cochain
`β : S →₀ ℝ` pairs with a configuration, `⟨β, F⟩ = ∑ₛ β s F s` (`pairing`), and defines the
character `φ_β F = e^{i⟨β, F⟩}` (`char`), a bounded continuous function. The real trigonometric
polynomials are the real-linear span of `cos ⟨β, ·⟩` and `sin ⟨β, ·⟩` (`realTrigPolynomial`).

## Main results

* `trigPolynomial`: the complex trigonometric polynomials, a star-subalgebra of the bounded
  continuous functions that separates points (`separatesPoints_trigPolynomial`).
* `ext_of_forall_integral_char_eq`: on a countable index set, a finite measure is determined by
  its character integrals.
* `ext_of_forall_integral_realTrigPolynomial_eq`: a finite measure is determined by its integrals
  of real trigonometric polynomials. This is the injectivity behind the separation argument for
  laws dominated on every real trigonometric polynomial.

## References

* [M] the lattice field-strength Osterwalder–Schrader manuscript of the paper host: Definition 5.2,
  Lemma 5.3, Propositions 10.1, 10.2, 10.7, Lemmas 10.4–10.6, Theorems 11.8, 12.8, 13.1, Lemma
  14.1, Theorem 14.2.
-/

@[expose] public section

open MeasureTheory Complex BoundedContinuousFunction Set

open scoped ComplexConjugate Pointwise

namespace RandomField

variable {S : Type*}

/-! ### The pairing of a finitely supported cochain with a configuration -/

/-- The pairing `⟨β, F⟩ = ∑ₛ β s * F s` of a finitely supported real cochain with a
configuration. -/
noncomputable def pairing (β : S →₀ ℝ) (F : S → ℝ) : ℝ :=
  β.sum fun s b ↦ b * F s

theorem pairing_apply (β : S →₀ ℝ) (F : S → ℝ) :
    pairing β F = ∑ s ∈ β.support, β s * F s :=
  rfl

@[simp]
theorem pairing_zero_left (F : S → ℝ) : pairing 0 F = 0 := by
  simp [pairing]

theorem pairing_add_left (β β' : S →₀ ℝ) (F : S → ℝ) :
    pairing (β + β') F = pairing β F + pairing β' F := by
  classical
  simp only [pairing]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _

theorem pairing_smul_left (c : ℝ) (β : S →₀ ℝ) (F : S → ℝ) :
    pairing (c • β) F = c * pairing β F := by
  classical
  simp only [pairing]
  rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

theorem pairing_neg_left (β : S →₀ ℝ) (F : S → ℝ) : pairing (-β) F = -pairing β F := by
  have h := pairing_smul_left (-1) β F
  rwa [neg_one_smul, neg_one_mul] at h

@[simp]
theorem pairing_single (s : S) (b : ℝ) (F : S → ℝ) :
    pairing (Finsupp.single s b) F = b * F s := by
  simp [pairing, Finsupp.sum_single_index]

@[fun_prop]
theorem continuous_pairing (β : S →₀ ℝ) : Continuous (pairing β) :=
  continuous_finsetSum _ fun s _ ↦ continuous_const.mul (continuous_apply s)

@[fun_prop]
theorem measurable_pairing (β : S →₀ ℝ) : Measurable (pairing β) := by
  unfold pairing Finsupp.sum
  exact Finset.measurable_sum _ fun s _ ↦ (measurable_pi_apply s).const_mul _

/-- The squared `ℓ²` norm `∑ₛ β s ^ 2` of a finitely supported cochain. -/
noncomputable def normSq (β : S →₀ ℝ) : ℝ :=
  β.sum fun _ b ↦ b ^ 2

theorem normSq_nonneg (β : S →₀ ℝ) : 0 ≤ normSq β :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem normSq_single (s : S) (b : ℝ) : normSq (Finsupp.single s b) = b ^ 2 := by
  simp [normSq, Finsupp.sum_single_index]

@[simp]
theorem normSq_neg (β : S →₀ ℝ) : normSq (-β) = normSq β := by
  simp [normSq, Finsupp.sum]

/-! ### Characters -/

/-- The **character** `φ_β F = e^{i⟨β, F⟩}` of a finitely supported cochain, a bounded continuous
function of the configuration. -/
noncomputable def char (β : S →₀ ℝ) : (S → ℝ) →ᵇ ℂ :=
  .mkOfBound ⟨fun F ↦ cexp (pairing β F * I), by fun_prop⟩ 2 fun F F' ↦ by
    refine (dist_le_norm_add_norm _ _).trans ?_
    simp only [ContinuousMap.coe_mk]
    rw [norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I]
    norm_num

@[simp]
theorem char_apply (β : S →₀ ℝ) (F : S → ℝ) : char β F = cexp (pairing β F * I) :=
  rfl

@[simp]
theorem norm_char_apply (β : S →₀ ℝ) (F : S → ℝ) : ‖char β F‖ = 1 :=
  norm_exp_ofReal_mul_I _

@[simp]
theorem char_zero : char (0 : S →₀ ℝ) = 1 := by
  ext F
  simp

theorem char_add (β β' : S →₀ ℝ) : char (β + β') = char β * char β' := by
  ext F
  simp only [char_apply, pairing_add_left, BoundedContinuousFunction.coe_mul, Pi.mul_apply,
    ofReal_add, add_mul, Complex.exp_add]

theorem char_neg (β : S →₀ ℝ) : char (-β) = star (char β) := by
  ext F
  simp only [char_apply, pairing_neg_left, BoundedContinuousFunction.star_apply, ofReal_neg,
    neg_mul, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg, RCLike.star_def]

/-- The characters as a monoid homomorphism. -/
noncomputable def charMonoidHom : Multiplicative (S →₀ ℝ) →* ((S → ℝ) →ᵇ ℂ) where
  toFun β := char β.toAdd
  map_one' := char_zero
  map_mul' β β' := char_add β.toAdd β'.toAdd

theorem range_charMonoidHom :
    (MonoidHom.mrange (charMonoidHom (S := S)) : Set ((S → ℝ) →ᵇ ℂ)) = range char := by
  ext f
  simp only [SetLike.mem_coe, MonoidHom.mem_mrange, mem_range]
  exact ⟨fun ⟨β, h⟩ ↦ ⟨β.toAdd, h⟩, fun ⟨β, h⟩ ↦ ⟨.ofAdd β, h⟩⟩

/-- The **complex trigonometric polynomials**: the star-subalgebra generated by the characters. -/
noncomputable def trigPolynomial (S : Type*) : StarSubalgebra ℂ ((S → ℝ) →ᵇ ℂ) :=
  StarAlgebra.adjoin ℂ (range char)

theorem char_mem_trigPolynomial (β : S →₀ ℝ) : char β ∈ trigPolynomial S :=
  StarAlgebra.subset_adjoin ℂ _ (mem_range_self β)

/-- A trigonometric polynomial is a linear combination of characters. -/
theorem mem_span_of_mem_trigPolynomial {f : (S → ℝ) →ᵇ ℂ} (hf : f ∈ trigPolynomial S) :
    f ∈ Submodule.span ℂ (range char) := by
  have hstar : range (char (S := S)) ∪ star (range char) = range char := by
    refine union_eq_left.2 fun f hf ↦ ?_
    obtain ⟨β, hβ⟩ := hf
    exact ⟨-β, by rw [char_neg, hβ, star_star]⟩
  have hf' : f ∈ Algebra.adjoin ℂ (range (char (S := S))) := by
    have := StarAlgebra.adjoin_toSubalgebra ℂ (range (char (S := S)))
    rw [hstar] at this
    rw [← this]
    exact hf
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, ← range_charMonoidHom,
    Submonoid.closure_eq] at hf'
  rwa [range_charMonoidHom] at hf'

/-- The characters, hence the trigonometric polynomials, separate points of `S → ℝ`. -/
theorem separatesPoints_trigPolynomial :
    ((trigPolynomial S).map (toContinuousMapStarₐ ℂ)).SeparatesPoints := by
  intro F F' hFF'
  obtain ⟨s, hs⟩ : ∃ s, F s ≠ F' s := Function.ne_iff.1 hFF'
  have hd : F s - F' s ≠ 0 := sub_ne_zero.2 hs
  set β := Finsupp.single s (Real.pi / (F s - F' s))
  suffices hw : char β F ≠ char β F' by
    use char β
    simp only [StarSubalgebra.coe_toSubalgebra, StarSubalgebra.coe_map, Set.mem_image,
      SetLike.mem_coe, exists_exists_and_eq_and, ne_eq]
    exact ⟨⟨char β, char_mem_trigPolynomial β, rfl⟩, hw⟩
  simp only [β, char_apply, pairing_single]
  have hπ : Real.pi / (F s - F' s) * F s - Real.pi / (F s - F' s) * F' s = Real.pi := by
    field_simp
  generalize Real.pi / (F s - F' s) = c at hπ
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have him := congrArg Complex.im hn
  simp only [ofReal_mul, mul_im, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, I_im, mul_one,
    zero_mul, add_zero, I_re, add_im, intCast_re, re_ofNat, im_ofNat, intCast_im, sub_self] at him
  have h2 : (1 : ℝ) = 2 * n := by
    have := Real.pi_pos
    nlinarith
  have h4 : (1 : ℤ) = 2 * n := by exact_mod_cast h2
  omega

/-! ### Real trigonometric polynomials -/

/-- The function `cos ⟨β, ·⟩`, the real part of the character. -/
noncomputable def cosChar (β : S →₀ ℝ) : (S → ℝ) →ᵇ ℝ :=
  .mkOfBound ⟨fun F ↦ Real.cos (pairing β F), by fun_prop⟩ 2 fun F F' ↦ by
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    have h1 := Real.abs_cos_le_one (pairing β F)
    have h2 := Real.abs_cos_le_one (pairing β F')
    exact (abs_sub _ _).trans (by linarith)

/-- The function `sin ⟨β, ·⟩`, the imaginary part of the character. -/
noncomputable def sinChar (β : S →₀ ℝ) : (S → ℝ) →ᵇ ℝ :=
  .mkOfBound ⟨fun F ↦ Real.sin (pairing β F), by fun_prop⟩ 2 fun F F' ↦ by
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    have h1 := Real.abs_sin_le_one (pairing β F)
    have h2 := Real.abs_sin_le_one (pairing β F')
    exact (abs_sub _ _).trans (by linarith)

@[simp]
theorem cosChar_apply (β : S →₀ ℝ) (F : S → ℝ) : cosChar β F = Real.cos (pairing β F) :=
  rfl

@[simp]
theorem sinChar_apply (β : S →₀ ℝ) (F : S → ℝ) : sinChar β F = Real.sin (pairing β F) :=
  rfl

theorem char_apply_eq_cosChar_add_sinChar (β : S →₀ ℝ) (F : S → ℝ) :
    char β F = (cosChar β F : ℂ) + (sinChar β F : ℂ) * I := by
  rw [char_apply, cosChar_apply, sinChar_apply, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]

variable (S) in
/-- The **real trigonometric polynomials**: the real-linear span of `cos ⟨β, ·⟩` and
`sin ⟨β, ·⟩`, the real-valued linear combinations of characters. -/
noncomputable def realTrigPolynomial : Submodule ℝ ((S → ℝ) →ᵇ ℝ) :=
  Submodule.span ℝ (range cosChar ∪ range sinChar)

theorem cosChar_mem_realTrigPolynomial (β : S →₀ ℝ) : cosChar β ∈ realTrigPolynomial S :=
  Submodule.subset_span (Or.inl (mem_range_self β))

theorem sinChar_mem_realTrigPolynomial (β : S →₀ ℝ) : sinChar β ∈ realTrigPolynomial S :=
  Submodule.subset_span (Or.inr (mem_range_self β))

variable [Countable S]

/-- Two finite measures with the same character integrals have the same integral of every linear
combination of characters. -/
theorem integral_eq_of_mem_span_char {P P' : Measure (S → ℝ)} [IsFiniteMeasure P]
    [IsFiniteMeasure P'] (h : ∀ β, ∫ F, char β F ∂P = ∫ F, char β F ∂P')
    {g : (S → ℝ) →ᵇ ℂ} (hg : g ∈ Submodule.span ℂ (range char)) :
    ∫ F, g F ∂P = ∫ F, g F ∂P' := by
  have hint (μ : Measure (S → ℝ)) [IsFiniteMeasure μ] (f : (S → ℝ) →ᵇ ℂ) :
      Integrable f μ := f.integrable μ
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨β, rfl⟩ := hx
    exact h β
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
    rw [integral_add (hint P x) (hint P y), integral_add (hint P' x) (hint P' y), hx, hy]
  | smul c x _ hx =>
    simp only [BoundedContinuousFunction.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, integral_const_mul, hx]

/-- **A finite measure on `S → ℝ` is determined by its character integrals**, `S` countable:
the trigonometric polynomials are a separating star-subalgebra of the bounded continuous
functions on the Polish space `S → ℝ`. -/
theorem ext_of_forall_integral_char_eq {P P' : Measure (S → ℝ)} [IsFiniteMeasure P]
    [IsFiniteMeasure P'] (h : ∀ β, ∫ F, char β F ∂P = ∫ F, char β F ∂P') : P = P' := by
  exact ext_of_forall_mem_subalgebra_integral_eq_of_polish separatesPoints_trigPolynomial
    fun g hg ↦ integral_eq_of_mem_span_char h (mem_span_of_mem_trigPolynomial hg)

/-- **A finite measure on `S → ℝ` is determined by its integrals of real trigonometric
polynomials**, `S` countable. -/
theorem ext_of_forall_integral_realTrigPolynomial_eq {P P' : Measure (S → ℝ)}
    [IsFiniteMeasure P] [IsFiniteMeasure P']
    (h : ∀ O ∈ realTrigPolynomial S, ∫ F, O F ∂P = ∫ F, O F ∂P') : P = P' := by
  refine ext_of_forall_integral_char_eq fun β ↦ ?_
  have hc := h _ (cosChar_mem_realTrigPolynomial β)
  have hs := h _ (sinChar_mem_realTrigPolynomial β)
  have hint (μ : Measure (S → ℝ)) [IsFiniteMeasure μ] : Integrable (char β) μ :=
    (char β).integrable μ
  apply Complex.ext
  · have h1 := integral_re (hint P)
    have h2 := integral_re (hint P')
    simp only [RCLike.re_to_complex] at h1 h2
    rw [← h1, ← h2]
    simpa only [char_apply, exp_ofReal_mul_I_re, cosChar_apply] using hc
  · have h1 := integral_im (hint P)
    have h2 := integral_im (hint P')
    simp only [RCLike.im_to_complex] at h1 h2
    rw [← h1, ← h2]
    simpa only [char_apply, exp_ofReal_mul_I_im, sinChar_apply] using hs

end RandomField
