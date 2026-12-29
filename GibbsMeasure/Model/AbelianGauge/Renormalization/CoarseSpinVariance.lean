/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Prod.Lex
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Variances of a random matrix with the two spin symmetries, bounded by quartic coefficients

QED3_supplement.tex, Theorem 5.16, proof, Step 12 (l.4632–4639), and Proposition 6.2, proof,
Step 1 (ii) (l.5178): with `â` the image of the index `a` under `γ_5`, "By (P2),
`conj δ𝒟_{ab'} = δ𝒟_{b̂' â}`, and Steps 8 and 9 give
`𝖤_N ‖δ𝒟 Ψ_u‖² = ∑_{a,b,b'} 𝖤_N[δ𝒟_{ab} δ𝒟_{b̂' â}] Ψ_u(b) conj Ψ_u(b') ≤ ℓ_⋆⁻³ |𝒜_4|_1`";
"summation of the identities of Steps 8 and 12 over all indices yields
`𝖤 ‖δ𝒟‖²_HS ≤ 2 ℓ_⋆³ δ_2`". This file has the two estimates for an abstract random matrix
`δ` on `V × (Fin 2 ⊕ Fin 2)` (the spin blocks of `Σ_3`), weighted by a nonnegative `β`: the
hypotheses are the block structure (P1), the symmetry (P2) in the form
`conj δ_{ab} = δ_{b̂ â}`, `â = (a.1, a.2.swap)`, and a bound `‖∫ β δ_{ab} δ_{cd}‖ ≤ I₀ g(S)` of
the mixed moments by a nonnegative function of the monomial
`S = {ψ̄_a, ψ_b, ψ̄_c, ψ_d}`; the conclusions bound the weighted means by `I₀` times the sum of
`g` over the monomials of degree four.

* `AbelianGauge.Extraction.eq_of_spinQuartic_eq`: the monomial determines the indices.
* `AbelianGauge.Extraction.integrableOn_and_setIntegral_norm_mul_sum_norm_sq_mulVec_le`: for
  `Ψ` in the first spin block with `‖Ψ(b)‖² ≤ c`,
  `∫ ‖β‖ ‖δ Ψ‖² ≤ I₀ c ∑_{|S| = 4} g(S)`.
* `AbelianGauge.Extraction.integrableOn_and_setIntegral_norm_mul_sum_sum_norm_sq_le`:
  `∫ ‖β‖ ‖δ‖²_HS ≤ 2 I₀ ∑_{|S| = 4} g(S)`.

## References

* QED3_supplement.tex: Theorem 5.16, proof, Steps 8 and 12 (l.4582–4594, l.4632–4639);
  Proposition 6.2, proof, Step 1 (l.5175–5179).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Matrix
open scoped ComplexOrder

namespace AbelianGauge.Extraction

section SpinVariance

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- **The quartic monomial of the variance determines its indices**: if
`{ψ̄_{(x, +i)}, ψ_{(y, +j)}, ψ̄_{(y', -j')}, ψ_{(x, -i)}}` agree for two choices of
`x, i, y, j, y', j'`, so do the indices. -/
theorem eq_of_spinQuartic_eq {x₁ y₁ y'₁ x₂ y₂ y'₂ : V} {i₁ j₁ j'₁ i₂ j₂ j'₂ : Fin 2}
    (h : ({toLex ((x₁, Sum.inl i₁), (1 : Fin 2)), toLex ((y₁, Sum.inl j₁), (0 : Fin 2)),
        toLex ((y'₁, Sum.inr j'₁), (1 : Fin 2)), toLex ((x₁, Sum.inr i₁), (0 : Fin 2))} :
        Finset ((V × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) =
      {toLex ((x₂, Sum.inl i₂), (1 : Fin 2)), toLex ((y₂, Sum.inl j₂), (0 : Fin 2)),
        toLex ((y'₂, Sum.inr j'₂), (1 : Fin 2)), toLex ((x₂, Sum.inr i₂), (0 : Fin 2))}) :
    x₁ = x₂ ∧ i₁ = i₂ ∧ y₁ = y₂ ∧ j₁ = j₂ ∧ y'₁ = y'₂ ∧ j'₁ = j'₂ := by
  have m1 : toLex ((x₁, Sum.inl i₁), (1 : Fin 2)) ∈
      ({toLex ((x₂, Sum.inl i₂), (1 : Fin 2)), toLex ((y₂, Sum.inl j₂), (0 : Fin 2)),
        toLex ((y'₂, Sum.inr j'₂), (1 : Fin 2)), toLex ((x₂, Sum.inr i₂), (0 : Fin 2))} :
        Finset ((V × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) := by
    rw [← h]
    simp
  have m2 : toLex ((y₁, Sum.inl j₁), (0 : Fin 2)) ∈
      ({toLex ((x₂, Sum.inl i₂), (1 : Fin 2)), toLex ((y₂, Sum.inl j₂), (0 : Fin 2)),
        toLex ((y'₂, Sum.inr j'₂), (1 : Fin 2)), toLex ((x₂, Sum.inr i₂), (0 : Fin 2))} :
        Finset ((V × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) := by
    rw [← h]
    simp
  have m3 : toLex ((y'₁, Sum.inr j'₁), (1 : Fin 2)) ∈
      ({toLex ((x₂, Sum.inl i₂), (1 : Fin 2)), toLex ((y₂, Sum.inl j₂), (0 : Fin 2)),
        toLex ((y'₂, Sum.inr j'₂), (1 : Fin 2)), toLex ((x₂, Sum.inr i₂), (0 : Fin 2))} :
        Finset ((V × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) := by
    rw [← h]
    simp
  have n1 : x₁ = x₂ ∧ i₁ = i₂ := by simpa using m1
  have n2 : y₁ = y₂ ∧ j₁ = j₂ := by simpa using m2
  have n3 : y'₁ = y'₂ ∧ j'₁ = j'₂ := by simpa using m3
  exact ⟨n1.1, n1.2, n2.1, n2.2, n3.1, n3.2⟩

omit [Fintype V] in
/-- The quartic monomial of the variance has four elements. -/
theorem card_spinQuartic (x y y' : V) (i j j' : Fin 2) :
    ({toLex ((x, Sum.inl i), (1 : Fin 2)), toLex ((y, Sum.inl j), (0 : Fin 2)),
        toLex ((y', Sum.inr j'), (1 : Fin 2)), toLex ((x, Sum.inr i), (0 : Fin 2))} :
        Finset ((V × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp), Finset.card_singleton]

/-- **A sum over an injective family of quartic monomials** is at most the sum over all
monomials of degree four, for a nonnegative `g`. -/
theorem sum_spinQuartic_le {g : Finset ((V × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℝ}
    (hg : ∀ S, 0 ≤ g S) {ι : Type*} [Fintype ι] (f : ι → V × Fin 2 × V × Fin 2 × V × Fin 2)
    (hf : Function.Injective f) :
    ∑ t, g {toLex (((f t).1, Sum.inl (f t).2.1), (1 : Fin 2)),
        toLex (((f t).2.2.1, Sum.inl (f t).2.2.2.1), (0 : Fin 2)),
        toLex (((f t).2.2.2.2.1, Sum.inr (f t).2.2.2.2.2), (1 : Fin 2)),
        toLex (((f t).1, Sum.inr (f t).2.1), (0 : Fin 2))} ≤
      ∑ S : Finset ((V × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) with S.card = 4, g S := by
  refine Finset.sum_le_sum_of_injOn (fun t ↦ {toLex (((f t).1, Sum.inl (f t).2.1), (1 : Fin 2)),
      toLex (((f t).2.2.1, Sum.inl (f t).2.2.2.1), (0 : Fin 2)),
      toLex (((f t).2.2.2.2.1, Sum.inr (f t).2.2.2.2.2), (1 : Fin 2)),
      toLex (((f t).1, Sum.inr (f t).2.1), (0 : Fin 2))}) ?_ ?_ (fun _ _ ↦ le_rfl)
    (fun S _ _ ↦ hg S)
  · intro t₁ _ t₂ _ h
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := eq_of_spinQuartic_eq h
    exact hf (Prod.ext e1 (Prod.ext e2 (Prod.ext e3 (Prod.ext e4 (Prod.ext e5 e6)))))
  · intro S hS
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hS
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, card_spinQuartic _ _ _ _ _ _⟩

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {s : Set Z} {β : Z → ℂ}
  {δ : Z → Matrix (V × (Fin 2 ⊕ Fin 2)) (V × (Fin 2 ⊕ Fin 2)) ℂ}

/-- `(‖w‖ : ℂ)² = w w̄`. -/
theorem ofReal_norm_sq_eq_mul_star (w : ℂ) : ((‖w‖ : ℝ) : ℂ) ^ 2 = w * star w := by
  rw [Complex.star_def, Complex.mul_conj']

omit [DecidableEq V] [MeasurableSpace Z] in
/-- Expanding the squared norm in the positive spin sector gives the signed-pair moments. -/
theorem sum_norm_sq_mulVec_eq_spin_sum (hβ : ∀ z, 0 ≤ β z)
    (h1 : ∀ z x y i j, δ z (x, Sum.inr i) (y, Sum.inl j) = 0)
    (h2 : ∀ z a b, star (δ z a b) = δ z (b.1, b.2.swap) (a.1, a.2.swap))
    (Ψ : V × (Fin 2 ⊕ Fin 2) → ℂ) (hΨ : ∀ x i, Ψ (x, Sum.inr i) = 0) :
    ∀ z, ((‖β z‖ * ∑ a, ‖(δ z *ᵥ Ψ) a‖ ^ 2 : ℝ) : ℂ) =
      ∑ t : V × Fin 2 × V × Fin 2 × V × Fin 2,
        β z * δ z (t.1, Sum.inl t.2.1) (t.2.2.2.2.1, Sum.inl t.2.2.2.2.2) *
          δ z (t.2.2.1, Sum.inr t.2.2.2.1) (t.1, Sum.inr t.2.1) *
          (Ψ (t.2.2.2.2.1, Sum.inl t.2.2.2.2.2) * star (Ψ (t.2.2.1, Sum.inl t.2.2.2.1))) := by
  have hw : ∀ z a, (δ z *ᵥ Ψ) a = ∑ y, ∑ j, δ z a (y, Sum.inl j) * Ψ (y, Sum.inl j) :=
    fun z a ↦ by
      rw [mulVec, dotProduct, Fintype.sum_prod_type]
      simp only [Fintype.sum_sum_type, hΨ, mul_zero, Finset.sum_const_zero, add_zero]
  have hv : ∀ z x i, (δ z *ᵥ Ψ) (x, Sum.inl i) * star ((δ z *ᵥ Ψ) (x, Sum.inl i)) =
      ∑ y, ∑ j, ∑ y', ∑ j', δ z (x, Sum.inl i) (y', Sum.inl j') *
        δ z (y, Sum.inr j) (x, Sum.inr i) * (Ψ (y', Sum.inl j') * star (Ψ (y, Sum.inl j))) :=
    fun z x i ↦ by
      rw [hw, star_sum]
      simp only [star_sum, star_mul', h2, Sum.swap_inl, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun y' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
      ring
  have hv0 : ∀ z x i, (δ z *ᵥ Ψ) (x, Sum.inr i) = 0 := fun z x i ↦ by
    rw [hw]
    simp only [h1, zero_mul, Finset.sum_const_zero]
  intro z
  have hβr : ((‖β z‖ : ℝ) : ℂ) = β z := (Complex.eq_coe_norm_of_nonneg (hβ z)).symm
  push_cast
  rw [hβr]
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, ofReal_norm_sq_eq_mul_star, hv,
    hv0, star_zero, mul_zero, Finset.sum_const_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun y' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
  ring

/-- A finite expansion of a real integrand by complex terms bounds its integral by
the sum of the bounds on the moduli of the individual integrals. -/
theorem integrable_and_integral_le_of_ofReal_eq_sum {ι : Type*} [Fintype ι]
    {f : Z → ℝ} {F : ι → Z → ℂ} {M : ι → ℝ}
    (hf : ∀ z, (f z : ℂ) = ∑ i, F i z)
    (hF : ∀ i, Integrable (F i) ν) (hM : ∀ i, ‖∫ z, F i z ∂ν‖ ≤ M i) :
    Integrable f ν ∧ ∫ z, f z ∂ν ≤ ∑ i, M i := by
  have hsum := integrable_finsetSum Finset.univ fun i _ ↦ hF i
  have hre (z) : f z = RCLike.re (∑ i, F i z) := by
    rw [← hf, RCLike.re_to_complex, Complex.ofReal_re]
  refine ⟨hsum.re.congr (Filter.Eventually.of_forall fun z ↦ (hre z).symm), ?_⟩
  rw [integral_congr_ae (Filter.Eventually.of_forall hre), integral_re hsum,
    integral_finsetSum _ fun i _ ↦ hF i]
  exact (RCLike.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hM i))

/-- **The weighted variance of `δ Ψ` for `Ψ` in the first spin block** (QED3_supplement.tex
l.4632–4639: `𝖤_N ‖δ𝒟 Ψ_u‖² = ∑_{a,b,b'} 𝖤_N[δ𝒟_{ab} δ𝒟_{b̂' â}] Ψ_u(b) conj Ψ_u(b')
≤ ℓ_⋆⁻³ |𝒜_4|_1`): let `β ≥ 0`, let `δ` vanish from the second spin block to the first (P1)
and obey `conj δ_{ab} = δ_{b̂ â}` (P2), let every mixed moment
`∫_s β δ_{(x,+i),(y,+j)} δ_{(y',-j'),(x,-i)}` be integrable with modulus at most `I₀ g(S)`,
`S` its monomial, and let `Ψ` vanish on the second spin block with `‖Ψ(b)‖² ≤ c`. Then
`β ‖δ Ψ‖²` is integrable on `s` and `∫_s ‖β‖ ‖δ Ψ‖² ≤ I₀ c ∑_{|S| = 4} g(S)`. -/
theorem integrableOn_and_setIntegral_norm_mul_sum_norm_sq_mulVec_le (hβ : ∀ z, 0 ≤ β z)
    (h1 : ∀ z x y i j, δ z (x, Sum.inr i) (y, Sum.inl j) = 0)
    (h2 : ∀ z a b, star (δ z a b) = δ z (b.1, b.2.swap) (a.1, a.2.swap))
    {I₀ : ℝ} (hI₀ : 0 ≤ I₀) {g : Finset ((V × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℝ}
    (hg : ∀ S, 0 ≤ g S)
    (hint : ∀ x i y j y' j', IntegrableOn (fun z ↦ β z * δ z (x, Sum.inl i) (y, Sum.inl j) *
      δ z (y', Sum.inr j') (x, Sum.inr i)) s ν)
    (hval : ∀ x i y j y' j', ‖∫ z in s, β z * δ z (x, Sum.inl i) (y, Sum.inl j) *
      δ z (y', Sum.inr j') (x, Sum.inr i) ∂ν‖ ≤ I₀ * g {toLex ((x, Sum.inl i), (1 : Fin 2)),
        toLex ((y, Sum.inl j), (0 : Fin 2)), toLex ((y', Sum.inr j'), (1 : Fin 2)),
        toLex ((x, Sum.inr i), (0 : Fin 2))})
    (Ψ : V × (Fin 2 ⊕ Fin 2) → ℂ) (hΨ : ∀ x i, Ψ (x, Sum.inr i) = 0) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ b, ‖Ψ b‖ ^ 2 ≤ c) :
    IntegrableOn (fun z ↦ ‖β z‖ * ∑ a, ‖(δ z *ᵥ Ψ) a‖ ^ 2) s ν ∧
      ∫ z in s, ‖β z‖ * ∑ a, ‖(δ z *ᵥ Ψ) a‖ ^ 2 ∂ν ≤
        I₀ * (c * ∑ S : Finset ((V × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) with S.card = 4, g S) := by
  let F (t : V × Fin 2 × V × Fin 2 × V × Fin 2) := fun z ↦
    β z * δ z (t.1, Sum.inl t.2.1) (t.2.2.2.2.1, Sum.inl t.2.2.2.2.2) *
      δ z (t.2.2.1, Sum.inr t.2.2.2.1) (t.1, Sum.inr t.2.1) *
      (Ψ (t.2.2.2.2.1, Sum.inl t.2.2.2.2.2) * star (Ψ (t.2.2.1, Sum.inl t.2.2.2.1)))
  let m (t : V × Fin 2 × V × Fin 2 × V × Fin 2) := g {
    toLex ((t.1, Sum.inl t.2.1), (1 : Fin 2)),
    toLex ((t.2.2.2.2.1, Sum.inl t.2.2.2.2.2), (0 : Fin 2)),
    toLex ((t.2.2.1, Sum.inr t.2.2.2.1), (1 : Fin 2)),
    toLex ((t.1, Sum.inr t.2.1), (0 : Fin 2))}
  have hi t : Integrable (F t) (ν.restrict s) :=
    Integrable.mul_const (hint t.1 t.2.1 t.2.2.2.2.1 t.2.2.2.2.2 t.2.2.1 t.2.2.2.1) _
  have hcc (a b) : ‖Ψ a‖ * ‖Ψ b‖ ≤ c := by
    nlinarith only [hc a, hc b, sq_nonneg (‖Ψ a‖ - ‖Ψ b‖)]
  have hb t : ‖∫ z in s, F t z ∂ν‖ ≤ I₀ * m t * c := by
    dsimp only [F]
    rw [integral_mul_const, norm_mul, norm_mul, norm_star]
    exact mul_le_mul (hval _ _ _ _ _ _) (hcc _ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg hI₀ (hg _))
  obtain ⟨hi', hle⟩ := integrable_and_integral_le_of_ofReal_eq_sum
    (ν := ν.restrict s) (F := F) (sum_norm_sq_mulVec_eq_spin_sum hβ h1 h2 Ψ hΨ) hi hb
  refine ⟨hi', hle.trans ?_⟩
  have hsum : ∑ t, m t ≤ ∑ S with S.card = 4, g S :=
    sum_spinQuartic_le hg (fun t : V × Fin 2 × V × Fin 2 × V × Fin 2 ↦
      (t.1, t.2.1, t.2.2.2.2.1, t.2.2.2.2.2, t.2.2.1, t.2.2.2.1)) fun t₁ t₂ h ↦ by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.2.2.1 (Prod.ext h.2.2.2.2.2
          (Prod.ext h.2.2.1 h.2.2.2.1))))
  calc ∑ t, I₀ * m t * c = I₀ * (c * ∑ t, m t) := by
         rw [← Finset.sum_mul, ← Finset.mul_sum]
         ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hc0) hI₀

/-- **The weighted mean of the squared Hilbert–Schmidt norm of `δ`** (QED3_supplement.tex
l.5178: "summation of the identities of Steps 8 and 12 over all indices yields
`𝖤 ‖δ𝒟‖²_HS ≤ 2 ℓ_⋆³ δ_2`"): with the hypotheses of
`integrableOn_and_setIntegral_norm_mul_sum_norm_sq_mulVec_le` and (P1) in both orders,
`β ‖δ‖²_HS` is integrable on `s` and `∫_s ‖β‖ ∑_{a,b} ‖δ_{ab}‖² ≤ 2 I₀ ∑_{|S| = 4} g(S)`: the
first spin block and the second each contribute at most `I₀ ∑ g`, through the monomials
`{ψ̄_a, ψ_b, ψ̄_{b̂}, ψ_{â}}` of an injective family. -/
theorem integrableOn_and_setIntegral_norm_mul_sum_sum_norm_sq_le (hβ : ∀ z, 0 ≤ β z)
    (h1 : ∀ z x y i j, δ z (x, Sum.inr i) (y, Sum.inl j) = 0)
    (h1' : ∀ z x y i j, δ z (x, Sum.inl i) (y, Sum.inr j) = 0)
    (h2 : ∀ z a b, star (δ z a b) = δ z (b.1, b.2.swap) (a.1, a.2.swap))
    {I₀ : ℝ} (hI₀ : 0 ≤ I₀) {g : Finset ((V × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℝ}
    (hg : ∀ S, 0 ≤ g S)
    (hint : ∀ x i y j, IntegrableOn (fun z ↦ β z * δ z (x, Sum.inl i) (y, Sum.inl j) *
      δ z (y, Sum.inr j) (x, Sum.inr i)) s ν)
    (hval : ∀ x i y j, ‖∫ z in s, β z * δ z (x, Sum.inl i) (y, Sum.inl j) *
      δ z (y, Sum.inr j) (x, Sum.inr i) ∂ν‖ ≤ I₀ * g {toLex ((x, Sum.inl i), (1 : Fin 2)),
        toLex ((y, Sum.inl j), (0 : Fin 2)), toLex ((y, Sum.inr j), (1 : Fin 2)),
        toLex ((x, Sum.inr i), (0 : Fin 2))}) :
    IntegrableOn (fun z ↦ ‖β z‖ * ∑ a, ∑ b, ‖δ z a b‖ ^ 2) s ν ∧
      ∫ z in s, ‖β z‖ * ∑ a, ∑ b, ‖δ z a b‖ ^ 2 ∂ν ≤
        I₀ * (2 * ∑ S : Finset ((V × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) with S.card = 4, g S) := by
  have key : ∀ z, ((‖β z‖ * ∑ a, ∑ b, ‖δ z a b‖ ^ 2 : ℝ) : ℂ) =
      ∑ t : V × Fin 2 × V × Fin 2,
        (β z * δ z (t.1, Sum.inl t.2.1) (t.2.2.1, Sum.inl t.2.2.2) *
            δ z (t.2.2.1, Sum.inr t.2.2.2) (t.1, Sum.inr t.2.1) +
          β z * δ z (t.2.2.1, Sum.inl t.2.2.2) (t.1, Sum.inl t.2.1) *
            δ z (t.1, Sum.inr t.2.1) (t.2.2.1, Sum.inr t.2.2.2)) := fun z ↦ by
    have hβr : ((‖β z‖ : ℝ) : ℂ) = β z := (Complex.eq_coe_norm_of_nonneg (hβ z)).symm
    push_cast
    rw [hβr]
    simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, ofReal_norm_sq_eq_mul_star, h2,
      h1, h1', Sum.swap_inl, Sum.swap_inr, mul_zero, zero_add, add_zero,
      Finset.sum_const_zero, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_ <;> ring
  have hH : ∀ t : V × Fin 2 × V × Fin 2, Integrable (fun z ↦
      β z * δ z (t.1, Sum.inl t.2.1) (t.2.2.1, Sum.inl t.2.2.2) *
          δ z (t.2.2.1, Sum.inr t.2.2.2) (t.1, Sum.inr t.2.1) +
        β z * δ z (t.2.2.1, Sum.inl t.2.2.2) (t.1, Sum.inl t.2.1) *
          δ z (t.1, Sum.inr t.2.1) (t.2.2.1, Sum.inr t.2.2.2)) (ν.restrict s) := fun t ↦
    Integrable.add (hint t.1 t.2.1 t.2.2.1 t.2.2.2)
      (hint t.2.2.1 t.2.2.2 t.1 t.2.1)
  have hF := integrable_finsetSum Finset.univ fun t _ ↦ hH t
  have hre : ∀ z, ‖β z‖ * ∑ a, ∑ b, ‖δ z a b‖ ^ 2 = RCLike.re (∑ t : V × Fin 2 × V × Fin 2,
      (β z * δ z (t.1, Sum.inl t.2.1) (t.2.2.1, Sum.inl t.2.2.2) *
          δ z (t.2.2.1, Sum.inr t.2.2.2) (t.1, Sum.inr t.2.1) +
        β z * δ z (t.2.2.1, Sum.inl t.2.2.2) (t.1, Sum.inl t.2.1) *
          δ z (t.1, Sum.inr t.2.1) (t.2.2.1, Sum.inr t.2.2.2))) :=
    fun z ↦ by rw [← key z, RCLike.re_to_complex, Complex.ofReal_re]
  refine ⟨hF.re.congr (Filter.Eventually.of_forall fun z ↦ (hre z).symm), ?_⟩
  rw [integral_congr_ae (Filter.Eventually.of_forall hre), integral_re hF,
    integral_finsetSum _ fun t _ ↦ hH t]
  have hb : ∀ t : V × Fin 2 × V × Fin 2, ‖∫ z in s,
      (β z * δ z (t.1, Sum.inl t.2.1) (t.2.2.1, Sum.inl t.2.2.2) *
          δ z (t.2.2.1, Sum.inr t.2.2.2) (t.1, Sum.inr t.2.1) +
        β z * δ z (t.2.2.1, Sum.inl t.2.2.2) (t.1, Sum.inl t.2.1) *
          δ z (t.1, Sum.inr t.2.1) (t.2.2.1, Sum.inr t.2.2.2)) ∂ν‖ ≤
      I₀ * g {toLex ((t.1, Sum.inl t.2.1), (1 : Fin 2)),
          toLex ((t.2.2.1, Sum.inl t.2.2.2), (0 : Fin 2)),
          toLex ((t.2.2.1, Sum.inr t.2.2.2), (1 : Fin 2)),
          toLex ((t.1, Sum.inr t.2.1), (0 : Fin 2))} +
        I₀ * g {toLex ((t.2.2.1, Sum.inl t.2.2.2), (1 : Fin 2)),
          toLex ((t.1, Sum.inl t.2.1), (0 : Fin 2)),
          toLex ((t.1, Sum.inr t.2.1), (1 : Fin 2)),
          toLex ((t.2.2.1, Sum.inr t.2.2.2), (0 : Fin 2))} := fun t ↦ by
    rw [integral_add (hint t.1 t.2.1 t.2.2.1 t.2.2.2)
      (hint t.2.2.1 t.2.2.2 t.1 t.2.1)]
    exact (norm_add_le _ _).trans (add_le_add (hval _ _ _ _) (hval _ _ _ _))
  have hs1 : ∑ t : V × Fin 2 × V × Fin 2, g {toLex ((t.1, Sum.inl t.2.1), (1 : Fin 2)),
        toLex ((t.2.2.1, Sum.inl t.2.2.2), (0 : Fin 2)),
        toLex ((t.2.2.1, Sum.inr t.2.2.2), (1 : Fin 2)),
        toLex ((t.1, Sum.inr t.2.1), (0 : Fin 2))} ≤
      ∑ S : Finset ((V × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) with S.card = 4, g S :=
    sum_spinQuartic_le hg (fun t : V × Fin 2 × V × Fin 2 ↦
      (t.1, t.2.1, t.2.2.1, t.2.2.2, t.2.2.1, t.2.2.2)) fun t₁ t₂ h ↦ by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2.1))
  have hs2 : ∑ t : V × Fin 2 × V × Fin 2, g {toLex ((t.2.2.1, Sum.inl t.2.2.2), (1 : Fin 2)),
        toLex ((t.1, Sum.inl t.2.1), (0 : Fin 2)),
        toLex ((t.1, Sum.inr t.2.1), (1 : Fin 2)),
        toLex ((t.2.2.1, Sum.inr t.2.2.2), (0 : Fin 2))} ≤
      ∑ S : Finset ((V × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) with S.card = 4, g S :=
    sum_spinQuartic_le hg (fun t : V × Fin 2 × V × Fin 2 ↦
      (t.2.2.1, t.2.2.2, t.1, t.2.1, t.1, t.2.1)) fun t₁ t₂ h ↦ by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2.2.1 (Prod.ext h.2.2.2.1 (Prod.ext h.1 h.2.1))
  calc RCLike.re (∑ t : V × Fin 2 × V × Fin 2, ∫ z in s,
        (β z * δ z (t.1, Sum.inl t.2.1) (t.2.2.1, Sum.inl t.2.2.2) *
            δ z (t.2.2.1, Sum.inr t.2.2.2) (t.1, Sum.inr t.2.1) +
          β z * δ z (t.2.2.1, Sum.inl t.2.2.2) (t.1, Sum.inl t.2.1) *
            δ z (t.1, Sum.inr t.2.1) (t.2.2.1, Sum.inr t.2.2.2)) ∂ν)
      ≤ ∑ t : V × Fin 2 × V × Fin 2, ‖∫ z in s,
        (β z * δ z (t.1, Sum.inl t.2.1) (t.2.2.1, Sum.inl t.2.2.2) *
            δ z (t.2.2.1, Sum.inr t.2.2.2) (t.1, Sum.inr t.2.1) +
          β z * δ z (t.2.2.1, Sum.inl t.2.2.2) (t.1, Sum.inl t.2.1) *
            δ z (t.1, Sum.inr t.2.1) (t.2.2.1, Sum.inr t.2.2.2)) ∂ν‖ :=
        (RCLike.re_le_norm _).trans (norm_sum_le _ _)
    _ ≤ _ := Finset.sum_le_sum fun t _ ↦ hb t
    _ = I₀ * (∑ t : V × Fin 2 × V × Fin 2, g {toLex ((t.1, Sum.inl t.2.1), (1 : Fin 2)),
          toLex ((t.2.2.1, Sum.inl t.2.2.2), (0 : Fin 2)),
          toLex ((t.2.2.1, Sum.inr t.2.2.2), (1 : Fin 2)),
          toLex ((t.1, Sum.inr t.2.1), (0 : Fin 2))} +
        ∑ t : V × Fin 2 × V × Fin 2, g {toLex ((t.2.2.1, Sum.inl t.2.2.2), (1 : Fin 2)),
          toLex ((t.1, Sum.inl t.2.1), (0 : Fin 2)),
          toLex ((t.1, Sum.inr t.2.1), (1 : Fin 2)),
          toLex ((t.2.2.1, Sum.inr t.2.2.2), (0 : Fin 2))}) := by
      rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
    _ ≤ I₀ * (2 * ∑ S : Finset ((V × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) with S.card = 4, g S) := by
      refine mul_le_mul_of_nonneg_left ?_ hI₀
      linarith only [hs1, hs2]

end SpinVariance

end AbelianGauge.Extraction

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.Extraction.eq_of_spinQuartic_eq' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.eq_of_spinQuartic_eq

/-- info:
'AbelianGauge.Extraction.card_spinQuartic' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.card_spinQuartic

/-- info:
'AbelianGauge.Extraction.sum_spinQuartic_le' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.sum_spinQuartic_le

/-- info:
'AbelianGauge.Extraction.ofReal_norm_sq_eq_mul_star' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.ofReal_norm_sq_eq_mul_star

/-- info:
'AbelianGauge.Extraction.integrableOn_and_setIntegral_norm_mul_sum_norm_sq_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.integrableOn_and_setIntegral_norm_mul_sum_norm_sq_mulVec_le

/-- info:
'AbelianGauge.Extraction.integrableOn_and_setIntegral_norm_mul_sum_sum_norm_sq_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.integrableOn_and_setIntegral_norm_mul_sum_sum_norm_sq_le

/-- info:
'AbelianGauge.Extraction.sum_norm_sq_mulVec_eq_spin_sum' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.sum_norm_sq_mulVec_eq_spin_sum

/-- info:
'AbelianGauge.Extraction.integrable_and_integral_le_of_ofReal_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.integrable_and_integral_le_of_ofReal_eq_sum
