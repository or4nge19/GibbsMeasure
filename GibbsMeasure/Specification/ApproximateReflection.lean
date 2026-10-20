/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Approximately normalized functionals are approximately Hermitian

Let `o` be a linear functional on a unital C*-normed algebra with `o 1 = 1` and
`‖o x‖ ≤ γ ‖x‖`. Then `o` is Hermitian up to `√(γ² - 1)`:

* `LinearMap.abs_im_apply_le_of_isSelfAdjoint`: `|Im o h| ≤ √(γ² - 1) ‖h‖` for self-adjoint `h`;
* `LinearMap.norm_apply_star_sub_conj_le`: `‖o (star x) - conj (o x)‖ ≤ 4 √(γ² - 1) ‖x‖`.

At `γ = 1` this is the Hermitian property of states; the algebra need not be complete, only the
C*-identity is used: `‖h + i s‖² = ‖h² + s²‖ ≤ ‖h‖² + s²` for self-adjoint `h` and real `s`.

This is the operator-algebra core of the approximate reflection identity for comparison states
([M] Theorem 11.8). There `o` is a normalized perturbed expectation of the
insertions `G_X` of a local operator algebra at a link plane, the reflection of an insertion is
the insertion of the adjoint, and amplification gives the bound `γ = γ_{t,i} → e^{ct}`. The
reflection defect `‖ℓ (Θ v) - conj (ℓ v)‖` of a functional `ℓ` (`reflectionDefect`) is then small
in the ordered limit, volume first and strength second:

* `eventually_eventually_le_of_le_mul_add_sqrt`: the ordered-limit lemma;
* `eventually_eventually_reflectionDefect_le`: **the approximate reflection identity**, for
  elements approximated by insertions up to an error controlled by the amplification constant;
* `reflectionDefect_le_add`: an exact-up-to-`C t` reduction (the elimination of outer layers)
  transfers the identity.

## References

* [M] the lattice field-strength Osterwalder–Schrader manuscript of the paper host: Definition 5.2,
  Lemma 5.3, Propositions 10.1, 10.2, 10.7, Lemmas 10.4–10.6, Theorems 11.8, 12.8, 13.1, Lemma
  14.1, Theorem 14.2.
-/

@[expose] public section

open Filter Topology

open scoped ComplexConjugate

section CStar

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A] [CStarRing A]
  [StarModule ℂ A]

/-- In a C*-normed algebra, `‖h + (s i) 1‖² ≤ ‖h‖² + s²` for self-adjoint `h` and real `s`. -/
theorem CStarRing.norm_add_smul_I_one_sq_le {h : A} (hh : IsSelfAdjoint h) (s : ℝ) :
    ‖h + ((s : ℂ) * Complex.I) • (1 : A)‖ ^ 2 ≤ ‖h‖ ^ 2 + s ^ 2 := by
  have hone : ‖(1 : A)‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial A with hA | hA
    · simp [Subsingleton.elim (1 : A) 0]
    · exact (CStarRing.norm_one).le
  have hstar :
      star (h + ((s : ℂ) * Complex.I) • (1 : A)) = h - ((s : ℂ) * Complex.I) • (1 : A) := by
    rw [star_add, star_smul, hh.star_eq, star_one, sub_eq_add_neg, ← neg_smul]
    congr 2
    simp [Complex.conj_ofReal]
  have hprod : star (h + ((s : ℂ) * Complex.I) • (1 : A)) * (h + ((s : ℂ) * Complex.I) • (1 : A))
      = h * h + ((s : ℂ) ^ 2) • (1 : A) := by
    have : ((s : ℂ) * Complex.I) * ((s : ℂ) * Complex.I) = -((s : ℂ) ^ 2) := by
      rw [show ((s : ℂ) * Complex.I) * ((s : ℂ) * Complex.I) = (s : ℂ) ^ 2 * (Complex.I * Complex.I)
        by ring, Complex.I_mul_I, mul_neg_one]
    rw [hstar]
    simp only [sub_mul, mul_add, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    rw [smul_sub, smul_smul, this, neg_smul]
    abel
  rw [sq, ← CStarRing.norm_star_mul_self, hprod]
  calc ‖h * h + ((s : ℂ) ^ 2) • (1 : A)‖ ≤ ‖h * h‖ + ‖((s : ℂ) ^ 2) • (1 : A)‖ := norm_add_le _ _
    _ ≤ ‖h‖ ^ 2 + s ^ 2 := by
      gcongr
      · rw [sq]
        exact norm_mul_le _ _
      · rw [norm_smul]
        calc ‖(s : ℂ) ^ 2‖ * ‖(1 : A)‖ ≤ ‖(s : ℂ) ^ 2‖ * 1 := by gcongr
          _ = s ^ 2 := by simp

variable {o : A →ₗ[ℂ] ℂ} {γ : ℝ}

/-- **A unital functional of norm at most `γ` is Hermitian up to `√(γ² - 1)`** on self-adjoint
elements. -/
theorem LinearMap.abs_im_apply_le_of_isSelfAdjoint (h1 : o 1 = 1)
    (hγ : ∀ x, ‖o x‖ ≤ γ * ‖x‖) {h : A} (hh : IsSelfAdjoint h) :
    |(o h).im| ≤ √(γ ^ 2 - 1) * ‖h‖ := by
  rcases eq_or_ne h 0 with rfl | hne
  · simp
  have hpos : 0 < ‖h‖ := norm_pos_iff.2 hne
  -- normalize `h`
  set x : A := ((‖h‖⁻¹ : ℝ) : ℂ) • h
  have hx : IsSelfAdjoint x := by
    simp only [x, IsSelfAdjoint, star_smul, hh.star_eq, Complex.star_def, Complex.conj_ofReal]
  have hxn : ‖x‖ = 1 := by
    simp only [x, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ hpos.ne'
  have hxh : h = ((‖h‖ : ℝ) : ℂ) • x := by
    simp only [x, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one,
      one_smul]
  clear_value x
  have hγ0 : 0 ≤ γ := by
    have := hγ 1
    rw [h1, norm_one] at this
    nlinarith [norm_nonneg (1 : A)]
  set v := (o x).im
  -- the quadratic inequality `(v + s)² ≤ γ² (1 + s²)`
  have hq : ∀ s : ℝ, 0 ≤ (γ ^ 2 - 1) * (s * s) + (-2 * v) * s + (γ ^ 2 - v ^ 2) := fun s ↦ by
    have h1' : ‖o (x + ((s : ℂ) * Complex.I) • (1 : A))‖ ^ 2 ≤ γ ^ 2 * (1 + s ^ 2) := by
      have := hγ (x + ((s : ℂ) * Complex.I) • (1 : A))
      have hn := CStarRing.norm_add_smul_I_one_sq_le hx s
      rw [hxn, one_pow] at hn
      calc ‖o (x + ((s : ℂ) * Complex.I) • (1 : A))‖ ^ 2
          ≤ (γ * ‖x + ((s : ℂ) * Complex.I) • (1 : A)‖) ^ 2 := by gcongr
        _ = γ ^ 2 * ‖x + ((s : ℂ) * Complex.I) • (1 : A)‖ ^ 2 := by ring
        _ ≤ γ ^ 2 * (1 + s ^ 2) := by gcongr
    have h2' : (v + s) ^ 2 ≤ ‖o (x + ((s : ℂ) * Complex.I) • (1 : A))‖ ^ 2 := by
      rw [map_add, map_smul, h1, smul_eq_mul, mul_one]
      have := Complex.abs_im_le_norm (o x + (s : ℂ) * Complex.I)
      have him : (o x + (s : ℂ) * Complex.I).im = v + s := by simp [v]
      rw [him] at this
      calc (v + s) ^ 2 = |v + s| ^ 2 := (sq_abs _).symm
        _ ≤ _ := by gcongr
    nlinarith
  have hd := discrim_le_zero hq
  simp only [discrim] at hd
  have hv : v ^ 2 ≤ γ ^ 2 - 1 := by
    have h3 : 0 ≤ γ ^ 2 * (γ ^ 2 - 1 - v ^ 2) := by nlinarith [hd]
    have hγ1 : 1 ≤ γ := by
      have := hγ 1
      rw [h1, norm_one] at this
      have h1n : ‖(1 : A)‖ ≤ 1 := by
        rcases subsingleton_or_nontrivial A with hA | hA
        · simp [Subsingleton.elim (1 : A) 0]
        · exact (CStarRing.norm_one).le
      nlinarith
    have hγ2 : 0 < γ ^ 2 := by positivity
    have := (mul_nonneg_iff_of_pos_left hγ2).1 h3
    linarith
  have hvabs : |v| ≤ √(γ ^ 2 - 1) := Real.abs_le_sqrt hv
  -- scale back
  have hoh : o h = ((‖h‖ : ℝ) : ℂ) * o x := by
    conv_lhs => rw [hxh]
    rw [map_smul, smul_eq_mul]
  rw [hoh, Complex.im_ofReal_mul, abs_mul, abs_norm, mul_comm]
  exact mul_le_mul_of_nonneg_right hvabs (norm_nonneg _)

/-- **A unital functional of norm at most `γ` is Hermitian up to `4 √(γ² - 1)`**:
`‖o (star x) - conj (o x)‖ ≤ 4 √(γ² - 1) ‖x‖`. -/
theorem LinearMap.norm_apply_star_sub_conj_le (h1 : o 1 = 1) (hγ : ∀ x, ‖o x‖ ≤ γ * ‖x‖)
    (x : A) : ‖o (star x) - conj (o x)‖ ≤ 4 * √(γ ^ 2 - 1) * ‖x‖ := by
  set H : A := ((realPart x : selfAdjoint A) : A)
  set K : A := ((imaginaryPart x : selfAdjoint A) : A)
  have hHs : IsSelfAdjoint H := (realPart x).2
  have hKs : IsSelfAdjoint K := (imaginaryPart x).2
  have hx : x = H + Complex.I • K := (realPart_add_I_smul_imaginaryPart x).symm
  have hxs : star x = H - Complex.I • K := by
    rw [hx, star_add, star_smul, hHs.star_eq, hKs.star_eq, Complex.star_def, Complex.conj_I,
      neg_smul, ← sub_eq_add_neg]
  have hHn : ‖H‖ ≤ ‖x‖ := by
    simp only [H, realPart_apply_coe, norm_smul]
    calc ‖(2⁻¹ : ℝ)‖ * ‖x + star x‖ ≤ 2⁻¹ * (‖x‖ + ‖star x‖) := by
          rw [Real.norm_of_nonneg (by norm_num)]
          gcongr
          exact norm_add_le _ _
      _ = ‖x‖ := by rw [norm_star]; ring
  have hKn : ‖K‖ ≤ ‖x‖ := by
    simp only [K, imaginaryPart_apply_coe, norm_smul, norm_neg, Complex.norm_I, one_mul]
    calc ‖(2⁻¹ : ℝ)‖ * ‖x - star x‖ ≤ 2⁻¹ * (‖x‖ + ‖star x‖) := by
          rw [Real.norm_of_nonneg (by norm_num)]
          gcongr
          exact norm_sub_le _ _
      _ = ‖x‖ := by rw [norm_star]; ring
  have hdiff : o (star x) - conj (o x) =
      (o H - conj (o H)) - Complex.I * (o K - conj (o K)) := by
    rw [hxs]
    conv_lhs => rw [hx]
    simp only [map_sub, map_add, map_smul, smul_eq_mul, map_mul, Complex.conj_I]
    ring
  have hH := LinearMap.abs_im_apply_le_of_isSelfAdjoint h1 hγ hHs
  have hK := LinearMap.abs_im_apply_le_of_isSelfAdjoint h1 hγ hKs
  rw [hdiff, Complex.sub_conj, Complex.sub_conj]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, one_mul,
    abs_two]
  have hs : 0 ≤ √(γ ^ 2 - 1) := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hHn hs, mul_le_mul_of_nonneg_left hKn hs]

end CStar

namespace RandomField

/-! ### The ordered limit -/

/-- **The ordered-limit lemma**: if for every `ε > 0` the defects are bounded by
`A γ + B √(γ² - 1)` with `A ≤ ε`, and the amplification constants `γ i k` are eventually in `i`
bounded by `g k → 1`, then the defects are eventually in `k`, eventually in `i`, below every
`δ > 0`. This is `lim_{t ↓ 0} limsup_{i → ∞} D = 0`: volume first, strength second. -/
theorem eventually_eventually_le_of_le_mul_add_sqrt {D γ : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 1)) (hγ0 : ∀ i k, 0 ≤ γ i k) (hγ : ∀ k, ∀ᶠ i in atTop, γ i k ≤ g k)
    (hD : ∀ ε > 0, ∃ a b : ℝ, 0 ≤ a ∧ a ≤ ε ∧ 0 ≤ b ∧
      ∀ k, ∀ᶠ i in atTop, D i k ≤ a * γ i k + b * √(γ i k ^ 2 - 1)) :
    ∀ δ > 0, ∀ᶠ k in atTop, ∀ᶠ i in atTop, D i k ≤ δ := by
  intro δ hδ
  obtain ⟨a, b, ha, haε, hb, hDab⟩ := hD (δ / 4) (by positivity)
  have hsq : Tendsto (fun k ↦ b * √(g k ^ 2 - 1)) atTop (𝓝 0) := by
    have : Tendsto (fun k ↦ b * √(g k ^ 2 - 1)) atTop (𝓝 (b * √((1 : ℝ) ^ 2 - 1))) :=
      (((hg.pow 2).sub_const 1).sqrt).const_mul b
    simpa using this
  filter_upwards [hsq.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 2)),
    hg.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with k hk hk2
  filter_upwards [hDab k, hγ k] with i hi hγi
  have hγg : γ i k ^ 2 - 1 ≤ g k ^ 2 - 1 := by
    have := hγ0 i k
    nlinarith
  calc D i k ≤ a * γ i k + b * √(γ i k ^ 2 - 1) := hi
    _ ≤ (δ / 4) * 2 + b * √(g k ^ 2 - 1) := by
        have h1 : a * γ i k ≤ (δ / 4) * 2 :=
          calc a * γ i k ≤ (δ / 4) * γ i k := mul_le_mul_of_nonneg_right haε (hγ0 i k)
            _ ≤ (δ / 4) * 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2 : b * √(γ i k ^ 2 - 1) ≤ b * √(g k ^ 2 - 1) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγg) hb
        linarith
    _ ≤ δ := by linarith

/-- The **reflection defect** `‖ℓ (Θ v) - conj (ℓ v)‖` of a linear functional at `v`, for a
conjugate-linear reflection `Θ`. -/
noncomputable def reflectionDefect {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Θ : V →ₗ⋆[ℂ] V) (ℓ : V →ₗ[ℂ] ℂ) (v : V) : ℝ :=
  ‖ℓ (Θ v) - conj (ℓ v)‖

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {Θ : V →ₗ⋆[ℂ] V}

/-- An exact-up-to-`c` reduction transfers the reflection defect: if `ℓ v` and `ℓ (Θ v)` are
within `c` of `ℓ w` and `ℓ (Θ w)` in total, the defects differ by at most `c`. -/
theorem reflectionDefect_le_add (ℓ : V →ₗ[ℂ] ℂ) {v w : V} {c : ℝ}
    (h : ‖ℓ v - ℓ w‖ + ‖ℓ (Θ v) - ℓ (Θ w)‖ ≤ c) :
    reflectionDefect Θ ℓ v ≤ reflectionDefect Θ ℓ w + c := by
  unfold reflectionDefect
  have : ℓ (Θ v) - conj (ℓ v) = (ℓ (Θ w) - conj (ℓ w)) + (ℓ (Θ v) - ℓ (Θ w)) -
      conj (ℓ v - ℓ w) := by
    rw [map_sub]
    ring
  rw [this]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_conj]
  linarith [norm_add_le (ℓ (Θ w) - conj (ℓ w)) (ℓ (Θ v) - ℓ (Θ w))]

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A] [CStarRing A]
  [StarModule ℂ A]

/-- **The approximate reflection identity** ([M] Theorem 11.8, abstract form). Let `G` insert a
unital C*-normed algebra `A` of local operators into a space `V` of local integrands, with the
reflection of an insertion the insertion of the adjoint, `Θ (G X) = G (star X)`, and let the
functionals `ℓ i k` (volume `i`, perturbation strength `k`) be normalized on `G 1` and amplified:
`‖ℓ i k (G X)‖ ≤ γ i k ‖X‖`, with `γ i k` eventually in `i` at most `g k → 1`. If an integrand `v`
is, for every `ε > 0`, an insertion `G X` up to an error whose expectations and reflected
expectations are at most `η γ i k` with `η ≤ ε`, then the reflection defect of `v` vanishes in the
ordered limit. -/
theorem eventually_eventually_reflectionDefect_le (G : A →ₗ[ℂ] V)
    (hG : ∀ X, Θ (G X) = G (star X)) {ℓ : ℕ → ℕ → V →ₗ[ℂ] ℂ} (h1 : ∀ i k, ℓ i k (G 1) = 1)
    {γ : ℕ → ℕ → ℝ} (hamp : ∀ i k X, ‖ℓ i k (G X)‖ ≤ γ i k * ‖X‖) {g : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 1)) (hγ0 : ∀ i k, 0 ≤ γ i k)
    (hγ : ∀ k, ∀ᶠ i in atTop, γ i k ≤ g k) {v : V}
    (hv : ∀ ε > 0, ∃ X : A, ∃ η : ℝ, 0 ≤ η ∧ η ≤ ε ∧ ∀ k, ∀ᶠ i in atTop,
      ‖ℓ i k (v - G X)‖ + ‖ℓ i k (Θ (v - G X))‖ ≤ η * γ i k) :
    ∀ δ > 0, ∀ᶠ k in atTop, ∀ᶠ i in atTop, reflectionDefect Θ (ℓ i k) v ≤ δ := by
  refine eventually_eventually_le_of_le_mul_add_sqrt hg hγ0 hγ fun ε hε ↦ ?_
  obtain ⟨X, η, hη0, hηε, hX⟩ := hv ε hε
  refine ⟨η, 4 * ‖X‖, hη0, hηε, by positivity, fun k ↦ (hX k).mono fun i hi ↦ ?_⟩
  set o : A →ₗ[ℂ] ℂ := (ℓ i k).comp G
  have hdef : reflectionDefect Θ (ℓ i k) (G X) ≤ 4 * √(γ i k ^ 2 - 1) * ‖X‖ := by
    unfold reflectionDefect
    rw [hG]
    exact LinearMap.norm_apply_star_sub_conj_le (o := o) (h1 i k) (hamp i k) X
  have hred := reflectionDefect_le_add (Θ := Θ) (ℓ i k) (v := v) (w := G X)
    (c := η * γ i k) (by simpa only [map_sub] using hi)
  linarith

end RandomField
