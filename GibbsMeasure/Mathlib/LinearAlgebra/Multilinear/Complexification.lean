/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Analysis.Complex.Basic

/-!
# Complexifying real-multilinear maps

Let `W'` be a complex vector space with real-linear maps `re, im : W' → W` behaving as real and
imaginary parts under multiplication by `i`, `re (i u) = −im u` and `im (i u) = re u`. A
real-multilinear map `M : Wᴵ → V` into a complex vector space extends to the complex-multilinear
map `M^ℂ(u) = ∑_{σ ⊆ ι} i^{|σ|} M((σ ? im : re) u)` (`MultilinearMap.complexify`): expand
`u = re u + i im u` in every slot. Complex multiplication in a slot exchanges `re` and `im` up to
sign, which is the flip of `σ` at that slot (`sum_complexWeight_smul_update_I_smul`).

For a section `ofReal : W → W'` of `re` with `im ∘ ofReal = 0`, `M^ℂ ∘ ofReal = M`
(`complexify_ofReal`); if moreover `u = ofReal (re u) + i ofReal (im u)` for every `u`,
complex-multilinear maps are determined by their values on `ofReal` (`ext_ofReal`), so `M^ℂ` is
the only complex-multilinear extension of `M` (`eq_complexify`). The complexification commutes
with real scalars, `(c M)^ℂ = c M^ℂ` (`complexify_smul`).

**Bounds** (`MultilinearMap.norm_complexify_apply_le`): if `‖M w‖ ≤ K ∏ⱼ p(wⱼ)` for a nonnegative
`p` and `p (re u), p (im u) ≤ q u`, then `‖M^ℂ u‖ ≤ 2^{|ι|} K ∏ⱼ q(uⱼ)`, each of the `2^{|ι|}`
terms having a unimodular weight. For `|ι| = 2` this is the complex Hessian estimate of a real
quadratic force with constant `4 K` (research note rs103 §5.3, where re-polarizing the
complexified quadratic map gives the weaker `24 C`, `K = 4 C`).

**Fields of a complex star module** `A`: the fieldwise real and imaginary parts
`LinearMap.compLeft realPart κ`, `LinearMap.compLeft imaginaryPart κ` on `κ → A` satisfy the
laws of `re`, `im` (`LinearMap.compLeft_realPart_I_smul`,
`LinearMap.compLeft_imaginaryPart_I_smul`), with the section
`LinearMap.compLeft (selfAdjoint.submodule ℝ A).subtype κ` and the splitting
`u = ℜ u + i ℑ u` (`LinearMap.compLeft_realPart_compLeft_subtype`,
`LinearMap.compLeft_imaginaryPart_compLeft_subtype`,
`LinearMap.compLeft_subtype_realPart_add_I_smul`): a real-multilinear map of Hermitian matrix
fields complexifies to complex matrix fields.

Moved from lgt `EuclideanQFT/ToMathlib/LinearAlgebra/Multilinear/Complexification.lean` (same
names) so that the carrier can consume it; the bounds and the field instance are new here.

Searched: pinned Mathlib (`MultilinearMap.baseChange` acts on `A ⊗[R] M` with values in
`A ⊗[R] N`; no complexification along real and imaginary parts);
`SchwartzMap.complexifyMultilinear` (`ToMathlib/Analysis/Distribution/SchwartzSpace/`) is the
case `W = 𝓢(E, ℝ)`, `W' = 𝓢(E, ℂ)`, `V = ℂ`.
-/

public section

open Complex Function

/-- `c • v = (Re c) • v + (Im c) • (i • v)` in a complex vector space with a compatible real
structure. -/
theorem Complex.smul_eq_re_smul_add_im_smul_I_smul {E : Type*} [AddCommGroup E] [Module ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] (c : ℂ) (v : E) : c • v = c.re • v + c.im • (I • v) := by
  have hrs (r : ℝ) (v : E) : (r : ℂ) • v = r • v := by
    rw [← smul_one_smul ℂ r v, Complex.real_smul, mul_one]
  conv_lhs => rw [← Complex.re_add_im c]
  rw [add_smul, mul_smul, hrs, hrs]

namespace MultilinearMap

variable {ι W W' V : Type*} [Fintype ι] [hι : DecidableEq ι]
  [AddCommGroup W] [Module ℝ W]
  [AddCommGroup W'] [Module ℂ W'] [Module ℝ W'] [IsScalarTower ℝ ℂ W']
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- The weight `i^{|σ|}` of the slots `σ` read through the imaginary part. -/
@[expose]
def complexWeight (σ : ι → Bool) : ℂ := ∏ j, if σ j then I else 1

theorem complexWeight_update (σ : ι → Bool) (i : ι) (b : Bool) :
    complexWeight (update σ i b) = (if b then I else 1) * ∏ j ∈ Finset.univ.erase i,
      if σ j then I else 1 := by
  rw [complexWeight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self]
  exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
    rw [update_of_ne (Finset.ne_of_mem_erase hj)])

variable (re im : W' →ₗ[ℝ] W)

omit [IsScalarTower ℝ ℂ W'] [IsScalarTower ℝ ℂ V] in
/-- **Multiplication by `i` in one slot flips that slot between `re` and `im`**: summing the
`σ`-terms with the `i`-th slot multiplied by `i` is `i` times the sum, through the involution
`σ ↦ σ` with `σᵢ` negated. -/
theorem sum_complexWeight_smul_update_I_smul (hre : ∀ u, re (I • u) = -im u)
    (him : ∀ u, im (I • u) = re u) (M : MultilinearMap (RingHom.id ℝ) (fun _ : ι ↦ W) V)
    (m : (ι → Bool) → ι → W) (hm : ∀ σ i j, j ≠ i → m (update σ i (!σ i)) j = m σ j)
    (i : ι) (u : W') :
    ∑ σ : ι → Bool, complexWeight σ • M (update (m σ) i (cond (σ i) im re (I • u))) =
      I • ∑ σ : ι → Bool, complexWeight σ • M (update (m σ) i (cond (σ i) im re u)) := by
  have hflip : Involutive fun σ : ι → Bool ↦ update σ i (!σ i) := fun σ ↦ by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [← Equiv.sum_comp (hflip.toPerm _), Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Involutive.coe_toPerm]
  have hmσ (v : W) : update (m (update σ i (!σ i))) i v = update (m σ) i v := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, hm σ i j hj]
  have hw : complexWeight σ = (if σ i then I else 1) * ∏ j ∈ Finset.univ.erase i,
      if σ j then I else 1 := by
    conv_lhs => rw [← update_eq_self i σ]
    exact complexWeight_update σ i (σ i)
  rw [hmσ, complexWeight_update, update_self, hw]
  cases σ i <;> simp only [Bool.cond_false, Bool.cond_true, Bool.not_false, Bool.not_true, hre,
    him, M.map_update_neg, smul_neg, smul_smul, ite_true, ite_false, Bool.false_eq_true,
    one_mul, ← neg_smul]
  rw [← mul_assoc, I_mul_I, neg_one_mul]

/-- **The complexification of a real-multilinear map** along `re`, `im`:
`M^ℂ(u) = ∑_σ i^{|σ|} M((σ ? im : re) u)`, `σ ⊆ ι` the slots read through `im`. -/
@[expose]
def complexify (hre : ∀ u, re (I • u) = -im u) (him : ∀ u, im (I • u) = re u)
    (M : MultilinearMap (RingHom.id ℝ) (fun _ : ι ↦ W) V) :
    MultilinearMap (RingHom.id ℂ) (fun _ : ι ↦ W') V where
  toFun u := ∑ σ : ι → Bool, complexWeight σ • M fun j ↦ cond (σ j) im re (u j)
  map_update_add' := by
    intro inst u i a b
    obtain rfl : inst = hι := Subsingleton.elim _ _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have h (v : W') : (fun j ↦ cond (σ j) im re (update u i v j)) =
        update (fun j ↦ cond (σ j) im re (u j)) i (cond (σ i) im re v) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [h, h, h, map_add, M.map_update_add, smul_add]
  map_update_smul' := by
    intro inst u i c a
    obtain rfl : inst = hι := Subsingleton.elim _ _
    have h (v : W') (σ : ι → Bool) : (fun j ↦ cond (σ j) im re (update u i v j)) =
        update (fun j ↦ cond (σ j) im re (u j)) i (cond (σ i) im re v) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    have hc : c • a = c.re • a + c.im • (I • a) := Complex.smul_eq_re_smul_add_im_smul_I_smul c a
    have hpart (b : Bool) (r : ℝ) (v : W') : cond b im re (r • v) = r • cond b im re v := by
      cases b <;> simp
    simp only [h, hc, map_add, hpart, M.map_update_add, M.map_update_smul, RingHom.id_apply,
      smul_add, Finset.sum_add_distrib]
    simp only [smul_comm (complexWeight _) (_ : ℝ), ← Finset.smul_sum]
    rw [sum_complexWeight_smul_update_I_smul re im hre him M
      (fun σ j ↦ cond (σ j) im re (u j)) (fun σ i j hj ↦ by simp [hj]) i a]
    exact (Complex.smul_eq_re_smul_add_im_smul_I_smul c _).symm

variable {re im}

theorem complexify_apply (hre : ∀ u, re (I • u) = -im u) (him : ∀ u, im (I • u) = re u)
    (M : MultilinearMap (RingHom.id ℝ) (fun _ : ι ↦ W) V) (u : ι → W') :
    complexify re im hre him M u =
      ∑ σ : ι → Bool, complexWeight σ • M fun j ↦ cond (σ j) im re (u j) :=
  rfl

/-- **The complexification extends the real map**: on `ofReal` only `σ = ∅` survives. -/
theorem complexify_ofReal (hre : ∀ u, re (I • u) = -im u) (him : ∀ u, im (I • u) = re u)
    {ofReal : W →ₗ[ℝ] W'} (hre' : ∀ w, re (ofReal w) = w) (him' : ∀ w, im (ofReal w) = 0)
    (M : MultilinearMap (RingHom.id ℝ) (fun _ : ι ↦ W) V) (w : ι → W) :
    complexify re im hre him M (fun j ↦ ofReal (w j)) = M w := by
  rw [complexify_apply, Finset.sum_eq_single (fun _ ↦ false)]
  · simp [complexWeight, hre']
  · intro σ _ hσ
    obtain ⟨j, hj⟩ : ∃ j, σ j = true := by
      by_contra H
      push Not at H
      exact hσ (funext fun j ↦ by simpa using H j)
    rw [M.map_coord_zero j (by simp [hj, him']), smul_zero]
  · simp

/-- **The complexification commutes with real scalars**: `(c M)^ℂ = c M^ℂ` for `c : ℝ`. -/
theorem complexify_smul (hre : ∀ u, re (I • u) = -im u) (him : ∀ u, im (I • u) = re u) (c : ℝ)
    (M : MultilinearMap (RingHom.id ℝ) (fun _ : ι ↦ W) V) :
    complexify re im hre him (c • M) = (c : ℂ) • complexify re im hre him M := by
  ext u
  simp only [complexify_apply, smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [smul_comm (c : ℂ), ← smul_one_smul ℂ c (M _), Complex.real_smul, mul_one]

omit [Fintype ι] [DecidableEq ι] [IsScalarTower ℝ ℂ W'] in
/-- **Complex-multilinear maps are determined by their values on `ofReal`**: in each slot
`u = ofReal (re u) + i ofReal (im u)`, one slot at a time. -/
theorem ext_ofReal [Finite ι] {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    {ofReal : W →ₗ[ℝ] W'} (hsplit : ∀ u, ofReal (re u) + I • ofReal (im u) = u)
    {L₁ L₂ : MultilinearMap (RingHom.id ℂ) (fun _ : ι ↦ W') V'}
    (h : ∀ w : ι → W, L₁ (fun j ↦ ofReal (w j)) = L₂ (fun j ↦ ofReal (w j))) : L₁ = L₂ := by
  classical
  cases nonempty_fintype ι
  have key (s : Finset ι) : ∀ u : ι → W', (∀ j ∉ s, ∃ r, u j = ofReal r) → L₁ u = L₂ u := by
    induction s using Finset.induction_on with
    | empty =>
      intro u hu
      choose r hr using fun j ↦ hu j (Finset.notMem_empty j)
      obtain rfl : u = fun j ↦ ofReal (r j) := funext hr
      exact h r
    | insert a s ha ih =>
      intro u hu
      have hreal (v : W) : ∀ j ∉ s, ∃ r, update u a (ofReal v) j = ofReal r := by
        intro j hj
        by_cases hja : j = a
        · subst hja; exact ⟨v, update_self _ _ _⟩
        · rw [update_of_ne hja]; exact hu j (by simp [hja, hj])
      have hsplit' (L : MultilinearMap (RingHom.id ℂ) (fun _ : ι ↦ W') V') : L u =
          L (update u a (ofReal (re (u a)))) + I • L (update u a (ofReal (im (u a)))) := by
        rw [← RingHom.id_apply I, ← L.map_update_smul, ← L.map_update_add, hsplit, update_eq_self]
      rw [hsplit' L₁, hsplit' L₂, ih _ (hreal _), ih _ (hreal _)]
  ext u
  exact key Finset.univ u fun j hj ↦ absurd (Finset.mem_univ j) hj

/-- **Uniqueness of the complexification**. -/
theorem eq_complexify (hre : ∀ u, re (I • u) = -im u) (him : ∀ u, im (I • u) = re u)
    {ofReal : W →ₗ[ℝ] W'} (hre' : ∀ w, re (ofReal w) = w) (him' : ∀ w, im (ofReal w) = 0)
    (hsplit : ∀ u, ofReal (re u) + I • ofReal (im u) = u)
    {M : MultilinearMap (RingHom.id ℝ) (fun _ : ι ↦ W) V}
    {L : MultilinearMap (RingHom.id ℂ) (fun _ : ι ↦ W') V}
    (h : ∀ w : ι → W, L (fun j ↦ ofReal (w j)) = M w) :
    L = complexify re im hre him M :=
  ext_ofReal hsplit fun w ↦ by rw [h, complexify_ofReal hre him hre' him']

end MultilinearMap

namespace MultilinearMap

section Norm

variable {ι W W' V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup W'] [Module ℂ W'] [Module ℝ W'] [IsScalarTower ℝ ℂ W']
  [NormedAddCommGroup V] [NormedSpace ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  {re im : W' →ₗ[ℝ] W}

/-- **The complexification of a bounded real-multilinear map**: if `‖M w‖ ≤ K ∏ⱼ p(wⱼ)` for a
nonnegative `p`, and `p (re u) ≤ q u`, `p (im u) ≤ q u`, then `‖M^ℂ u‖ ≤ 2^{|ι|} K ∏ⱼ q(uⱼ)`:
each of the `2^{|ι|}` terms of `complexify_apply` has a weight of norm one. -/
theorem norm_complexify_apply_le (hre : ∀ u, re (I • u) = -im u)
    (him : ∀ u, im (I • u) = re u) (M : MultilinearMap (RingHom.id ℝ) (fun _ : ι ↦ W) V) {p : W → ℝ}
    {q : W' → ℝ} {K : ℝ} (hK : 0 ≤ K) (hp : ∀ w, 0 ≤ p w) (hM : ∀ w, ‖M w‖ ≤ K * ∏ j, p (w j))
    (hq : ∀ u, p (re u) ≤ q u ∧ p (im u) ≤ q u) (u : ι → W') :
    ‖complexify re im hre him M u‖ ≤ 2 ^ Fintype.card ι * K * ∏ j, q (u j) := by
  rw [complexify_apply]
  have hw (σ : ι → Bool) : ‖complexWeight σ‖ = 1 := by
    rw [complexWeight, norm_prod]
    exact Finset.prod_eq_one fun j _ ↦ by split_ifs <;> simp
  have hterm (σ : ι → Bool) :
      ‖complexWeight σ • M fun j ↦ cond (σ j) im re (u j)‖ ≤ K * ∏ j, q (u j) := by
    rw [norm_smul, hw, one_mul]
    refine (hM _).trans (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun j _ ↦ hp _) fun j _ ↦ ?_) hK)
    cases σ j
    · exact (hq (u j)).1
    · exact (hq (u j)).2
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun σ _ ↦ hterm σ).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  ring

end Norm

end MultilinearMap

namespace LinearMap

open ComplexStarModule

variable {κ A : Type*} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]

/-- The fieldwise real part of `i z` is minus the fieldwise imaginary part of `z`. -/
theorem compLeft_realPart_I_smul (z : κ → A) :
    LinearMap.compLeft realPart κ (I • z) = -LinearMap.compLeft imaginaryPart κ z :=
  funext fun l ↦ realPart_I_smul (z l)

/-- The fieldwise imaginary part of `i z` is the fieldwise real part of `z`. -/
theorem compLeft_imaginaryPart_I_smul (z : κ → A) :
    LinearMap.compLeft imaginaryPart κ (I • z) = LinearMap.compLeft realPart κ z :=
  funext fun l ↦ imaginaryPart_I_smul (z l)

/-- The fieldwise real part of a self-adjoint field is the field. -/
theorem compLeft_realPart_compLeft_subtype (w : κ → selfAdjoint A) :
    LinearMap.compLeft realPart κ (LinearMap.compLeft (selfAdjoint.submodule ℝ A).subtype κ w) =
      w :=
  funext fun _ ↦ selfAdjoint.realPart_coe

/-- The fieldwise imaginary part of a self-adjoint field vanishes. -/
theorem compLeft_imaginaryPart_compLeft_subtype (w : κ → selfAdjoint A) :
    LinearMap.compLeft imaginaryPart κ
      (LinearMap.compLeft (selfAdjoint.submodule ℝ A).subtype κ w) = 0 :=
  funext fun _ ↦ selfAdjoint.imaginaryPart_coe

/-- **A field is its fieldwise real part plus `i` times its imaginary part**. -/
theorem compLeft_subtype_realPart_add_I_smul (z : κ → A) :
    LinearMap.compLeft (selfAdjoint.submodule ℝ A).subtype κ (LinearMap.compLeft realPart κ z) +
      I • LinearMap.compLeft (selfAdjoint.submodule ℝ A).subtype κ
        (LinearMap.compLeft imaginaryPart κ z) = z :=
  funext fun l ↦ realPart_add_I_smul_imaginaryPart (z l)

end LinearMap
