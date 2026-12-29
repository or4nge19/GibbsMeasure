/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.BoxPoincareSharp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# The Poincaré inequality for `1`-forms on a discrete box, modulo gradients

A `1`-form on the box `ι → Fin n` (`d = #ι` directions, side `n`) with values in a real inner
product space `E` is a family `A : ι → (ι → Fin n) → E`; `A μ x` is its value on the link
`x → x + e μ`, which exists when `x μ + 1 < n` (`boxLinkPart` forgets the other values). The
gradient of a function `f` is `boxGradient f μ x = f (x + e μ) - f x` on the links, and the curl
of `A` on the plaquette at `x` spanned by `μ` then `ν` is
`boxCurl A μ ν x = (A ν (x + e μ) - A ν x) - (A μ (x + e ν) - A μ x)`.

**Theorem** (`exists_sum_norm_boxLinkPart_sub_boxGradient_sq_le`). For every `1`-form `A` and every
set `s` of directions there is a function `f` with

  `∑_{μ ∈ s} ∑_x ‖A μ x - boxGradient f μ x‖² ≤ (n² / 16) ∑_{μ, ν ∈ s} ∑_x ‖boxCurl A μ ν x‖²`

(links only on the left; each plaquette of the directions of `s` counted with both orientations
on the right, `boxCurlEnergy`). For `s = univ` (`exists_sum_norm_sub_boxGradient_sq_le`): the
distance of a `1`-form to the gradients is at most `n² / 8` times the curl energy of its
plaquettes, for every `d`. On a block of side `n` of a lattice of spacing `1 / n` this is
`‖A - ∇ f‖² ≤ C ‖d A‖²` uniformly in `n`: the free `1`-form Laplacian of the block has no small
eigenvalue on the forms orthogonal to the gradients.

**Proof**, by adding the directions one at a time, as for the scalar inequality
`sum_norm_sub_boxPartialMean_sq_le` (constant `n² / 8`), of which it is the `1`-form analogue.
For `s` take the gauge `f` whose residual `r = A - ∇_s f` is orthogonal to all the gradients
along `s` (`exists_boxGradient_orthogonal`, the orthogonal projection of finite-dimensional
spaces); it is the best gauge (`sum_norm_residual_sq_le_of_orthogonal`), so `‖r‖²` is bounded by
the inequality for `s`. For a new direction `ν`, the `ν`-component of the residual
`b = A ν - ∇_ν f` has the gradients along `s`

  `∇_μ b = (d A)_{μν} + r_μ(· + e ν) - r_μ`

(`boxGradient_residual_eq`), and the two last terms are orthogonal to `∇_s b`: `r` is orthogonal
to the gradients of `b` and of `b` shifted by `-e ν`. So `‖∇_s b‖ ≤ ‖(d A)_{·ν}‖`
(`sum_norm_boxGradient_residual_sq_le`). The gauge `f + ψ`, `ψ` the sum along `ν` of the partial
mean `β = P_s b` (constant along `s`, `∇_ν ψ = β`), leaves `r` and replaces `b` by `b - P_s b`,
which the scalar inequality along `s` bounds by `n² / 8 ‖∇_s b‖²`.

## Searches

Mathlib `d13f23b7`: no Poincaré or Friedrichs inequality for discrete forms (searched `Poincar`,
`Friedrichs`, `Gaffney`, `curl`, `Hodge` in `Mathlib/Analysis` and `Mathlib/LinearAlgebra`); the
scalar box inequalities are `GibbsMeasure.Mathlib.Analysis.InnerProductSpace.BoxPoincare` and
`…BoxPoincareSharp`.
-/

@[expose] public section

open Finset Function

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-! ### Links, gradients and curls of the box -/

section Defs

variable [AddCommGroup E]

/-- The values of a `1`-form on the links of the box: `A μ x` on the link `x → x + e μ` when
`x μ + 1 < n`, and `0` at the sites with no such link. -/
def boxLinkPart (A : ι → (ι → Fin n) → E) (μ : ι) (x : ι → Fin n) : E :=
  if (x μ : ℕ) + 1 < n then A μ x else 0

/-- The **gradient** of `f` on the links of the box: `f (x + e μ) - f x` when `x μ + 1 < n`. -/
def boxGradient (f : (ι → Fin n) → E) (μ : ι) (x : ι → Fin n) : E :=
  if h : (x μ : ℕ) + 1 < n then f (update x μ ⟨x μ + 1, h⟩) - f x else 0

/-- The **curl** of a `1`-form on the plaquette at `x` spanned by `μ` then `ν`:
`(A ν (x + e μ) - A ν x) - (A μ (x + e ν) - A μ x)`, and `0` if the plaquette leaves the box. -/
def boxCurl (A : ι → (ι → Fin n) → E) (μ ν : ι) (x : ι → Fin n) : E :=
  if h : (x μ : ℕ) + 1 < n ∧ (x ν : ℕ) + 1 < n then
    (A ν (update x μ ⟨x μ + 1, h.1⟩) - A ν x) - (A μ (update x ν ⟨x ν + 1, h.2⟩) - A μ x)
  else 0

omit [Fintype ι] in
theorem boxGradient_add (f g : (ι → Fin n) → E) (μ : ι) (x : ι → Fin n) :
    boxGradient (f + g) μ x = boxGradient f μ x + boxGradient g μ x := by
  unfold boxGradient
  split_ifs
  · simp only [Pi.add_apply]
    abel
  · simp

omit [Fintype ι] in
theorem boxGradient_sub (f g : (ι → Fin n) → E) (μ : ι) (x : ι → Fin n) :
    boxGradient (f - g) μ x = boxGradient f μ x - boxGradient g μ x := by
  unfold boxGradient
  split_ifs
  · simp only [Pi.sub_apply]
    abel
  · simp

omit [Fintype ι] in
theorem boxGradient_of_not {f : (ι → Fin n) → E} {μ : ι} {x : ι → Fin n}
    (h : ¬ (x μ : ℕ) + 1 < n) : boxGradient f μ x = 0 :=
  dite_eq_right h

omit [Fintype ι] [DecidableEq ι] in
theorem boxLinkPart_of_not {A : ι → (ι → Fin n) → E} {μ : ι} {x : ι → Fin n}
    (h : ¬ (x μ : ℕ) + 1 < n) : boxLinkPart A μ x = 0 :=
  ite_eq_right h

omit [Fintype ι] in
/-- The curl vanishes on the degenerate plaquettes. -/
theorem boxCurl_self (A : ι → (ι → Fin n) → E) (μ : ι) (x : ι → Fin n) :
    boxCurl A μ μ x = 0 := by
  unfold boxCurl
  split_ifs <;> simp

omit [Fintype ι] in
/-- The curl is antisymmetric. -/
theorem boxCurl_swap (A : ι → (ι → Fin n) → E) (μ ν : ι) (x : ι → Fin n) :
    boxCurl A ν μ x = -boxCurl A μ ν x := by
  unfold boxCurl
  by_cases h : (x μ : ℕ) + 1 < n ∧ (x ν : ℕ) + 1 < n
  · rw [dite_eq_left ⟨h.2, h.1⟩, dite_eq_left h]
    abel
  · rw [dite_eq_right fun h' ↦ h ⟨h'.2, h'.1⟩, dite_eq_right h, neg_zero]

end Defs

/-! ### Shifting one coordinate by one -/

section Shift

/-- The site `x - e ν` (the coordinate `ν` lowered by one, and unchanged at `0`). -/
def boxPred (ν : ι) (x : ι → Fin n) : ι → Fin n :=
  update x ν ⟨(x ν : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) (x ν).2⟩

omit [Fintype ι] in
theorem boxPred_update_succ {ν : ι} {x : ι → Fin n} (h : (x ν : ℕ) + 1 < n) :
    boxPred ν (update x ν ⟨x ν + 1, h⟩) = x := by
  funext j
  by_cases hj : j = ν
  · subst hj
    simp [boxPred]
  · simp [boxPred, hj]

omit [Fintype ι] in
theorem update_succ_boxPred {ν : ι} {y : ι → Fin n} (h : 0 < (y ν : ℕ)) :
    update (boxPred ν y) ν ⟨(boxPred ν y ν : ℕ) + 1,
      by simp only [boxPred, update_self]; omega⟩ = y := by
  funext j
  by_cases hj : j = ν
  · subst hj
    simp only [boxPred, update_self, Fin.ext_iff]
    omega
  · simp [boxPred, hj]

omit [Fintype ι] in
theorem boxPred_update_of_ne {ν μ : ι} (h : μ ≠ ν) (x : ι → Fin n) (a : Fin n) :
    boxPred ν (update x μ a) = update (boxPred ν x) μ a := by
  simp only [boxPred, update_of_ne (Ne.symm h)]
  exact update_comm h _ _ _

/-- **Reindexing by the shift `x ↦ x + e ν`**: the sites with a successor along `ν` correspond to
the sites with a predecessor. -/
theorem sum_dite_update_succ {M : Type*} [AddCommMonoid M] (ν : ι)
    (F : (ι → Fin n) → M) :
    ∑ x, (if h : (x ν : ℕ) + 1 < n then F (update x ν ⟨x ν + 1, h⟩) else 0) =
      ∑ y, if 0 < (y ν : ℕ) then F y else 0 := by
  rw [← sum_filter, ← sum_filter_add_sum_filter_not univ (fun x : ι → Fin n ↦ (x ν : ℕ) + 1 < n)]
  rw [sum_eq_zero (s := univ.filter fun x : ι → Fin n ↦ ¬ (x ν : ℕ) + 1 < n)
    (fun x hx ↦ dite_eq_right (mem_filter.1 hx).2), add_zero]
  refine sum_bij' (fun x hx ↦ update x ν ⟨x ν + 1, (mem_filter.1 hx).2⟩)
    (fun y _ ↦ boxPred ν y) (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun x hx ↦ ?_) (fun y hy ↦ ?_)
    (fun x hx ↦ ?_)
  · simp
  · have hy' := (mem_filter.1 hy).2
    simp only [mem_filter, mem_univ, true_and, boxPred, update_self]
    omega
  · exact boxPred_update_succ _
  · have hy' := (mem_filter.1 hy).2
    exact update_succ_boxPred hy'
  · rw [dite_eq_left (mem_filter.1 hx).2]

end Shift

/-! ### The inequality -/

section Inner

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **curl energy** of a `1`-form over the directions of `s`: the plaquettes spanned by two
directions of `s`, each with both orientations. -/
noncomputable def boxCurlEnergy (s : Finset ι) (A : ι → (ι → Fin n) → E) : ℝ :=
  ∑ μ ∈ s, ∑ ν ∈ s, ∑ x, ‖boxCurl A μ ν x‖ ^ 2

omit [InnerProductSpace ℝ E] in
theorem boxCurlEnergy_nonneg (s : Finset ι) (A : ι → (ι → Fin n) → E) :
    0 ≤ boxCurlEnergy s A :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity

omit [InnerProductSpace ℝ E] in
/-- Adding a direction `ν ∉ s` adds the plaquettes spanned by `ν` and a direction of `s`, with
both orientations. -/
theorem boxCurlEnergy_insert {s : Finset ι} {ν : ι} (hν : ν ∉ s) (A : ι → (ι → Fin n) → E) :
    boxCurlEnergy (insert ν s) A =
      boxCurlEnergy s A + 2 * ∑ μ ∈ s, ∑ x, ‖boxCurl A μ ν x‖ ^ 2 := by
  have hswap : ∀ μ x, ‖boxCurl A ν μ x‖ = ‖boxCurl A μ ν x‖ := fun μ x ↦ by
    rw [boxCurl_swap, norm_neg]
  simp only [boxCurlEnergy, sum_insert hν, boxCurl_self, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, zero_add, hswap,
    sum_add_distrib]
  ring

omit [InnerProductSpace ℝ E] in
/-- The energy along `μ` is the squared norm of the gradient along `μ`. -/
theorem boxEnergy_eq_sum_norm_boxGradient_sq (μ : ι) (f : (ι → Fin n) → E) :
    boxEnergy μ f = ∑ x, ‖boxGradient f μ x‖ ^ 2 := by
  unfold boxEnergy boxGradient
  refine sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> simp

/-- **The best gauge**: there is `f` whose residual `A - ∇_s f` on the links of the directions of
`s` is orthogonal to the gradients along `s` of all functions. -/
theorem exists_boxGradient_orthogonal [FiniteDimensional ℝ E] (s : Finset ι)
    (A : ι → (ι → Fin n) → E) :
    ∃ f : (ι → Fin n) → E, ∀ g : (ι → Fin n) → E,
      ∑ μ ∈ s, ∑ x, inner ℝ (boxLinkPart A μ x - boxGradient f μ x) (boxGradient g μ x) = 0 := by
  let G : ((ι → Fin n) → E) →ₗ[ℝ] (ι × (ι → Fin n) → E) :=
    { toFun := fun f p ↦ if p.1 ∈ s then boxGradient f p.1 p.2 else 0
      map_add' := fun f g ↦ by
        funext p
        simp only [Pi.add_apply, boxGradient_add]
        split_ifs <;> simp
      map_smul' := fun c f ↦ by
        funext p
        simp only [Pi.smul_apply, RingHom.id_apply]
        split_ifs
        · unfold boxGradient
          split_ifs
          · simp only [Pi.smul_apply, smul_sub]
          · simp
        · simp }
  let T : ((ι → Fin n) → E) →ₗ[ℝ] PiLp 2 (fun _ : ι × (ι → Fin n) ↦ E) :=
    (WithLp.linearEquiv 2 ℝ (ι × (ι → Fin n) → E)).symm.toLinearMap ∘ₗ G
  have hT : ∀ f p, (T f).ofLp p = if p.1 ∈ s then boxGradient f p.1 p.2 else 0 :=
    fun _ _ ↦ rfl
  let K := LinearMap.range T
  have hK : IsComplete (K : Set (PiLp 2 (fun _ : ι × (ι → Fin n) ↦ E))) :=
    Submodule.isComplete_of_finiteDimensional K
  let u : PiLp 2 (fun _ : ι × (ι → Fin n) ↦ E) :=
    WithLp.toLp 2 fun p ↦ if p.1 ∈ s then boxLinkPart A p.1 p.2 else 0
  have hu : ∀ p, u.ofLp p = if p.1 ∈ s then boxLinkPart A p.1 p.2 else 0 := fun _ ↦ rfl
  obtain ⟨v, hvK, hv⟩ := K.exists_norm_eq_iInf_of_complete_subspace hK u
  have horth := (Submodule.norm_eq_iInf_iff_real_inner_eq_zero K hvK).1 hv
  obtain ⟨f, rfl⟩ := hvK
  refine ⟨f, fun g ↦ ?_⟩
  have h := horth (T g) ⟨g, rfl⟩
  rw [PiLp.inner_apply, Fintype.sum_prod_type] at h
  rw [← h]
  refine (sum_congr rfl fun μ hμ ↦ sum_congr rfl fun x _ ↦ ?_).trans
    (sum_subset (subset_univ s) fun μ _ hμ ↦ sum_eq_zero fun x _ ↦ ?_)
  · simp only [WithLp.ofLp_sub, Pi.sub_apply, hT, hu, ite_eq_left hμ]
  · simp only [WithLp.ofLp_sub, Pi.sub_apply, hT, hu, ite_eq_right hμ, sub_zero, inner_zero_left]

/-- **The orthogonal residual is the smallest**: if `A - ∇_s f` is orthogonal to the gradients
along `s`, then `∑_{μ ∈ s} ‖A μ - ∇_μ f‖² ≤ ∑_{μ ∈ s} ‖A μ - ∇_μ g‖²` for every `g`. -/
theorem sum_norm_residual_sq_le_of_orthogonal {s : Finset ι} {A : ι → (ι → Fin n) → E}
    {f : (ι → Fin n) → E}
    (hf : ∀ g : (ι → Fin n) → E,
      ∑ μ ∈ s, ∑ x, inner ℝ (boxLinkPart A μ x - boxGradient f μ x) (boxGradient g μ x) = 0)
    (g : (ι → Fin n) → E) :
    ∑ μ ∈ s, ∑ x, ‖boxLinkPart A μ x - boxGradient f μ x‖ ^ 2 ≤
      ∑ μ ∈ s, ∑ x, ‖boxLinkPart A μ x - boxGradient g μ x‖ ^ 2 := by
  have he : ∀ μ x, boxLinkPart A μ x - boxGradient g μ x =
      (boxLinkPart A μ x - boxGradient f μ x) + boxGradient (f - g) μ x := fun μ x ↦ by
    rw [boxGradient_sub]
    abel
  have h0 := hf (f - g)
  have hsq : ∀ μ x, ‖boxLinkPart A μ x - boxGradient g μ x‖ ^ 2 =
      ‖boxLinkPart A μ x - boxGradient f μ x‖ ^ 2 + ‖boxGradient (f - g) μ x‖ ^ 2 +
        2 * inner ℝ (boxLinkPart A μ x - boxGradient f μ x) (boxGradient (f - g) μ x) :=
    fun μ x ↦ by
      rw [he, norm_add_sq_real]
      ring
  simp only [hsq, sum_add_distrib, ← mul_sum, h0, mul_zero, add_zero]
  have : 0 ≤ ∑ μ ∈ s, ∑ x, ‖boxGradient (f - g) μ x‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity
  linarith

omit [Fintype ι] [InnerProductSpace ℝ E] in
/-- **The gradient of the `ν`-residual along `μ ≠ ν`** is the curl plus the difference of the
`μ`-residuals across the link `x → x + e ν`:
`∇_μ b = (d A)_{μν} + r_μ(· + e ν) - r_μ` with `r = A - ∇ f`, `b = A ν - ∇_ν f`. -/
theorem boxGradient_residual_eq (A : ι → (ι → Fin n) → E) (f : (ι → Fin n) → E) {μ ν : ι}
    (hμν : μ ≠ ν) (x : ι → Fin n) :
    boxGradient (fun y ↦ boxLinkPart A ν y - boxGradient f ν y) μ x =
      boxCurl A μ ν x +
        (if h : (x μ : ℕ) + 1 < n ∧ (x ν : ℕ) + 1 < n then
          (boxLinkPart A μ (update x ν ⟨x ν + 1, h.2⟩) -
            boxGradient f μ (update x ν ⟨x ν + 1, h.2⟩)) -
              (boxLinkPart A μ x - boxGradient f μ x) else 0) := by
  have hνμ := Ne.symm hμν
  by_cases h : (x μ : ℕ) + 1 < n ∧ (x ν : ℕ) + 1 < n
  · obtain ⟨h1, h2⟩ := h
    rw [dite_eq_left ⟨h1, h2⟩]
    have hxμν : (update x μ ⟨x μ + 1, h1⟩ ν : ℕ) + 1 < n := by
      rw [update_of_ne hνμ]
      exact h2
    have hxνμ : (update x ν ⟨x ν + 1, h2⟩ μ : ℕ) + 1 < n := by
      rw [update_of_ne hμν]
      exact h1
    have hc : update (update x μ ⟨x μ + 1, h1⟩) ν
        ⟨update x μ ⟨x μ + 1, h1⟩ ν + 1, hxμν⟩ =
        update (update x ν ⟨x ν + 1, h2⟩) μ ⟨update x ν ⟨x ν + 1, h2⟩ μ + 1, hxνμ⟩ := by
      simp only [update_of_ne hνμ, update_of_ne hμν]
      exact update_comm hμν _ _ _
    simp only [boxGradient, boxLinkPart, boxCurl, dite_eq_left h1, dite_eq_left h2,
      dite_eq_left (And.intro h1 h2), ite_eq_left h1, ite_eq_left h2, ite_eq_left hxμν,
      ite_eq_left hxνμ, dite_eq_left hxμν, dite_eq_left hxνμ, hc]
    abel
  · rw [dite_eq_right h]
    simp only [boxCurl, dite_eq_right h, add_zero]
    unfold boxGradient
    split_ifs with h1
    · have h2 : ¬ (x ν : ℕ) + 1 < n := fun h2 ↦ h ⟨h1, h2⟩
      have h2' : ¬ (update x μ ⟨x μ + 1, h1⟩ ν : ℕ) + 1 < n := by
        rw [update_of_ne hνμ]
        exact h2
      simp [boxLinkPart, h2, h2']
    · rfl

/-- **The `ν`-residual has small gradients along `s`**: if `ν ∉ s` and the residual
`r = A - ∇_s f` is orthogonal to the gradients along `s`, the gradients along `s` of
`b = A ν - ∇_ν f` are at most the curls of the plaquettes spanned by `s` and `ν`. -/
theorem sum_norm_boxGradient_residual_sq_le {s : Finset ι} {ν : ι} (hν : ν ∉ s)
    {A : ι → (ι → Fin n) → E} {f : (ι → Fin n) → E}
    (hf : ∀ g : (ι → Fin n) → E,
      ∑ μ ∈ s, ∑ x, inner ℝ (boxLinkPart A μ x - boxGradient f μ x) (boxGradient g μ x) = 0) :
    ∑ μ ∈ s, ∑ x, ‖boxGradient (fun y ↦ boxLinkPart A ν y - boxGradient f ν y) μ x‖ ^ 2 ≤
      ∑ μ ∈ s, ∑ x, ‖boxCurl A μ ν x‖ ^ 2 := by
  set b : (ι → Fin n) → E := fun y ↦ boxLinkPart A ν y - boxGradient f ν y with hb
  set r : ι → (ι → Fin n) → E := fun μ y ↦ boxLinkPart A μ y - boxGradient f μ y with hr
  set g : ι → (ι → Fin n) → E := fun μ x ↦ boxGradient b μ x with hg
  -- `b` shifted by `-e ν`
  set b' : (ι → Fin n) → E := fun y ↦ if 0 < (y ν : ℕ) then b (boxPred ν y) else 0 with hb'
  have hgb' : ∀ μ ∈ s, ∀ y, boxGradient b' μ y =
      if 0 < (y ν : ℕ) then g μ (boxPred ν y) else 0 := by
    intro μ hμ y
    have hμν : μ ≠ ν := fun h ↦ hν (h ▸ hμ)
    have hpμ : boxPred ν y μ = y μ := by simp [boxPred, update_of_ne hμν]
    by_cases h1 : (y μ : ℕ) + 1 < n
    · have hyν : update y μ ⟨y μ + 1, h1⟩ ν = y ν := update_of_ne (Ne.symm hμν) _ _
      have h1' : (boxPred ν y μ : ℕ) + 1 < n := by rw [hpμ]; exact h1
      have hfin : (⟨y μ + 1, h1⟩ : Fin n) = ⟨boxPred ν y μ + 1, h1'⟩ := Fin.ext (by simp [hpμ])
      rw [boxGradient, dite_eq_left h1]
      simp only [hb', hyν]
      by_cases h0 : 0 < (y ν : ℕ)
      · rw [ite_eq_left h0, ite_eq_left h0, ite_eq_left h0, hg]
        simp only [boxGradient, dite_eq_left h1', boxPred_update_of_ne hμν, hfin]
      · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h0, sub_zero]
    · rw [boxGradient_of_not h1]
      by_cases h0 : 0 < (y ν : ℕ)
      · rw [ite_eq_left h0, hg]
        exact (boxGradient_of_not (by rw [hpμ]; exact h1)).symm
      · rw [ite_eq_right h0]
  -- the decomposition of `g`
  have hdec : ∀ μ ∈ s, ∀ x, g μ x = boxCurl A μ ν x +
      ((if h : (x ν : ℕ) + 1 < n then
          (if (x μ : ℕ) + 1 < n then r μ (update x ν ⟨x ν + 1, h⟩) else 0) else 0) -
        (if (x μ : ℕ) + 1 < n ∧ (x ν : ℕ) + 1 < n then r μ x else 0)) := by
    intro μ hμ x
    have hμν : μ ≠ ν := fun h ↦ hν (h ▸ hμ)
    change boxGradient (fun y ↦ boxLinkPart A ν y - boxGradient f ν y) μ x = _
    rw [boxGradient_residual_eq A f hμν x]
    congr 1
    by_cases h : (x μ : ℕ) + 1 < n ∧ (x ν : ℕ) + 1 < n
    · rw [dite_eq_left h, dite_eq_left h.2, ite_eq_left h.1, ite_eq_left h]
    · rw [dite_eq_right h, ite_eq_right h]
      by_cases h2 : (x ν : ℕ) + 1 < n
      · rw [dite_eq_left h2, ite_eq_right fun h1 ↦ h ⟨h1, h2⟩, sub_zero]
      · rw [dite_eq_right h2, sub_zero]
  -- the support of `g`
  have hsupp : ∀ μ ∈ s, ∀ x, ¬ ((x μ : ℕ) + 1 < n ∧ (x ν : ℕ) + 1 < n) → g μ x = 0 := by
    intro μ hμ x h
    rw [hdec μ hμ x]
    simp only [boxCurl, dite_eq_right h, ite_eq_right h, zero_add, sub_zero]
    split_ifs with h2 h1
    · exact absurd ⟨h1, h2⟩ h
    · rfl
    · rfl
  -- orthogonality to `r μ x`
  have hA : ∑ μ ∈ s, ∑ x, inner ℝ (g μ x)
      (if (x μ : ℕ) + 1 < n ∧ (x ν : ℕ) + 1 < n then r μ x else 0) = 0 := by
    have h := hf b
    rw [← h]
    refine sum_congr rfl fun μ hμ ↦ sum_congr rfl fun x _ ↦ ?_
    split_ifs with h1
    · exact real_inner_comm _ _
    · have h0 : boxGradient b μ x = 0 := hsupp μ hμ x h1
      rw [h0, inner_zero_right, inner_zero_right]
  -- orthogonality to `r μ (x + e ν)`
  have hB : ∑ μ ∈ s, ∑ x, inner ℝ (g μ x)
      (if h : (x ν : ℕ) + 1 < n then
        (if (x μ : ℕ) + 1 < n then r μ (update x ν ⟨x ν + 1, h⟩) else 0) else 0) = 0 := by
    have h := hf b'
    rw [← h]
    refine sum_congr rfl fun μ hμ ↦ ?_
    have hμν : μ ≠ ν := fun h ↦ hν (h ▸ hμ)
    have hstep : ∀ x, inner ℝ (g μ x)
        (if h : (x ν : ℕ) + 1 < n then
          (if (x μ : ℕ) + 1 < n then r μ (update x ν ⟨x ν + 1, h⟩) else 0) else 0) =
        if h : (x ν : ℕ) + 1 < n then
          inner ℝ (r μ (update x ν ⟨x ν + 1, h⟩))
            (g μ (boxPred ν (update x ν ⟨x ν + 1, h⟩))) else 0 := by
      intro x
      by_cases h2 : (x ν : ℕ) + 1 < n
      · rw [dite_eq_left h2, dite_eq_left h2, boxPred_update_succ h2]
        by_cases h1 : (x μ : ℕ) + 1 < n
        · rw [ite_eq_left h1, real_inner_comm]
        · rw [ite_eq_right h1, hsupp μ hμ x fun h ↦ h1 h.1, inner_zero_left, inner_zero_right]
      · rw [dite_eq_right h2, dite_eq_right h2, inner_zero_right]
    simp only [hstep]
    rw [sum_dite_update_succ ν (fun y ↦ inner ℝ (r μ y) (g μ (boxPred ν y)))]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [hgb' μ hμ y]
    by_cases h0 : 0 < (y ν : ℕ)
    · rw [ite_eq_left h0, ite_eq_left h0]
    · rw [ite_eq_right h0, ite_eq_right h0, inner_zero_right]
  -- `‖g‖² = ⟨g, curl⟩`
  have hgg : ∑ μ ∈ s, ∑ x, ‖g μ x‖ ^ 2 = ∑ μ ∈ s, ∑ x, inner ℝ (g μ x) (boxCurl A μ ν x) := by
    have : ∀ μ ∈ s, ∀ x, ‖g μ x‖ ^ 2 = inner ℝ (g μ x) (boxCurl A μ ν x) +
        (inner ℝ (g μ x) (if h : (x ν : ℕ) + 1 < n then
          (if (x μ : ℕ) + 1 < n then r μ (update x ν ⟨x ν + 1, h⟩) else 0) else 0) -
         inner ℝ (g μ x)
          (if (x μ : ℕ) + 1 < n ∧ (x ν : ℕ) + 1 < n then r μ x else 0)) := by
      intro μ hμ x
      rw [← inner_sub_right, ← inner_add_right, ← hdec μ hμ x, real_inner_self_eq_norm_sq]
    rw [sum_congr rfl fun μ hμ ↦ sum_congr rfl fun x _ ↦ this μ hμ x]
    simp only [sum_add_distrib, sum_sub_distrib, hA, hB, sub_zero, add_zero]
  -- conclude by `⟨g, c⟩ ≤ (‖g‖² + ‖c‖²) / 2`
  have hle : ∀ μ x, inner ℝ (g μ x) (boxCurl A μ ν x) ≤
      (‖g μ x‖ ^ 2 + ‖boxCurl A μ ν x‖ ^ 2) / 2 := fun μ x ↦ by
    have h1 := real_inner_le_norm (g μ x) (boxCurl A μ ν x)
    nlinarith [sq_nonneg (‖g μ x‖ - ‖boxCurl A μ ν x‖)]
  have hsum := sum_le_sum fun μ (_ : μ ∈ s) ↦ sum_le_sum fun x (_ : x ∈ univ) ↦ hle μ x
  rw [← hgg] at hsum
  simp only [← sum_div, sum_add_distrib] at hsum
  change ∑ μ ∈ s, ∑ x, ‖g μ x‖ ^ 2 ≤ _
  linarith

/-- **The Poincaré inequality for `1`-forms over the directions of `s`**: for every `1`-form `A`
there is `f` with
`∑_{μ ∈ s} ∑_x ‖A μ x - ∇_μ f x‖² ≤ (n² / 16) ∑_{μ, ν ∈ s} ∑_x ‖(d A)_{μν} x‖²` (links only on
the left). -/
theorem exists_sum_norm_boxLinkPart_sub_boxGradient_sq_le [NeZero n] [FiniteDimensional ℝ E]
    (s : Finset ι) (A : ι → (ι → Fin n) → E) :
    ∃ f : (ι → Fin n) → E, ∑ μ ∈ s, ∑ x, ‖boxLinkPart A μ x - boxGradient f μ x‖ ^ 2 ≤
      n ^ 2 / 16 * boxCurlEnergy s A := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [boxCurlEnergy]⟩
  | insert ν s hν ih =>
    obtain ⟨f₀, hf₀⟩ := ih
    obtain ⟨f, hf⟩ := exists_boxGradient_orthogonal s A
    have hr := (sum_norm_residual_sq_le_of_orthogonal hf f₀).trans hf₀
    set b : (ι → Fin n) → E := fun y ↦ boxLinkPart A ν y - boxGradient f ν y with hb
    set β := boxPartialMean s b with hβ
    set ψ : (ι → Fin n) → E := fun x ↦ ∑ t ∈ Iio (x ν), β (update x ν t) with hψ
    -- `ψ` is constant along the directions of `s`
    have hψs : ∀ μ ∈ s, ∀ x, boxGradient ψ μ x = 0 := by
      intro μ hμ x
      have hμν : μ ≠ ν := fun h ↦ hν (h ▸ hμ)
      unfold boxGradient
      split_ifs with h
      · rw [sub_eq_zero]
        simp only [hψ, update_of_ne (Ne.symm hμν)]
        refine sum_congr rfl fun t _ ↦ ?_
        rw [update_comm hμν, hβ, boxPartialMean_update_of_mem hμ]
      · rfl
    -- `∇_ν ψ = β` on the links
    have hψν : ∀ x, (x ν : ℕ) + 1 < n → boxGradient ψ ν x = β x := by
      intro x h
      rw [boxGradient, dite_eq_left h]
      simp only [hψ, update_self, update_idem]
      have hI : Iio (⟨x ν + 1, h⟩ : Fin n) = cons (x ν) (Iio (x ν)) (by simp) := by
        ext t
        simp only [mem_Iio, mem_cons, Fin.lt_def, Fin.ext_iff]
        omega
      rw [hI, sum_cons, update_eq_self, add_sub_cancel_right]
    refine ⟨f + ψ, ?_⟩
    rw [sum_insert hν, boxCurlEnergy_insert hν]
    -- the directions of `s`
    have hs : ∑ μ ∈ s, ∑ x, ‖boxLinkPart A μ x - boxGradient (f + ψ) μ x‖ ^ 2 =
        ∑ μ ∈ s, ∑ x, ‖boxLinkPart A μ x - boxGradient f μ x‖ ^ 2 := by
      refine sum_congr rfl fun μ hμ ↦ sum_congr rfl fun x _ ↦ ?_
      rw [boxGradient_add, hψs μ hμ x, add_zero]
    -- the direction `ν`
    have hν' : ∑ x, ‖boxLinkPart A ν x - boxGradient (f + ψ) ν x‖ ^ 2 ≤
        ∑ x, ‖b x - β x‖ ^ 2 := by
      refine sum_le_sum fun x _ ↦ ?_
      by_cases h : (x ν : ℕ) + 1 < n
      · rw [boxGradient_add, hψν x h, hb, sub_add_eq_sub_sub]
      · rw [boxLinkPart_of_not h, boxGradient_of_not h, sub_zero, norm_zero]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
    have hP := sum_norm_sub_boxPartialMean_sq_le s b
    have hG := sum_norm_boxGradient_residual_sq_le hν hf
    simp only [boxEnergy_eq_sum_norm_boxGradient_sq] at hP
    have hn : (0 : ℝ) ≤ n ^ 2 / 8 := by positivity
    have := mul_le_mul_of_nonneg_left hG hn
    rw [hs]
    nlinarith

/-- **The Poincaré inequality for `1`-forms on a box**: the distance of a `1`-form to the
gradients is at most `n² / 8` times the curl energy of its plaquettes,
`∑_μ ∑_x ‖A μ x - ∇_μ f x‖² ≤ (n² / 16) ∑_{μ, ν} ∑_x ‖(d A)_{μν} x‖²` (links only on the left,
each plaquette counted with both orientations on the right), for every number of directions. -/
theorem exists_sum_norm_sub_boxGradient_sq_le [NeZero n] [FiniteDimensional ℝ E]
    (A : ι → (ι → Fin n) → E) :
    ∃ f : (ι → Fin n) → E, ∑ μ, ∑ x, ‖boxLinkPart A μ x - boxGradient f μ x‖ ^ 2 ≤
      n ^ 2 / 16 * boxCurlEnergy univ A :=
  exists_sum_norm_boxLinkPart_sub_boxGradient_sq_le univ A

end Inner
