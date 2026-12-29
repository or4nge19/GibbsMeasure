/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.BlochNorm

/-!
# Momentum blocks of matrices on the discrete torus and cyclic trace bounds

For a matrix `A` on the fields of the torus `(ℤ/M)^ι` with fibres `m`, `m'`, its **momentum
blocks** are `Â(p, q) = M^{-d} ∑_{x, y} \bar e_p(x) A (x, ·) (y, ·) e_q(y)`
(`Matrix.momentumBlock`), the matrix of `A` in the normalized Bloch waves `M^{-d/2} e_p ⊗ δ_i`,
`d = |ι|`.

* `Matrix.momentumBlock_mul`: `(A B)^(p, q) = ∑_r Â(p, r) B̂(r, q)`, and
  `Matrix.sum_trace_momentumBlock`: `∑_p tr Â(p, p) = tr A`. Both come from the completeness of the
  characters, `(Matrix.blochTransform)ᴴ 𝓕 = M^d` (`Matrix.conjTranspose_blochTransform_mul_self`).
* `Matrix.IsTorusInvariant.momentumBlock_eq`: a torus-invariant matrix is block diagonal, with its
  Bloch symbols (`Matrix.blochSymbol`) as blocks; `Matrix.momentumBlock_diagonal`: a fibrewise
  multiplication `v` has the blocks `diag(M^{-d} v̂(p - q))`, its Fourier coefficients
  (`Matrix.blochCoeff`) at the momentum difference. Hence the blocks of `G diag(v) K` for
  torus-invariant `G`, `K` (`Matrix.momentumBlock_mul_diagonal_mul`).
* For the `L²` operator norm (with `‖T̂_p‖ ≤ ‖T‖`,
  `Matrix.IsTorusInvariant.l2_opNorm_blochSymbol_le` of `BlochNorm`):
  `Matrix.norm_momentumBlock_mul_le` (`‖(A B)^(p, q)‖ ≤ ∑_r ‖Â(p, r)‖ ‖B̂(r, q)‖`) and
  `Matrix.norm_trace_le_card_mul_sum_norm_momentumBlock` (`|tr A| ≤ |m| ∑_p ‖Â(p, p)‖`);
  `Matrix.trace_submatrix_equiv_self`: relabeling preserves the trace.
* **The cyclic trace bounds** ([PR1] eq:response-cyclic-contact): if the blocks of each factor are
  dominated by `r(p) f_i(p - q)`, then for one, two and three factors
  `|tr A| ≤ |m| (∑_p r(p)) F₁`, `|tr AB| ≤ |m| (∑_p r(p)²) ∑_k f₁(k) f₂(-k)`
  (`≤ |m| (∑_p r(p)²) ‖f₁‖₁ ‖f₂‖_∞`) and
  `|tr ABC| ≤ |m| (∑_p r(p)³) ‖f₁‖₁ ‖f₂‖₁ ‖f₃‖_∞`
  (`Matrix.norm_trace_le_of_norm_momentumBlock_le`,
  `Matrix.norm_trace_mul_le_sum_of_norm_momentumBlock_le`,
  `Matrix.norm_trace_mul_le_of_norm_momentumBlock_le`,
  `Matrix.norm_trace_mul_mul_le_of_norm_momentumBlock_le`): the arithmetic–geometric mean
  inequality puts the product of the `l` translates of `r` into `∑_p r(p)^l`, and the sums over
  the momentum differences factor (`Finset.sum_sum_mul_apply_sub_left`, …).

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), §3.2, eq:response-cyclic-contact.
-/

@[expose] public section

open Finset ZMod

/-! ### Sums of translates over a finite group -/

namespace Finset

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `∑_p ∑_q a(p) f(p - q) = (∑ a) (∑ f)`. -/
theorem sum_sum_mul_apply_sub_left (a f : G → ℝ) :
    ∑ p, ∑ q, a p * f (p - q) = (∑ p, a p) * ∑ k, f k := by
  rw [sum_mul]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.subLeft p) f

/-- `∑_p ∑_q a(q) f(p - q) = (∑ a) (∑ f)`. -/
theorem sum_sum_mul_apply_sub_right (a f : G → ℝ) :
    ∑ p, ∑ q, a q * f (p - q) = (∑ q, a q) * ∑ k, f k := by
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [← mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.subRight q) f

/-- `∑_{p,q,s} a(p) f(p - q) g(q - s) = (∑ a) (∑ f) (∑ g)`. -/
theorem sum_sum_sum_mul_apply_sub_left (a f g : G → ℝ) :
    ∑ p, ∑ q, ∑ s, a p * f (p - q) * g (q - s) = (∑ p, a p) * (∑ k, f k) * ∑ k, g k := by
  have hg : ∀ q, ∑ s, g (q - s) = ∑ k, g k := fun q ↦ Equiv.sum_comp (Equiv.subLeft q) g
  calc ∑ p, ∑ q, ∑ s, a p * f (p - q) * g (q - s)
      = ∑ p, ∑ q, a p * f (p - q) * ∑ k, g k :=
        sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ by rw [← hg q, mul_sum]
    _ = _ := by rw [← sum_sum_mul_apply_sub_left, sum_mul]; simp only [sum_mul]

/-- `∑_{p,q,s} a(q) f(p - q) g(q - s) = (∑ a) (∑ f) (∑ g)`. -/
theorem sum_sum_sum_mul_apply_sub_mid (a f g : G → ℝ) :
    ∑ p, ∑ q, ∑ s, a q * f (p - q) * g (q - s) = (∑ p, a p) * (∑ k, f k) * ∑ k, g k := by
  have hg : ∀ q, ∑ s, g (q - s) = ∑ k, g k := fun q ↦ Equiv.sum_comp (Equiv.subLeft q) g
  calc ∑ p, ∑ q, ∑ s, a q * f (p - q) * g (q - s)
      = ∑ p, ∑ q, a q * f (p - q) * ∑ k, g k :=
        sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ by rw [← hg q, mul_sum]
    _ = _ := by rw [← sum_sum_mul_apply_sub_right, sum_mul]; simp only [sum_mul]

/-- `∑_{p,q,s} a(s) f(p - q) g(q - s) = (∑ a) (∑ f) (∑ g)`. -/
theorem sum_sum_sum_mul_apply_sub_right (a f g : G → ℝ) :
    ∑ p, ∑ q, ∑ s, a s * f (p - q) * g (q - s) = (∑ p, a p) * (∑ k, f k) * ∑ k, g k := by
  calc ∑ p, ∑ q, ∑ s, a s * f (p - q) * g (q - s)
      = ∑ p, ∑ q, (∑ s, a s * g (q - s)) * f (p - q) :=
        sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ by
          rw [sum_mul]; exact sum_congr rfl fun s _ ↦ by ring
    _ = (∑ q, ∑ s, a s * g (q - s)) * ∑ k, f k := sum_sum_mul_apply_sub_right _ f
    _ = _ := by rw [sum_sum_mul_apply_sub_right]; ring

/-- **The two-term cyclic sum**: for `r, f, g ≥ 0` and `g ≤ C`,
`∑_{p,q} r(p) f(p - q) r(q) g(q - p) ≤ (∑ r²) (∑ f) C`. -/
theorem sum_sum_cyclic_two_le {r f g : G → ℝ} {C : ℝ} (hr : ∀ p, 0 ≤ r p) (hf : ∀ k, 0 ≤ f k)
    (hgC : ∀ k, g k ≤ C) (hg : ∀ k, 0 ≤ g k) :
    ∑ p, ∑ q, r p * f (p - q) * (r q * g (q - p)) ≤ (∑ p, r p ^ 2) * (∑ k, f k) * C := by
  have hC : 0 ≤ C := (hg 0).trans (hgC 0)
  calc ∑ p, ∑ q, r p * f (p - q) * (r q * g (q - p))
      ≤ ∑ p, ∑ q, C / 2 * (r p ^ 2 * f (p - q) + r q ^ 2 * f (p - q)) := by
        refine sum_le_sum fun p _ ↦ sum_le_sum fun q _ ↦ ?_
        have h1 : r p * f (p - q) * (r q * g (q - p)) ≤ r p * r q * f (p - q) * C := by
          have e : r p * f (p - q) * (r q * g (q - p)) = r p * r q * f (p - q) * g (q - p) := by
            ring
          rw [e]
          exact mul_le_mul_of_nonneg_left (hgC _) (mul_nonneg (mul_nonneg (hr p) (hr q)) (hf _))
        have h2 : r p * r q ≤ (r p ^ 2 + r q ^ 2) / 2 := by nlinarith [sq_nonneg (r p - r q)]
        have e2 : C / 2 * (r p ^ 2 * f (p - q) + r q ^ 2 * f (p - q)) =
            (r p ^ 2 + r q ^ 2) / 2 * f (p - q) * C := by ring
        rw [e2]
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (hf _)) hC)
    _ = C / 2 * ((∑ p, ∑ q, r p ^ 2 * f (p - q)) + ∑ p, ∑ q, r q ^ 2 * f (p - q)) := by
        simp only [mul_sum, sum_add_distrib, mul_add]
    _ = _ := by
        rw [sum_sum_mul_apply_sub_left, sum_sum_mul_apply_sub_right]
        ring

/-- **The two-term cyclic sum, momentum-difference form**: for `r, f, g ≥ 0`,
`∑_{p,q} r(p) f(p - q) r(q) g(q - p) ≤ (∑ r²) ∑_k f(k) g(-k)`. -/
theorem sum_sum_cyclic_two_le_sum {r f g : G → ℝ} (hr : ∀ p, 0 ≤ r p) (hf : ∀ k, 0 ≤ f k)
    (hg : ∀ k, 0 ≤ g k) :
    ∑ p, ∑ q, r p * f (p - q) * (r q * g (q - p)) ≤ (∑ p, r p ^ 2) * ∑ k, f k * g (-k) := by
  set F : G → ℝ := fun k ↦ f k * g (-k)
  have hF : ∀ p q, f (p - q) * g (q - p) = F (p - q) := fun p q ↦ by simp only [F, neg_sub]
  calc ∑ p, ∑ q, r p * f (p - q) * (r q * g (q - p))
      ≤ ∑ p, ∑ q, (r p ^ 2 * F (p - q) + r q ^ 2 * F (p - q)) / 2 := by
        refine sum_le_sum fun p _ ↦ sum_le_sum fun q _ ↦ ?_
        have hFpq : 0 ≤ F (p - q) := mul_nonneg (hf _) (hg _)
        have e : r p * f (p - q) * (r q * g (q - p)) = r p * r q * F (p - q) := by
          rw [← hF]; ring
        rw [e]
        nlinarith [mul_nonneg hFpq (sq_nonneg (r p - r q))]
    _ = ((∑ p, ∑ q, r p ^ 2 * F (p - q)) + ∑ p, ∑ q, r q ^ 2 * F (p - q)) / 2 := by
        simp only [← sum_add_distrib, sum_div]
    _ = _ := by
        rw [sum_sum_mul_apply_sub_left, sum_sum_mul_apply_sub_right]
        ring

/-- **The three-term cyclic sum**: for `r, f, g, h ≥ 0` and `h ≤ C`,
`∑_{p,q,s} r(p) f(p - q) r(q) g(q - s) r(s) h(s - p) ≤ (∑ r³) (∑ f) (∑ g) C`. -/
theorem sum_sum_sum_cyclic_three_le {r f g h : G → ℝ} {C : ℝ} (hr : ∀ p, 0 ≤ r p)
    (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k) (hhC : ∀ k, h k ≤ C) (hh : ∀ k, 0 ≤ h k) :
    ∑ p, ∑ q, ∑ s, r p * f (p - q) * (r q * g (q - s)) * (r s * h (s - p)) ≤
      (∑ p, r p ^ 3) * (∑ k, f k) * (∑ k, g k) * C := by
  have hC : 0 ≤ C := (hh 0).trans (hhC 0)
  calc ∑ p, ∑ q, ∑ s, r p * f (p - q) * (r q * g (q - s)) * (r s * h (s - p))
      ≤ ∑ p, ∑ q, ∑ s, C / 3 * (r p ^ 3 * f (p - q) * g (q - s) +
          r q ^ 3 * f (p - q) * g (q - s) + r s ^ 3 * f (p - q) * g (q - s)) := by
        refine sum_le_sum fun p _ ↦ sum_le_sum fun q _ ↦ sum_le_sum fun s _ ↦ ?_
        have hfg : 0 ≤ f (p - q) * g (q - s) := mul_nonneg (hf _) (hg _)
        have hrrr : 0 ≤ r p * r q * r s := mul_nonneg (mul_nonneg (hr p) (hr q)) (hr s)
        have h1 : r p * f (p - q) * (r q * g (q - s)) * (r s * h (s - p)) ≤
            r p * r q * r s * (f (p - q) * g (q - s)) * C := by
          have e : r p * f (p - q) * (r q * g (q - s)) * (r s * h (s - p)) =
              r p * r q * r s * (f (p - q) * g (q - s)) * h (s - p) := by ring
          rw [e]
          exact mul_le_mul_of_nonneg_left (hhC _) (mul_nonneg hrrr hfg)
        have h2 : r p * r q * r s ≤ (r p ^ 3 + r q ^ 3 + r s ^ 3) / 3 := by
          nlinarith [mul_nonneg (add_nonneg (add_nonneg (hr p) (hr q)) (hr s))
            (add_nonneg (add_nonneg (sq_nonneg (r p - r q)) (sq_nonneg (r q - r s)))
              (sq_nonneg (r s - r p)))]
        have e2 : C / 3 * (r p ^ 3 * f (p - q) * g (q - s) + r q ^ 3 * f (p - q) * g (q - s) +
            r s ^ 3 * f (p - q) * g (q - s)) =
              (r p ^ 3 + r q ^ 3 + r s ^ 3) / 3 * (f (p - q) * g (q - s)) * C := by ring
        rw [e2]
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hfg) hC)
    _ = C / 3 * ((∑ p, ∑ q, ∑ s, r p ^ 3 * f (p - q) * g (q - s)) +
          (∑ p, ∑ q, ∑ s, r q ^ 3 * f (p - q) * g (q - s)) +
          ∑ p, ∑ q, ∑ s, r s ^ 3 * f (p - q) * g (q - s)) := by
        simp only [mul_sum, sum_add_distrib, mul_add]
    _ = _ := by
        rw [sum_sum_sum_mul_apply_sub_left, sum_sum_sum_mul_apply_sub_mid,
          sum_sum_sum_mul_apply_sub_right]
        ring

end Finset

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M] {m m' m'' : Type*}

/-! ### The Bloch transform and the momentum blocks -/

variable (ι M m) in
/-- **The Bloch transform** `𝓕 (p, i) (x, j) = [i = j] \bar e_p(x)` of the fields of the torus
`(ℤ/M)^ι` with fibre `m`, unnormalized: `𝓕ᴴ 𝓕 = M^d` (`conjTranspose_blochTransform_mul_self`). -/
noncomputable def blochTransform [DecidableEq m] :
    Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m) ℂ :=
  of fun a b ↦ if a.2 = b.2 then star (torusChar M a.1 b.1) else 0

/-- **Completeness of the characters**: `∑_r e_r(y) \bar e_r(y') = M^d [y = y']`. -/
theorem sum_torusChar_mul_star_torusChar (y y' : ι → ZMod M) :
    ∑ r, torusChar M r y * star (torusChar M r y') =
      if y = y' then (M : ℂ) ^ Fintype.card ι else 0 := by
  calc ∑ r, torusChar M r y * star (torusChar M r y')
      = ∑ r, star (torusChar M y' r) * torusChar M y r :=
        sum_congr rfl fun r _ ↦ by rw [torusChar_comm r y, torusChar_comm r y', mul_comm]
    _ = _ := by rw [sum_star_torusChar_mul_torusChar]; simp only [@eq_comm _ y']

omit [DecidableEq ι] in
theorem blochTransform_apply [DecidableEq m] (p x : ι → ZMod M) (i j : m) :
    blochTransform ι M m (p, i) (x, j) = if i = j then star (torusChar M p x) else 0 :=
  rfl

omit [DecidableEq ι] in
theorem star_blochTransform_apply [DecidableEq m] (p x : ι → ZMod M) (i j : m) :
    star (blochTransform ι M m (p, i) (x, j)) = if i = j then torusChar M p x else 0 := by
  rw [blochTransform_apply]
  split_ifs <;> simp

/-- `𝓕ᴴ 𝓕 = M^d`. -/
theorem conjTranspose_blochTransform_mul_self [Fintype m] [DecidableEq m] :
    (blochTransform ι M m)ᴴ * blochTransform ι M m = ((M : ℂ) ^ Fintype.card ι) • 1 := by
  ext ⟨x, i⟩ ⟨y, j⟩
  have h : ∀ r, ∑ k, star (blochTransform ι M m (r, k) (x, i)) *
      blochTransform ι M m (r, k) (y, j) =
        if i = j then torusChar M r x * star (torusChar M r y) else 0 := fun r ↦ by
    rw [Finset.sum_eq_single i]
    · simp only [blochTransform_apply]
      split_ifs <;> simp_all
    · intro k _ hk
      simp [star_blochTransform_apply, hk]
    · simp
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, h, Matrix.smul_apply,
    Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, and_true, sum_torusChar_mul_star_torusChar]
    split_ifs <;> simp
  · simp [hij]

/-- **The momentum blocks** of a matrix on the fields of the torus:
`Â(p, q) = M^{-d} ∑_{x, y} \bar e_p(x) A (x, ·) (y, ·) e_q(y)`. -/
noncomputable def momentumBlock (A : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') ℂ)
    (p q : ι → ZMod M) : Matrix m m' ℂ :=
  of fun i j ↦ ((M : ℂ) ^ Fintype.card ι)⁻¹ *
    ∑ x, ∑ y, star (torusChar M p x) * A (x, i) (y, j) * torusChar M q y

theorem momentumBlock_apply (A : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') ℂ)
    (p q : ι → ZMod M) (i : m) (j : m') :
    A.momentumBlock p q i j = ((M : ℂ) ^ Fintype.card ι)⁻¹ *
      ∑ x, ∑ y, star (torusChar M p x) * A (x, i) (y, j) * torusChar M q y :=
  rfl

/-- The momentum blocks are the blocks of `M^{-d} 𝓕 A 𝓕ᴴ`. -/
theorem momentumBlock_eq_blochTransform [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']
    (A : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') ℂ) (p q : ι → ZMod M) (i : m) (j : m') :
    A.momentumBlock p q i j = ((M : ℂ) ^ Fintype.card ι)⁻¹ *
      (blochTransform ι M m * A * (blochTransform ι M m')ᴴ) (p, i) (q, j) := by
  have hFA : ∀ y, (blochTransform ι M m * A) (p, i) (y, j) =
      ∑ x, star (torusChar M p x) * A (x, i) (y, j) := fun y ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [blochTransform_apply]
    · intro k _ hk
      simp [blochTransform_apply, Ne.symm hk]
    · simp
  rw [momentumBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp only [conjTranspose_apply, star_blochTransform_apply, ite_true, hFA, sum_mul]
  · intro l _ hl
    simp [conjTranspose_apply, star_blochTransform_apply, Ne.symm hl]
  · simp

/-- **The momentum blocks of a product**: `(A B)^(p, q) = ∑_r Â(p, r) B̂(r, q)`. -/
theorem momentumBlock_mul [Fintype m'] (A : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') ℂ)
    (B : Matrix ((ι → ZMod M) × m') ((ι → ZMod M) × m'') ℂ) (p q : ι → ZMod M) :
    (A * B).momentumBlock p q = ∑ r, A.momentumBlock p r * B.momentumBlock r q := by
  classical
  ext i k
  -- the entry `(i, k)` only sees the row fibre `i` and the column fibre `k`
  have hL : (A * B).momentumBlock p q i k =
      (A.submatrix (fun a : (ι → ZMod M) × Unit ↦ (a.1, i)) id *
        B.submatrix id (fun b : (ι → ZMod M) × Unit ↦ (b.1, k))).momentumBlock p q () () :=
    rfl
  have hR : (∑ r, A.momentumBlock p r * B.momentumBlock r q) i k =
      (∑ r, (A.submatrix (fun a : (ι → ZMod M) × Unit ↦ (a.1, i)) id).momentumBlock p r *
        (B.submatrix id (fun b : (ι → ZMod M) × Unit ↦ (b.1, k))).momentumBlock r q) () () := by
    simp only [Matrix.sum_apply, Matrix.mul_apply]
    rfl
  rw [hL, hR]
  set A₁ := A.submatrix (fun a : (ι → ZMod M) × Unit ↦ (a.1, i)) id
  set B₁ := B.submatrix id (fun b : (ι → ZMod M) × Unit ↦ (b.1, k))
  set c : ℂ := ((M : ℂ) ^ Fintype.card ι)⁻¹
  have hc : c * (M : ℂ) ^ Fintype.card ι = 1 :=
    inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne M)))
  set F := blochTransform ι M Unit
  set F' := blochTransform ι M m'
  have hmid : F * (A₁ * B₁) * Fᴴ = c • ((F * A₁ * F'ᴴ) * (F' * B₁ * Fᴴ)) := by
    have h : F * A₁ * F'ᴴ * (F' * B₁ * Fᴴ) = F * A₁ * (F'ᴴ * F') * B₁ * Fᴴ := by
      simp only [Matrix.mul_assoc]
    rw [h, conjTranspose_blochTransform_mul_self, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.smul_mul, smul_smul, hc, one_smul, Matrix.mul_assoc F A₁ B₁]
  rw [Matrix.sum_apply, momentumBlock_eq_blochTransform, hmid, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [show (A₁.momentumBlock p r * B₁.momentumBlock r q) () () =
      ∑ j, A₁.momentumBlock p r () j * B₁.momentumBlock r q j () from Matrix.mul_apply,
    Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [momentumBlock_eq_blochTransform, momentumBlock_eq_blochTransform]
  ring

/-- **The trace through the momentum blocks**: `∑_p tr Â(p, p) = tr A`. -/
theorem sum_trace_momentumBlock [Fintype m]
    (A : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m) ℂ) :
    ∑ p, (A.momentumBlock p p).trace = A.trace := by
  classical
  have hM : ((M : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne M))
  set F := blochTransform ι M m
  have h : (F * A * Fᴴ).trace = (M : ℂ) ^ Fintype.card ι * A.trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, conjTranspose_blochTransform_mul_self,
      Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul]
  simp only [trace, diag, momentumBlock_eq_blochTransform, ← mul_sum]
  rw [← Fintype.sum_prod_type (f := fun a ↦ (F * A * Fᴴ) a a)]
  change ((M : ℂ) ^ Fintype.card ι)⁻¹ * (F * A * Fᴴ).trace = A.trace
  rw [h, ← mul_assoc, inv_mul_cancel₀ hM, one_mul]

/-- **A torus-invariant matrix is block diagonal in momentum**, with its Bloch symbols as blocks. -/
theorem IsTorusInvariant.momentumBlock_eq {T : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') ℂ}
    (hT : T.IsTorusInvariant) (p q : ι → ZMod M) :
    T.momentumBlock p q = if p = q then T.blochSymbol p else 0 := by
  have hM : ((M : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne M))
  ext i j
  rw [momentumBlock_apply]
  have h : ∀ x, ∑ y, star (torusChar M p x) * T (x, i) (y, j) * torusChar M q y =
      star (torusChar M p x) * torusChar M q x * T.blochSymbol q i j := fun x ↦ by
    simp only [mul_assoc, ← mul_sum, hT.sum_apply_mul_torusChar]
  simp only [h, ← sum_mul, sum_star_torusChar_mul_torusChar]
  split_ifs with hpq
  · subst hpq
    rw [← mul_assoc, inv_mul_cancel₀ hM, one_mul]
  · simp

/-- **The momentum blocks of a fibrewise multiplication** are diagonal, with the normalized
Fourier coefficients at the momentum difference: `diag(M^{-d} v̂(p - q))`. -/
theorem momentumBlock_diagonal [DecidableEq m] (v : (ι → ZMod M) × m → ℂ) (p q : ι → ZMod M) :
    (diagonal v).momentumBlock p q =
      diagonal fun i ↦ ((M : ℂ) ^ Fintype.card ι)⁻¹ * blochCoeff v (p - q) i := by
  ext i j
  rw [momentumBlock_apply, diagonal_apply]
  have h : ∀ x, ∑ y, star (torusChar M p x) * diagonal v (x, i) (y, j) * torusChar M q y =
      if i = j then star (torusChar M (p - q) x) * v (x, i) else 0 := fun x ↦ by
    rw [Finset.sum_eq_single x]
    · by_cases hij : i = j
      · subst hij
        rw [diagonal_apply_eq, sub_eq_add_neg, torusChar_add_left, star_mul',
          star_torusChar (-q), neg_neg]
        simp only [ite_true]
        ring
      · rw [diagonal_apply_ne _ (fun h ↦ hij (Prod.mk.inj h).2)]
        simp [hij]
    · intro y _ hy
      rw [diagonal_apply_ne _ (fun h ↦ hy (Prod.mk.inj h).1.symm)]
      ring
    · simp
  simp only [h]
  split_ifs with hij
  · subst hij
    rw [blochCoeff_apply]
  · simp

/-- **The momentum blocks of `G diag(v) K`** for torus-invariant `G`, `K`:
`Ĝ_p diag(M^{-d} v̂(p - q)) K̂_q`. -/
theorem momentumBlock_mul_diagonal_mul [Fintype m] [DecidableEq m]
    {G K : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m) ℂ} (hG : G.IsTorusInvariant)
    (hK : K.IsTorusInvariant) (v : (ι → ZMod M) × m → ℂ) (p q : ι → ZMod M) :
    (G * diagonal v * K).momentumBlock p q = G.blochSymbol p *
      diagonal (fun i ↦ ((M : ℂ) ^ Fintype.card ι)⁻¹ * blochCoeff v (p - q) i) *
        K.blochSymbol q := by
  simp only [momentumBlock_mul, hG.momentumBlock_eq, hK.momentumBlock_eq, momentumBlock_diagonal,
    ite_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]

omit [Fintype ι] [DecidableEq ι] [NeZero M] in
/-- Relabeling the rows and columns by the same equivalence preserves the trace. -/
theorem trace_submatrix_equiv_self {R n : Type*} [AddCommMonoid R] [Fintype m] [Fintype n]
    (A : Matrix m m R) (e : n ≃ m) : (A.submatrix e e).trace = A.trace :=
  Equiv.sum_comp e fun i ↦ A i i

/-! ### Operator-norm bounds -/

open scoped Matrix.Norms.L2Operator

/-- `|tr X| ≤ |m| ‖X‖` for the `L²` operator norm. -/
theorem norm_trace_le_card_mul_l2_opNorm [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) :
    ‖X.trace‖ ≤ Fintype.card m * ‖X‖ := by
  calc ‖X.trace‖ ≤ ∑ i, ‖X i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : m, ‖X‖ := sum_le_sum fun i _ ↦ norm_apply_le_l2_opNorm X i i
    _ = _ := by simp

/-- `‖(A B)^(p, q)‖ ≤ ∑_r ‖Â(p, r)‖ ‖B̂(r, q)‖`. -/
theorem norm_momentumBlock_mul_le [Fintype m] [Fintype m'] [DecidableEq m']
    [Fintype m''] [DecidableEq m''] (A : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') ℂ)
    (B : Matrix ((ι → ZMod M) × m') ((ι → ZMod M) × m'') ℂ) (p q : ι → ZMod M) :
    ‖(A * B).momentumBlock p q‖ ≤ ∑ r, ‖A.momentumBlock p r‖ * ‖B.momentumBlock r q‖ := by
  rw [momentumBlock_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun r _ ↦ l2_opNorm_mul _ _)

/-- `|tr A| ≤ |m| ∑_p ‖Â(p, p)‖`. -/
theorem norm_trace_le_card_mul_sum_norm_momentumBlock [Fintype m] [DecidableEq m]
    (A : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m) ℂ) :
    ‖A.trace‖ ≤ Fintype.card m * ∑ p, ‖A.momentumBlock p p‖ := by
  rw [← sum_trace_momentumBlock, mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun p _ ↦ norm_trace_le_card_mul_l2_opNorm _)

/-- `‖(G diag(v) K)^(p, q)‖ ≤ ‖Ĝ_p‖ F ‖K̂_q‖` if `|M^{-d} v̂_i(p - q)| ≤ F` for every fibre
index. -/
theorem norm_momentumBlock_mul_diagonal_mul_le [Fintype m] [DecidableEq m]
    {G K : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m) ℂ} (hG : G.IsTorusInvariant)
    (hK : K.IsTorusInvariant) (v : (ι → ZMod M) × m → ℂ) (p q : ι → ZMod M) {F : ℝ}
    (hF0 : 0 ≤ F) (hF : ∀ i, ‖((M : ℂ) ^ Fintype.card ι)⁻¹ * blochCoeff v (p - q) i‖ ≤ F) :
    ‖(G * diagonal v * K).momentumBlock p q‖ ≤ ‖G.blochSymbol p‖ * F * ‖K.blochSymbol q‖ := by
  rw [momentumBlock_mul_diagonal_mul hG hK]
  refine (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ((l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) (norm_nonneg _))
  rw [l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hF0).2 hF

/-! ### Cyclic trace bounds -/

/-- **The one-factor trace bound**: if `‖Â(p, p)‖ ≤ r(p) F`, then `|tr A| ≤ |m| (∑ r) F`. -/
theorem norm_trace_le_of_norm_momentumBlock_le [Fintype m] [DecidableEq m]
    {A : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m) ℂ} {r : (ι → ZMod M) → ℝ} {F : ℝ}
    (hA : ∀ p, ‖A.momentumBlock p p‖ ≤ r p * F) :
    ‖A.trace‖ ≤ Fintype.card m * ((∑ p, r p) * F) := by
  refine (norm_trace_le_card_mul_sum_norm_momentumBlock A).trans ?_
  rw [sum_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun p _ ↦ hA p) (Nat.cast_nonneg _)

/-- **The two-factor cyclic trace bound** ([PR1] eq:response-cyclic-contact, `l = 2`): if
`‖Â(p, q)‖ ≤ r(p) f(p - q)` and `‖B̂(p, q)‖ ≤ r(p) g(p - q)` with `r, f, g ≥ 0` and `g ≤ C`, then
`|tr AB| ≤ |m| (∑ r²) (∑ f) C`. -/
theorem norm_trace_mul_le_of_norm_momentumBlock_le [Fintype m] [DecidableEq m]
    {A B : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m) ℂ} {r f g : (ι → ZMod M) → ℝ} {C : ℝ}
    (hr : ∀ p, 0 ≤ r p) (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k) (hgC : ∀ k, g k ≤ C)
    (hA : ∀ p q, ‖A.momentumBlock p q‖ ≤ r p * f (p - q))
    (hB : ∀ p q, ‖B.momentumBlock p q‖ ≤ r p * g (p - q)) :
    ‖(A * B).trace‖ ≤ Fintype.card m * ((∑ p, r p ^ 2) * (∑ k, f k) * C) := by
  refine (norm_trace_le_card_mul_sum_norm_momentumBlock _).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine (sum_le_sum fun p _ ↦ (norm_momentumBlock_mul_le A B p p).trans
    (sum_le_sum fun q _ ↦ mul_le_mul (hA p q) (hB q p) (norm_nonneg _)
      (mul_nonneg (hr p) (hf _)))).trans ?_
  exact sum_sum_cyclic_two_le hr hf hgC hg

/-- **The two-factor cyclic trace bound, momentum-difference form**: if
`‖Â(p, q)‖ ≤ r(p) f(p - q)` and `‖B̂(p, q)‖ ≤ r(p) g(p - q)` with `r, f, g ≥ 0`, then
`|tr AB| ≤ |m| (∑ r²) ∑_k f(k) g(-k)`. -/
theorem norm_trace_mul_le_sum_of_norm_momentumBlock_le [Fintype m] [DecidableEq m]
    {A B : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m) ℂ} {r f g : (ι → ZMod M) → ℝ}
    (hr : ∀ p, 0 ≤ r p) (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (hA : ∀ p q, ‖A.momentumBlock p q‖ ≤ r p * f (p - q))
    (hB : ∀ p q, ‖B.momentumBlock p q‖ ≤ r p * g (p - q)) :
    ‖(A * B).trace‖ ≤ Fintype.card m * ((∑ p, r p ^ 2) * ∑ k, f k * g (-k)) := by
  refine (norm_trace_le_card_mul_sum_norm_momentumBlock _).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine (sum_le_sum fun p _ ↦ (norm_momentumBlock_mul_le A B p p).trans
    (sum_le_sum fun q _ ↦ mul_le_mul (hA p q) (hB q p) (norm_nonneg _)
      (mul_nonneg (hr p) (hf _)))).trans ?_
  exact sum_sum_cyclic_two_le_sum hr hf hg

/-- **The three-factor cyclic trace bound** ([PR1] eq:response-cyclic-contact, `l = 3`): if the
blocks of `A`, `B`, `C` are dominated by `r(p) f(p - q)`, `r(p) g(p - q)`, `r(p) h(p - q)` with
`r, f, g, h ≥ 0` and `h ≤ H`, then `|tr ABC| ≤ |m| (∑ r³) (∑ f) (∑ g) H`. -/
theorem norm_trace_mul_mul_le_of_norm_momentumBlock_le [Fintype m] [DecidableEq m]
    {A B C : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m) ℂ} {r f g h : (ι → ZMod M) → ℝ}
    {H : ℝ} (hr : ∀ p, 0 ≤ r p) (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k) (hh : ∀ k, 0 ≤ h k)
    (hhH : ∀ k, h k ≤ H) (hA : ∀ p q, ‖A.momentumBlock p q‖ ≤ r p * f (p - q))
    (hB : ∀ p q, ‖B.momentumBlock p q‖ ≤ r p * g (p - q))
    (hC : ∀ p q, ‖C.momentumBlock p q‖ ≤ r p * h (p - q)) :
    ‖(A * B * C).trace‖ ≤ Fintype.card m * ((∑ p, r p ^ 3) * (∑ k, f k) * (∑ k, g k) * H) := by
  refine (norm_trace_le_card_mul_sum_norm_momentumBlock _).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hAB : ∀ p s, ‖(A * B).momentumBlock p s‖ ≤ ∑ q, r p * f (p - q) * (r q * g (q - s)) :=
    fun p s ↦ (norm_momentumBlock_mul_le A B p s).trans (sum_le_sum fun q _ ↦
      mul_le_mul (hA p q) (hB q s) (norm_nonneg _) (mul_nonneg (hr p) (hf _)))
  calc ∑ p, ‖(A * B * C).momentumBlock p p‖
      ≤ ∑ p, ∑ s, (∑ q, r p * f (p - q) * (r q * g (q - s))) * (r s * h (s - p)) :=
        sum_le_sum fun p _ ↦ (norm_momentumBlock_mul_le (A * B) C p p).trans
          (sum_le_sum fun s _ ↦ mul_le_mul (hAB p s) (hC s p) (norm_nonneg _)
            (sum_nonneg fun q _ ↦ mul_nonneg (mul_nonneg (hr p) (hf _))
              (mul_nonneg (hr q) (hg _))))
    _ = ∑ p, ∑ q, ∑ s, r p * f (p - q) * (r q * g (q - s)) * (r s * h (s - p)) :=
        sum_congr rfl fun p _ ↦ by simp only [sum_mul]; exact sum_comm
    _ ≤ _ := sum_sum_sum_cyclic_three_le hr hf hg hhH hh

end Matrix
