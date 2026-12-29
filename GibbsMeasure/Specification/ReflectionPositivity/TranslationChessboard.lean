/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.ReflectionPositivity

/-!
# The chessboard estimate from reflection positivity and a translation

Let `Z : 𝒜 → E` be a functional on a commutative monoid, `T` a multiplicative automorphism (the
translation by one slab) with `T^{2N} = 1`, and `Θ` a multiplicative involution
(the reflection in the walls between the slabs `-1, 0` and `N - 1, N`) with `Θ T Θ = T⁻¹`. The
content `Y` of the slab `0` is **placed** in the slab `z` as `T^{-z} Y`, and its reflected copy as
`T^{-z-1} Θ Y`; the **fold** of `Y` places `Y` in the even slabs and `Θ Y` in the odd ones
(`slabFold`). If `Z` satisfies the Cauchy–Schwarz inequality
`‖Z(Θ y · x)‖² ≤ ‖Z(Θ x · x)‖ ‖Z(Θ y · y)‖` for the products `x, y` of placed contents in the upper
half `{0, …, N - 1}` (reflection positivity at the walls), and `Z ∘ T = Z` on the products of
placed contents, then for contents `Y_z` of the slab `0`

  `‖Z(∏_z T^{-z} Y_z)‖^{2N} ≤ ∏_z ‖Z(Fold Y_z)‖`

(`norm_pow_prod_le_prod_slabFold`). This is the chessboard estimate in one direction of
Fröhlich–Israel–Lieb–Simon ([FILS78, §4]), proved through Georgii's Lemma (17.9)
(`pow_le_prod_of_chessboard`): the words over the finite alphabet of placed and reflected
contents satisfy his hypotheses (i) (the shift is `T`) and (ii) (Cauchy–Schwarz at the wall:
the Cauchy–Schwarz inequality at a reflection, `sq_le_mul_of_reflection_split`, for the placed
letters, which `Θ` carries to the mirror slab, `reflect_slabPlace`).
It is the one-direction comparison of [LP1] `thm:slab-chessboard` on a torus that is rectangular
in the frame, `eq:slab-chessboard-rectangular`, without transfer operators.

## Main definitions

* `MeasureTheory.GibbsMeasure.slabPlace`: the placement of a letter in a slab.
* `MeasureTheory.GibbsMeasure.slabFold`: the fold of a slab content.

## Main results

* `MeasureTheory.GibbsMeasure.norm_pow_prod_le_prod_slabFold`; transported by an equivalence of
  monoids, `MeasureTheory.GibbsMeasure.norm_pow_prod_le_prod_slabFold_mulAutConj` (the conjugated
  automorphisms `mulAutConj`).

## References

* [FILS78] J. Fröhlich, R. Israel, E. H. Lieb, B. Simon, *Phase transitions and reflection
  positivity. I*, Comm. Math. Phys. 62 (1978), §4.
* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, Lemma (17.9).
* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), Proposition `thm:slab-chessboard`.
-/

@[expose] public section

namespace MeasureTheory.GibbsMeasure

variable {𝒜 E : Type*} [CommMonoid 𝒜] [SeminormedAddCommGroup E] {N : ℕ} [NeZero N]

/-- **The placement of a letter `(j, b)` in the slab `z`**: the content `Y j` translated from the
slab `0` (`b = false`), or its reflected copy translated from the slab `-1` (`b = true`). -/
def slabPlace (T Θ : MulAut 𝒜) (Y : ZMod (2 * N) → 𝒜) (z : ZMod (2 * N))
    (a : ZMod (2 * N) × Bool) : 𝒜 :=
  if a.2 then (T⁻¹ ^ (z.val + 1)) (Θ (Y a.1)) else (T⁻¹ ^ z.val) (Y a.1)

/-- **The fold of a slab content**: `Y` in the even slabs and its reflected copy `Θ Y` in the odd
slabs, `∏_w (T^{-w} Y or T^{-w-1} Θ Y)`. -/
def slabFold (N : ℕ) [NeZero N] (T Θ : MulAut 𝒜) (Y : 𝒜) : 𝒜 :=
  ∏ w : ZMod (2 * N), if Even w.val then (T⁻¹ ^ w.val) Y else (T⁻¹ ^ (w.val + 1)) (Θ Y)

omit [SeminormedAddCommGroup E] [NeZero N] in
theorem pow_eq_one_of_natCast_eq_zero {T : MulAut 𝒜} (hT : T ^ (2 * N) = 1) {m : ℕ}
    (h : (m : ZMod (2 * N)) = 0) : T ^ m = 1 := by
  rw [pow_eq_pow_mod m hT, ← ZMod.val_natCast, h, ZMod.val_zero, pow_zero]

variable {T Θ : MulAut 𝒜} (hT : T ^ (2 * N) = 1) (hΘ : Θ * Θ = 1) (hΘT : Θ * T * Θ = T⁻¹)
include hT hΘ hΘT

/-- **The reflection of a placed letter** is the placed reflected letter in the mirror slab
`-1 - z`. -/
theorem reflect_slabPlace (Y : ZMod (2 * N) → 𝒜) (z : ZMod (2 * N)) (a : ZMod (2 * N) × Bool) :
    Θ (slabPlace T Θ Y z a) = slabPlace T Θ Y (-1 - z) (a.1, !a.2) := by
  have hΘ' : Θ⁻¹ = Θ := inv_eq_of_mul_eq_one_right hΘ
  have hconj (k : ℕ) : Θ * T⁻¹ ^ k * Θ = T ^ k := by
    have h : MulAut.conj Θ (T⁻¹ ^ k) = T ^ k := by
      rw [map_pow, map_inv, MulAut.conj_apply, hΘ', hΘT, inv_inv]
    rwa [MulAut.conj_apply, hΘ'] at h
  have hΘΘ (x : 𝒜) : Θ (Θ x) = x := congrArg (· x) hΘ
  set k := (-1 - z).val
  have hk : (k : ZMod (2 * N)) = -1 - z := ZMod.natCast_zmod_val _
  have h0 : T ^ (z.val + (k + 1)) = 1 := pow_eq_one_of_natCast_eq_zero hT (by
    push_cast; rw [hk, ZMod.natCast_val, ZMod.cast_id', id]; ring)
  have h1 : T ^ z.val = T⁻¹ ^ (k + 1) := by
    rw [inv_pow]; exact eq_inv_of_mul_eq_one_left (by rw [← pow_add, h0])
  have h2 : T ^ (z.val + 1) = T⁻¹ ^ k := by
    rw [inv_pow]; exact eq_inv_of_mul_eq_one_left (by rw [← pow_add, ← h0]; ring_nf)
  obtain ⟨j, b⟩ := a
  have happ (f g : MulAut 𝒜) (x : 𝒜) (hfg : Θ * f * Θ = g) : Θ (f x) = g (Θ x) := by
    rw [← hfg, MulAut.mul_apply, MulAut.mul_apply, hΘΘ]
  cases b
  · simp only [slabPlace, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
    rw [happ _ _ _ (hconj z.val), h1]
  · simp only [slabPlace, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [happ _ _ _ (hconj (z.val + 1)), hΘΘ, h2]

omit [NeZero N] hΘ hΘT in
theorem inv_pow_eq_of_natCast_eq {k m : ℕ} (h : (k : ZMod (2 * N)) = m) :
    T⁻¹ ^ k = T⁻¹ ^ m := by
  have hT' : T⁻¹ ^ (2 * N) = 1 := by rw [inv_pow, hT, inv_one]
  rw [pow_eq_pow_mod k hT', pow_eq_pow_mod m hT', ← ZMod.val_natCast, ← ZMod.val_natCast, h]

omit hΘ hΘT in
/-- **The translation moves a placed letter one slab down.** -/
theorem slabPlace_sub_one (Y : ZMod (2 * N) → 𝒜) (z : ZMod (2 * N)) (a : ZMod (2 * N) × Bool) :
    slabPlace T Θ Y (z - 1) a = T (slabPlace T Θ Y z a) := by
  have key (m : ℕ) : T⁻¹ ^ ((z - 1).val + m) = T * T⁻¹ ^ (z.val + m) := by
    have h : T⁻¹ ^ ((z - 1).val + 1 + m) = T⁻¹ ^ (z.val + m) :=
      inv_pow_eq_of_natCast_eq hT (by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val, Nat.cast_one, sub_add_cancel])
    rw [← h, add_assoc, add_comm 1 m, ← add_assoc, pow_succ, ← mul_assoc]
    group
  obtain ⟨j, b⟩ := a
  cases b
  · simp only [slabPlace, Bool.false_eq_true, ite_false]
    have := congrArg (· (Y j)) (key 0)
    simpa only [add_zero, MulAut.mul_apply] using this
  · simp only [slabPlace, ite_true]
    have := congrArg (· (Θ (Y j))) (key 1)
    simpa only [MulAut.mul_apply] using this

/-- **The chessboard estimate in one direction** ([FILS78, §4], [LP1] `thm:slab-chessboard` on a
torus rectangular in the frame): for a functional invariant under the translation of the products
of placed contents and satisfying the Cauchy–Schwarz inequality at the walls on the products of
placed contents of the upper half,
`‖Z(∏_z T^{-z} Y_z)‖^{2N} ≤ ∏_z ‖Z(Fold Y_z)‖`. -/
theorem norm_pow_prod_le_prod_slabFold (Z : 𝒜 → E) (Y : ZMod (2 * N) → 𝒜)
    (hZT : ∀ α : ZMod (2 * N) → ZMod (2 * N) × Bool,
      Z (T (∏ z, slabPlace T Θ Y z (α z))) = Z (∏ z, slabPlace T Θ Y z (α z)))
    (hCS : ∀ a b : ZMod (2 * N) → ZMod (2 * N) × Bool,
      ‖Z (Θ (∏ z ∈ torusPosFinset N, slabPlace T Θ Y z (b z)) *
          ∏ z ∈ torusPosFinset N, slabPlace T Θ Y z (a z))‖ ^ 2 ≤
        ‖Z (Θ (∏ z ∈ torusPosFinset N, slabPlace T Θ Y z (a z)) *
          ∏ z ∈ torusPosFinset N, slabPlace T Θ Y z (a z))‖ *
        ‖Z (Θ (∏ z ∈ torusPosFinset N, slabPlace T Θ Y z (b z)) *
          ∏ z ∈ torusPosFinset N, slabPlace T Θ Y z (b z))‖) :
    ‖Z (∏ z : ZMod (2 * N), (T⁻¹ ^ z.val) (Y z))‖ ^ (2 * N) ≤
      ∏ z : ZMod (2 * N), ‖Z (slabFold N T Θ (Y z))‖ := by
  set t : ZMod (2 * N) × Bool → ZMod (2 * N) × Bool := fun a ↦ (a.1, !a.2) with ht
  set D : (ZMod (2 * N) → ZMod (2 * N) × Bool) → ℝ :=
    fun α ↦ ‖Z (∏ z, slabPlace T Θ Y z (α z))‖ with hD
  have htt : ∀ a, t (t a) = a := fun a ↦ by simp [ht]
  have hshift (α : ZMod (2 * N) → ZMod (2 * N) × Bool) : D (fun z ↦ α (z + 1)) = D α := by
    simp only [hD]
    have h : ∏ z, slabPlace T Θ Y z (α (z + 1)) = T (∏ z, slabPlace T Θ Y z (α z)) := by
      rw [map_prod, ← Equiv.prod_comp (Equiv.addRight (1 : ZMod (2 * N)))
        (fun w ↦ T (slabPlace T Θ Y w (α w)))]
      refine Finset.prod_congr rfl fun z _ ↦ ?_
      rw [Equiv.coe_addRight, ← slabPlace_sub_one hT, add_sub_cancel_right]
    rw [h, hZT]
  -- the Cauchy–Schwarz inequality at the walls for the folded words: the reflection split
  have hCS' (α : ZMod (2 * N) → ZMod (2 * N) × Bool) :
      D α ^ 2 ≤ D (foldPos N t α) * D (foldNeg N t α) :=
    sq_le_mul_of_reflection_split (fun x ↦ ‖Z x‖) (fun z : ZMod (2 * N) ↦ z.val < N)
      (σ := fun z ↦ -1 - z) (t := t) (Θ := Θ) (P := slabPlace T Θ Y) neg_one_sub_neg_one_sub
      (fun z ↦ show (-1 - z).val < N ↔ ¬z.val < N by
        have := ZMod.val_lt z
        rw [val_neg_one_sub]
        omega)
      htt (fun z a ↦ reflect_slabPlace hT hΘ hΘT Y z a) hCS α
  have hmain := pow_le_prod_of_chessboard (NeZero.pos N) htt (fun α ↦ norm_nonneg _) hshift hCS'
    fun z ↦ (z, false)
  have hl : D (fun z ↦ (z, false)) = ‖Z (∏ z : ZMod (2 * N), (T⁻¹ ^ z.val) (Y z))‖ := by
    simp [hD, slabPlace]
  have hr (z : ZMod (2 * N)) : D (altConfig N t (z, false)) = ‖Z (slabFold N T Θ (Y z))‖ := by
    simp only [hD, slabFold, altConfig]
    congr 2
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    split_ifs <;> simp [slabPlace, ht]
  calc ‖Z (∏ z : ZMod (2 * N), (T⁻¹ ^ z.val) (Y z))‖ ^ (2 * N)
      = D (fun z ↦ (z, false)) ^ (2 * N) := by rw [hl]
    _ ≤ ∏ z, D (altConfig N t (z, false)) := hmain
    _ = ∏ z : ZMod (2 * N), ‖Z (slabFold N T Θ (Y z))‖ := by simp only [hr]

/-! ### Conjugation by an equivalence -/

section Conj

omit hT hΘ hΘT

variable {ℬ : Type*} [CommMonoid ℬ]

omit [SeminormedAddCommGroup E] in
/-- **Conjugation of the automorphisms by an equivalence** `e : 𝒜 ≃* ℬ`: `T ↦ e⁻¹ T e`, a
group homomorphism. -/
def mulAutConj (e : 𝒜 ≃* ℬ) : MulAut ℬ →* MulAut 𝒜 where
  toFun T := (e.trans T).trans e.symm
  map_one' := MulEquiv.ext fun x ↦ e.symm_apply_apply x
  map_mul' T T' := MulEquiv.ext fun x ↦ by
    simp only [MulEquiv.trans_apply, MulAut.mul_apply, MulEquiv.apply_symm_apply]

omit [SeminormedAddCommGroup E] [NeZero N] in
theorem mulAutConj_apply (e : 𝒜 ≃* ℬ) (T : MulAut ℬ) (x : 𝒜) :
    mulAutConj e T x = e.symm (T (e x)) :=
  rfl

omit [SeminormedAddCommGroup E] [NeZero N] in
theorem mulAutConj_inv_apply (e : 𝒜 ≃* ℬ) (T : MulAut ℬ) (x : 𝒜) :
    (mulAutConj e T)⁻¹ x = e.symm (T⁻¹ (e x)) := by
  rw [← map_inv]
  rfl

omit [SeminormedAddCommGroup E] [NeZero N] in
theorem mulAutConj_inv_pow_apply (e : 𝒜 ≃* ℬ) (T : MulAut ℬ) (k : ℕ) (x : 𝒜) :
    ((mulAutConj e T)⁻¹ ^ k) x = e.symm ((T⁻¹ ^ k) (e x)) := by
  rw [← map_inv, ← map_pow]
  rfl

omit [SeminormedAddCommGroup E] [NeZero N] in
/-- **The placed letters of the conjugated automorphisms** are the preimages of the placed
images. -/
theorem map_slabPlace_mulAutConj (e : 𝒜 ≃* ℬ) (T Θ : MulAut ℬ) (Y : ZMod (2 * N) → 𝒜)
    (z : ZMod (2 * N)) (a : ZMod (2 * N) × Bool) :
    e (slabPlace (mulAutConj e T) (mulAutConj e Θ) Y z a) =
      slabPlace T Θ (fun j ↦ e (Y j)) z a := by
  unfold slabPlace
  split_ifs <;> simp only [mulAutConj_inv_pow_apply, mulAutConj_apply, MulEquiv.apply_symm_apply]

omit [SeminormedAddCommGroup E] in
/-- **The fold of the conjugated automorphisms** is the preimage of the fold of the image. -/
theorem map_slabFold_mulAutConj (e : 𝒜 ≃* ℬ) (T Θ : MulAut ℬ) (Y : 𝒜) :
    e (slabFold N (mulAutConj e T) (mulAutConj e Θ) Y) = slabFold N T Θ (e Y) := by
  unfold slabFold
  rw [map_prod]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  split_ifs <;> simp only [mulAutConj_inv_pow_apply, mulAutConj_apply, MulEquiv.apply_symm_apply]

/-- **The chessboard estimate transported by an equivalence**: the estimate of
`norm_pow_prod_le_prod_slabFold` for `T`, `Θ` on `ℬ` and the images of the contents is the
estimate for the conjugated automorphisms on `𝒜`, read through `e`. -/
theorem norm_pow_prod_le_prod_slabFold_mulAutConj (e : 𝒜 ≃* ℬ) {T Θ : MulAut ℬ}
    (hT : T ^ (2 * N) = 1) (hΘ : Θ * Θ = 1) (hΘT : Θ * T * Θ = T⁻¹) (Z : ℬ → E)
    (Y : ZMod (2 * N) → 𝒜)
    (hZT : ∀ α : ZMod (2 * N) → ZMod (2 * N) × Bool,
      Z (T (∏ z, slabPlace T Θ (fun j ↦ e (Y j)) z (α z))) =
        Z (∏ z, slabPlace T Θ (fun j ↦ e (Y j)) z (α z)))
    (hCS : ∀ a b : ZMod (2 * N) → ZMod (2 * N) × Bool,
      ‖Z (Θ (∏ z ∈ torusPosFinset N, slabPlace T Θ (fun j ↦ e (Y j)) z (b z)) *
          ∏ z ∈ torusPosFinset N, slabPlace T Θ (fun j ↦ e (Y j)) z (a z))‖ ^ 2 ≤
        ‖Z (Θ (∏ z ∈ torusPosFinset N, slabPlace T Θ (fun j ↦ e (Y j)) z (a z)) *
          ∏ z ∈ torusPosFinset N, slabPlace T Θ (fun j ↦ e (Y j)) z (a z))‖ *
        ‖Z (Θ (∏ z ∈ torusPosFinset N, slabPlace T Θ (fun j ↦ e (Y j)) z (b z)) *
          ∏ z ∈ torusPosFinset N, slabPlace T Θ (fun j ↦ e (Y j)) z (b z))‖) :
    ‖Z (e (∏ z : ZMod (2 * N), ((mulAutConj e T)⁻¹ ^ z.val) (Y z)))‖ ^ (2 * N) ≤
      ∏ z : ZMod (2 * N), ‖Z (e (slabFold N (mulAutConj e T) (mulAutConj e Θ) (Y z)))‖ := by
  have h1 : e (∏ z : ZMod (2 * N), ((mulAutConj e T)⁻¹ ^ z.val) (Y z)) =
      ∏ z : ZMod (2 * N), (T⁻¹ ^ z.val) (e (Y z)) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun z _ ↦ by
      rw [mulAutConj_inv_pow_apply, MulEquiv.apply_symm_apply]
  simp only [h1, map_slabFold_mulAutConj]
  exact norm_pow_prod_le_prod_slabFold hT hΘ hΘT Z (fun j ↦ e (Y j)) hZT hCS

end Conj

end MeasureTheory.GibbsMeasure
