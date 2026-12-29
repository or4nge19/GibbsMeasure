/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.ReflectionPositivity.TranslationChessboard
public import GibbsMeasure.Specification.ReflectionPositivity.SlabTransfer

/-!
# The chessboard estimate of cell arrays from the one-direction folds

Let `Z : 𝒜 → E` be a functional on a commutative monoid satisfying in every direction `a` of a
frame the one-direction chessboard estimate `‖Z(∏_z T_a^{-z} Y_z)‖^{2L_a} ≤ ∏_z ‖Z(Fold_a Y_z)‖`
of `TranslationChessboard`. For a cell array `G : (∀ a, Fin (2 L_a)) → 𝒜`, the content of the
layer `j` of the direction `a` moved to the slab `0` is `Y_j = T_a^j (∏_{κ_a = j} G_κ)`, and its
fold is the product of the layer moves `layerMove θ a j G` with the slab moves
`θ a j i = T_a^{-i} T_a^j` (`i` even) or `T_a^{-i-1} Θ_a T_a^j` (`i` odd) (`slabMove`,
`prod_layerMove_slabMove`). Hence the one-direction estimates for these contents are the
per-direction comparisons of `norm_pow_prod_le_prod_cellMove`
(`norm_pow_prod_le_prod_layerMove_of_slabFold`), and through the frame
`‖Z(∏_κ G_κ)‖^{∏_a 2L_a} ≤ ∏_κ ‖Z(Fold_κ G_κ)‖` ([LP1] `eq:slab-chessboard-rectangular`, in the
frame in which the torus is rectangular).

## Main definitions

* `MeasureTheory.GibbsMeasure.slabMove`: the move of a letter from the layer `j` to the layer `i`.

## Main results

* `MeasureTheory.GibbsMeasure.prod_layerMove_slabMove`.
* `MeasureTheory.GibbsMeasure.norm_pow_prod_le_prod_layerMove_of_slabFold`.
* `MeasureTheory.GibbsMeasure.norm_pow_prod_le_prod_cellMove_of_slabFold`.
* `MeasureTheory.GibbsMeasure.slabMove_mapsTo`,
  `MeasureTheory.GibbsMeasure.layerMove_slabMove_mapsTo`: a predicate on the layers moved by
  `T⁻¹`, `Θ` is carried by the slab moves, and a cell predicate carried by the slab moves is kept
  by the layer moves (the closure hypothesis of the frame).
* `MeasureTheory.GibbsMeasure.cellMove_eq_of_layer`: an array equivariant under the slab moves of
  each direction is invariant under the folds; this equivariance includes the midplane symmetry of
  each cell content (`inv_apply_apply_eq_of_slabMove_eq`).
* `MeasureTheory.GibbsMeasure.norm_pow_le_of_cellMove`,
  `MeasureTheory.GibbsMeasure.norm_div_pow_le_of_cellMove` ([LP1] `eq:diag-amplified-power`): for
  an array `V` invariant under the folds and an insertion `x` placed with `V` in one cell,
  `‖Z(V x)/Z(V)‖^{∏ 2Lₐ} ≤ ‖Z(V ∏_κ Fold x)/Z(V)‖`.
-/

@[expose] public section

open Finset

namespace MeasureTheory.GibbsMeasure

theorem val_finEquiv {n : ℕ} [NeZero n] (i : Fin n) : (ZMod.finEquiv n i).val = i.val := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ k => rfl

variable {𝒜 E : Type*} [CommMonoid 𝒜] [SeminormedAddCommGroup E]

/-- **The move of a letter from the layer `j` to the layer `i`** of the fold:
`T^{-i} T^j` for `i` even, `T^{-i-1} Θ T^j` for `i` odd. -/
def slabMove (L : ℕ) (T Θ : MulAut 𝒜) (j i : Fin (2 * L)) : MulAut 𝒜 :=
  if Even i.val then T⁻¹ ^ i.val * T ^ j.val else T⁻¹ ^ (i.val + 1) * Θ * T ^ j.val

variable {d : ℕ} {L : Fin d → ℕ}

/-- **The product of a layer move is the fold of the content of the layer**: for slab moves in the
direction `a`, `∏_κ (layerMove θ a j G) κ = Fold (T^j ∏_{κ_a = j} G_κ)`. -/
theorem prod_layerMove_slabMove {a : Fin d} [NeZero (L a)] (T Θ : MulAut 𝒜)
    (θ : (b : Fin d) → Fin (2 * L b) → Fin (2 * L b) → 𝒜 → 𝒜)
    (hθ : ∀ j i x, θ a j i x = slabMove (L a) T Θ j i x) (G : (∀ b, Fin (2 * L b)) → 𝒜)
    (j : Fin (2 * L a)) :
    ∏ κ, layerMove θ a j G κ =
      slabFold (L a) T Θ ((T ^ j.val) (∏ κ ∈ univ.filter (fun κ ↦ κ a = j), G κ)) := by
  classical
  have hfib (i : Fin (2 * L a)) :
      ∏ κ ∈ univ.filter (fun κ : ∀ b, Fin (2 * L b) ↦ κ a = i), layerMove θ a j G κ =
        slabMove (L a) T Θ j i (∏ κ ∈ univ.filter (fun κ ↦ κ a = j), G κ) := by
    rw [map_prod]
    refine prod_nbij' (fun κ ↦ Function.update κ a j) (fun κ ↦ Function.update κ a i)
      (fun κ hκ ↦ ?_) (fun κ hκ ↦ ?_) (fun κ hκ ↦ ?_) (fun κ hκ ↦ ?_) (fun κ hκ ↦ ?_)
    · simp
    · simp
    · simp only [mem_filter, mem_univ, true_and] at hκ
      rw [Function.update_idem, ← hκ, Function.update_eq_self]
    · simp only [mem_filter, mem_univ, true_and] at hκ
      rw [Function.update_idem, ← hκ, Function.update_eq_self]
    · simp only [mem_filter, mem_univ, true_and] at hκ
      simp only [layerMove, hθ, hκ]
  rw [← prod_fiberwise univ (fun κ : ∀ b, Fin (2 * L b) ↦ κ a)]
  simp only [hfib]
  rw [slabFold, ← (ZMod.finEquiv (2 * L a)).toEquiv.prod_comp]
  refine prod_congr rfl fun i _ ↦ ?_
  simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, val_finEquiv, slabMove]
  split_ifs <;> simp only [MulAut.mul_apply]

/-- **The per-direction comparison of a cell array from the one-direction chessboard estimate**:
if the contents `Y_z = T^z (∏_{κ_a = z} G_κ)` of the layers of the direction `a`, moved to the
slab `0`, satisfy `‖Z(∏_z T^{-z} Y_z)‖^{2L} ≤ ∏_z ‖Z(Fold Y_z)‖`, then
`‖Z(∏_κ G_κ)‖^{2L} ≤ ∏_j ‖Z(∏_κ (layerMove θ a j G) κ)‖` for the slab moves `θ`. -/
theorem norm_pow_prod_le_prod_layerMove_of_slabFold {a : Fin d} [NeZero (L a)]
    {T Θ : MulAut 𝒜}
    (θ : (b : Fin d) → Fin (2 * L b) → Fin (2 * L b) → 𝒜 → 𝒜)
    (hθ : ∀ j i x, θ a j i x = slabMove (L a) T Θ j i x) (Z : 𝒜 → E)
    (G : (∀ b, Fin (2 * L b)) → 𝒜)
    (hY : ‖Z (∏ z : ZMod (2 * L a), (T⁻¹ ^ z.val) ((T ^ z.val)
        (∏ κ ∈ univ.filter (fun κ ↦ κ a = (ZMod.finEquiv (2 * L a)).symm z), G κ)))‖ ^
          (2 * L a) ≤
      ∏ z : ZMod (2 * L a), ‖Z (slabFold (L a) T Θ ((T ^ z.val)
        (∏ κ ∈ univ.filter (fun κ ↦ κ a = (ZMod.finEquiv (2 * L a)).symm z), G κ)))‖) :
    ‖Z (∏ κ, G κ)‖ ^ (2 * L a) ≤ ∏ j, ‖Z (∏ κ, layerMove θ a j G κ)‖ := by
  classical
  have h1 : ∏ κ, G κ = ∏ z : ZMod (2 * L a), (T⁻¹ ^ z.val) ((T ^ z.val)
      (∏ κ ∈ univ.filter (fun κ ↦ κ a = (ZMod.finEquiv (2 * L a)).symm z), G κ)) := by
    have h0 (k : ℕ) (x : 𝒜) : (T⁻¹ ^ k) ((T ^ k) x) = x := by
      rw [inv_pow, MulAut.inv_apply_self]
    simp only [h0]
    rw [← prod_fiberwise univ (fun κ : ∀ b, Fin (2 * L b) ↦ κ a),
      ← (ZMod.finEquiv (2 * L a)).symm.toEquiv.prod_comp]
    rfl
  rw [h1]
  refine hY.trans (le_of_eq ?_)
  rw [← (ZMod.finEquiv (2 * L a)).toEquiv.prod_comp]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [prod_layerMove_slabMove T Θ θ hθ G j]
  simp [val_finEquiv]

/-- **The chessboard estimate of cell arrays through a frame from the one-direction folds**: if
a class `P` of cell arrays is closed under the slab moves and in every direction `a` the contents
of the layers moved to the slab `0` satisfy the one-direction chessboard estimate, then
`‖Z(∏_κ G_κ)‖^{∏_a 2L_a} ≤ ∏_κ ‖Z(∏_κ' (Fold_κ G_κ) κ')‖`. -/
theorem norm_pow_prod_le_prod_cellMove_of_slabFold [∀ a, NeZero (L a)] (T Θ : Fin d → MulAut 𝒜)
    (P : ((∀ b, Fin (2 * L b)) → 𝒜) → Prop) (Z : 𝒜 → E)
    (hP : ∀ a j G, P G →
      P (layerMove (fun b j i x ↦ slabMove (L b) (T b) (Θ b) j i x) a j G))
    (hY : ∀ a G, P G →
      ‖Z (∏ z : ZMod (2 * L a), ((T a)⁻¹ ^ z.val) ((T a ^ z.val)
        (∏ κ ∈ univ.filter (fun κ ↦ κ a = (ZMod.finEquiv (2 * L a)).symm z), G κ)))‖ ^
          (2 * L a) ≤
      ∏ z : ZMod (2 * L a), ‖Z (slabFold (L a) (T a) (Θ a) ((T a ^ z.val)
        (∏ κ ∈ univ.filter (fun κ ↦ κ a = (ZMod.finEquiv (2 * L a)).symm z), G κ)))‖)
    (G : (∀ b, Fin (2 * L b)) → 𝒜) (hG : P G) :
    ‖Z (∏ κ, G κ)‖ ^ ∏ a, (2 * L a) ≤
      ∏ κ, ‖Z (∏ κ', cellMove (fun b j i x ↦ slabMove (L b) (T b) (Θ b) j i x) κ (G κ) κ')‖ :=
  norm_pow_prod_le_prod_cellMove (fun b j i x ↦ slabMove (L b) (T b) (Θ b) j i x) P
    (fun _ G ↦ Z (∏ κ, G κ)) hP
    (fun a G hG ↦ norm_pow_prod_le_prod_layerMove_of_slabFold _ (fun _ _ _ ↦ rfl) Z G
      (hY a G hG)) G hG

/-- **A predicate preserved by `T`, `T⁻¹` and `Θ` is preserved by the slab moves.** -/
theorem slabMove_preserves {Q : 𝒜 → Prop} {T Θ : MulAut 𝒜} (hT : ∀ x, Q x → Q (T x))
    (hT' : ∀ x, Q x → Q (T⁻¹ x)) (hΘ : ∀ x, Q x → Q (Θ x)) (L : ℕ) (j i : Fin (2 * L))
    {x : 𝒜} (hx : Q x) : Q (slabMove L T Θ j i x) := by
  have hpow (U : MulAut 𝒜) (hU : ∀ x, Q x → Q (U x)) (k : ℕ) : ∀ x, Q x → Q ((U ^ k) x) := by
    induction k with
    | zero => exact fun x hx ↦ hx
    | succ k ih => exact fun x hx ↦ by rw [pow_succ', MulAut.mul_apply]; exact hU _ (ih x hx)
  unfold slabMove
  split_ifs
  · rw [MulAut.mul_apply]
    exact hpow _ hT' _ _ (hpow _ hT _ _ hx)
  · rw [MulAut.mul_apply, MulAut.mul_apply]
    exact hpow _ hT' _ _ (hΘ _ (hpow _ hT _ _ hx))

omit [SeminormedAddCommGroup E] in
/-- The slab moves of conjugated automorphisms are the conjugated slab moves. -/
theorem slabMove_mulAutConj {ℬ : Type*} [CommMonoid ℬ] (e : 𝒜 ≃* ℬ) (T Θ : MulAut ℬ) (L : ℕ)
    (j i : Fin (2 * L)) :
    slabMove L (mulAutConj e T) (mulAutConj e Θ) j i = mulAutConj e (slabMove L T Θ j i) := by
  unfold slabMove
  split_ifs <;> simp only [map_mul, map_pow, map_inv]

section MapsTo

variable {Q : ℕ → 𝒜 → Prop} {T Θ : MulAut 𝒜} {L : ℕ}

omit [SeminormedAddCommGroup E] in
/-- `T⁻¹ ^ k` moves a predicate on the layers up by `k` layers. -/
theorem inv_pow_mapsTo (hT' : ∀ j x, Q j x → Q (j + 1) (T⁻¹ x)) (k : ℕ) :
    ∀ j x, Q j x → Q (j + k) ((T⁻¹ ^ k) x) := by
  induction k with
  | zero => exact fun j x hx ↦ hx
  | succ k ih =>
    intro j x hx
    rw [pow_succ', MulAut.mul_apply, ← add_assoc]
    exact hT' _ _ (ih j x hx)

omit [SeminormedAddCommGroup E] in
/-- `T ^ j` moves the layer `j` to the layer `0` when `T ^ {2L} = 1`. -/
theorem pow_mapsTo_zero (hT : T ^ (2 * L) = 1) (hT' : ∀ j x, Q j x → Q (j + 1) (T⁻¹ x))
    (hadd : ∀ j x, Q (j + 2 * L) x → Q j x) {j : ℕ} (hj : j ≤ 2 * L) {x : 𝒜} (hx : Q j x) :
    Q 0 ((T ^ j) x) := by
  have hTj : T ^ j = T⁻¹ ^ (2 * L - j) := by
    rw [inv_pow, eq_inv_iff_mul_eq_one, ← pow_add, show j + (2 * L - j) = 2 * L by omega, hT]
  rw [hTj]
  have h := inv_pow_mapsTo hT' (2 * L - j) j x hx
  rw [show j + (2 * L - j) = 0 + 2 * L by omega] at h
  exact hadd 0 _ h

omit [SeminormedAddCommGroup E] in
/-- **The slab moves carry the layer `j` to the layer `i`** for a predicate `Q` on the layers: if
`T⁻¹` moves it up by one layer, `Θ` carries the layer `0` to the layer `2L - 1`, the layer
`j + 2L` is the layer `j` and `T ^ {2L} = 1`, then `slabMove L T Θ j i` carries `Q j` to `Q i`. -/
theorem slabMove_mapsTo (hT : T ^ (2 * L) = 1) (hT' : ∀ j x, Q j x → Q (j + 1) (T⁻¹ x))
    (hΘ : ∀ x, Q 0 x → Q (2 * L - 1) (Θ x)) (hadd : ∀ j x, Q (j + 2 * L) x → Q j x)
    (j i : Fin (2 * L)) {x : 𝒜} (hx : Q j x) : Q i (slabMove L T Θ j i x) := by
  have h0 := pow_mapsTo_zero hT hT' hadd j.isLt.le hx
  unfold slabMove
  split_ifs
  · rw [MulAut.mul_apply]
    simpa using inv_pow_mapsTo hT' i.val 0 _ h0
  · rw [MulAut.mul_apply, MulAut.mul_apply]
    have h := inv_pow_mapsTo hT' (i.val + 1) (2 * L - 1) _ (hΘ _ h0)
    rw [show 2 * L - 1 + (i.val + 1) = i.val + 2 * L by omega] at h
    exact hadd _ _ h

end MapsTo

omit [SeminormedAddCommGroup E] in
/-- **A cell predicate carried by the slab moves is kept by the layer moves.** -/
theorem layerMove_slabMove_mapsTo (T Θ : Fin d → MulAut 𝒜)
    {loc : (∀ b, Fin (2 * L b)) → 𝒜 → Prop}
    (h : ∀ a κ (j i : Fin (2 * L a)) x, loc (Function.update κ a j) x →
      loc (Function.update κ a i) (slabMove (L a) (T a) (Θ a) j i x))
    (a : Fin d) (j : Fin (2 * L a)) {G : (∀ b, Fin (2 * L b)) → 𝒜} (hG : ∀ κ, loc κ (G κ))
    (κ : ∀ b, Fin (2 * L b)) :
    loc κ (layerMove (fun b j i x ↦ slabMove (L b) (T b) (Θ b) j i x) a j G κ) := by
  have h' := h a κ j (κ a) (G (Function.update κ a j)) (hG _)
  rw [Function.update_eq_self] at h'
  exact h'

/-! ### The amplification by an invariant array -/

section Amplification

omit [SeminormedAddCommGroup E] in
/-- A fold of multiplicative maps is multiplicative. -/
theorem foldl_mul_of_map_mul {n : ℕ} (φ : Fin n → 𝒜 → 𝒜)
    (hφ : ∀ a x y, φ a (x * y) = φ a x * φ a y) (x y : 𝒜) :
    Fin.foldl n (fun z a ↦ φ a z) (x * y) =
      Fin.foldl n (fun z a ↦ φ a z) x * Fin.foldl n (fun z a ↦ φ a z) y := by
  induction n with
  | zero => simp only [Fin.foldl_zero]
  | succ n ih =>
    simp only [Fin.foldl_succ_last]
    rw [ih (fun a ↦ φ a.castSucc) (fun a ↦ hφ a.castSucc), hφ]

omit [SeminormedAddCommGroup E] in
/-- **The fold of a product is the product of the folds** for multiplicative moves. -/
theorem cellMove_mul {θ : (a : Fin d) → Fin (2 * L a) → Fin (2 * L a) → 𝒜 → 𝒜}
    (hθ : ∀ a j i x y, θ a j i (x * y) = θ a j i x * θ a j i y) (κ₀ : ∀ a, Fin (2 * L a))
    (x y : 𝒜) (κ : ∀ a, Fin (2 * L a)) :
    cellMove θ κ₀ (x * y) κ = cellMove θ κ₀ x κ * cellMove θ κ₀ y κ :=
  foldl_mul_of_map_mul (fun a ↦ θ a (κ₀ a) (κ a)) (fun a ↦ hθ a (κ₀ a) (κ a)) x y

omit [SeminormedAddCommGroup E] in
/-- **Induction along a fold**: a predicate on the number of processed indices which holds
initially and is carried by each step holds at the end. -/
theorem foldl_induction {α : Type*} {n : ℕ} (f : α → Fin n → α) (Q : ℕ → α → Prop) {x : α}
    (h0 : Q 0 x) (hs : ∀ (i : Fin n) y, Q i y → Q (i + 1) (f y i)) : Q n (Fin.foldl n f x) := by
  induction n with
  | zero => simpa only [Fin.foldl_zero] using h0
  | succ n ih =>
    rw [Fin.foldl_succ_last]
    exact hs (Fin.last n) _ (ih (fun y i ↦ f y i.castSucc) fun i y hy ↦ hs i.castSucc y hy)

omit [SeminormedAddCommGroup E] in
/-- **Equivariance under all the slab moves forces the midplane symmetry of each layer**: if
`slabMove L T Θ j i (V j) = V i` for all layers `j, i`, then `T⁻¹ (Θ (V 0)) = V 0`. The slab moves
are not a groupoid action (a move from an odd layer back to an even one does not undo the
reflection), so equivariance under all of them says that the content of the layer `0` is
invariant under `T⁻¹ Θ`, the reflection through the midplane of its own slab. -/
theorem inv_apply_apply_eq_of_slabMove_eq {T Θ : MulAut 𝒜} {L : ℕ} [NeZero L]
    {V : Fin (2 * L) → 𝒜} (hE : ∀ j i, slabMove L T Θ j i (V j) = V i) :
    T⁻¹ (Θ (V ⟨0, by have := NeZero.pos L; omega⟩)) = V ⟨0, by have := NeZero.pos L; omega⟩ := by
  have hL := NeZero.pos L
  have h01 := hE ⟨0, by omega⟩ ⟨1, by omega⟩
  have h10 := hE ⟨1, by omega⟩ ⟨0, by omega⟩
  simp only [slabMove, Nat.not_even_one, ite_false, Even.zero, ite_true, pow_zero,
    one_mul, pow_one, MulAut.mul_apply, MulAut.one_apply] at h01 h10
  rw [← h01] at h10
  have e : ∀ y, (T⁻¹ ^ (1 + 1)) y = T⁻¹ (T⁻¹ y) := fun y ↦ by
    rw [pow_succ, pow_one, MulAut.mul_apply]
  rw [e, MulAut.apply_inv_self] at h10
  exact h10

omit [CommMonoid 𝒜] [SeminormedAddCommGroup E] in
/-- **An array equivariant under the moves of each direction is invariant under the folds**: if
`θ a j i (V κ) = V κ'` whenever `κ'` is `κ` with its layer `j` of the direction `a` replaced by
`i`, then `cellMove θ κ (V κ) κ' = V κ'`. For the slab moves this equivariance includes the
symmetry of each cell content in the midplanes of its cell (`inv_apply_apply_eq_of_slabMove_eq`). -/
theorem cellMove_eq_of_layer {θ : (a : Fin d) → Fin (2 * L a) → Fin (2 * L a) → 𝒜 → 𝒜}
    (V : (∀ b, Fin (2 * L b)) → 𝒜)
    (hE : ∀ a κ (j i : Fin (2 * L a)),
      θ a j i (V (Function.update κ a j)) = V (Function.update κ a i))
    (κ κ' : ∀ b, Fin (2 * L b)) : cellMove θ κ (V κ) κ' = V κ' := by
  classical
  let ν : ℕ → ∀ b, Fin (2 * L b) := fun k b ↦ if b.val < k then κ' b else κ b
  have hν0 : ν 0 = κ := funext fun b ↦ ite_eq_right (Nat.not_lt_zero _)
  have hνd : ν d = κ' := funext fun b ↦ ite_eq_left b.isLt
  have hstep (i : Fin d) : Function.update (ν i) i (κ' i) = ν (i + 1) := by
    funext b
    rcases eq_or_ne b i with rfl | hb
    · simp [ν]
    · rw [Function.update_of_ne hb]
      have : b.val ≠ i.val := fun h ↦ hb (Fin.ext h)
      simp only [ν]
      by_cases hlt : b.val < i.val
      · rw [ite_eq_left hlt, ite_eq_left (by omega)]
      · rw [ite_eq_right hlt, ite_eq_right (by omega)]
  have hκ (i : Fin d) : Function.update (ν i) i (κ i) = ν i := by
    rw [Function.update_eq_iff]
    exact ⟨by simp [ν], fun _ _ ↦ rfl⟩
  have h := foldl_induction (fun x a ↦ θ a (κ a) (κ' a) x) (fun k y ↦ y = V (ν k))
    (x := V κ) (by rw [hν0]) fun i y hy ↦ by
      rw [hy, ← hκ i, hE, hstep]
  rw [cellMove, h, hνd]

/-- **The amplification by an invariant array** ([LP1] `eq:diag-amplified-power`): if an array
`V` of a class closed under the slab moves is invariant under the folds,
`cellMove θ κ (V κ) κ' = V κ'`, then an insertion `x` placed with `V` in the cell `κ₀`,
`G = V` except `G κ₀ = V κ₀ x`, satisfies

  `‖Z(V x)‖^{∏ 2Lₐ} ≤ ‖Z(V ∏_κ Fold_κ₀ x)‖ ‖Z(V)‖^{∏ 2Lₐ - 1}`,

`V = ∏_κ V κ`: all the cells but `κ₀` fold to `V`, and the fold of `V κ₀ x` is `V` times the
copies of `x`. -/
theorem norm_pow_le_of_cellMove [∀ a, NeZero (L a)] (T Θ : Fin d → MulAut 𝒜)
    (P : ((∀ b, Fin (2 * L b)) → 𝒜) → Prop) (Z : 𝒜 → E)
    (hP : ∀ a j G, P G →
      P (layerMove (fun b j i x ↦ slabMove (L b) (T b) (Θ b) j i x) a j G))
    (hY : ∀ a G, P G →
      ‖Z (∏ z : ZMod (2 * L a), ((T a)⁻¹ ^ z.val) ((T a ^ z.val)
        (∏ κ ∈ univ.filter (fun κ ↦ κ a = (ZMod.finEquiv (2 * L a)).symm z), G κ)))‖ ^
          (2 * L a) ≤
      ∏ z : ZMod (2 * L a), ‖Z (slabFold (L a) (T a) (Θ a) ((T a ^ z.val)
        (∏ κ ∈ univ.filter (fun κ ↦ κ a = (ZMod.finEquiv (2 * L a)).symm z), G κ)))‖)
    (V : (∀ b, Fin (2 * L b)) → 𝒜)
    (hV : ∀ κ κ', cellMove (fun b j i x ↦ slabMove (L b) (T b) (Θ b) j i x) κ (V κ) κ' = V κ')
    (κ₀ : ∀ b, Fin (2 * L b)) (x : 𝒜) (hG : P (Function.update V κ₀ (V κ₀ * x))) :
    ‖Z ((∏ κ, V κ) * x)‖ ^ ∏ a, (2 * L a) ≤
      ‖Z ((∏ κ, V κ) *
        ∏ κ, cellMove (fun b j i x ↦ slabMove (L b) (T b) (Θ b) j i x) κ₀ x κ)‖ *
        ‖Z (∏ κ, V κ)‖ ^ (∏ a, (2 * L a) - 1) := by
  classical
  have h := norm_pow_prod_le_prod_cellMove_of_slabFold T Θ P Z hP hY _ hG
  have hl : ∏ κ, Function.update V κ₀ (V κ₀ * x) κ = (∏ κ, V κ) * x := by
    rw [Finset.prod_update_of_mem (mem_univ _), sdiff_singleton_eq_erase,
      ← Finset.mul_prod_erase univ V (mem_univ κ₀), mul_right_comm]
  have hcard : (univ.erase κ₀).card = ∏ a, (2 * L a) - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_pi]
    simp only [Fintype.card_fin]
  have hr : ∏ κ, ‖Z (∏ κ', cellMove (fun b j i x ↦ slabMove (L b) (T b) (Θ b) j i x) κ
      (Function.update V κ₀ (V κ₀ * x) κ) κ')‖ =
      ‖Z ((∏ κ, V κ) *
        ∏ κ, cellMove (fun b j i x ↦ slabMove (L b) (T b) (Θ b) j i x) κ₀ x κ)‖ *
        ‖Z (∏ κ, V κ)‖ ^ (∏ a, (2 * L a) - 1) := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ κ₀), Function.update_self]
    congr 1
    · simp only [cellMove_mul (fun b j i x y ↦ map_mul (slabMove (L b) (T b) (Θ b) j i) x y),
        prod_mul_distrib, hV]
    · rw [← hcard, ← prod_const]
      refine prod_congr rfl fun κ hκ ↦ ?_
      rw [Function.update_of_ne (ne_of_mem_erase hκ)]
      simp only [hV]
  rwa [hl, hr] at h

/-- **[LP1] `eq:diag-amplified-power`**: in the ratio form, for `Z(V) ≠ 0`,
`‖Z(V x) / Z(V)‖^{∏ 2Lₐ} ≤ ‖Z(V ∏_κ Fold_κ₀ x) / Z(V)‖`. -/
theorem norm_div_pow_le_of_cellMove {E : Type*} [NormedField E] [∀ a, NeZero (L a)]
    (T Θ : Fin d → MulAut 𝒜)
    (P : ((∀ b, Fin (2 * L b)) → 𝒜) → Prop) (Z : 𝒜 → E)
    (hP : ∀ a j G, P G →
      P (layerMove (fun b j i x ↦ slabMove (L b) (T b) (Θ b) j i x) a j G))
    (hY : ∀ a G, P G →
      ‖Z (∏ z : ZMod (2 * L a), ((T a)⁻¹ ^ z.val) ((T a ^ z.val)
        (∏ κ ∈ univ.filter (fun κ ↦ κ a = (ZMod.finEquiv (2 * L a)).symm z), G κ)))‖ ^
          (2 * L a) ≤
      ∏ z : ZMod (2 * L a), ‖Z (slabFold (L a) (T a) (Θ a) ((T a ^ z.val)
        (∏ κ ∈ univ.filter (fun κ ↦ κ a = (ZMod.finEquiv (2 * L a)).symm z), G κ)))‖)
    (V : (∀ b, Fin (2 * L b)) → 𝒜)
    (hV : ∀ κ κ', cellMove (fun b j i x ↦ slabMove (L b) (T b) (Θ b) j i x) κ (V κ) κ' = V κ')
    (κ₀ : ∀ b, Fin (2 * L b)) (x : 𝒜) (hG : P (Function.update V κ₀ (V κ₀ * x)))
    (hZ : Z (∏ κ, V κ) ≠ 0) :
    ‖Z ((∏ κ, V κ) * x) / Z (∏ κ, V κ)‖ ^ ∏ a, (2 * L a) ≤
      ‖Z ((∏ κ, V κ) *
        ∏ κ, cellMove (fun b j i x ↦ slabMove (L b) (T b) (Θ b) j i x) κ₀ x κ) /
          Z (∏ κ, V κ)‖ := by
  have h := norm_pow_le_of_cellMove T Θ P Z hP hY V hV κ₀ x hG
  have hpos : 0 < ‖Z (∏ κ, V κ)‖ := norm_pos_iff.2 hZ
  have hn : 1 ≤ ∏ a, (2 * L a) :=
    Finset.one_le_prod fun a _ ↦ by have := NeZero.pos (L a); omega
  rw [norm_div, norm_div, div_pow, div_le_div_iff₀ (pow_pos hpos _) hpos]
  calc (‖Z ((∏ κ, V κ) * x)‖ ^ ∏ a, (2 * L a)) * ‖Z (∏ κ, V κ)‖
      ≤ ‖Z ((∏ κ, V κ) *
          ∏ κ, cellMove (fun b j i x ↦ slabMove (L b) (T b) (Θ b) j i x) κ₀ x κ)‖ *
          ‖Z (∏ κ, V κ)‖ ^ (∏ a, (2 * L a) - 1) * ‖Z (∏ κ, V κ)‖ :=
        mul_le_mul_of_nonneg_right h hpos.le
    _ = _ := by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]

end Amplification

end MeasureTheory.GibbsMeasure
