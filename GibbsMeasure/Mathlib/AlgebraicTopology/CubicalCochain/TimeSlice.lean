/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Basic

/-!
# Time slices of the cubical complex of a product

Let `T × Y` be a product lattice: a time factor `T` with step `τ` and a spatial lattice `Y` with
steps `e' : Fin n → Y`. Its steps in the directions `Fin (n + 1)` are
`timeSteps τ e' = Fin.cons (τ, 0) (fun i ↦ (0, e' i))`; the time direction is `0`, the least
direction. A cell of `T × Y` either is **spatial**, `{t} × c` with `c` a cell of `Y`
(`spatialCell t c`), or spans the time direction, `[t, t + τ] × c` (`temporalCell t c`), and
every cell is exactly one of these (`cellEquiv`). The **spatial and temporal slices** of a cochain
`u` at the time `t` are `u (spatialCell t ·)` and `u (temporalCell t ·)` (`spatialSlice`,
`temporalSlice`).

The coboundary splits accordingly (`coboundary_spatialCell`, `coboundary_temporalCell`):

* `(d u)({t} × c) = (d (u at t))(c)`: the spatial part of `d` is the coboundary of `Y`;
* `(d u)([t, t + τ] × c) = u({t + τ} × c) - u({t} × c) - (d (temporal part of u at t))(c)`.

For a lattice gauge field `A` on the links of `T × Y` with spatial slices `A_t` and temporal links
`a_t`, the second formula is the electric field strength `F^el_t = A_{t+1} - A_t - d a_t`, and the
first one the magnetic field strength `F^mag_t = d A_t`; for an integer flux `z` on the
plaquettes, closedness on the cubes `[t, t + τ] × σ` is `z^mag_{t+1} - z^mag_t = d z^el_t`.

## Main results

* `spatialCell`, `temporalCell`, `cellEquiv`, `vertexCellEquiv`: the cells of `T × Y`.
* `spatialSlice`, `temporalSlice`: the slices of a cochain.
* `coboundary_spatialCell`, `coboundary_temporalCell`: the coboundary in time slices.

## References

* [LP] *Reflection positivity for chamber QED on the infinite lattice* (paper host, `LPM1`), §5.1:
  `eq:slab-slice-curvatures`.
-/

@[expose] public section

open Finset

namespace CubicalCochain

variable {T Y R : Type*} [CommRing R] {n k : ℕ}

/-- **The steps of a product lattice** `T × Y`: the time step `(τ, 0)` in the direction `0`, the
spatial steps `(0, e' i)` in the directions `i.succ`. -/
def timeSteps [Zero T] [Zero Y] (τ : T) (e' : Fin n → Y) : Fin (n + 1) → T × Y :=
  Fin.cons (τ, 0) fun i ↦ (0, e' i)

@[simp]
theorem timeSteps_zero [Zero T] [Zero Y] (τ : T) (e' : Fin n → Y) :
    timeSteps τ e' 0 = (τ, 0) :=
  rfl

@[simp]
theorem timeSteps_succ [Zero T] [Zero Y] (τ : T) (e' : Fin n → Y) (i : Fin n) :
    timeSteps τ e' i.succ = (0, e' i) :=
  rfl

theorem timeSteps_succEmb [Zero T] [Zero Y] (τ : T) (e' : Fin n → Y) (i : Fin n) :
    timeSteps τ e' (Fin.succEmb n i) = (0, e' i) :=
  rfl

/-! ### The spatial and temporal cells -/

/-- The spatial directions of a cell of `Y`, as directions of `T × Y`. -/
def succDirs (D : Set.powersetCard (Fin n) k) : Set.powersetCard (Fin (n + 1)) k :=
  Set.powersetCard.ofCard (s := (D : Finset (Fin n)).map (Fin.succEmb n))
    (by rw [card_map, Set.powersetCard.card_eq])

theorem zero_notMem_map_succEmb (D : Finset (Fin n)) :
    (0 : Fin (n + 1)) ∉ D.map (Fin.succEmb n) := by
  simp [Fin.succ_ne_zero]

theorem map_succEmb_erase_succEmb (D : Finset (Fin n)) (j : Fin n) :
    (D.map (Fin.succEmb n)).erase (Fin.succEmb n j) = (D.erase j).map (Fin.succEmb n) :=
  (map_erase _ _ _).symm

theorem card_filter_map_succEmb_lt (D : Finset (Fin n)) (j : Fin n)
    [DecidablePred (· < Fin.succEmb n j)] [DecidablePred (· < j)] :
    #{i ∈ D.map (Fin.succEmb n) | i < Fin.succEmb n j} = #{i ∈ D | i < j} := by
  rw [filter_map, card_map]
  exact congrArg card (filter_congr fun i _ ↦ by simp [Fin.succ_lt_succ_iff])

theorem card_filter_insert_zero_map_succEmb_lt (D : Finset (Fin n)) (j : Fin n)
    [DecidablePred (· < Fin.succEmb n j)] [DecidablePred (· < j)] :
    #{i ∈ insert 0 (D.map (Fin.succEmb n)) | i < Fin.succEmb n j} = #{i ∈ D | i < j} + 1 := by
  have hpos : (0 : Fin (n + 1)) < Fin.succEmb n j := Fin.succ_pos j
  rw [filter_insert, ite_eq_left hpos, card_insert_of_notMem
    (fun h ↦ zero_notMem_map_succEmb D (mem_filter.1 h).1), card_filter_map_succEmb_lt]

/-- The directions of a cell of `Y` together with the time direction. -/
def consDirs (D : Set.powersetCard (Fin n) k) : Set.powersetCard (Fin (n + 1)) (k + 1) :=
  Set.powersetCard.ofCard (s := insert 0 ((D : Finset (Fin n)).map (Fin.succEmb n)))
    (by rw [card_insert_of_notMem (zero_notMem_map_succEmb _), card_map,
      Set.powersetCard.card_eq])

@[simp]
theorem coe_succDirs (D : Set.powersetCard (Fin n) k) :
    ((succDirs D : Set.powersetCard (Fin (n + 1)) k) : Finset (Fin (n + 1))) =
      (D : Finset (Fin n)).map (Fin.succEmb n) :=
  rfl

@[simp]
theorem coe_consDirs (D : Set.powersetCard (Fin n) k) :
    ((consDirs D : Set.powersetCard (Fin (n + 1)) (k + 1)) : Finset (Fin (n + 1))) =
      insert 0 ((D : Finset (Fin n)).map (Fin.succEmb n)) :=
  rfl

/-- **The spatial cell** `{t} × c`. -/
def spatialCell (t : T) (c : CubicalCell Y (Fin n) k) : CubicalCell (T × Y) (Fin (n + 1)) k :=
  ⟨(t, c.site), succDirs c.dirs⟩

/-- **The temporal cell** `[t, t + τ] × c`. -/
def temporalCell (t : T) (c : CubicalCell Y (Fin n) k) :
    CubicalCell (T × Y) (Fin (n + 1)) (k + 1) :=
  ⟨(t, c.site), consDirs c.dirs⟩

/-- **The spatial slice** of a cochain at the time `t`. -/
def spatialSlice (t : T) (u : CubicalCell (T × Y) (Fin (n + 1)) k → R) :
    CubicalCell Y (Fin n) k → R :=
  fun c ↦ u (spatialCell t c)

/-- **The temporal slice** of a cochain at the time `t`: its values on the cells
`[t, t + τ] × c`. -/
def temporalSlice (t : T) (u : CubicalCell (T × Y) (Fin (n + 1)) (k + 1) → R) :
    CubicalCell Y (Fin n) k → R :=
  fun c ↦ u (temporalCell t c)

theorem extend_map_succEmb (t : T) (u : CubicalCell (T × Y) (Fin (n + 1)) k → R) (y : Y)
    (D : Finset (Fin n)) :
    extend k u (t, y) (D.map (Fin.succEmb n)) = extend k (spatialSlice t u) y D := by
  simp only [extend_apply, card_map]
  split_ifs with h
  · simp only [spatialSlice, spatialCell]
    congr 2
  · rfl

theorem extend_insert_zero_map_succEmb (t : T) (u : CubicalCell (T × Y) (Fin (n + 1)) (k + 1) → R)
    (y : Y) (D : Finset (Fin n)) :
    extend (k + 1) u (t, y) (insert 0 (D.map (Fin.succEmb n))) =
      extend k (temporalSlice t u) y D := by
  simp only [extend_apply, card_insert_of_notMem (zero_notMem_map_succEmb D), card_map,
    add_left_inj]
  split_ifs with h
  · simp only [temporalSlice, temporalCell]
    congr 2
  · rfl

/-! ### Every cell is spatial or temporal -/

theorem map_succEmb_preimage_succ {D : Finset (Fin (n + 1))} (hD : (0 : Fin (n + 1)) ∉ D) :
    (D.preimage Fin.succ (Fin.succ_injective n).injOn).map (Fin.succEmb n) = D := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [hD, Fin.succ_ne_zero]
  · simp

theorem card_preimage_succ {D : Finset (Fin (n + 1))} (hD : (0 : Fin (n + 1)) ∉ D) :
    #(D.preimage Fin.succ (Fin.succ_injective n).injOn) = #D := by
  conv_rhs => rw [← map_succEmb_preimage_succ hD]
  rw [card_map]

/-- The cell of `Y` underlying a cell of `T × Y` that does not span the time direction. -/
noncomputable def spatialPart (c : CubicalCell (T × Y) (Fin (n + 1)) k)
    (h : (0 : Fin (n + 1)) ∉ (c.dirs : Finset _)) : CubicalCell Y (Fin n) k :=
  ⟨c.site.2, Set.powersetCard.ofCard (s := (c.dirs : Finset (Fin (n + 1))).preimage Fin.succ
    (Fin.succ_injective n).injOn) (by rw [card_preimage_succ h, Set.powersetCard.card_eq])⟩

/-- The cell of `Y` underlying a cell of `T × Y` that spans the time direction. -/
noncomputable def temporalPart (c : CubicalCell (T × Y) (Fin (n + 1)) (k + 1))
    (h : (0 : Fin (n + 1)) ∈ (c.dirs : Finset _)) : CubicalCell Y (Fin n) k :=
  ⟨c.site.2, Set.powersetCard.ofCard
    (s := ((c.dirs : Finset (Fin (n + 1))).erase 0).preimage Fin.succ (Fin.succ_injective n).injOn)
    (by rw [card_preimage_succ (notMem_erase 0 _), card_erase_of_mem h, Set.powersetCard.card_eq,
      Nat.add_sub_cancel])⟩

/-- **Every cell of `T × Y` is spatial or temporal**:
`(T × Y)^{k+1} ≃ T × Y^{k+1} ⊕ T × Y^k`, `{t} × c ↤ (t, c)`, `[t, t + τ] × c ↤ (t, c)`. -/
noncomputable def cellEquiv :
    (T × CubicalCell Y (Fin n) (k + 1)) ⊕ (T × CubicalCell Y (Fin n) k) ≃
      CubicalCell (T × Y) (Fin (n + 1)) (k + 1) where
  toFun := Sum.elim (fun p ↦ spatialCell p.1 p.2) (fun p ↦ temporalCell p.1 p.2)
  invFun c := if h : (0 : Fin (n + 1)) ∈ (c.dirs : Finset _) then
      .inr (c.site.1, temporalPart c h) else .inl (c.site.1, spatialPart c h)
  left_inv p := by
    rcases p with ⟨t, c⟩ | ⟨t, c⟩
    · have h : (0 : Fin (n + 1)) ∉ ((spatialCell t c).dirs : Finset _) :=
        zero_notMem_map_succEmb _
      change (if h0 : (0 : Fin (n + 1)) ∈ ((spatialCell t c).dirs : Finset _) then _ else _) = _
      rw [dite_eq_right h]
      congr 1
      refine Prod.ext rfl (CubicalCell.ext rfl (Subtype.ext ?_))
      exact preimage_map (Fin.succEmb n) _
    · have h : (0 : Fin (n + 1)) ∈ ((temporalCell t c).dirs : Finset _) := mem_insert_self _ _
      change (if h0 : (0 : Fin (n + 1)) ∈ ((temporalCell t c).dirs : Finset _) then _ else _) = _
      rw [dite_eq_left h]
      congr 1
      refine Prod.ext rfl (CubicalCell.ext rfl (Subtype.ext ?_))
      change (((insert 0 ((c.dirs : Finset (Fin n)).map (Fin.succEmb n))).erase 0).preimage
        Fin.succ (Fin.succ_injective n).injOn) = _
      simp only [erase_insert (zero_notMem_map_succEmb _)]
      exact preimage_map (Fin.succEmb n) _
  right_inv c := by
    by_cases h : (0 : Fin (n + 1)) ∈ (c.dirs : Finset _)
    · change Sum.elim _ _ (if h0 : (0 : Fin (n + 1)) ∈ (c.dirs : Finset _) then _ else _) = _
      rw [dite_eq_left h, Sum.elim_inr]
      refine CubicalCell.ext rfl (Subtype.ext ?_)
      change insert 0 ((((c.dirs : Finset (Fin (n + 1))).erase 0).preimage Fin.succ
        (Fin.succ_injective n).injOn).map (Fin.succEmb n)) = _
      rw [map_succEmb_preimage_succ (notMem_erase 0 _), insert_erase h]
    · change Sum.elim _ _ (if h0 : (0 : Fin (n + 1)) ∈ (c.dirs : Finset _) then _ else _) = _
      rw [dite_eq_right h, Sum.elim_inl]
      refine CubicalCell.ext rfl (Subtype.ext ?_)
      exact map_succEmb_preimage_succ h

@[simp]
theorem cellEquiv_inl (t : T) (c : CubicalCell Y (Fin n) (k + 1)) :
    cellEquiv (.inl (t, c)) = spatialCell t c :=
  rfl

@[simp]
theorem cellEquiv_inr (t : T) (c : CubicalCell Y (Fin n) k) :
    cellEquiv (.inr (t, c)) = temporalCell t c :=
  rfl

/-- **The vertices of `T × Y`** are the pairs of a time and a vertex of `Y`. -/
noncomputable def vertexCellEquiv :
    T × CubicalCell Y (Fin n) 0 ≃ CubicalCell (T × Y) (Fin (n + 1)) 0 where
  toFun p := spatialCell p.1 p.2
  invFun c := (c.site.1, ⟨c.site.2, Set.powersetCard.ofCard (s := ∅) card_empty⟩)
  left_inv p := by
    obtain ⟨t, c⟩ := p
    refine Prod.ext rfl (CubicalCell.ext rfl (Subtype.ext ?_))
    exact (card_eq_zero.1 (Set.powersetCard.card_eq c.dirs)).symm
  right_inv c := by
    refine CubicalCell.ext rfl (Subtype.ext ?_)
    change ((∅ : Finset (Fin n)).map (Fin.succEmb n)) = _
    rw [map_empty]
    exact (card_eq_zero.1 (Set.powersetCard.card_eq c.dirs)).symm

variable [AddCommGroup T] [AddCommGroup Y]

/-- **The spatial part of the coboundary** is the coboundary of the slice:
`(d u)({t} × c) = (d (u at t))(c)`. -/
theorem coboundary_spatialCell (τ : T) (e' : Fin n → Y)
    (u : CubicalCell (T × Y) (Fin (n + 1)) k → R) (t : T) (c : CubicalCell Y (Fin n) (k + 1)) :
    coboundary (timeSteps τ e') k u (spatialCell t c) =
      coboundary e' k (spatialSlice t u) c := by
  rw [coboundary_apply, coboundary_apply]
  simp only [spatialCell, coe_succDirs, sum_map]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [card_filter_map_succEmb_lt, timeSteps_succEmb, map_succEmb_erase_succEmb, Prod.mk_add_mk,
    add_zero, extend_map_succEmb, extend_map_succEmb]

/-- **The temporal part of the coboundary**:
`(d u)([t, t + τ] × c) = u({t + τ} × c) - u({t} × c) - (d (temporal part of u at t))(c)`. -/
theorem coboundary_temporalCell (τ : T) (e' : Fin n → Y)
    (u : CubicalCell (T × Y) (Fin (n + 1)) (k + 1) → R) (t : T)
    (c : CubicalCell Y (Fin n) (k + 1)) :
    coboundary (timeSteps τ e') (k + 1) u (temporalCell t c) =
      spatialSlice (t + τ) u c - spatialSlice t u c -
        coboundary e' k (temporalSlice t u) c := by
  rw [coboundary_apply, coboundary_apply]
  simp only [temporalCell, coe_consDirs]
  rw [sum_insert (zero_notMem_map_succEmb _), sum_map]
  have h0 : #{i ∈ insert 0 ((c.dirs : Finset (Fin n)).map (Fin.succEmb n)) | i < 0} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro i _
    exact Fin.not_lt_zero i
  rw [h0, pow_zero, one_mul, erase_insert (zero_notMem_map_succEmb _), timeSteps_zero,
    Prod.mk_add_mk, add_zero, extend_map_succEmb, extend_map_succEmb,
    extend_apply_of_card_eq _ _ (Set.powersetCard.card_eq _),
    extend_apply_of_card_eq _ _ (Set.powersetCard.card_eq _), sub_eq_add_neg _ (∑ _ ∈ _, _),
    ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  have hne : (0 : Fin (n + 1)) ≠ Fin.succEmb n j := (Fin.succ_ne_zero j).symm
  rw [card_filter_insert_zero_map_succEmb_lt, pow_succ, timeSteps_succEmb, Prod.mk_add_mk,
    add_zero, erase_insert_of_ne hne, map_succEmb_erase_succEmb,
    extend_insert_zero_map_succEmb, extend_insert_zero_map_succEmb]
  ring

end CubicalCochain
