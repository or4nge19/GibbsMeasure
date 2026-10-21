/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberGraphLayers
public import GibbsMeasure.Model.ChamberDirac.Reflection
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.TimeSlice
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockCyclic

/-!
# The time slabs of the chamber Dirac matrix

On the photon lattice `T × Y`, with the time step `τ` and the spatial steps `e'` (`timeHom`), the
chamber sites `((t, y), r)` lie above the site plane `t` (sign `r.left 0 = 1`) or below it
(`r.left 0 = -1`). The slab of the time `t` consists of the **lower half-slab** of the sites
`((t, y), r)` with `r.left 0 = 1` (`lowerChamber t`) and the **upper half-slab** of the sites
`((t + τ, y), R₀ r)` (`upperChamber t`), `R₀ = timeFlip` the reflection of the time coordinate;
both are labelled by `Y × {r // r.left 0 = 1}`.

Along a bond the sign changes exactly at the **crossing bonds** (`left_chamberNeighbor_zero`):
type `n + 1` at a site whose largest coordinate is the time (`r.right 0 = 0`), crossing the link
plane `t + 1/2` and moving the photon site by `± τ` (`fst_fst_chamberNeighbor`), and type `0` at a
site whose smallest coordinate is the time (`r.right⁻¹ 0 = n`), crossing the site plane `t`. Both
reflect the time coordinate (`snd_chamberNeighbor_of_crossing`) and keep the spatial position.

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §5.1, the proof of `eq:slab-slice-determinant`.
-/

@[expose] public section

open Equiv Finset Function Matrix SemidirectProduct CubicalCochain CubicalCell

namespace AffineSignedPerm

variable {n : ℕ} {T Y : Type*} [AddCommGroup T] [AddCommGroup Y]

/-! ### The lattice of time slices -/

/-- **The lattice map of the time steps**: `v ↦ (v₀ τ, ∑ⱼ v_{j+1} e'ⱼ)`. -/
def timeHom (τ : T) (e' : Fin n → Y) : (Fin (n + 1) → ℤ) →+ T × Y where
  toFun v := (v 0 • τ, ∑ j, v j.succ • e' j)
  map_zero' := by simp
  map_add' v w := by simp [add_zsmul, Finset.sum_add_distrib]

theorem timeHom_apply (τ : T) (e' : Fin n → Y) (v : Fin (n + 1) → ℤ) :
    timeHom τ e' v = (v 0 • τ, ∑ j, v j.succ • e' j) :=
  rfl

theorem timeHom_single (τ : T) (e' : Fin n → Y) (μ : Fin (n + 1)) :
    timeHom τ e' (Pi.single μ 1) = timeSteps τ e' μ := by
  induction μ using Fin.cases with
  | zero => simp [timeHom_apply, timeSteps]
  | succ j =>
    simp only [timeHom_apply, timeSteps_succ, Prod.mk.injEq]
    refine ⟨by simp [Fin.succ_ne_zero], ?_⟩
    rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi]) (by simp)]
    simp

theorem fun_timeHom_single (τ : T) (e' : Fin n → Y) :
    (fun μ ↦ timeHom τ e' (Pi.single μ 1)) = timeSteps τ e' :=
  funext (timeHom_single τ e')

/-- **The reflection of the time coordinate**, `R₀ = diag(-1, 1, …, 1)`. -/
def timeFlip : SignedPerm (Fin (n + 1)) :=
  inl (Pi.mulSingle 0 (-1))

theorem timeFlip_mul_self : (timeFlip : SignedPerm (Fin (n + 1))) * timeFlip = 1 := by
  rw [timeFlip, ← inl.map_mul, ← Pi.mulSingle_mul]
  simp

theorem left_timeFlip_mul_zero (r : SignedPerm (Fin (n + 1))) :
    (timeFlip * r).left 0 = -r.left 0 := by
  simp [timeFlip, SignedPerm.mul_left_apply]

theorem right_timeFlip_mul (r : SignedPerm (Fin (n + 1))) : (timeFlip * r).right = r.right := by
  simp [timeFlip]

/-! ### Bonds across the time planes -/

variable {X : Type*} [AddCommGroup X]

theorem left_chamberNeighbor_zero (p : (Fin (n + 1) → ℤ) →+ X)
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    (chamberNeighbor p x i).2.left 0 =
      if (i = 0 ∧ x.2.right⁻¹ 0 = Fin.last n) ∨ (i = Fin.last (n + 1) ∧ x.2.right⁻¹ 0 = 0) then
        -x.2.left 0 else x.2.left 0 := by
  have h := layerSign_mul_wallReflection 0 (inr x.2) i
  simp only [layerSign, modulusIndex, mul_right, right_inr] at h
  rw [chamberNeighbor_snd]
  refine Units.val_injective ?_
  rw [h]
  have e1 : ((i : ℕ) = 0 ∧ ((x.2.right⁻¹ 0 : Fin (n + 1)) : ℕ) = n) ↔
      (i = 0 ∧ x.2.right⁻¹ 0 = Fin.last n) := by
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]
  have e2 : ((i : ℕ) = n + 1 ∧ ((x.2.right⁻¹ 0 : Fin (n + 1)) : ℕ) = 0) ↔
      (i = Fin.last (n + 1) ∧ x.2.right⁻¹ 0 = 0) := by
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]
  simp only [e1, e2]
  split_ifs <;> simp

theorem mul_inl_mulSingle_eq_timeFlip_mul {r : SignedPerm (Fin (n + 1))} {j : Fin (n + 1)}
    (h : r.right⁻¹ 0 = j) : r * inl (Pi.mulSingle j (-1)) = timeFlip * r := by
  refine SemidirectProduct.ext (funext fun μ ↦ ?_) (by simp [timeFlip])
  rw [SignedPerm.mul_left_apply, SignedPerm.mul_left_apply, timeFlip, left_inl, left_inl,
    right_inl, inv_one, Perm.one_apply, mul_comm]
  congr 1
  by_cases hμ : μ = 0
  · subst hμ
    simp [h]
  · have : r.right⁻¹ μ ≠ j := fun h' ↦ hμ (r.right⁻¹.injective (h'.trans h.symm))
    rw [Pi.mulSingle_eq_of_ne this, Pi.mulSingle_eq_of_ne hμ]

/-- **The crossing bonds reflect the time coordinate**: a bond of type `0` at a site whose
smallest coordinate is the time, or of type `n + 1` at a site whose largest coordinate is the
time, ends at the site with linear part `R₀ r`. -/
theorem snd_chamberNeighbor_of_crossing (p : (Fin (n + 1) → ℤ) →+ X)
    {x : X × SignedPerm (Fin (n + 1))} {i : Fin (n + 2)}
    (h : (i = 0 ∧ x.2.right⁻¹ 0 = Fin.last n) ∨ (i = Fin.last (n + 1) ∧ x.2.right⁻¹ 0 = 0)) :
    (chamberNeighbor p x i).2 = timeFlip * x.2 := by
  rw [chamberNeighbor_snd]
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [wallReflection_zero, right_inr, mul_inl_mulSingle_eq_timeFlip_mul h]
  · rw [wallReflection_last, mul_inl_mulSingle_eq_timeFlip_mul h]

variable (τ : T) (e' : Fin n → Y)

/-- **The time along a bond**: only a bond of type `n + 1` at a site whose largest coordinate is
the time moves it, by `± τ` with the sign of the site. -/
theorem fst_fst_chamberNeighbor (x : (T × Y) × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    (chamberNeighbor (timeHom τ e') x i).1.1 = x.1.1 +
      if i = Fin.last (n + 1) ∧ x.2.right⁻¹ 0 = 0 then (x.2.left 0 : ℤ) • τ else 0 := by
  have h := translationPart_mul_wallReflection_apply 0 (inr x.2) i
  rw [translationPart_mul, translationPart_inr, zero_add, right_inr] at h
  simp only [layerSign, modulusIndex, right_inr, Pi.zero_apply, zero_add] at h
  have e2 : ((i : ℕ) = n + 1 ∧ ((x.2.right⁻¹ 0 : Fin (n + 1)) : ℕ) = 0) ↔
      (i = Fin.last (n + 1) ∧ x.2.right⁻¹ 0 = 0) := by
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]
  simp only [e2] at h
  simp only [chamberNeighbor, chamberAct, Prod.fst_add, timeHom_apply, h]
  split_ifs <;> simp

/-- **The spatial position along a crossing bond** is unchanged. -/
theorem fst_snd_chamberNeighbor_of_crossing {x : (T × Y) × SignedPerm (Fin (n + 1))}
    {i : Fin (n + 2)}
    (h : (i = 0 ∧ x.2.right⁻¹ 0 = Fin.last n) ∨ (i = Fin.last (n + 1) ∧ x.2.right⁻¹ 0 = 0)) :
    (chamberNeighbor (timeHom τ e') x i).1.2 = x.1.2 := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, h⟩
  · rw [chamberNeighbor_fst_of_ne _ _ (Fin.last_pos.ne)]
  · have h0 : x.2.right 0 = 0 := (Equiv.Perm.inv_eq_iff_eq.1 h).symm
    rw [chamberNeighbor_last_fst, h0, timeHom_single]
    simp [timeSteps]

/-- Along a bond which keeps the sign, the time is unchanged. -/
theorem fst_fst_chamberNeighbor_of_left_eq {x : (T × Y) × SignedPerm (Fin (n + 1))}
    {i : Fin (n + 2)} (h : (chamberNeighbor (timeHom τ e') x i).2.left 0 = x.2.left 0) :
    (chamberNeighbor (timeHom τ e') x i).1.1 = x.1.1 := by
  rw [fst_fst_chamberNeighbor]
  rw [left_chamberNeighbor_zero] at h
  split_ifs with h'
  · rw [ite_eq_left (Or.inr h')] at h
    exact absurd h (by rcases Int.units_eq_one_or (x.2.left 0) with h1 | h1 <;> simp [h1])
  · rw [add_zero]

/-! ### The half-slabs -/

/-- The labels `(y, r)`, `r.left 0 = 1`, of the chamber sites of a half-slab. -/
abbrev SlabLabel (n : ℕ) (Y : Type*) := Y × {r : SignedPerm (Fin (n + 1)) // r.left 0 = 1}

/-- **The lower half-slab of the slab `t`**: the sites `((t, y), r)` above the site plane `t`. -/
def lowerChamber (t : T) (c : SlabLabel n Y) : (T × Y) × SignedPerm (Fin (n + 1)) :=
  ((t, c.1), c.2.1)

/-- **The upper half-slab of the slab `t`**: the sites `((t + τ, y), R₀ r)` below the site
plane `t + τ`. -/
def upperChamber (t : T) (c : SlabLabel n Y) : (T × Y) × SignedPerm (Fin (n + 1)) :=
  ((t + τ, c.1), timeFlip * c.2.1)

omit [AddCommGroup T] [AddCommGroup Y] in
@[simp]
theorem left_lowerChamber (t : T) (c : SlabLabel n Y) : (lowerChamber t c).2.left 0 = 1 :=
  c.2.2

omit [AddCommGroup Y] in
@[simp]
theorem left_upperChamber (t : T) (c : SlabLabel n Y) :
    (upperChamber τ t c).2.left 0 = -1 := by
  rw [upperChamber, left_timeFlip_mul_zero, c.2.2]

omit [AddCommGroup Y] in
@[simp]
theorem right_upperChamber (t : T) (c : SlabLabel n Y) :
    (upperChamber τ t c).2.right = c.2.1.right :=
  right_timeFlip_mul _

omit [AddCommGroup T] [AddCommGroup Y] in
theorem lowerChamber_injective : Injective fun tc : T × SlabLabel n Y ↦
    lowerChamber (Y := Y) tc.1 tc.2 := by
  rintro ⟨t, y, r⟩ ⟨t', y', r'⟩ h
  simp only [lowerChamber, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, h⟩ := h
  rw [Subtype.ext h]

omit [AddCommGroup Y] in
theorem upperChamber_injective : Injective fun tc : T × SlabLabel n Y ↦
    upperChamber τ tc.1 tc.2 := by
  rintro ⟨t, y, r⟩ ⟨t', y', r'⟩ h
  simp only [upperChamber, Prod.mk.injEq, add_left_inj, mul_right_inj] at h
  obtain ⟨⟨rfl, rfl⟩, h⟩ := h
  rw [Subtype.ext h]

omit [AddCommGroup Y] in
theorem lowerChamber_ne_upperChamber (t t' : T) (c c' : SlabLabel n Y) :
    lowerChamber t c ≠ upperChamber τ t' c' := fun h ↦ by
  have := congrArg (fun x ↦ x.2.left 0) h
  simp only [left_lowerChamber, left_upperChamber] at this
  exact absurd this (by decide)

theorem chamberNeighbor_lowerChamber_last (t : T) {c : SlabLabel n Y}
    (hc : c.2.1.right⁻¹ 0 = 0) :
    chamberNeighbor (timeHom τ e') (lowerChamber t c) (Fin.last (n + 1)) = upperChamber τ t c := by
  have hx : (Fin.last (n + 1) = 0 ∧ (lowerChamber t c).2.right⁻¹ 0 = Fin.last n) ∨
      (Fin.last (n + 1) = Fin.last (n + 1) ∧ (lowerChamber t c).2.right⁻¹ 0 = 0) :=
    Or.inr ⟨rfl, hc⟩
  refine Prod.ext (Prod.ext ?_ (fst_snd_chamberNeighbor_of_crossing τ e' hx))
    (snd_chamberNeighbor_of_crossing _ hx)
  rw [fst_fst_chamberNeighbor, ite_eq_left ⟨rfl, hc⟩]
  simp [lowerChamber, upperChamber, c.2.2]

theorem chamberNeighbor_upperChamber_last (t : T) {c : SlabLabel n Y}
    (hc : c.2.1.right⁻¹ 0 = 0) :
    chamberNeighbor (timeHom τ e') (upperChamber τ t c) (Fin.last (n + 1)) = lowerChamber t c := by
  have hc' : (upperChamber τ t c).2.right⁻¹ 0 = 0 := by rw [right_upperChamber, hc]
  have hx : (Fin.last (n + 1) = 0 ∧ (upperChamber τ t c).2.right⁻¹ 0 = Fin.last n) ∨
      (Fin.last (n + 1) = Fin.last (n + 1) ∧ (upperChamber τ t c).2.right⁻¹ 0 = 0) :=
    Or.inr ⟨rfl, hc'⟩
  refine Prod.ext (Prod.ext ?_ (fst_snd_chamberNeighbor_of_crossing τ e' hx))
    ((snd_chamberNeighbor_of_crossing _ hx).trans ?_)
  · rw [fst_fst_chamberNeighbor, ite_eq_left ⟨rfl, hc'⟩, left_upperChamber]
    simp [lowerChamber, upperChamber]
  · simp [upperChamber, lowerChamber, ← mul_assoc, timeFlip_mul_self]

theorem chamberNeighbor_lowerChamber_zero (t : T) {c : SlabLabel n Y}
    (hc : c.2.1.right⁻¹ 0 = Fin.last n) :
    chamberNeighbor (timeHom τ e') (lowerChamber t c) 0 = upperChamber τ (t - τ) c := by
  have hx : ((0 : Fin (n + 2)) = 0 ∧ (lowerChamber t c).2.right⁻¹ 0 = Fin.last n) ∨
      ((0 : Fin (n + 2)) = Fin.last (n + 1) ∧ (lowerChamber t c).2.right⁻¹ 0 = 0) :=
    Or.inl ⟨rfl, hc⟩
  refine Prod.ext (Prod.ext ?_ (fst_snd_chamberNeighbor_of_crossing τ e' hx))
    (snd_chamberNeighbor_of_crossing _ hx)
  rw [fst_fst_chamberNeighbor, ite_eq_right (fun h ↦ (Fin.last_pos (n := n)).ne h.1)]
  simp [lowerChamber, upperChamber]

theorem chamberNeighbor_upperChamber_zero (t : T) {c : SlabLabel n Y}
    (hc : c.2.1.right⁻¹ 0 = Fin.last n) :
    chamberNeighbor (timeHom τ e') (upperChamber τ t c) 0 = lowerChamber (t + τ) c := by
  have hc' : (upperChamber τ t c).2.right⁻¹ 0 = Fin.last n := by rw [right_upperChamber, hc]
  have hx : ((0 : Fin (n + 2)) = 0 ∧ (upperChamber τ t c).2.right⁻¹ 0 = Fin.last n) ∨
      ((0 : Fin (n + 2)) = Fin.last (n + 1) ∧ (upperChamber τ t c).2.right⁻¹ 0 = 0) :=
    Or.inl ⟨rfl, hc'⟩
  refine Prod.ext (Prod.ext ?_ (fst_snd_chamberNeighbor_of_crossing τ e' hx))
    ((snd_chamberNeighbor_of_crossing _ hx).trans ?_)
  · rw [fst_fst_chamberNeighbor, ite_eq_right (fun h ↦ (Fin.last_pos (n := n)).ne h.1)]
    simp [lowerChamber, upperChamber]
  · simp [upperChamber, lowerChamber, ← mul_assoc, timeFlip_mul_self]

/-- A bond between sites of opposite signs is a crossing bond. -/
theorem crossing_of_chamberNeighbor_eq (p : (Fin (n + 1) → ℤ) →+ X)
    {x y : X × SignedPerm (Fin (n + 1))} (hxy : x.2.left 0 ≠ y.2.left 0) {i : Fin (n + 2)}
    (h : chamberNeighbor p x i = y) :
    (i = 0 ∧ x.2.right⁻¹ 0 = Fin.last n) ∨ (i = Fin.last (n + 1) ∧ x.2.right⁻¹ 0 = 0) := by
  by_contra hc
  have := left_chamberNeighbor_zero p x i
  rw [ite_eq_right hc, h] at this
  exact hxy this.symm

/-- **The upper-to-lower blocks**: from the upper half-slab of the slab `t`, the bonds of type
`n + 1` cross the link plane to the lower half-slab of the slab `t`, and those of type `0` cross
the site plane to the lower half-slab of the slab `t + τ`. -/
theorem chamberNeighbor_upperChamber_eq_lowerChamber_iff (t t' : T) (c c' : SlabLabel n Y)
    (i : Fin (n + 2)) :
    chamberNeighbor (timeHom τ e') (upperChamber τ t c) i = lowerChamber t' c' ↔
      (i = 0 ∧ c.2.1.right⁻¹ 0 = Fin.last n ∧ t' = t + τ ∧ c' = c) ∨
        (i = Fin.last (n + 1) ∧ c.2.1.right⁻¹ 0 = 0 ∧ t' = t ∧ c' = c) := by
  constructor
  · intro h
    have hx := crossing_of_chamberNeighbor_eq _ (by simp) h
    rw [right_upperChamber] at hx
    rcases hx with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
    · rw [chamberNeighbor_upperChamber_zero τ e' t hc] at h
      have := lowerChamber_injective (Y := Y) (n := n) (T := T) (a₁ := (t + τ, c))
        (a₂ := (t', c')) h
      simp only [Prod.mk.injEq] at this
      exact Or.inl ⟨rfl, hc, this.1.symm, this.2.symm⟩
    · rw [chamberNeighbor_upperChamber_last τ e' t hc] at h
      have := lowerChamber_injective (Y := Y) (n := n) (T := T) (a₁ := (t, c)) (a₂ := (t', c')) h
      simp only [Prod.mk.injEq] at this
      exact Or.inr ⟨rfl, hc, this.1.symm, this.2.symm⟩
  · rintro (⟨rfl, hc, h1, rfl⟩ | ⟨rfl, hc, h1, rfl⟩)
    · rw [h1]
      exact chamberNeighbor_upperChamber_zero τ e' t hc
    · rw [h1]
      exact chamberNeighbor_upperChamber_last τ e' t hc

/-- **The lower-to-upper blocks**: from the lower half-slab of the slab `t`, the bonds of type
`n + 1` cross the link plane to the upper half-slab of the slab `t`, and those of type `0` cross
the site plane to the upper half-slab of the slab `t - τ`. -/
theorem chamberNeighbor_lowerChamber_eq_upperChamber_iff (t t' : T) (c c' : SlabLabel n Y)
    (i : Fin (n + 2)) :
    chamberNeighbor (timeHom τ e') (lowerChamber t c) i = upperChamber τ t' c' ↔
      (i = 0 ∧ c.2.1.right⁻¹ 0 = Fin.last n ∧ t' + τ = t ∧ c' = c) ∨
        (i = Fin.last (n + 1) ∧ c.2.1.right⁻¹ 0 = 0 ∧ t' = t ∧ c' = c) := by
  constructor
  · intro h
    have hx := crossing_of_chamberNeighbor_eq _ (by simp) h
    rcases hx with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
    · rw [chamberNeighbor_lowerChamber_zero τ e' t hc] at h
      have := upperChamber_injective τ (Y := Y) (n := n) (a₁ := (t - τ, c)) (a₂ := (t', c')) h
      simp only [Prod.mk.injEq] at this
      exact Or.inl ⟨rfl, hc, by rw [← this.1, sub_add_cancel], this.2.symm⟩
    · rw [chamberNeighbor_lowerChamber_last τ e' t hc] at h
      have := upperChamber_injective τ (Y := Y) (n := n) (a₁ := (t, c)) (a₂ := (t', c')) h
      simp only [Prod.mk.injEq] at this
      exact Or.inr ⟨rfl, hc, this.1.symm, this.2.symm⟩
  · rintro (⟨rfl, hc, h, rfl⟩ | ⟨rfl, hc, h1, rfl⟩)
    · rw [chamberNeighbor_lowerChamber_zero τ e' t hc, ← h, add_sub_cancel_right]
    · rw [h1]
      exact chamberNeighbor_lowerChamber_last τ e' t hc

/-- No bond joins the lower half-slabs of two different slabs. -/
theorem chamberNeighbor_lowerChamber_ne {t t' : T} (htt : t ≠ t') (c c' : SlabLabel n Y)
    (i : Fin (n + 2)) : chamberNeighbor (timeHom τ e') (lowerChamber t c) i ≠ lowerChamber t' c' :=
  fun h ↦ htt <| by
    have h1 : (chamberNeighbor (timeHom τ e') (lowerChamber t c) i).2.left 0 =
        (lowerChamber t c).2.left 0 := by rw [h]; simp
    have := fst_fst_chamberNeighbor_of_left_eq τ e' h1
    rw [h] at this
    exact this.symm

/-- No bond joins the upper half-slabs of two different slabs. -/
theorem chamberNeighbor_upperChamber_ne {t t' : T} (htt : t ≠ t') (c c' : SlabLabel n Y)
    (i : Fin (n + 2)) :
    chamberNeighbor (timeHom τ e') (upperChamber τ t c) i ≠ upperChamber τ t' c' :=
  fun h ↦ htt <| by
    have h1 : (chamberNeighbor (timeHom τ e') (upperChamber τ t c) i).2.left 0 =
        (upperChamber τ t c).2.left 0 := by rw [h]; simp
    have := fst_fst_chamberNeighbor_of_left_eq τ e' h1
    rw [h] at this
    simpa [upperChamber] using this.symm

/-! ### The crossing hopping blocks -/

/-- The direction of a bond of type `n + 1` at a site whose largest coordinate is the time. -/
theorem bondDirection_last_of_right_inv {r : SignedPerm (Fin (n + 1))} (h : r.right⁻¹ 0 = 0) :
    bondDirection r (Fin.last (n + 1)) = Pi.single 0 ((r.left 0 : ℤ) : ℝ) := by
  have h1 : (wallNormal (Fin.last (n + 1)) ⬝ᵥ wallNormal (Fin.last (n + 1)) : ℤ) = 1 := by
    simp [wallNormal_last]
  have h2 : (fun μ ↦ (wallNormal (Fin.last (n + 1)) μ : ℝ)) = -Pi.single 0 1 := by
    funext μ
    rw [wallNormal_last]
    rcases eq_or_ne μ 0 with rfl | hμ <;> simp [*]
  have h0 : r.right 0 = 0 := (Equiv.Perm.inv_eq_iff_eq.1 h).symm
  rw [bondDirection, h1, h2, Int.cast_one, Real.sqrt_one, inv_one, one_smul, smul_neg, neg_neg,
    SignedPerm.smul_single, h0, Units.smul_def, zsmul_eq_mul, mul_one]

/-- The direction of a bond of type `0` at a site whose smallest coordinate is the time. -/
theorem bondDirection_zero_of_right_inv {r : SignedPerm (Fin (n + 1))}
    (h : r.right⁻¹ 0 = Fin.last n) :
    bondDirection r 0 = Pi.single 0 (-((r.left 0 : ℤ) : ℝ)) := by
  have h1 : (wallNormal (0 : Fin (n + 2)) ⬝ᵥ wallNormal 0 : ℤ) = 1 := by
    simp [wallNormal_zero]
  have h2 : (fun μ ↦ (wallNormal (0 : Fin (n + 2)) μ : ℝ)) = Pi.single (Fin.last n) 1 := by
    funext μ
    rw [wallNormal_zero]
    rcases eq_or_ne μ (Fin.last n) with rfl | hμ <;> simp [*]
  have h0 : r.right (Fin.last n) = 0 := (Equiv.Perm.inv_eq_iff_eq.1 h).symm
  rw [bondDirection, h1, h2, Int.cast_one, Real.sqrt_one, inv_one, one_smul,
    SignedPerm.smul_single, h0, Units.smul_def, zsmul_eq_mul, mul_one, ← Pi.single_neg]

theorem spinMatrix_single_zero {s : Type*} (γ : Fin (n + 1) → Matrix s s ℂ) (a : ℝ) :
    spinMatrix γ (Pi.single 0 a) = (a : ℂ) • γ 0 := by
  rw [spinMatrix, Finset.sum_eq_single 0 (fun μ _ hμ ↦ by simp [hμ]) (by simp)]
  simp

variable {s : Type*} [DecidableEq s] {γ : Fin (n + 1) → Matrix s s ℂ} {ev : s → ℝ}

/-- **The hopping block of a link-plane crossing**, for `γ₀ = diag(ev)`:
`(w_{n+1}/2) (ρ - r₀ γ₀)`, `r₀ = ±1` the sign of the site. -/
theorem bondHopping_last_of_right_inv (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ))
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) {r : SignedPerm (Fin (n + 1))} (h : r.right⁻¹ 0 = 0) :
    bondHopping γ w ρ r (Fin.last (n + 1)) = diagonal fun σ ↦
      ((w (Fin.last (n + 1)) / 2 : ℝ) : ℂ) * (ρ - ((r.left 0 : ℤ) : ℂ) * ev σ) := by
  rw [bondHopping_eq_spinMatrix, bondDirection_last_of_right_inv h, spinMatrix_single_zero, hγ0]
  ext σ σ'
  by_cases hσ : σ = σ' <;> simp [hσ, one_apply]

/-- **The hopping block of a site-plane crossing**, for `γ₀ = diag(ev)`:
`(w₀/2) (ρ + r₀ γ₀)`, `r₀ = ±1` the sign of the site. -/
theorem bondHopping_zero_of_right_inv (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ))
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) {r : SignedPerm (Fin (n + 1))} (h : r.right⁻¹ 0 = Fin.last n) :
    bondHopping γ w ρ r 0 = diagonal fun σ ↦
      ((w 0 / 2 : ℝ) : ℂ) * (ρ + ((r.left 0 : ℤ) : ℂ) * ev σ) := by
  rw [bondHopping_eq_spinMatrix, bondDirection_zero_of_right_inv h, spinMatrix_single_zero, hγ0]
  ext σ σ'
  by_cases hσ : σ = σ' <;> simp [hσ, one_apply]

/-! ### The blocks of the chamber Dirac matrix between half-slabs -/

variable [DecidableEq T] [DecidableEq Y] (γ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (u : CubicalCell (T × Y) (Fin (n + 1)) 1 → Circle)

omit [DecidableEq T] [DecidableEq Y] in
theorem bondPhase_upperChamber_last (t : T) {c : SlabLabel n Y} (hc : c.2.1.right⁻¹ 0 = 0) :
    bondPhase (timeHom τ e') u (upperChamber τ t c) (Fin.last (n + 1)) =
      (u (linkEquiv ((t, c.1), 0)))⁻¹ := by
  have h0 : c.2.1.right 0 = 0 := (Equiv.Perm.inv_eq_iff_eq.1 hc).symm
  rw [bondPhase_last, right_upperChamber, h0, ite_eq_right (by simp), timeHom_single]
  simp [upperChamber, timeSteps]

omit [DecidableEq T] [DecidableEq Y] in
theorem bondPhase_lowerChamber_last (t : T) {c : SlabLabel n Y} (hc : c.2.1.right⁻¹ 0 = 0) :
    bondPhase (timeHom τ e') u (lowerChamber t c) (Fin.last (n + 1)) =
      u (linkEquiv ((t, c.1), 0)) := by
  have h0 : c.2.1.right 0 = 0 := (Equiv.Perm.inv_eq_iff_eq.1 hc).symm
  rw [bondPhase_last]
  simp [lowerChamber, h0, c.2.2]

/-- **The blocks from the upper half-slab of the slab `t` to the lower half-slabs**: the
site-plane crossing to the slab `t + τ` and the link-plane crossing within the slab `t`. -/
theorem submatrix_chamberDirac_upperChamber_lowerChamber
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (t t' : T) (c c' : SlabLabel n Y) :
    (chamberDirac (timeHom τ e') γ w ρ M u).submatrix (Prod.mk (upperChamber τ t c))
        (Prod.mk (lowerChamber t' c')) =
      -((if t' = t + τ ∧ c' = c ∧ c.2.1.right⁻¹ 0 = Fin.last n then
          diagonal (fun σ ↦ ((w 0 / 2 : ℝ) : ℂ) * (ρ - ev σ)) else 0) +
        (if t' = t ∧ c' = c ∧ c.2.1.right⁻¹ 0 = 0 then
          (((u (linkEquiv ((t, c.1), 0)))⁻¹ : Circle) : ℂ) •
            diagonal (fun σ ↦ ((w (Fin.last (n + 1)) / 2 : ℝ) : ℂ) * (ρ + ev σ)) else 0)) := by
  rw [submatrix_chamberDirac, ite_eq_right (lowerChamber_ne_upperChamber τ _ _ _ _).symm,
    zero_sub]
  congr 1
  have hiff := chamberNeighbor_upperChamber_eq_lowerChamber_iff τ e' t t' c c'
  rw [Finset.sum_eq_add 0 (Fin.last (n + 1)) (Fin.last_pos (n := n)).ne
    (fun i _ hi ↦ ite_eq_right fun h ↦ by
      rcases (hiff i).1 h with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hi.1 rfl
      · exact hi.2 rfl) (by simp) (by simp)]
  congr 1
  · by_cases hc : t' = t + τ ∧ c' = c ∧ c.2.1.right⁻¹ 0 = Fin.last n
    · rw [ite_eq_left ((hiff 0).2 (Or.inl ⟨rfl, hc.2.2, hc.1, hc.2.1⟩)), ite_eq_left hc,
        bondPhase, ite_eq_right (Fin.last_pos (n := n)).ne, Circle.coe_one, one_smul,
        bondHopping_zero_of_right_inv hγ0 w ρ (by rw [right_upperChamber]; exact hc.2.2),
        left_upperChamber]
      congr 1
      funext σ
      push_cast
      ring
    · rw [ite_eq_right hc, ite_eq_right fun h ↦ by
        rcases (hiff 0).1 h with ⟨-, h1, h2, h3⟩ | ⟨h0, -⟩
        · exact hc ⟨h2, h3, h1⟩
        · exact (Fin.last_pos (n := n)).ne h0]
  · by_cases hc : t' = t ∧ c' = c ∧ c.2.1.right⁻¹ 0 = 0
    · rw [ite_eq_left ((hiff _).2 (Or.inr ⟨rfl, hc.2.2, hc.1, hc.2.1⟩)), ite_eq_left hc,
        bondPhase_upperChamber_last τ e' u t hc.2.2,
        bondHopping_last_of_right_inv hγ0 w ρ (by rw [right_upperChamber]; exact hc.2.2),
        left_upperChamber]
      congr 2
      funext σ
      push_cast
      ring
    · rw [ite_eq_right hc, ite_eq_right fun h ↦ by
        rcases (hiff _).1 h with ⟨h0, -⟩ | ⟨-, h1, h2, h3⟩
        · exact (Fin.last_pos (n := n)).ne h0.symm
        · exact hc ⟨h2, h3, h1⟩]

/-- **The blocks from the lower half-slab of the slab `t` to the upper half-slabs**: the
site-plane crossing to the slab `t - τ` and the link-plane crossing within the slab `t`. -/
theorem submatrix_chamberDirac_lowerChamber_upperChamber
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (t t' : T) (c c' : SlabLabel n Y) :
    (chamberDirac (timeHom τ e') γ w ρ M u).submatrix (Prod.mk (lowerChamber t c))
        (Prod.mk (upperChamber τ t' c')) =
      -((if t' + τ = t ∧ c' = c ∧ c.2.1.right⁻¹ 0 = Fin.last n then
          diagonal (fun σ ↦ ((w 0 / 2 : ℝ) : ℂ) * (ρ + ev σ)) else 0) +
        (if t' = t ∧ c' = c ∧ c.2.1.right⁻¹ 0 = 0 then
          ((u (linkEquiv ((t, c.1), 0)) : Circle) : ℂ) •
            diagonal (fun σ ↦ ((w (Fin.last (n + 1)) / 2 : ℝ) : ℂ) * (ρ - ev σ)) else 0)) := by
  rw [submatrix_chamberDirac, ite_eq_right (lowerChamber_ne_upperChamber τ _ _ _ _), zero_sub]
  congr 1
  have hiff := chamberNeighbor_lowerChamber_eq_upperChamber_iff τ e' t t' c c'
  rw [Finset.sum_eq_add 0 (Fin.last (n + 1)) (Fin.last_pos (n := n)).ne
    (fun i _ hi ↦ ite_eq_right fun h ↦ by
      rcases (hiff i).1 h with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hi.1 rfl
      · exact hi.2 rfl) (by simp) (by simp)]
  congr 1
  · by_cases hc : t' + τ = t ∧ c' = c ∧ c.2.1.right⁻¹ 0 = Fin.last n
    · rw [ite_eq_left ((hiff 0).2 (Or.inl ⟨rfl, hc.2.2, hc.1, hc.2.1⟩)), ite_eq_left hc,
        bondPhase, ite_eq_right (Fin.last_pos (n := n)).ne, Circle.coe_one, one_smul,
        bondHopping_zero_of_right_inv hγ0 w ρ (r := (lowerChamber t c).2) hc.2.2,
        left_lowerChamber]
      congr 1
      funext σ
      push_cast
      ring
    · rw [ite_eq_right hc, ite_eq_right fun h ↦ by
        rcases (hiff 0).1 h with ⟨-, h1, h2, h3⟩ | ⟨h0, -⟩
        · exact hc ⟨h2, h3, h1⟩
        · exact (Fin.last_pos (n := n)).ne h0]
  · by_cases hc : t' = t ∧ c' = c ∧ c.2.1.right⁻¹ 0 = 0
    · rw [ite_eq_left ((hiff _).2 (Or.inr ⟨rfl, hc.2.2, hc.1, hc.2.1⟩)), ite_eq_left hc,
        bondPhase_lowerChamber_last τ e' u t hc.2.2,
        bondHopping_last_of_right_inv hγ0 w ρ (r := (lowerChamber t c).2) hc.2.2,
        left_lowerChamber]
      congr 2
      funext σ
      push_cast
      ring
    · rw [ite_eq_right hc, ite_eq_right fun h ↦ by
        rcases (hiff _).1 h with ⟨h0, -⟩ | ⟨-, h1, h2, h3⟩
        · exact (Fin.last_pos (n := n)).ne h0.symm
        · exact hc ⟨h2, h3, h1⟩]

/-- The lower half-slabs of different slabs are not coupled. -/
theorem submatrix_chamberDirac_lowerChamber_lowerChamber {t t' : T} (htt : t ≠ t')
    (c c' : SlabLabel n Y) :
    (chamberDirac (timeHom τ e') γ w ρ M u).submatrix (Prod.mk (lowerChamber t c))
        (Prod.mk (lowerChamber t' c')) = 0 := by
  rw [submatrix_chamberDirac, ite_eq_right fun h ↦ htt (congrArg (·.1.1) h),
    Finset.sum_eq_zero fun i _ ↦ ite_eq_right (chamberNeighbor_lowerChamber_ne τ e' htt c c' i),
    sub_zero]

/-- The upper half-slabs of different slabs are not coupled. -/
theorem submatrix_chamberDirac_upperChamber_upperChamber {t t' : T} (htt : t ≠ t')
    (c c' : SlabLabel n Y) :
    (chamberDirac (timeHom τ e') γ w ρ M u).submatrix (Prod.mk (upperChamber τ t c))
        (Prod.mk (upperChamber τ t' c')) = 0 := by
  rw [submatrix_chamberDirac, ite_eq_right fun h ↦ htt (by
      simpa [upperChamber] using congrArg (·.1.1) h),
    Finset.sum_eq_zero fun i _ ↦ ite_eq_right (chamberNeighbor_upperChamber_ne τ e' htt c c' i),
    sub_zero]

/-! ### The reflection in a site plane -/

/-- **The reflection of the photon lattice in the site plane `t₁`**: `(t, y) ↦ (2 t₁ - t, y)`. -/
def siteReflection (t₁ : T) : LatticeReflection fun μ ↦ timeHom τ e' (Pi.single μ 1) where
  toFun x := (t₁ + t₁ - x.1, x.2)
  dirs := Equiv.refl _
  sign := Pi.mulSingle (0 : Fin (n + 1)) (-1 : ℤˣ)
  map_add_step x μ := by
    simp only [timeHom_single, Equiv.refl_apply]
    induction μ using Fin.cases with
    | zero =>
      refine Prod.ext ?_ (by simp [timeSteps])
      simp [timeSteps]
      abel
    | succ j => simp [timeSteps, Fin.succ_ne_zero]
  toFun_toFun x := by simp
  dirs_dirs _ := rfl
  sign_dirs _ := rfl

omit [DecidableEq T] [DecidableEq Y] in
theorem signedPerm_siteReflection (t₁ : T) :
    (siteReflection τ e' t₁).signedPerm = timeFlip := by
  rfl

omit [DecidableEq T] [DecidableEq Y] in
theorem chamberReflect_siteReflection_lowerChamber (t : T) (c : SlabLabel n Y) :
    chamberReflect (siteReflection τ e' (t + τ)) (lowerChamber (t + τ) c) = upperChamber τ t c := by
  refine Prod.ext ?_ (by rw [chamberReflect_snd, signedPerm_siteReflection]; rfl)
  simp [chamberReflect, siteReflection, lowerChamber, upperChamber]

omit [DecidableEq T] [DecidableEq Y] in
/-- The site reflection fixes the spatial links of its site plane. -/
theorem reflectLinkField_siteReflection_linkEquiv (t₁ : T) (y : Y) {μ : Fin (n + 1)}
    (hμ : μ ≠ 0) :
    reflectLinkField (siteReflection τ e' t₁) u (linkEquiv ((t₁, y), μ)) =
      u (linkEquiv ((t₁, y), μ)) := by
  rw [reflectLinkField_linkEquiv]
  have hs : (siteReflection τ e' t₁).sign μ = 1 := by
    simp [siteReflection, hμ]
  rw [hs]
  simp [siteReflection]

omit [DecidableEq T] [DecidableEq Y] in
/-- **The bond phases inside a lower half-slab** only see the spatial links of its site plane, so
they are fixed by the reflection in that plane. -/
theorem bondPhase_reflectLinkField_lowerChamber (t₁ : T) (c c' : SlabLabel n Y)
    (i : Fin (n + 2))
    (h : chamberNeighbor (timeHom τ e') (lowerChamber t₁ c) i = lowerChamber t₁ c') :
    bondPhase (timeHom τ e') (reflectLinkField (siteReflection τ e' t₁) u) (lowerChamber t₁ c) i =
      bondPhase (timeHom τ e') u (lowerChamber t₁ c) i := by
  by_cases hi : i = Fin.last (n + 1)
  · subst hi
    have hμ : c.2.1.right 0 ≠ 0 := fun h0 ↦ by
      have hc : c.2.1.right⁻¹ 0 = 0 := by rw [Equiv.Perm.inv_eq_iff_eq, h0]
      rw [chamberNeighbor_lowerChamber_last τ e' t₁ hc] at h
      exact lowerChamber_ne_upperChamber τ _ _ _ _ h.symm
    have hsub : (t₁, c.1) - timeHom τ e' (Pi.single (c.2.1.right 0) 1) =
        (t₁, c.1 - (timeHom τ e' (Pi.single (c.2.1.right 0) 1)).2) := by
      refine Prod.ext ?_ rfl
      simp [timeHom_apply, Pi.single_apply, Ne.symm hμ]
    rw [bondPhase_last, bondPhase_last]
    simp only [lowerChamber]
    rw [hsub, reflectLinkField_siteReflection_linkEquiv τ e' u t₁ _ hμ,
      reflectLinkField_siteReflection_linkEquiv τ e' u t₁ _ hμ]
  · simp [bondPhase, hi]

/-- **The blocks of a lower half-slab** only see the spatial links of its site plane, so they are
unchanged by the reflection in that plane. -/
theorem submatrix_chamberDirac_reflectLinkField_lowerChamber (t₁ : T) (c c' : SlabLabel n Y) :
    (chamberDirac (timeHom τ e') γ w ρ M (reflectLinkField (siteReflection τ e' t₁) u)).submatrix
        (Prod.mk (lowerChamber t₁ c)) (Prod.mk (lowerChamber t₁ c')) =
      (chamberDirac (timeHom τ e') γ w ρ M u).submatrix (Prod.mk (lowerChamber t₁ c))
        (Prod.mk (lowerChamber t₁ c')) := by
  rw [submatrix_chamberDirac, submatrix_chamberDirac]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : chamberNeighbor (timeHom τ e') (lowerChamber t₁ c) i = lowerChamber t₁ c'
  · rw [ite_eq_left h, ite_eq_left h, bondPhase_reflectLinkField_lowerChamber τ e' u t₁ c c' i h]
  · rw [ite_eq_right h, ite_eq_right h]

theorem timeFlip_smul (v : Fin (n + 1) → ℝ) :
    (timeFlip : SignedPerm (Fin (n + 1))) • v =
      v - (2 * ((Pi.single 0 1 : Fin (n + 1) → ℝ) ⬝ᵥ v)) • Pi.single 0 1 := by
  funext μ
  rw [SignedPerm.smul_apply]
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp [timeFlip]
    ring
  · simp [timeFlip, hμ]

/-- **The upper half-slab is the reflected lower half-slab** ([LP] `eq:slab-matrix-adjoint`): the
blocks of the upper half-slab of the slab `t` are `γ₀ 𝒟(y', x')ᴴ γ₀` with the blocks of the lower
half-slab of the slab `t + τ`, by the reflection in the site plane `t + τ` (which fixes the spatial
links of that plane). -/
theorem submatrix_chamberDirac_upperChamber_upperChamber_self [Fintype s]
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (t : T)
    (c c' : SlabLabel n Y) :
    (chamberDirac (timeHom τ e') γ w ρ M u).submatrix (Prod.mk (upperChamber τ t c))
        (Prod.mk (upperChamber τ t c')) =
      γ 0 * ((chamberDirac (timeHom τ e') γ w ρ M u).submatrix
        (Prod.mk (lowerChamber (t + τ) c')) (Prod.mk (lowerChamber (t + τ) c)))ᴴ * γ 0 := by
  have ha : (Pi.single 0 1 : Fin (n + 1) → ℝ) ⬝ᵥ Pi.single 0 1 = 1 := by simp
  have hJ : spinMatrix γ (Pi.single 0 1) = γ 0 := by
    rw [spinMatrix_single_zero, Complex.ofReal_one, one_smul]
  have h1 := submatrix_chamberDirac_reflectLinkField hγ hγγ ha timeFlip_smul
    (siteReflection τ e' (t + τ)) (signedPerm_siteReflection τ e' _) w ρ M u
    (lowerChamber (t + τ) c') (lowerChamber (t + τ) c)
  rw [chamberReflect_siteReflection_lowerChamber, chamberReflect_siteReflection_lowerChamber,
    submatrix_chamberDirac_reflectLinkField_lowerChamber, hJ] at h1
  have hJJ : γ 0 * γ 0 = 1 := by
    rw [← hJ]
    exact spinMatrix_mul_self_of_dotProduct hγγ ha
  rw [h1, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, (hγ 0).eq]
  simp only [Matrix.mul_assoc]
  rw [hJJ, Matrix.mul_one, ← Matrix.mul_assoc, hJJ, Matrix.one_mul]

end AffineSignedPerm
