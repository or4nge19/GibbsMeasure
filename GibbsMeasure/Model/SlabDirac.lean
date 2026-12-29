/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberGraphLayers
public import GibbsMeasure.Model.ChamberDirac.Gauge
public import Mathlib.Analysis.Matrix.Spectrum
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
open scoped Kronecker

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
  by_cases hσ : σ = σ' <;> simp [hσ, Matrix.one_apply]

/-- **The hopping block of a site-plane crossing**, for `γ₀ = diag(ev)`:
`(w₀/2) (ρ + r₀ γ₀)`, `r₀ = ±1` the sign of the site. -/
theorem bondHopping_zero_of_right_inv (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ))
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) {r : SignedPerm (Fin (n + 1))} (h : r.right⁻¹ 0 = Fin.last n) :
    bondHopping γ w ρ r 0 = diagonal fun σ ↦
      ((w 0 / 2 : ℝ) : ℂ) * (ρ + ((r.left 0 : ℤ) : ℂ) * ev σ) := by
  rw [bondHopping_eq_spinMatrix, bondDirection_zero_of_right_inv h, spinMatrix_single_zero, hγ0]
  ext σ σ'
  by_cases hσ : σ = σ' <;> simp [hσ, Matrix.one_apply]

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

/-! ### The half-slabs of `k + 2` slabs -/

theorem finRotate_ne_self {k : ℕ} (i : Fin (k + 2)) : finRotate (k + 2) i ≠ i := by
  intro h
  have := congrArg Fin.val h
  rw [coe_finRotate] at this
  split_ifs at this with hi
  · rw [hi, Fin.val_last] at this
    omega
  · omega

variable {k : ℕ} (e : Fin (k + 2) ≃ T)

/-- **The chamber sites of the half-slabs of `k + 2` slabs**: `(i, 0)` is the upper and `(i, 1)`
the lower half-slab of the slab `e i`. -/
def slabChamber (ib : Fin (k + 2) × Fin 2) (c : SlabLabel n Y) :
    (T × Y) × SignedPerm (Fin (n + 1)) :=
  if ib.2 = 0 then upperChamber τ (e ib.1) c else lowerChamber (e ib.1) c

omit [AddCommGroup Y] [DecidableEq T] [DecidableEq Y] in
@[simp]
theorem slabChamber_zero (i : Fin (k + 2)) (c : SlabLabel n Y) :
    slabChamber τ e (i, 0) c = upperChamber τ (e i) c :=
  ite_eq_left rfl

omit [AddCommGroup Y] [DecidableEq T] [DecidableEq Y] in
@[simp]
theorem slabChamber_one (i : Fin (k + 2)) (c : SlabLabel n Y) :
    slabChamber τ e (i, 1) c = lowerChamber (e i) c :=
  ite_eq_right Fin.zero_lt_one.ne'

omit [AddCommGroup Y] [DecidableEq T] [DecidableEq Y] in
theorem slabChamber_bijective :
    Bijective fun p : (Fin (k + 2) × Fin 2) × SlabLabel n Y ↦ slabChamber τ e p.1 p.2 := by
  constructor
  · rintro ⟨⟨i, b⟩, c⟩ ⟨⟨i', b'⟩, c'⟩ h
    simp only at h
    fin_cases b <;> fin_cases b' <;> simp only [Fin.zero_eta, Fin.mk_one, slabChamber_zero,
      slabChamber_one] at h
    · have := upperChamber_injective τ (a₁ := (e i, c)) (a₂ := (e i', c')) h
      simp only [Prod.mk.injEq, e.injective.eq_iff] at this
      rw [this.1, this.2]
    · exact absurd h.symm (lowerChamber_ne_upperChamber τ _ _ _ _)
    · exact absurd h (lowerChamber_ne_upperChamber τ _ _ _ _)
    · have := lowerChamber_injective (a₁ := (e i, c)) (a₂ := (e i', c')) h
      simp only [Prod.mk.injEq, e.injective.eq_iff] at this
      rw [this.1, this.2]
  · rintro ⟨⟨t, y⟩, r⟩
    rcases Int.units_eq_one_or (r.left 0) with h | h
    · exact ⟨((e.symm t, 1), (y, ⟨r, h⟩)), by simp [lowerChamber]⟩
    · have h' : (timeFlip * r).left 0 = 1 := by rw [left_timeFlip_mul_zero, h, neg_neg]
      refine ⟨((e.symm (t - τ), 0), (y, ⟨timeFlip * r, h'⟩)), ?_⟩
      simp [upperChamber, ← mul_assoc, timeFlip_mul_self]

variable (s) in
/-- The index set of the chamber fermions of a half-slab: the labels and the spins, ordered by an
enumeration. -/
abbrev SlabIndex (n : ℕ) (Y : Type*) [Fintype Y] [Fintype s] :=
  Fin (Fintype.card (SlabLabel n Y × s))

variable [Fintype Y] [Fintype s]

/-- The label and the spin of an index of a half-slab. -/
noncomputable def slabLabel : SlabIndex s n Y ≃ SlabLabel n Y × s :=
  (Fintype.equivFin _).symm

/-- **The chamber fermions of `k + 2` slabs** indexed by the half-slab and its index. -/
noncomputable def slabEquiv :
    (Fin (k + 2) × Fin 2) × SlabIndex s n Y ≃ ((T × Y) × SignedPerm (Fin (n + 1))) × s :=
  ((Equiv.refl _).prodCongr slabLabel).trans ((Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.ofBijective _ (slabChamber_bijective τ e)).prodCongr (Equiv.refl s)))

omit [AddCommGroup Y] [DecidableEq T] [DecidableEq Y] [DecidableEq s] in
theorem slabEquiv_apply (ib : Fin (k + 2) × Fin 2) (a : SlabIndex s n Y) :
    slabEquiv τ e (ib, a) = (slabChamber τ e ib (slabLabel a).1, (slabLabel a).2) :=
  rfl

/-- **The twist of the upper half-slabs** by `γ₀ = diag(ev)`. -/
noncomputable def slabTwist (ev : s → ℝ) :
    Matrix (((T × Y) × SignedPerm (Fin (n + 1))) × s) (((T × Y) × SignedPerm (Fin (n + 1))) × s)
      ℂ :=
  diagonal fun x ↦ if x.1.2.left 0 = 1 then 1 else (ev x.2 : ℂ)

/-- **The block of the lower half-slab of the slab `t`.** -/
noncomputable def lowerBlock (t : T) : Matrix (SlabIndex s n Y) (SlabIndex s n Y) ℂ :=
  (chamberDirac (timeHom τ e') γ w ρ M u).submatrix
    (fun a ↦ (lowerChamber t (slabLabel a).1, (slabLabel a).2))
    (fun a ↦ (lowerChamber t (slabLabel a).1, (slabLabel a).2))

/-- **The weights of the link-plane crossing modes** `(w_{n+1}/2) (1 ± ev ρ)`, at the sites
whose largest coordinate is the time. -/
noncomputable def linkWeight (w : Fin (n + 2) → ℝ) (ρ : ℝ) (ev : s → ℝ)
    (m : SlabIndex s n Y ×ₗ Fin 2) : ℝ :=
  if (slabLabel (ofLex m).1).1.2.1.right⁻¹ 0 = 0 then
    w (Fin.last (n + 1)) / 2 * (1 + (if (ofLex m).2 = 0 then 1 else -1) *
      ev (slabLabel (ofLex m).1).2 * ρ)
  else 0

/-- **The weights of the site-plane crossing modes** `(w₀/2) (1 ± ev ρ)`, at the sites whose
smallest coordinate is the time. -/
noncomputable def siteWeight (w : Fin (n + 2) → ℝ) (ρ : ℝ) (ev : s → ℝ)
    (m : SlabIndex s n Y ×ₗ Fin 2) : ℝ :=
  if (slabLabel (ofLex m).1).1.2.1.right⁻¹ 0 = Fin.last n then
    w 0 / 2 * (1 + (if (ofLex m).2 = 0 then 1 else -1) * ev (slabLabel (ofLex m).1).2 * ρ)
  else 0

/-- **The phases of the link-plane crossing modes** at the time `t`: the time link under the
mode, with charge `-1` for `ε = 0` and `+1` for `ε = 1`. -/
noncomputable def linkPhase (t : T) (m : SlabIndex s n Y ×ₗ Fin 2) : ℂ :=
  if (ofLex m).2 = 0 then
    (((u (linkEquiv ((t, (slabLabel (ofLex m).1).1.1), 0)))⁻¹ : Circle) : ℂ)
  else ((u (linkEquiv ((t, (slabLabel (ofLex m).1).1.1), 0)) : Circle) : ℂ)

omit [AddCommGroup Y] [DecidableEq T] [DecidableEq Y] [DecidableEq s] in
theorem linkWeight_toLex (w : Fin (n + 2) → ℝ) (ρ : ℝ) (ev : s → ℝ) (a : SlabIndex s n Y)
    (ε : Fin 2) : linkWeight w ρ ev (toLex (a, ε)) =
      if (slabLabel a).1.2.1.right⁻¹ 0 = 0 then
        w (Fin.last (n + 1)) / 2 * (1 + (if ε = 0 then 1 else -1) * ev (slabLabel a).2 * ρ)
      else 0 :=
  rfl

omit [AddCommGroup Y] [DecidableEq T] [DecidableEq Y] [DecidableEq s] in
theorem siteWeight_toLex (w : Fin (n + 2) → ℝ) (ρ : ℝ) (ev : s → ℝ) (a : SlabIndex s n Y)
    (ε : Fin 2) : siteWeight w ρ ev (toLex (a, ε)) =
      if (slabLabel a).1.2.1.right⁻¹ 0 = Fin.last n then
        w 0 / 2 * (1 + (if ε = 0 then 1 else -1) * ev (slabLabel a).2 * ρ)
      else 0 :=
  rfl

omit [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y] [DecidableEq s] in
theorem linkPhase_toLex_zero (t : T) (a : SlabIndex s n Y) :
    linkPhase u t (toLex (a, 0)) =
      (((u (linkEquiv ((t, (slabLabel a).1.1), 0)))⁻¹ : Circle) : ℂ) :=
  rfl

omit [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y] [DecidableEq s] in
theorem linkPhase_toLex_one (t : T) (a : SlabIndex s n Y) :
    linkPhase u t (toLex (a, 1)) = ((u (linkEquiv ((t, (slabLabel a).1.1), 0)) : Circle) : ℂ) :=
  rfl

/-- **The chamber Dirac matrix is block-cyclic over the half-slabs** ([LP] §5.1, the proof of
`eq:slab-slice-determinant`): for `γ₀ = diag(ev)`, `ev = ±1`, and times `e i` decreasing by `τ`,
the chamber Dirac matrix on the photon lattice `T × Y`, twisted by `γ₀` on the upper half-slabs
and indexed by the half-slabs, is the block-cyclic matrix of the slabs `e i`: the lower half-slab
of the slab `t` carries the block `lowerBlock t`, the upper half-slab its reflection, the
adjoint of the block of the lower half-slab of the slab `t + τ`; the link-plane crossings inside
a slab have the weights `linkWeight` and the phases of the time links, and the site-plane
crossings between slabs the weights `siteWeight`. -/
theorem submatrix_slabTwist_mul_chamberDirac [Fintype T]
    (he : ∀ i, e (finRotate (k + 2) i) + τ = e i) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1) :
    Matrix.submatrix (slabTwist (T := T) (Y := Y) (n := n) ev *
        chamberDirac (timeHom τ e') γ w ρ M u * slabTwist ev) (slabEquiv τ e) (slabEquiv τ e) =
      ExteriorAlgebra.pairedMatrix
        (fun i ↦ (lowerBlock τ e' γ w ρ M u (e ((finRotate (k + 2)).symm i)))ᴴ)
        (fun i ↦ lowerBlock τ e' γ w ρ M u (e i))
        (fun i m ↦ (linkWeight w ρ ev m : ℂ) * linkPhase u (e i) m)
        (fun _ m ↦ (siteWeight w ρ ev m : ℂ)) := by
  have hev2 (σ : s) : (ev σ : ℂ) * ev σ = 1 := by rcases hev σ with h | h <;> simp [h]
  have hτ (i : Fin (k + 2)) : e i + τ = e ((finRotate (k + 2)).symm i) := by
    have := he ((finRotate (k + 2)).symm i)
    rwa [Equiv.apply_symm_apply] at this
  have hτ0 (i : Fin (k + 2)) : e i + τ ≠ e i := fun h ↦ by
    rw [hτ, e.injective.eq_iff, Equiv.symm_apply_eq] at h
    exact finRotate_ne_self i h.symm
  have hD (x y : (T × Y) × SignedPerm (Fin (n + 1))) (σ σ' : s) :
      chamberDirac (timeHom τ e') γ w ρ M u (x, σ) (y, σ') =
        (chamberDirac (timeHom τ e') γ w ρ M u).submatrix (Prod.mk x) (Prod.mk y) σ σ' := rfl
  have hA (a a' : SlabIndex s n Y) : a = a' ↔ (slabLabel a).1 = (slabLabel a').1 ∧
      (slabLabel a).2 = (slabLabel a').2 := by
    rw [← Prod.ext_iff, slabLabel.injective.eq_iff]
  ext ⟨⟨i, b⟩, a⟩ ⟨⟨i', b'⟩, a'⟩
  simp only [submatrix_apply, slabTwist, diagonal_mul, mul_diagonal, slabEquiv_apply]
  have hc1 (i i' : Fin (k + 2)) : e i' = e i ↔ i' = i := e.injective.eq_iff
  have hc2 (i i' : Fin (k + 2)) : e i' = e i + τ ↔ i = finRotate (k + 2) i' := by
    rw [hτ, e.injective.eq_iff, Equiv.eq_symm_apply, eq_comm]
  have hc3 (i i' : Fin (k + 2)) : e i' + τ = e i ↔ i' = finRotate (k + 2) i := by
    rw [hτ, e.injective.eq_iff, Equiv.symm_apply_eq]
  have hu : (-1 : ℤˣ) ≠ 1 := by decide
  have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
  fin_cases b <;> fin_cases b'
  · -- upper, upper
    simp only [Fin.zero_eta, slabChamber_zero, left_upperChamber, ite_eq_right hu,
      ExteriorAlgebra.pairedMatrix_apply_zero_zero]
    by_cases hii : i = i'
    · subst hii
      rw [ite_eq_left rfl, hD, submatrix_chamberDirac_upperChamber_upperChamber_self τ e' γ w ρ M u
        hγ hγγ, hγ0, hτ]
      simp only [diagonal_mul, mul_diagonal, conjTranspose_apply, lowerBlock, submatrix_apply]
      linear_combination (star ((chamberDirac (timeHom τ e') γ w ρ M u)
        (lowerChamber (e ((finRotate (k + 2)).symm i)) (slabLabel a').1, (slabLabel a').2)
        (lowerChamber (e ((finRotate (k + 2)).symm i)) (slabLabel a).1, (slabLabel a).2))) *
          ((ev (slabLabel a').2 : ℂ) * ev (slabLabel a').2 * hev2 (slabLabel a).2 +
            hev2 (slabLabel a').2)
    · rw [ite_eq_right hii, hD, submatrix_chamberDirac_upperChamber_upperChamber τ e' γ w ρ M u
        (fun h ↦ hii (e.injective h))]
      simp
  · -- upper, lower
    simp only [Fin.zero_eta, Fin.mk_one, slabChamber_zero, slabChamber_one, left_upperChamber,
      left_lowerChamber, ite_eq_right hu, ite_true, mul_one,
      ExteriorAlgebra.pairedMatrix_apply_zero_one]
    rw [hD, submatrix_chamberDirac_upperChamber_lowerChamber τ e' γ w ρ M u hγ0]
    simp only [hc1, hc2, Matrix.neg_apply, Matrix.add_apply, Matrix.ite_apply,
      Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, linkWeight_toLex, siteWeight_toLex,
      linkPhase_toLex_zero]
    by_cases ha : a = a'
    · obtain rfl := ha
      simp only [and_true, true_and, diagonal_apply_eq]
      by_cases h1 : i' = i
      · obtain rfl := h1
        have h2 : ¬ i' = finRotate (k + 2) i' := (finRotate_ne_self i').symm
        simp only [h2, true_and, false_and, ↓reduceIte, add_zero, zero_add]
        split_ifs <;> rcases hev (slabLabel a).2 with hσ | hσ <;> simp only [hσ] <;> push_cast <;>
          ring
      · by_cases h2 : i = finRotate (k + 2) i'
        · obtain rfl := h2
          have h3 : ¬ i' = finRotate (k + 2) i' := (finRotate_ne_self i').symm
          simp only [h3, h10, true_and, false_and, ↓reduceIte, add_zero, zero_add]
          split_ifs <;> rcases hev (slabLabel a).2 with hσ | hσ <;> simp only [hσ] <;>
            push_cast <;> ring
        · simp only [h1, h2, false_and, ↓reduceIte, add_zero, neg_zero, mul_zero]
    · simp only [ha, and_false, ↓reduceIte, add_zero]
      by_cases hcc : (slabLabel a').1 = (slabLabel a).1
      · have hσ : (slabLabel a).2 ≠ (slabLabel a').2 := fun h ↦ ha ((hA a a').2 ⟨hcc.symm, h⟩)
        simp only [diagonal_apply_ne _ hσ, mul_zero, ite_self, add_zero, neg_zero]
      · simp only [hcc, false_and, and_false, ↓reduceIte, add_zero, neg_zero, mul_zero]
  · -- lower, upper
    simp only [Fin.zero_eta, Fin.mk_one, slabChamber_zero, slabChamber_one, left_upperChamber,
      left_lowerChamber, ite_eq_right hu, ite_true, one_mul,
      ExteriorAlgebra.pairedMatrix_apply_one_zero]
    rw [hD, submatrix_chamberDirac_lowerChamber_upperChamber τ e' γ w ρ M u hγ0]
    simp only [hc1, hc3, Matrix.neg_apply, Matrix.add_apply, Matrix.ite_apply,
      Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, linkWeight_toLex, siteWeight_toLex,
      linkPhase_toLex_one]
    by_cases ha : a = a'
    · obtain rfl := ha
      simp only [and_true, true_and, diagonal_apply_eq]
      by_cases h1 : i' = i
      · obtain rfl := h1
        have h2 : ¬ i' = finRotate (k + 2) i' := (finRotate_ne_self i').symm
        simp only [h2, h10, true_and, false_and, ↓reduceIte, zero_add]
        split_ifs <;> rcases hev (slabLabel a).2 with hσ | hσ <;> simp only [hσ] <;>
          push_cast <;> ring
      · have h1' : ¬ i = i' := fun h ↦ h1 h.symm
        by_cases h2 : i' = finRotate (k + 2) i
        · obtain rfl := h2
          simp only [h1, h1', true_and, false_and, ↓reduceIte, add_zero]
          split_ifs <;> rcases hev (slabLabel a).2 with hσ | hσ <;> simp only [hσ] <;>
            push_cast <;> ring
        · simp only [h1, h1', h2, false_and, ↓reduceIte, add_zero, neg_zero, zero_mul]
    · simp only [ha, and_false, ↓reduceIte, add_zero]
      by_cases hcc : (slabLabel a').1 = (slabLabel a).1
      · have hσ : (slabLabel a).2 ≠ (slabLabel a').2 := fun h ↦ ha ((hA a a').2 ⟨hcc.symm, h⟩)
        simp only [diagonal_apply_ne _ hσ, mul_zero, ite_self, add_zero, neg_zero, zero_mul]
      · simp only [hcc, false_and, and_false, ↓reduceIte, add_zero, neg_zero, zero_mul]
  · -- lower, lower
    simp only [Fin.mk_one, slabChamber_one, left_lowerChamber, ite_true, one_mul, mul_one,
      ExteriorAlgebra.pairedMatrix_apply_one_one]
    by_cases hii : i = i'
    · subst hii
      rw [ite_eq_left rfl]
      rfl
    · rw [ite_eq_right hii, hD, submatrix_chamberDirac_lowerChamber_lowerChamber τ e' γ w ρ M u
        (fun h ↦ hii (e.injective h))]
      simp

/-! ### The block of a lower half-slab as a function of its spatial links -/

omit [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y] [Fintype Y] in
/-- The spatial cell `{t} × (y, y + e'ⱼ)` is the link of `T × Y` in the direction `j + 1`. -/
theorem spatialCell_linkEquiv (t : T) (y : Y) (j : Fin n) :
    spatialCell t (linkEquiv (y, j)) = linkEquiv ((t, y), j.succ) :=
  CubicalCell.ext rfl (Subtype.ext (by simp [spatialCell]))

omit [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y] [Fintype Y] in
/-- The temporal cell `[t, t + τ] × {y}` is the link of `T × Y` in the direction `0`. -/
theorem temporalCell_vertexEquiv (t : T) (y : Y) :
    temporalCell t (vertexEquiv y : CubicalCell Y (Fin n) 0) = linkEquiv ((t, y), 0) :=
  CubicalCell.ext rfl (Subtype.ext (by simp [temporalCell, vertexEquiv]))

/-- **The time-independent extension** of a spatial link field of `Y` to `T × Y`, trivial on
the time links. -/
noncomputable def extendSpatial (v : CubicalCell Y (Fin n) 1 → Circle)
    (b : CubicalCell (T × Y) (Fin (n + 1)) 1) : Circle :=
  Fin.cases 1 (fun j ↦ v (linkEquiv ((linkEquiv.symm b).1.2, j))) (linkEquiv.symm b).2

omit [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y] [Fintype Y] in
@[simp]
theorem extendSpatial_linkEquiv_succ (v : CubicalCell Y (Fin n) 1 → Circle) (x : T × Y)
    (j : Fin n) : extendSpatial v (linkEquiv (x, j.succ)) = v (linkEquiv (x.2, j)) := by
  rw [extendSpatial, Equiv.symm_apply_apply]
  rfl

omit [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y] [Fintype Y] in
@[simp]
theorem extendSpatial_linkEquiv_zero (v : CubicalCell Y (Fin n) 1 → Circle) (x : T × Y) :
    extendSpatial v (linkEquiv (x, 0)) = 1 := by
  rw [extendSpatial, Equiv.symm_apply_apply]
  rfl

omit [DecidableEq T] [DecidableEq Y] [Fintype Y] in
/-- **The bond phases inside a lower half-slab** only see the spatial links of its site plane. -/
theorem bondPhase_lowerChamber_congr {u u' : CubicalCell (T × Y) (Fin (n + 1)) 1 → Circle}
    (t : T) (h : ∀ (y : Y) (j : Fin n),
      u (linkEquiv ((t, y), j.succ)) = u' (linkEquiv ((t, y), j.succ)))
    (c c' : SlabLabel n Y) (i : Fin (n + 2))
    (hn : chamberNeighbor (timeHom τ e') (lowerChamber t c) i = lowerChamber t c') :
    bondPhase (timeHom τ e') u (lowerChamber t c) i =
      bondPhase (timeHom τ e') u' (lowerChamber t c) i := by
  by_cases hi : i = Fin.last (n + 1)
  · subst hi
    have hμ : c.2.1.right 0 ≠ 0 := fun h0 ↦ by
      have hc : c.2.1.right⁻¹ 0 = 0 := by rw [Equiv.Perm.inv_eq_iff_eq, h0]
      rw [chamberNeighbor_lowerChamber_last τ e' t hc] at hn
      exact lowerChamber_ne_upperChamber τ _ _ _ _ hn.symm
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 hμ
    have hsub : (t, c.1) - timeHom τ e' (Pi.single (c.2.1.right 0) 1) = (t, c.1 - e' j) := by
      rw [← hj, timeHom_single]
      simp [timeSteps]
    have hh (y : Y) : u (linkEquiv ((t, y), c.2.1.right 0)) =
        u' (linkEquiv ((t, y), c.2.1.right 0)) := by
      rw [← hj]
      exact h y j
    rw [bondPhase_last, bondPhase_last]
    simp only [lowerChamber]
    simp only [hsub, hh]
  · simp [bondPhase, hi]

/-- **Locality of the lower blocks**: the block of the lower half-slab of the slab `t` only
depends on the spatial links of the site plane `t`. -/
theorem lowerBlock_congr {u u' : CubicalCell (T × Y) (Fin (n + 1)) 1 → Circle} (t : T)
    (h : ∀ (y : Y) (j : Fin n),
      u (linkEquiv ((t, y), j.succ)) = u' (linkEquiv ((t, y), j.succ))) :
    lowerBlock τ e' γ w ρ M u t = lowerBlock τ e' γ w ρ M u' t := by
  ext a a'
  have hD (u : CubicalCell (T × Y) (Fin (n + 1)) 1 → Circle) :
      lowerBlock τ e' γ w ρ M u t a a' = (chamberDirac (timeHom τ e') γ w ρ M u).submatrix
        (Prod.mk (lowerChamber t (slabLabel a).1)) (Prod.mk (lowerChamber t (slabLabel a').1))
          (slabLabel a).2 (slabLabel a').2 := rfl
  have hblock (c c' : SlabLabel n Y) :
      (chamberDirac (timeHom τ e') γ w ρ M u).submatrix (Prod.mk (lowerChamber t c))
        (Prod.mk (lowerChamber t c')) =
      (chamberDirac (timeHom τ e') γ w ρ M u').submatrix (Prod.mk (lowerChamber t c))
        (Prod.mk (lowerChamber t c')) := by
    rw [submatrix_chamberDirac, submatrix_chamberDirac]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hn : chamberNeighbor (timeHom τ e') (lowerChamber t c) i = lowerChamber t c'
    · rw [ite_eq_left hn, ite_eq_left hn, bondPhase_lowerChamber_congr τ e' t h _ _ i hn]
    · rw [ite_eq_right hn, ite_eq_right hn]
  rw [hD, hD, hblock]

/-- **Translation of the lower blocks** to the time `0`. -/
theorem lowerBlock_translate (t : T) :
    lowerBlock τ e' γ w ρ M u t =
      lowerBlock τ e' γ w ρ M (fun b ↦ u ⟨b.site + (t, 0), b.dirs⟩) 0 := by
  rw [lowerBlock, lowerBlock, chamberDirac_translate, submatrix_submatrix]
  congr 1
  · funext a
    simp [lowerChamber]
  · funext a
    simp [lowerChamber]

/-- **The block of a lower half-slab** with the spatial link field `v` on its site plane. -/
noncomputable def spatialBlock (v : CubicalCell Y (Fin n) 1 → Circle) :
    Matrix (SlabIndex s n Y) (SlabIndex s n Y) ℂ :=
  lowerBlock τ e' γ w ρ M (extendSpatial v) (0 : T)

theorem lowerBlock_eq_spatialBlock (t : T) :
    lowerBlock τ e' γ w ρ M u t =
      spatialBlock τ e' γ w ρ M (fun b ↦ u (spatialCell t b)) := by
  rw [lowerBlock_translate, spatialBlock]
  refine lowerBlock_congr τ e' γ w ρ M 0 fun y j ↦ ?_
  rw [extendSpatial_linkEquiv_succ, spatialCell_linkEquiv]
  congr 1
  refine CubicalCell.ext ?_ rfl
  simp

omit [AddCommGroup T] [AddCommGroup Y] in
theorem det_slabTwist_mul_mul_slabTwist [Fintype T] (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    (D : Matrix (((T × Y) × SignedPerm (Fin (n + 1))) × s)
      (((T × Y) × SignedPerm (Fin (n + 1))) × s) ℂ) :
    det (slabTwist ev * D * slabTwist ev) = det D := by
  rw [det_mul, det_mul, mul_comm (det (slabTwist ev)), mul_assoc, ← det_mul, slabTwist,
    diagonal_mul_diagonal, det_diagonal]
  rw [Finset.prod_eq_one fun x _ ↦ ?_, mul_one]
  split_ifs
  · exact one_mul 1
  · rcases hev x.2 with h | h <;> simp [h]

omit [AddCommGroup Y] [DecidableEq s] [DecidableEq Y] in
theorem linkWeight_nonneg {w : Fin (n + 2) → ℝ} (hw : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) {ev : s → ℝ} (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    (m : SlabIndex s n Y ×ₗ Fin 2) : 0 ≤ linkWeight w ρ ev m := by
  rw [linkWeight]
  have := abs_le.1 hρ
  split_ifs
  · refine mul_nonneg (by linarith) ?_
    rcases hev (slabLabel (ofLex m).1).2 with h | h <;> rw [h] <;> linarith
  · refine mul_nonneg (by linarith) ?_
    rcases hev (slabLabel (ofLex m).1).2 with h | h <;> rw [h] <;> linarith
  · exact le_rfl

omit [AddCommGroup Y] [DecidableEq s] [DecidableEq Y] in
theorem siteWeight_nonneg {w : Fin (n + 2) → ℝ} (hw : 0 ≤ w 0) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) {ev : s → ℝ} (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    (m : SlabIndex s n Y ×ₗ Fin 2) : 0 ≤ siteWeight w ρ ev m := by
  rw [siteWeight]
  have := abs_le.1 hρ
  split_ifs
  · refine mul_nonneg (by linarith) ?_
    rcases hev (slabLabel (ofLex m).1).2 with h | h <;> rw [h] <;> linarith
  · refine mul_nonneg (by linarith) ?_
    rcases hev (slabLabel (ofLex m).1).2 with h | h <;> rw [h] <;> linarith
  · exact le_rfl

/-- **The chamber determinant as a transfer trace** ([LP] `eq:slab-slice-determinant`): for
`γ₀ = diag(ev)`, `ev = ±1`, nonnegative crossing weights `w₀, w_{n+1}`, `|ρ| ≤ 1`, and times
`e i` decreasing by `τ`, if the time links carry the phases `φ` up to the antiperiodic seam at
the slab `i₀`, then

`det 𝒟 = tr ∏ᵢ (𝔑̂(t_{i-1})⋆ φᵢ 𝔑̂(tᵢ))`, `tᵢ = e i`,

`𝔑̂(t)` the weighted half-slab matrix (`ExteriorAlgebra.weightedHalfSlabMatrix`) of the block of
the lower half-slab of the slab `t`, with the link-plane weights `linkWeight` above it and the
site-plane weights `siteWeight` below it. -/
theorem det_chamberDirac_eq_trace [Fintype T] (he : ∀ i, e (finRotate (k + 2) i) + τ = e i)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) (hρ : |ρ| ≤ 1)
    (φ : Fin (k + 2) → SlabIndex s n Y ×ₗ Fin 2 → ℂ) (i₀ : Fin (k + 2))
    (hφ : ∀ i m, linkPhase u (e i) m = (if i = i₀ then -1 else 1) * φ i m) :
    det (chamberDirac (timeHom τ e') γ w ρ M u) =
      trace (List.ofFn fun i ↦ (ExteriorAlgebra.weightedHalfSlabMatrix (linkWeight w ρ ev)
        (siteWeight w ρ ev) (lowerBlock τ e' γ w ρ M u (e ((finRotate (k + 2)).symm i))))ᴴ *
          ExteriorAlgebra.fockWeight (φ i) * ExteriorAlgebra.weightedHalfSlabMatrix
            (linkWeight w ρ ev) (siteWeight w ρ ev) (lowerBlock τ e' γ w ρ M u (e i))).prod := by
  rw [← det_slabTwist_mul_mul_slabTwist hev, ← det_submatrix_equiv_self (slabEquiv τ e),
    submatrix_slabTwist_mul_chamberDirac τ e' γ w ρ M u e he hγ hγγ hγ0 hev]
  have h := ExteriorAlgebra.det_pairedMatrix_conjTranspose
    (fun i ↦ lowerBlock τ e' γ w ρ M u (e i)) (linkWeight_nonneg hwl hρ hev)
    (siteWeight_nonneg hw0 hρ hev) φ i₀
  refine Eq.trans ?_ h
  congr 2
  funext i m
  rw [hφ]
  ring

/-! ### Frames of the spin space -/

section Frame

variable {X : Type*} [AddCommGroup X] [DecidableEq X] {s' : Type*} [Fintype s'] [DecidableEq s']

/-- **A unitary change of the spin frame conjugates the chamber Dirac matrix**:
`𝒟_{V⋆ γ V} = (1 ⊗ V⋆) 𝒟_γ (1 ⊗ V)`. -/
theorem chamberDirac_conj (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s' s' ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (V : unitaryGroup s' ℂ) [Fintype X] :
    chamberDirac p (fun μ ↦ star (V : Matrix s' s' ℂ) * γ μ * (V : Matrix s' s' ℂ)) w ρ M u =
      (1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ star (V : Matrix s' s' ℂ) *
        chamberDirac p γ w ρ M u *
          ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ (V : Matrix s' s' ℂ)) := by
  have hV : star (V : Matrix s' s' ℂ) * V = 1 := Unitary.coe_star_mul_self V
  have key (x y : X × SignedPerm (Fin (n + 1))) :
      (chamberDirac p (fun μ ↦ star (V : Matrix s' s' ℂ) * γ μ * (V : Matrix s' s' ℂ)) w ρ M
        u).submatrix (Prod.mk x) (Prod.mk y) =
      star (V : Matrix s' s' ℂ) * (chamberDirac p γ w ρ M u).submatrix (Prod.mk x)
        (Prod.mk y) * (V : Matrix s' s' ℂ) := by
    rw [submatrix_chamberDirac, submatrix_chamberDirac, Matrix.mul_sub, Matrix.sub_mul,
      Finset.mul_sum, Finset.sum_mul]
    refine congrArg₂ (· - ·) ?_ (Finset.sum_congr rfl fun i _ ↦ ?_)
    · split_ifs
      · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hV]
      · rw [Matrix.mul_zero, Matrix.zero_mul]
    · split_ifs
      · rw [Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        simp only [bondHopping, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_one, hV, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
      · rw [Matrix.mul_zero, Matrix.zero_mul]
  ext a b
  rw [one_kronecker_mul_mul_one_kronecker_apply, ← key]
  rfl

theorem det_chamberDirac_conj (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s' s' ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (V : unitaryGroup s' ℂ) [Fintype X] :
    det (chamberDirac p (fun μ ↦ star (V : Matrix s' s' ℂ) * γ μ * (V : Matrix s' s' ℂ)) w ρ M
      u) =
      det (chamberDirac p γ w ρ M u) := by
  rw [chamberDirac_conj, det_mul, det_mul, mul_comm (det _) (det (chamberDirac p γ w ρ M u)),
    mul_assoc, ← det_mul, ← mul_kronecker_mul, Matrix.one_mul, Unitary.coe_star_mul_self,
    one_kronecker_one, det_one, mul_one]

/-! ### The eigenvector frame of a unit spin matrix -/

section SpinFrame

variable {γ : Fin (n + 1) → Matrix s' s' ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)

/-- **The spin matrix of a conjugated family** is the conjugated spin matrix:
`(V⋆ γ V)_a = V⋆ γ_a V`. -/
theorem spinMatrix_conj (V : unitaryGroup s' ℂ) (a : Fin (n + 1) → ℝ) :
    spinMatrix (fun μ ↦ star (V : Matrix s' s' ℂ) * γ μ * (V : Matrix s' s' ℂ)) a =
      star (V : Matrix s' s' ℂ) * spinMatrix γ a * (V : Matrix s' s' ℂ) := by
  simp only [spinMatrix, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

omit [Fintype s'] [DecidableEq s'] in
/-- **The spin matrix of a doubled family** `diag(σ, -σ)` is `diag(σ_a, -σ_a)`. -/
theorem spinMatrix_fromBlocks_neg (a : Fin (n + 1) → ℝ) :
    spinMatrix (fun μ ↦ fromBlocks (γ μ) 0 0 (-γ μ)) a =
      fromBlocks (spinMatrix γ a) 0 0 (-spinMatrix γ a) := by
  ext (i | i) (j | j) <;> simp [spinMatrix, Matrix.sum_apply, Finset.sum_neg_distrib]

omit [Fintype s'] in
/-- **A doubled family is diagonal where its half is**: `σ_a = diag(j)` gives
`diag(σ, -σ)_a = diag(j, -j)`. -/
theorem spinMatrix_fromBlocks_neg_eq_diagonal {a : Fin (n + 1) → ℝ} {j : s' → ℂ}
    (h : spinMatrix γ a = diagonal j) :
    spinMatrix (fun μ ↦ fromBlocks (γ μ) 0 0 (-γ μ)) a = diagonal (Sum.elim j fun σ ↦ -j σ) := by
  rw [spinMatrix_fromBlocks_neg, h, diagonal_neg, fromBlocks_diagonal]

/-- **The eigenvector frame of a spin matrix** `γ_a`: the unitary whose columns are the
eigenvectors of the Hermitian matrix `γ_a` (`Matrix.IsHermitian.eigenvectorUnitary`). For a unit
vector `a` and a Hermitian Clifford family, `γ_a` is diagonal in it with the signs `± 1`
(`spinMatrix_spinFrame`, `spinFrameSign_eq_one_or`). -/
noncomputable def spinFrame (a : Fin (n + 1) → ℝ) : unitaryGroup s' ℂ :=
  (spinMatrix_isHermitian hγ a).eigenvectorUnitary

/-- **The signs of a spin matrix in its frame**: the eigenvalues of `γ_a`. -/
noncomputable def spinFrameSign (a : Fin (n + 1) → ℝ) : s' → ℝ :=
  (spinMatrix_isHermitian hγ a).eigenvalues

/-- **A spin matrix is diagonal in its frame**: `V⋆ γ_a V = diag(j)`. -/
theorem star_spinFrame_mul_spinMatrix_mul (a : Fin (n + 1) → ℝ) :
    star (spinFrame hγ a : Matrix s' s' ℂ) * spinMatrix γ a * (spinFrame hγ a : Matrix s' s' ℂ) =
      diagonal fun σ ↦ (spinFrameSign hγ a σ : ℂ) := by
  have hd := (spinMatrix_isHermitian hγ a).conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at hd
  exact hd

/-- **The frame family diagonalises the spin matrix**: `(V⋆ γ V)_a = diag(j)`, `V` the frame of
`γ_a`. -/
theorem spinMatrix_spinFrame (a : Fin (n + 1) → ℝ) :
    spinMatrix (fun μ ↦ star (spinFrame hγ a : Matrix s' s' ℂ) * γ μ *
      (spinFrame hγ a : Matrix s' s' ℂ)) a = diagonal fun σ ↦ (spinFrameSign hγ a σ : ℂ) := by
  rw [spinMatrix_conj, star_spinFrame_mul_spinMatrix_mul]

include hγγ in
/-- **The signs of a unit spin matrix are `± 1`**: `γ_a² = 1` for `a ⬝ᵥ a = 1`. -/
theorem spinFrameSign_eq_one_or {a : Fin (n + 1) → ℝ} (ha : a ⬝ᵥ a = 1) (σ : s') :
    spinFrameSign hγ a σ = 1 ∨ spinFrameSign hγ a σ = -1 := by
  set V := spinFrame hγ a
  have hd := star_spinFrame_mul_spinMatrix_mul hγ a
  have hV : (V : Matrix s' s' ℂ) * star (V : Matrix s' s' ℂ) = 1 := Unitary.coe_mul_star_self V
  have hsq : (diagonal fun σ ↦ (spinFrameSign hγ a σ : ℂ)) *
      diagonal (fun σ ↦ (spinFrameSign hγ a σ : ℂ)) = 1 := by
    rw [← hd]
    calc star (V : Matrix s' s' ℂ) * spinMatrix γ a * (V : Matrix s' s' ℂ) *
          (star (V : Matrix s' s' ℂ) * spinMatrix γ a * (V : Matrix s' s' ℂ))
        = star (V : Matrix s' s' ℂ) * (spinMatrix γ a * ((V : Matrix s' s' ℂ) *
            star (V : Matrix s' s' ℂ)) * spinMatrix γ a) * (V : Matrix s' s' ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hV, Matrix.mul_one, spinMatrix_mul_self_of_dotProduct hγγ ha, Matrix.mul_one,
            Unitary.coe_star_mul_self]
  have h := congrFun (congrFun hsq σ) σ
  rw [diagonal_mul_diagonal, diagonal_apply_eq, one_apply_eq] at h
  have h' : spinFrameSign hγ a σ * spinFrameSign hγ a σ = 1 := by exact_mod_cast h
  exact mul_self_eq_one_iff.1 h'

include hγ hγγ in
/-- **The time spin matrix is diagonal in an eigenframe** (the frame of the unit vector `e₀`,
`spinFrame`): for a Hermitian Clifford family `γ` there are a unitary `V` and signs `ev = ±1` with
`V⋆ γ₀ V = diag(ev)`; the family `V⋆ γ V` is again a Hermitian Clifford family. -/
theorem exists_unitary_conj_diagonal :
    ∃ (V : unitaryGroup s' ℂ) (ev : s' → ℝ),
      star (V : Matrix s' s' ℂ) * γ 0 * (V : Matrix s' s' ℂ) = diagonal (fun σ ↦ (ev σ : ℂ)) ∧
        ∀ σ, ev σ = 1 ∨ ev σ = -1 := by
  have h0 : spinMatrix γ (Pi.single 0 1) = γ 0 := by
    rw [spinMatrix_single_zero, Complex.ofReal_one, one_smul]
  have ha : (Pi.single 0 1 : Fin (n + 1) → ℝ) ⬝ᵥ Pi.single 0 1 = 1 := by simp
  refine ⟨spinFrame hγ (Pi.single 0 1), spinFrameSign hγ (Pi.single 0 1), ?_,
    spinFrameSign_eq_one_or hγ hγγ ha⟩
  rw [← h0]
  exact star_spinFrame_mul_spinMatrix_mul hγ _

end SpinFrame

/-- The conjugated family is a Hermitian Clifford family. -/
theorem isHermitian_conj {γ : Fin (n + 1) → Matrix s' s' ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (V : unitaryGroup s' ℂ) (μ : Fin (n + 1)) :
    (star (V : Matrix s' s' ℂ) * γ μ * (V : Matrix s' s' ℂ)).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, (hγ μ).eq, Matrix.star_eq_conjTranspose,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem clifford_conj {γ : Fin (n + 1) → Matrix s' s' ℂ}
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (V : unitaryGroup s' ℂ)
    (μ ν : Fin (n + 1)) :
    star (V : Matrix s' s' ℂ) * γ μ * (V : Matrix s' s' ℂ) *
        (star (V : Matrix s' s' ℂ) * γ ν * (V : Matrix s' s' ℂ)) +
      star (V : Matrix s' s' ℂ) * γ ν * (V : Matrix s' s' ℂ) *
        (star (V : Matrix s' s' ℂ) * γ μ * (V : Matrix s' s' ℂ)) =
      if μ = ν then 2 else 0 := by
  have hV : (V : Matrix s' s' ℂ) * star (V : Matrix s' s' ℂ) = 1 := Unitary.coe_mul_star_self V
  have e1 : star (V : Matrix s' s' ℂ) * γ μ * (V : Matrix s' s' ℂ) *
      (star (V : Matrix s' s' ℂ) * γ ν * (V : Matrix s' s' ℂ)) =
      star (V : Matrix s' s' ℂ) * (γ μ * γ ν) * (V : Matrix s' s' ℂ) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V : Matrix s' s' ℂ), hV, Matrix.one_mul]
  have e2 : star (V : Matrix s' s' ℂ) * γ ν * (V : Matrix s' s' ℂ) *
      (star (V : Matrix s' s' ℂ) * γ μ * (V : Matrix s' s' ℂ)) =
      star (V : Matrix s' s' ℂ) * (γ ν * γ μ) * (V : Matrix s' s' ℂ) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V : Matrix s' s' ℂ), hV, Matrix.one_mul]
  rw [e1, e2, ← Matrix.add_mul, ← Matrix.mul_add, hγγ]
  split_ifs
  · rw [show (2 : Matrix s' s' ℂ) = (2 : ℂ) • 1 by rw [two_smul, one_add_one_eq_two],
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Unitary.coe_star_mul_self]
  · rw [Matrix.mul_zero, Matrix.zero_mul]

end Frame

end AffineSignedPerm
