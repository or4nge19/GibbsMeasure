/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceDeterminant

/-!
# The half-slab blocks depend only on the cross-section

The block `spatialBlock τ e' γ w ρ M v` of the chamber Dirac matrix of `T × Y` on a lower half-slab
in the spatial link field `v` is defined through the whole torus `T × Y`. It depends only on the
cross-section `Y` (its steps `e'`) and on `v`, not on the time cycle `T` nor its step `τ`
(`spatialBlock_eq`): within a lower half-slab the bonds are spatial or cross a wall without
changing the time, and the only bond leaving the time slice (the link-plane crossing) leads to an
upper half-slab. Hence so do the weighted half-slab matrices (`slabMatrix_eq`) out of which the
slice operators of the transfer representation are built ([LP1, prop:slab-pressure]: the half-step
`Y = 𝔖[1]` "is independent of `n₁`").

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4 (`thm:slab-operators`, proof of `prop:slab-pressure`).
-/

@[expose] public section

open Matrix CubicalCochain CubicalCell AffineSignedPerm

namespace AbelianGauge

variable {T T' Y : Type*} [AddCommGroup T] [AddCommGroup T'] [AddCommGroup Y] {n : ℕ}
  (τ : T) (τ' : T') (e' : Fin n → Y)

omit [AddCommGroup T] [AddCommGroup Y] in
theorem lowerChamber_inj {t : T} {c c' : SlabLabel n Y} :
    lowerChamber t c = lowerChamber t c' ↔ c = c' := by
  constructor
  · intro h
    have h1 := congrArg (fun x ↦ x.1.2) h
    have h2 := congrArg (fun x ↦ x.2) h
    exact Prod.ext h1 (Subtype.ext h2)
  · rintro rfl
    rfl

/-- **The neighbours of a chamber site of `T × Y`**: the time moves by `(r v) 0 • τ` and the
space by `∑ⱼ (r v) (j + 1) • e' j`, `v` the translation part of the wall reflection. -/
theorem chamberNeighbor_timeHom (t : T) (y : Y) (r : SignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) :
    chamberNeighbor (timeHom τ e') ((t, y), r) i =
      ((t + (r • translationPart (wallReflection i)) 0 • τ,
        y + ∑ j, (r • translationPart (wallReflection i)) j.succ • e' j),
          r * (wallReflection i).right) :=
  rfl

/-- Off the link-plane crossing of a time-like site, the wall reflections keep the time. -/
theorem smul_translationPart_wallReflection_zero {r : SignedPerm (Fin (n + 1))}
    {i : Fin (n + 2)} (h : ¬(i = Fin.last (n + 1) ∧ r.right⁻¹ 0 = 0)) :
    (r • translationPart (wallReflection i)) 0 = 0 := by
  rw [translationPart_wallReflection]
  split_ifs with hi
  · rw [SignedPerm.smul_apply, Pi.single_eq_of_ne (fun h0 ↦ h ⟨hi, h0⟩), smul_zero]
  · rw [smul_zero, Pi.zero_apply]

variable [DecidableEq T] [DecidableEq T'] [DecidableEq Y]

omit [DecidableEq T] [DecidableEq T'] [DecidableEq Y] in
/-- **The bonds inside a lower half-slab do not see the time cycle.** -/
theorem chamberNeighbor_lowerChamber_eq_iff (t : T) (t' : T') (c c' : SlabLabel n Y)
    (i : Fin (n + 2)) :
    chamberNeighbor (timeHom τ e') (lowerChamber t c) i = lowerChamber t c' ↔
      chamberNeighbor (timeHom τ' e') (lowerChamber t' c) i = lowerChamber t' c' := by
  by_cases h : i = Fin.last (n + 1) ∧ c.2.1.right⁻¹ 0 = 0
  · obtain ⟨rfl, hc⟩ := h
    rw [chamberNeighbor_lowerChamber_last τ e' t hc, chamberNeighbor_lowerChamber_last τ' e' t' hc]
    exact ⟨fun h ↦ absurd h.symm (lowerChamber_ne_upperChamber τ _ _ _ _),
      fun h ↦ absurd h.symm (lowerChamber_ne_upperChamber τ' _ _ _ _)⟩
  · have h0 := smul_translationPart_wallReflection_zero (r := c.2.1) h
    simp only [lowerChamber, chamberNeighbor_timeHom, h0, zero_smul, add_zero, Prod.mk.injEq,
      true_and]

variable [Fintype Y] {s : Type*} [Fintype s] [DecidableEq s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

omit [DecidableEq T] [DecidableEq T'] [DecidableEq Y] [Fintype Y] [Fintype s] [DecidableEq s] in
/-- The bond phases inside a lower half-slab in the spatial field `v` do not see the time
cycle. -/
theorem bondPhase_lowerChamber_extendSpatial (v : CubicalCell Y (Fin n) 1 → Circle) (t : T)
    (t' : T') (c c' : SlabLabel n Y) (i : Fin (n + 2))
    (hn : chamberNeighbor (timeHom τ e') (lowerChamber t c) i = lowerChamber t c') :
    bondPhase (timeHom τ e') (extendSpatial v) (lowerChamber t c) i =
      bondPhase (timeHom τ' e') (extendSpatial v) (lowerChamber t' c) i := by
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
    have hsub' : (t', c.1) - timeHom τ' e' (Pi.single (c.2.1.right 0) 1) = (t', c.1 - e' j) := by
      rw [← hj, timeHom_single]
      simp [timeSteps]
    have hh : ∀ x : T × Y, extendSpatial v (linkEquiv (x, c.2.1.right 0)) =
        v (linkEquiv (x.2, j)) := fun x ↦ by rw [← hj, extendSpatial_linkEquiv_succ]
    have hh' : ∀ x : T' × Y, extendSpatial v (linkEquiv (x, c.2.1.right 0)) =
        v (linkEquiv (x.2, j)) := fun x ↦ by rw [← hj, extendSpatial_linkEquiv_succ]
    rw [bondPhase_last, bondPhase_last]
    simp only [lowerChamber]
    simp only [hsub, hsub', hh, hh']
  · simp [bondPhase, hi]

/-- **The lower half-slab block depends only on the cross-section**: it is the same for every time
cycle `T` and step `τ`. -/
theorem spatialBlock_eq (v : CubicalCell Y (Fin n) 1 → Circle) :
    spatialBlock τ e' γ w ρ M v = spatialBlock τ' e' γ w ρ M v := by
  ext a a'
  have hD : spatialBlock τ e' γ w ρ M v a a' =
      (chamberDirac (timeHom τ e') γ w ρ M (extendSpatial v)).submatrix
        (Prod.mk (lowerChamber (0 : T) (slabLabel a).1))
        (Prod.mk (lowerChamber (0 : T) (slabLabel a').1)) (slabLabel a).2 (slabLabel a').2 := rfl
  have hD' : spatialBlock τ' e' γ w ρ M v a a' =
      (chamberDirac (timeHom τ' e') γ w ρ M (extendSpatial v)).submatrix
        (Prod.mk (lowerChamber (0 : T') (slabLabel a).1))
        (Prod.mk (lowerChamber (0 : T') (slabLabel a').1)) (slabLabel a).2 (slabLabel a').2 := rfl
  have hsum : (∑ i, if chamberNeighbor (timeHom τ e') (lowerChamber (0 : T) (slabLabel a).1) i =
      lowerChamber 0 (slabLabel a').1 then (bondPhase (timeHom τ e') (extendSpatial v)
        (lowerChamber (0 : T) (slabLabel a).1) i : ℂ) •
          bondHopping γ w ρ (lowerChamber (0 : T) (slabLabel a).1).2 i else 0) =
      ∑ i, if chamberNeighbor (timeHom τ' e') (lowerChamber (0 : T') (slabLabel a).1) i =
        lowerChamber 0 (slabLabel a').1 then (bondPhase (timeHom τ' e') (extendSpatial v)
          (lowerChamber (0 : T') (slabLabel a).1) i : ℂ) •
            bondHopping γ w ρ (lowerChamber (0 : T') (slabLabel a).1).2 i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hn : chamberNeighbor (timeHom τ e') (lowerChamber (0 : T) (slabLabel a).1) i =
        lowerChamber 0 (slabLabel a').1
    · rw [ite_eq_left hn,
        ite_eq_left ((chamberNeighbor_lowerChamber_eq_iff τ τ' e' 0 0 _ _ i).1 hn),
        bondPhase_lowerChamber_extendSpatial τ τ' e' v 0 0 _ _ i hn]
      rfl
    · rw [ite_eq_right hn, ite_eq_right fun h ↦
        hn ((chamberNeighbor_lowerChamber_eq_iff τ τ' e' 0 0 _ _ i).2 h)]
  rw [hD, hD', submatrix_chamberDirac, submatrix_chamberDirac, hsum]
  simp only [lowerChamber_inj]

variable {e' : Fin n → Y} {r : ℝ}

/-- **The weighted half-slab matrices depend only on the cross-section.** -/
theorem slabMatrix_eq (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (u : Configuration e' r 1) :
    slabMatrix τ e' γ w ρ M ev bgs u = slabMatrix τ' e' γ w ρ M ev bgs u := by
  rw [slabMatrix, slabMatrix, spatialBlock_eq τ τ']

end AbelianGauge
