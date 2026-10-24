/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Configuration
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Pullback

/-!
# Configurations pulled back along a map of lattices

An additive map `φ : X →+ Y` sending the steps of `X` to those of `Y` (`φ (e i) = e' i`), e.g. the
quotient map `ℤ^{n+1} → ℤ^{n+1} ⧸ Γ` of a torus, pulls cochains back by composition on cells,
`u ↦ (c ↦ u ⟨φ c.site, c.dirs⟩)`, and this commutes with the coboundary
(`CubicalCochain.coboundary_comp`). Hence it pulls the configurations of `Y` back to those of `X`
(`comapConfig`): closed integer fluxes stay closed and integer shifts go to integer shifts
(`comapRep_integerShift`). The field strength and the phases of the pulled-back configuration are
the pulled-back field strength and phases (`fieldStrength_comapConfig`, `phase_comapConfig`).

This is how a configuration of a torus is read by an observable of the infinite lattice `ℤ^{n+1}`
supported in a box that the quotient map embeds.
-/

@[expose] public section

open CubicalCochain

namespace AbelianGauge

variable {X Y ι : Type*} [AddCommGroup X] [AddCommGroup Y] [LinearOrder ι] [Fintype ι]
  {e : ι → X} {e' : ι → Y} (φ : X →+ Y) (hφ : ∀ i, φ (e i) = e' i)

include hφ in
/-- **Pulling back along a map of lattices commutes with `d`.** -/
theorem coboundary_comp_addMonoidHom {R : Type*} [CommRing R] {k : ℕ}
    (u : CubicalCell Y ι k → R) :
    coboundary e k (fun c ↦ u ⟨φ c.site, c.dirs⟩) =
      fun c ↦ coboundary e' k u ⟨φ c.site, c.dirs⟩ :=
  coboundary_comp (φ := φ) (fun x i ↦ by rw [map_add, hφ]) u

/-- **The pullback of the representatives** `(A, z) ↦ (A ∘ φ, z ∘ φ)`. -/
def comapRep (k : ℕ) : ((CubicalCell Y ι k → ℝ) × cocycles ℤ e' (k + 1)) →+
    ((CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) where
  toFun q := (fun c ↦ q.1 ⟨φ c.site, c.dirs⟩,
    ⟨fun c ↦ (q.2 : CubicalCell Y ι (k + 1) → ℤ) ⟨φ c.site, c.dirs⟩, by
      rw [mem_cocycles_iff, coboundary_comp_addMonoidHom φ hφ, mem_cocycles_iff.1 q.2.2]
      rfl⟩)
  map_zero' := Prod.ext rfl (Subtype.ext rfl)
  map_add' _ _ := Prod.ext rfl (Subtype.ext rfl)

@[simp]
theorem comapRep_apply_fst (k : ℕ) (q : (CubicalCell Y ι k → ℝ) × cocycles ℤ e' (k + 1)) :
    (comapRep φ hφ k q).1 = fun c ↦ q.1 ⟨φ c.site, c.dirs⟩ :=
  rfl

@[simp]
theorem coe_comapRep_apply_snd (k : ℕ) (q : (CubicalCell Y ι k → ℝ) × cocycles ℤ e' (k + 1)) :
    ((comapRep φ hφ k q).2 : CubicalCell X ι (k + 1) → ℤ) =
      fun c ↦ (q.2 : CubicalCell Y ι (k + 1) → ℤ) ⟨φ c.site, c.dirs⟩ :=
  rfl

/-- The pullback of an integer shift is the integer shift of the pullback. -/
theorem comapRep_integerShift (r : ℝ) (k : ℕ) (n : CubicalCell Y ι k → ℤ) :
    comapRep φ hφ k (integerShift e' r k n) =
      integerShift e r k (fun c ↦ n ⟨φ c.site, c.dirs⟩) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  simp only [coe_comapRep_apply_snd, integerShift_apply, NegMemClass.coe_neg]
  rw [coboundary_comp_addMonoidHom φ hφ]
  rfl

/-- **The pullback of the configurations** along a map of lattices sending steps to steps. -/
def comapConfig (r : ℝ) (k : ℕ) : Configuration e' r k →+ Configuration e r k :=
  QuotientAddGroup.map _ _ (comapRep φ hφ k) fun q ⟨n, hn⟩ ↦
    ⟨fun c ↦ n ⟨φ c.site, c.dirs⟩, by rw [← comapRep_integerShift, hn]⟩

variable {r : ℝ} {k : ℕ}

@[simp]
theorem comapConfig_mk (q : (CubicalCell Y ι k → ℝ) × cocycles ℤ e' (k + 1)) :
    comapConfig φ hφ r k (q : Configuration e' r k) = (comapRep φ hφ k q : Configuration e r k) :=
  rfl

/-- **The field strength of the pullback** is the pulled-back field strength. -/
theorem fieldStrength_comapConfig (c : Configuration e' r k) :
    fieldStrength e r k (comapConfig φ hφ r k c) =
      fun σ ↦ fieldStrength e' r k c ⟨φ σ.site, σ.dirs⟩ := by
  induction c using QuotientAddGroup.induction_on with
  | H q =>
    rw [comapConfig_mk, fieldStrength_mk, fieldStrength_mk, comapRep_apply_fst,
      coe_comapRep_apply_snd, coboundary_comp_addMonoidHom φ hφ]
    rfl

/-- **The phases of the pullback** are the pulled-back phases. -/
theorem phase_comapConfig (c : Configuration e' r k) (b : CubicalCell X ι k) :
    phase e r k (comapConfig φ hφ r k c) b = phase e' r k c ⟨φ b.site, b.dirs⟩ := by
  induction c using QuotientAddGroup.induction_on with
  | H q => rfl

end AbelianGauge
