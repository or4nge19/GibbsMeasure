/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Map
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Reorient
public import GibbsMeasure.Model.AbelianGauge.DiagonalReflection

/-!
# Antidiagonal reflections on split tori

The split lattice is invariant under every coordinate sign change. Negating one
of the two diagonal coordinates therefore conjugates its diagonal reflection to
the antidiagonal reflection. Transport and reorientation of cubical cells supply
the half-cell partition and all incidence identities in every degree.
-/

@[expose] public section

open Finset CubicalCochain

namespace LatticeGauge

variable {d : ℕ} (τ σ : Fin d) (m : ℕ) (s : Fin d → ℤˣ)

/-- The split lattice is invariant under arbitrary coordinate sign changes. -/
theorem map_diagSplitLattice_signedPerm_refl :
    (diagSplitLattice τ σ m).map (signedPerm (Equiv.refl _) s).toAddMonoidHom =
      diagSplitLattice τ σ m := by
  have hmem {x : Fin d → ℤ} (hx : x ∈ diagSplitLattice τ σ m) :
      signedPerm (Equiv.refl _) s x ∈ diagSplitLattice τ σ m := by
    obtain ⟨hL, hd⟩ := mem_diagSplitLattice.mp hx
    apply mem_diagSplitLattice.mpr
    refine ⟨fun i ↦ ?_, ?_⟩
    · simpa [signedPerm_apply] using dvd_mul_of_dvd_right (hL i) (s i : ℤ)
    · have ha : (2 * m : ℤ) ∣ x τ + x σ := by
        obtain ⟨j, hj⟩ := hd
        obtain ⟨l, hl⟩ := hL σ
        exact ⟨j + l, by linarith⟩
      rcases Int.units_eq_one_or (s τ) with hτ | hτ <;>
        rcases Int.units_eq_one_or (s σ) with hσ | hσ <;>
        simp only [signedPerm_apply, Equiv.refl_symm, Equiv.refl_apply, hτ, hσ,
          Units.val_one, Units.val_neg, one_mul, neg_one_mul]
      · exact hd
      · simpa [sub_eq_add_neg] using ha
      · simpa [sub_eq_add_neg, add_comm] using (dvd_neg.mpr ha)
      · simpa [sub_eq_add_neg, add_comm] using (dvd_neg.mpr hd)
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hmem hx
  · intro x hx
    refine ⟨signedPerm (Equiv.refl _) s x, hmem hx, ?_⟩
    ext i
    simp [signedPerm_apply, ← mul_assoc, ← Units.val_mul, Int.units_mul_self]

/-- The coordinate sign changes acting on the existing split quotient torus. -/
def signChangeSplitTorus :
    ((Fin d → ℤ) ⧸ diagSplitLattice τ σ m) ≃+
      ((Fin d → ℤ) ⧸ diagSplitLattice τ σ m) :=
  QuotientAddGroup.congr _ _ (signedPerm (Equiv.refl _) s)
    (map_diagSplitLattice_signedPerm_refl τ σ m s)

@[simp]
theorem signChangeSplitTorus_mk (x : Fin d → ℤ) :
    signChangeSplitTorus τ σ m s x =
      ((signedPerm (Equiv.refl _) s x : Fin d → ℤ) :
        (Fin d → ℤ) ⧸ diagSplitLattice τ σ m) :=
  rfl

@[simp]
theorem signChangeSplitTorus_symm_mk (x : Fin d → ℤ) :
    (signChangeSplitTorus τ σ m s).symm x =
      ((signedPerm (Equiv.refl _) s x : Fin d → ℤ) :
        (Fin d → ℤ) ⧸ diagSplitLattice τ σ m) := by
  apply (signChangeSplitTorus τ σ m s).injective
  rw [AddEquiv.apply_symm_apply, signChangeSplitTorus_mk]
  congr 1
  ext i
  simp [signedPerm_apply, ← mul_assoc, ← Units.val_mul, Int.units_mul_self]

theorem signChangeSplitTorus_signed_step (i : Fin d) :
    signChangeSplitTorus τ σ m s
      ((s i : ℤ) • ((Pi.single i 1 : Fin d → ℤ) :
        (Fin d → ℤ) ⧸ diagSplitLattice τ σ m)) =
      ((Pi.single i 1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ diagSplitLattice τ σ m) := by
  rw [map_zsmul, signChangeSplitTorus_mk, signedPerm_single]
  rw [QuotientAddGroup.mk_zsmul]
  simp only [Equiv.refl_apply, smul_smul, ← Units.val_mul, Int.units_mul_self,
    Units.val_one, one_smul]

end LatticeGauge

namespace CubicalCochain.SplitReflection

open LatticeGauge

variable {d : ℕ} {τ σ : Fin d}

open Classical in
/-- Reflection in `xτ + xσ = k` on the split torus, with every cell incidence proved. -/
noncomputable def antidiagonalSplit (hτσ : τ ≠ σ) (m : ℕ) [NeZero m] (k : ℤ) :
    SplitReflection (X := (Fin d → ℤ) ⧸ diagSplitLattice τ σ m)
      (QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin d → Fin d → ℤ)) :=
  ((diagonalSplit hτσ m k).reorient (Pi.mulSingle σ (-1))).map
    (signChangeSplitTorus τ σ m (Pi.mulSingle σ (-1)))
    (signChangeSplitTorus_signed_step τ σ m (Pi.mulSingle σ (-1)))

@[simp]
theorem antidiagonalSplit_dirs (hτσ : τ ≠ σ) (m : ℕ) [NeZero m] (k : ℤ) :
    (antidiagonalSplit hτσ m k).dirs = Equiv.swap τ σ :=
  rfl

@[simp]
theorem antidiagonalSplit_sign (hτσ : τ ≠ σ) (m : ℕ) [NeZero m] (k : ℤ) (i : Fin d) :
    (antidiagonalSplit hτσ m k).sign i = if i = τ ∨ i = σ then -1 else 1 := by
  change (Pi.mulSingle σ (-1) : Fin d → ℤˣ) i * 1 *
    (Pi.mulSingle σ (-1) : Fin d → ℤˣ) (Equiv.swap τ σ i) = _
  by_cases hiτ : i = τ
  · subst i
    simp [hτσ]
  by_cases hiσ : i = σ
  · subst i
    simp [hτσ]
  simp [hiτ, hiσ, Equiv.swap_apply_of_ne_of_ne hiτ hiσ]

/-- The constructed reflection has the usual antidiagonal site formula. -/
theorem antidiagonalSplit_toFun_mk (hτσ : τ ≠ σ) (m : ℕ) [NeZero m] (k : ℤ)
    (x : Fin d → ℤ) :
    (antidiagonalSplit hτσ m k).toFun x =
      ((fun i ↦ if i = τ then k - x σ else if i = σ then k - x τ else x i :
        Fin d → ℤ) : (Fin d → ℤ) ⧸ diagSplitLattice τ σ m) := by
  change signChangeSplitTorus τ σ m (Pi.mulSingle σ (-1))
    (diagRefl τ σ k _
      ((signChangeSplitTorus τ σ m (Pi.mulSingle σ (-1))).symm x)) = _
  rw [signChangeSplitTorus_symm_mk, diagRefl_mk, signChangeSplitTorus_mk]
  congr 1
  ext i
  by_cases hiτ : i = τ
  · subst i
    simp [signedPerm_apply, hτσ, sub_eq_add_neg, add_comm]
  by_cases hiσ : i = σ
  · subst i
    simp [signedPerm_apply, hτσ, hτσ.symm, sub_eq_add_neg, add_comm]
  simp [signedPerm_apply, hiτ, hiσ,
    Equiv.swap_apply_of_ne_of_ne hiτ hiσ]

end CubicalCochain.SplitReflection
