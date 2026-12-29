/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Basic
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Basic

/-!
# Holonomy of a field supported on one link

A plaquette encounters a fixed positive link at most once when the unit steps
are nonzero. Its holonomy is consequently the link value, its inverse, or `1`.
The field is the native `Pi.mulSingle`, for an arbitrary structure group.
-/

@[expose] public section

namespace LatticeGauge

variable {X ι G : Type*} [AddCommGroup X] [DecidableEq X] [LinearOrder ι] [Group G]

/-- A plaquette of a one-link field has at most one nonidentity factor. -/
theorem plaquetteHolonomy_mulSingle_eq_one_or_eq_or_eq_inv (e : ι → X)
    (he : ∀ μ, e μ ≠ 0) (b : LatticeLink X ι) (g : G) (p : LatticePlaquette X ι) :
    plaquetteHolonomy e (Pi.mulSingle b g) p = 1 ∨
      plaquetteHolonomy e (Pi.mulSingle b g) p = g ∨
      plaquetteHolonomy e (Pi.mulSingle b g) p = g⁻¹ := by
  have hdir := p.dir1_lt_dir2.ne
  have h13 : ¬ ((⟨p.site, p.dir1⟩ : LatticeLink X ι) = b ∧
      (⟨p.site + e p.dir2, p.dir1⟩ : LatticeLink X ι) = b) := by
    rintro ⟨h1, h3⟩
    have h := congrArg LatticeLink.site (h3.trans h1.symm)
    exact he _ (add_eq_left.1 h)
  have h24 : ¬ ((⟨p.site + e p.dir1, p.dir2⟩ : LatticeLink X ι) = b ∧
      (⟨p.site, p.dir2⟩ : LatticeLink X ι) = b) := by
    rintro ⟨h2, h4⟩
    have h := congrArg LatticeLink.site (h2.trans h4.symm)
    exact he _ (add_eq_left.1 h)
  have hdirs (x y : X) : (⟨x, p.dir1⟩ : LatticeLink X ι) ≠ ⟨y, p.dir2⟩ :=
    fun h ↦ hdir (congrArg LatticeLink.dir h)
  have h12 := hdirs p.site (p.site + e p.dir1)
  have h14 := hdirs p.site p.site
  have h32 := hdirs (p.site + e p.dir2) (p.site + e p.dir1)
  have h34 := hdirs (p.site + e p.dir2) p.site
  by_cases h1 : (⟨p.site, p.dir1⟩ : LatticeLink X ι) = b <;>
    by_cases h2 : (⟨p.site + e p.dir1, p.dir2⟩ : LatticeLink X ι) = b <;>
    by_cases h3 : (⟨p.site + e p.dir2, p.dir1⟩ : LatticeLink X ι) = b <;>
    by_cases h4 : (⟨p.site, p.dir2⟩ : LatticeLink X ι) = b <;>
    simp_all [plaquetteHolonomy, squareHolonomy]

/-- The plaquette starting at the exceptional link reads it positively. -/
theorem plaquetteHolonomy_mulSingle_base (e : ι → X) {μ ν : ι} (hμν : μ < ν)
    (hν : e ν ≠ 0) (x : X) (g : G) :
    plaquetteHolonomy e (Pi.mulSingle (⟨x, μ⟩ : LatticeLink X ι) g)
      ⟨x, μ, ν, hμν⟩ = g := by
  simp [plaquetteHolonomy, squareHolonomy, LatticeLink.mk.injEq, hμν.ne', hν]

end LatticeGauge
