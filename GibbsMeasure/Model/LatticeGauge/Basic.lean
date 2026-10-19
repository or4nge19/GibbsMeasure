/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Tactic.Group

/-!
# Links, plaquettes and holonomy of a lattice gauge field

Let `X` be an additive group with unit steps `e : ι → X` (the convention of `CubicalCochain`):
`ℤᵈ` with `e = Pi.single · 1`, the cubic torus `(ℤ/N)ᵈ`, a torus `ℤᵈ ⧸ Γ`. A link
`⟨x, μ⟩ : LatticeLink X ι` is the oriented edge `x → x + e μ`; a plaquette
`⟨x, μ, ν, h⟩ : LatticePlaquette X ι`, `h : μ < ν`, is the oriented square `x + [0,1]^{μ, ν}`.
They are the `1`- and `2`-cells of the cubical complex, with the orientation of
`CubicalCell` (`LatticeLink.equivCubicalCell`, `LatticePlaquette.equivCubicalCell`); the
directions are kept as a direction and as an ordered pair because the nonabelian holonomy reads
them in that order.

A gauge field with values in a group `G` is `U : LatticeLink X ι → G`, the parallel transport
along each link (a link traversed backwards carries `U⁻¹`). The holonomy around the square at `x`
spanned by `μ` then `ν` is `U(x, μ) U(x + e μ, ν) U(x + e ν, μ)⁻¹ U(x, ν)⁻¹` (`squareHolonomy`);
exchanging `μ` and `ν` inverts it (`squareHolonomy_swap`), and translating the field translates
the square (`squareHolonomy_translate`). The holonomy of a plaquette is that of its square
(`plaquetteHolonomy`). For an abelian field `U = ofAdd ∘ A` it is the lattice curl,
`ofAdd ((dA)(p))` (`plaquetteHolonomy_ofAdd`, from `CubicalCochain.coboundary_one_apply`).
-/

@[expose] public section

open MeasureTheory

namespace LatticeGauge

/-! ### Links and plaquettes -/

/-- An oriented link `x → x + e dir` of a lattice `X` with unit steps in the directions `ι`. -/
@[ext]
structure LatticeLink (X ι : Type*) where
  /-- The site the link starts at. -/
  site : X
  /-- The direction of the link. -/
  dir : ι
  deriving DecidableEq

/-- An oriented plaquette: the square `site + [0,1]^{dir1, dir2}`, `dir1 < dir2`, with boundary
`site → site + e dir1 → site + e dir1 + e dir2 → site + e dir2 → site`. -/
@[ext]
structure LatticePlaquette (X ι : Type*) [LT ι] where
  /-- The lowest vertex of the square. -/
  site : X
  /-- The first direction. -/
  dir1 : ι
  /-- The second direction. -/
  dir2 : ι
  dir1_lt_dir2 : dir1 < dir2
  deriving DecidableEq

namespace LatticeLink

variable {X Y ι κ : Type*}

/-- A link is its base site and its direction. -/
def equivProd : LatticeLink X ι ≃ X × ι where
  toFun l := (l.site, l.dir)
  invFun p := ⟨p.1, p.2⟩

@[simp]
theorem equivProd_apply (l : LatticeLink X ι) : equivProd l = (l.site, l.dir) :=
  rfl

@[simp]
theorem equivProd_symm_apply (p : X × ι) : equivProd.symm p = ⟨p.1, p.2⟩ :=
  rfl

instance [Fintype X] [Fintype ι] : Fintype (LatticeLink X ι) :=
  .ofEquiv _ equivProd.symm

instance [Finite X] [Finite ι] : Finite (LatticeLink X ι) :=
  .of_equiv _ equivProd.symm

instance [Countable X] [Countable ι] : Countable (LatticeLink X ι) :=
  .of_equiv _ equivProd.symm

/-- The links are the `1`-cells of the cubical complex. -/
noncomputable def equivCubicalCell [LinearOrder ι] : LatticeLink X ι ≃ CubicalCell X ι 1 :=
  equivProd.trans CubicalCell.linkEquiv

theorem equivCubicalCell_apply [LinearOrder ι] (l : LatticeLink X ι) :
    equivCubicalCell l = CubicalCell.linkEquiv (l.site, l.dir) :=
  rfl

/-- A bijection of the sites and one of the directions act on links. -/
def congr (f : X ≃ Y) (g : ι ≃ κ) : LatticeLink X ι ≃ LatticeLink Y κ :=
  equivProd.trans ((f.prodCongr g).trans equivProd.symm)

@[simp]
theorem congr_apply (f : X ≃ Y) (g : ι ≃ κ) (l : LatticeLink X ι) :
    congr f g l = ⟨f l.site, g l.dir⟩ :=
  rfl

end LatticeLink

namespace LatticePlaquette

variable {X ι : Type*}

/-- A plaquette is its base site and its two directions in increasing order. -/
def equivProd [LT ι] : LatticePlaquette X ι ≃ X × {p : ι × ι // p.1 < p.2} where
  toFun p := (p.site, ⟨(p.dir1, p.dir2), p.dir1_lt_dir2⟩)
  invFun p := ⟨p.1, p.2.1.1, p.2.1.2, p.2.2⟩

@[simp]
theorem equivProd_apply [LT ι] (p : LatticePlaquette X ι) :
    equivProd p = (p.site, ⟨(p.dir1, p.dir2), p.dir1_lt_dir2⟩) :=
  rfl

instance [Fintype X] [LT ι] [Fintype ι] [DecidableRel (α := ι) (· < ·)] :
    Fintype (LatticePlaquette X ι) :=
  .ofEquiv _ equivProd.symm

instance [Finite X] [LT ι] [Finite ι] : Finite (LatticePlaquette X ι) :=
  .of_equiv _ equivProd.symm

instance [Countable X] [LT ι] [Countable ι] : Countable (LatticePlaquette X ι) :=
  have : Countable {p : ι × ι // p.1 < p.2} := Subtype.countable
  .of_equiv _ equivProd.symm

/-- The plaquettes are the `2`-cells of the cubical complex, `(x; μ < ν) ↦ x + [0,1]^{μ, ν}`. -/
def equivCubicalCell [LinearOrder ι] : LatticePlaquette X ι ≃ CubicalCell X ι 2 :=
  equivProd.trans CubicalCell.plaquetteEquiv

theorem equivCubicalCell_apply [LinearOrder ι] (p : LatticePlaquette X ι) :
    equivCubicalCell p = CubicalCell.plaquetteEquiv (p.site, ⟨(p.dir1, p.dir2), p.dir1_lt_dir2⟩) :=
  rfl

/-- The translation `x ↦ x + a` of the plaquettes. -/
def translate [AddGroup X] [LT ι] (a : X) : LatticePlaquette X ι ≃ LatticePlaquette X ι where
  toFun p := ⟨p.site + a, p.dir1, p.dir2, p.dir1_lt_dir2⟩
  invFun p := ⟨p.site - a, p.dir1, p.dir2, p.dir1_lt_dir2⟩
  left_inv p := by simp
  right_inv p := by simp

@[simp]
theorem translate_apply [AddGroup X] [LT ι] (a : X) (p : LatticePlaquette X ι) :
    translate a p = ⟨p.site + a, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :=
  rfl

end LatticePlaquette

/-! ### Holonomy -/

variable {X ι G : Type*} [Group G]

section Add

variable [Add X]

/-- The holonomy `U(x, μ) U(x + e μ, ν) U(x + e ν, μ)⁻¹ U(x, ν)⁻¹` of the gauge field `U` around
the square at `x` spanned by `μ` then `ν`. -/
def squareHolonomy (e : ι → X) (U : LatticeLink X ι → G) (x : X) (μ ν : ι) : G :=
  U ⟨x, μ⟩ * U ⟨x + e μ, ν⟩ * (U ⟨x + e ν, μ⟩)⁻¹ * (U ⟨x, ν⟩)⁻¹

/-- The holonomy of a plaquette: the ordered product of the transports around its boundary. -/
def plaquetteHolonomy [LT ι] (e : ι → X) (U : LatticeLink X ι → G) (p : LatticePlaquette X ι) :
    G :=
  squareHolonomy e U p.site p.dir1 p.dir2

theorem squareHolonomy_swap (e : ι → X) (U : LatticeLink X ι → G) (x : X) (μ ν : ι) :
    squareHolonomy e U x ν μ = (squareHolonomy e U x μ ν)⁻¹ := by
  simp only [squareHolonomy]
  group

theorem measurable_squareHolonomy [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (e : ι → X) (x : X) (μ ν : ι) :
    Measurable fun U : LatticeLink X ι → G ↦ squareHolonomy e U x μ ν := by
  unfold squareHolonomy
  fun_prop

theorem measurable_plaquetteHolonomy [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    [LT ι] (e : ι → X) (p : LatticePlaquette X ι) :
    Measurable fun U : LatticeLink X ι → G ↦ plaquetteHolonomy e U p :=
  measurable_squareHolonomy e p.site p.dir1 p.dir2

end Add

/-- Translating the gauge field translates the square. -/
theorem squareHolonomy_translate [AddCommSemigroup X] (e : ι → X) (U : LatticeLink X ι → G)
    (a x : X) (μ ν : ι) :
    squareHolonomy e (fun l ↦ U ⟨l.site + a, l.dir⟩) x μ ν = squareHolonomy e U (x + a) μ ν := by
  simp only [squareHolonomy, add_right_comm _ a]

/-- **The holonomy of an abelian gauge field is its curl**: for `U = ofAdd ∘ A`, the holonomy of
the plaquette `p` is `ofAdd` of the coboundary of the `1`-cochain `A` on the `2`-cell `p`. -/
theorem plaquetteHolonomy_ofAdd [AddCommGroup X] [LinearOrder ι] [Fintype ι] {R : Type*}
    [CommRing R] (e : ι → X) (A : CubicalCell X ι 1 → R) (p : LatticePlaquette X ι) :
    plaquetteHolonomy e (fun l ↦ Multiplicative.ofAdd (A l.equivCubicalCell)) p =
      Multiplicative.ofAdd (CubicalCochain.coboundary e 1 A p.equivCubicalCell) := by
  rw [LatticePlaquette.equivCubicalCell_apply, CubicalCochain.coboundary_one_apply]
  simp only [plaquetteHolonomy, squareHolonomy, LatticeLink.equivCubicalCell_apply,
    ← ofAdd_neg, ← ofAdd_add, sub_eq_add_neg]

end LatticeGauge
