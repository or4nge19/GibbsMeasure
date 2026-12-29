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

/-- A bijection of the sites acts on the plaquettes. -/
def congrSite {Y : Type*} [LT ι] (f : X ≃ Y) : LatticePlaquette X ι ≃ LatticePlaquette Y ι where
  toFun p := ⟨f p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩
  invFun p := ⟨f.symm p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩
  left_inv p := by simp
  right_inv p := by simp

@[simp]
theorem congrSite_apply {Y : Type*} [LT ι] (f : X ≃ Y) (p : LatticePlaquette X ι) :
    congrSite f p = ⟨f p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :=
  rfl

end LatticePlaquette


section CellEquivalences

variable {X ι : Type*} [LinearOrder ι]

@[simp]
theorem LatticeLink.equivCubicalCell_symm_linkEquiv (x : X) (j : ι) :
    (LatticeLink.equivCubicalCell (X := X) (ι := ι)).symm
      (CubicalCell.linkEquiv (x, j)) = ⟨x, j⟩ := by
  rw [Equiv.symm_apply_eq, LatticeLink.equivCubicalCell_apply]

@[simp]
theorem LatticePlaquette.equivCubicalCell_symm_plaquetteEquiv (x : X) {i j : ι}
    (h : i < j) :
    (LatticePlaquette.equivCubicalCell (X := X) (ι := ι)).symm
      (CubicalCell.plaquetteEquiv (x, ⟨(i, j), h⟩)) = ⟨x, i, j, h⟩ := by
  rw [Equiv.symm_apply_eq, LatticePlaquette.equivCubicalCell_apply]

end CellEquivalences

section Cochains

variable {X ι : Type*}


/-- Link fields as cubical one-cochains, by the existing cell equivalence. -/
noncomputable def linkCochainEquiv (R M : Type*) [Semiring R] [AddCommMonoid M]
    [Module R M] [LinearOrder ι] :
    (LatticeLink X ι → M) ≃ₗ[R] (CubicalCell X ι 1 → M) :=
  LinearEquiv.funCongrLeft R M LatticeLink.equivCubicalCell.symm

/-- Plaquette fields as cubical two-cochains, by the existing cell equivalence. -/
def plaquetteCochainEquiv (R M : Type*) [Semiring R] [AddCommMonoid M]
    [Module R M] [LinearOrder ι] :
    (LatticePlaquette X ι → M) ≃ₗ[R] (CubicalCell X ι 2 → M) :=
  LinearEquiv.funCongrLeft R M LatticePlaquette.equivCubicalCell.symm

end Cochains

section Curl

variable {X ι M : Type*} [AddCommGroup X] [LinearOrder ι] [AddCommGroup M]

/-- The cubical differential on link fields, transported to lattice plaquettes. -/
noncomputable def curl (e : ι → X) :
    (LatticeLink X ι → M) →+ LatticePlaquette X ι → M where
  toFun u p := CubicalCochain.coboundary e 1
    (u ∘ LatticeLink.equivCubicalCell.symm) p.equivCubicalCell
  map_zero' := by ext p; exact congrFun (map_zero (CubicalCochain.coboundary e 1)) _
  map_add' u v := by
    ext p
    exact congrFun (map_add (CubicalCochain.coboundary e 1)
      (u ∘ LatticeLink.equivCubicalCell.symm) (v ∘ LatticeLink.equivCubicalCell.symm)) _

/-- The four boundary values of the cubical differential. -/
theorem curl_apply (e : ι → X) (u : LatticeLink X ι → M) (p : LatticePlaquette X ι) :
    curl e u p = u ⟨p.site, p.dir1⟩ + u ⟨p.site + e p.dir1, p.dir2⟩ -
      u ⟨p.site + e p.dir2, p.dir1⟩ - u ⟨p.site, p.dir2⟩ := by
  change CubicalCochain.coboundary e 1 (u ∘ LatticeLink.equivCubicalCell.symm)
    p.equivCubicalCell = _
  rw [LatticePlaquette.equivCubicalCell_apply, CubicalCochain.coboundary_one_apply]
  have h (x : X) (j : ι) :
      LatticeLink.equivCubicalCell.symm (CubicalCell.linkEquiv (x, j)) = ⟨x, j⟩ := by
    rw [Equiv.symm_apply_eq, LatticeLink.equivCubicalCell_apply]
  simp only [Function.comp_apply, h]

theorem curl_smul {R : Type*} [Semiring R] [Module R M]
    (e : ι → X) (r : R) (u : LatticeLink X ι → M) : curl e (r • u) = r • curl e u := by
  ext p
  simp only [curl_apply, Pi.smul_apply, smul_sub, smul_add]

/-- The scalar-linear view of the additive lattice curl. -/
noncomputable def curlₗ (R : Type*) [Semiring R] [Module R M] (e : ι → X) :
    (LatticeLink X ι → M) →ₗ[R] LatticePlaquette X ι → M :=
  { curl e with map_smul' := curl_smul e }

@[simp]
theorem curlₗ_apply (R : Type*) [Semiring R] [Module R M] (e : ι → X)
    (u : LatticeLink X ι → M) : curlₗ R e u = curl e u := rfl

end Curl

section Divergence

variable {X ι M : Type*} [AddCommGroup X] [Fintype ι] [AddCommGroup M]

/-- The adjoint of the lattice gradient, as the sum of backward differences. -/
def divergence (e : ι → X) : (LatticeLink X ι → M) →+ X → M where
  toFun u x := ∑ j, fwdDiff (-e j) (fun x ↦ u ⟨x, j⟩) x
  map_zero' := by ext x; simp [fwdDiff]
  map_add' u v := by
    ext x
    simp only [fwdDiff, Pi.add_apply, add_sub_add_comm, Finset.sum_add_distrib]

theorem divergence_apply (e : ι → X) (u : LatticeLink X ι → M) (x : X) :
    divergence e u x = ∑ j, (u ⟨x - e j, j⟩ - u ⟨x, j⟩) := by
  simp only [divergence, fwdDiff, sub_eq_add_neg, AddMonoidHom.coe_mk, ZeroHom.coe_mk]

theorem divergence_smul {R : Type*} [Semiring R] [Module R M]
    (e : ι → X) (r : R) (u : LatticeLink X ι → M) :
    divergence e (r • u) = r • divergence e u := by
  ext x
  simp only [divergence_apply, Pi.smul_apply, smul_sub, Finset.smul_sum]

/-- The scalar-linear view of the additive lattice divergence. -/
def divergenceₗ (R : Type*) [Semiring R] [Module R M] (e : ι → X) :
    (LatticeLink X ι → M) →ₗ[R] X → M :=
  { divergence e with map_smul' := divergence_smul e }

@[simp]
theorem divergenceₗ_apply (R : Type*) [Semiring R] [Module R M] (e : ι → X)
    (u : LatticeLink X ι → M) : divergenceₗ R e u = divergence e u := rfl

end Divergence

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

/-! ### The boundary links of a plaquette and the plaquettes through a link -/

namespace LatticePlaquette

variable [DecidableEq X] [DecidableEq ι]

/-- The boundary links of the plaquette `⟨x, μ, ν⟩`: `⟨x, μ⟩`, `⟨x + e μ, ν⟩`, `⟨x + e ν, μ⟩` and
`⟨x, ν⟩`, the links whose transports enter its holonomy. -/
def links [Add X] [LT ι] (e : ι → X) (p : LatticePlaquette X ι) : Finset (LatticeLink X ι) :=
  {⟨p.site, p.dir1⟩, ⟨p.site + e p.dir1, p.dir2⟩, ⟨p.site + e p.dir2, p.dir1⟩, ⟨p.site, p.dir2⟩}

theorem mem_links [Add X] [LT ι] {e : ι → X} {p : LatticePlaquette X ι} {l : LatticeLink X ι} :
    l ∈ p.links e ↔ l = ⟨p.site, p.dir1⟩ ∨ l = ⟨p.site + e p.dir1, p.dir2⟩ ∨
      l = ⟨p.site + e p.dir2, p.dir1⟩ ∨ l = ⟨p.site, p.dir2⟩ := by
  simp [links]

theorem card_links_le [Add X] [LT ι] (e : ι → X) (p : LatticePlaquette X ι) :
    (p.links e).card ≤ 4 :=
  Finset.card_le_four

theorem links_nonempty [Add X] [LT ι] (e : ι → X) (p : LatticePlaquette X ι) :
    (p.links e).Nonempty :=
  Finset.insert_nonempty _ _

end LatticePlaquette

namespace LatticeLink

variable [AddGroup X] [LinearOrder ι]

/-- The plaquettes with the link `l` on their boundary, indexed by the other direction `ν` of the
square and its side: the square spanned by `l.dir` and `ν` at `l.site` (`b = false`) or at
`l.site - e ν` (`b = true`). -/
def plaquette (e : ι → X) (l : LatticeLink X ι) (ν : {ν // ν ≠ l.dir}) (b : Bool) :
    LatticePlaquette X ι :=
  if h : l.dir < ν then ⟨cond b (l.site - e ν) l.site, l.dir, ν, h⟩
  else ⟨cond b (l.site - e ν) l.site, ν, l.dir, lt_of_le_of_ne (not_lt.1 h) ν.2⟩

/-- Every plaquette through `l` is one of the `2 (|ι| - 1)` squares `l.plaquette e ν b`. -/
theorem exists_eq_plaquette [DecidableEq X] [DecidableEq ι] {e : ι → X} {l : LatticeLink X ι}
    {p : LatticePlaquette X ι} (h : l ∈ p.links e) : ∃ ν b, p = l.plaquette e ν b := by
  obtain ⟨x, μ, ν, hμν⟩ := p
  rcases LatticePlaquette.mem_links.1 h with rfl | rfl | rfl | rfl
  · exact ⟨⟨ν, hμν.ne'⟩, false, by simp [plaquette, hμν]⟩
  · exact ⟨⟨μ, hμν.ne⟩, true, by simp [plaquette, hμν.not_gt]⟩
  · exact ⟨⟨ν, hμν.ne'⟩, true, by simp [plaquette, hμν]⟩
  · exact ⟨⟨μ, hμν.ne⟩, false, by simp [plaquette, hμν.not_gt]⟩

/-- The plaquettes through `l` lie among the squares `l.plaquette e ν b`. -/
theorem setOf_mem_links_subset_range [DecidableEq X] [DecidableEq ι] (e : ι → X)
    (l : LatticeLink X ι) :
    {p : LatticePlaquette X ι | l ∈ p.links e} ⊆
      Set.range fun q : {ν // ν ≠ l.dir} × Bool ↦ l.plaquette e q.1 q.2 :=
  fun _ hp ↦ by
    obtain ⟨ν, b, rfl⟩ := exists_eq_plaquette hp
    exact ⟨(ν, b), rfl⟩

/-- A link lies on finitely many plaquettes. -/
theorem finite_setOf_mem_links [DecidableEq X] [DecidableEq ι] [Finite ι] (e : ι → X)
    (l : LatticeLink X ι) : {p : LatticePlaquette X ι | l ∈ p.links e}.Finite :=
  (Set.finite_range _).subset (setOf_mem_links_subset_range e l)

end LatticeLink

end LatticeGauge
