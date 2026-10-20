/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Wilson
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Pullback
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Lattice symmetries and gauge transformations of the plaquette potential

The symmetries of the plaquette potential `plaquettePotential e f` of a plaquette energy `f`, as
transformations of the gauge fields in the sense of Georgii (5.1)
(`MeasureTheory.GibbsMeasure.Transformation`, acting by `(τ U)(τ_* l) = τ_l (U l)`).

**Lattice motions.** A bijection `φ` of the sites is *cubical* along a permutation `σ` of the
directions and signs `s` if `φ (x + e i) = φ x + s i • e (σ i)` (the convention of
`CubicalCochain.pullback`): the translations, and on `ℤⁱ` every lattice isometry
`x ↦ r x + a`, `r = CubicalCochain.signedPerm σ s` a signed permutation (the hypercubic group).
It carries the edge `x → x + e i` onto the edge `φ x → φ x + s i e (σ i)`, which is the link
`linkMap e φ σ s ⟨x, i⟩` traversed forwards if `s i = 1` and backwards if `s i = -1`. On gauge
fields it acts by `cubicalTransformation e φ σ s`: the links move by `linkMap` and the transports
on the reversed links are inverted, so the transport along the image of an edge is the transport
along the edge (`edgeTransport_cubicalTransformation`). The image of the square at `x` spanned by
`i < j` is the square with lowest corner `loopCorner …` spanned by `σ i`, `σ j`
(`plaquetteMap`); its holonomy is conjugate to the old one or to its inverse
(`exists_loopHolonomy_eq`, `loopHolonomy_cubicalTransformation`). Hence for a plaquette energy
which is a class function invariant under inversion — Wilson's `n − re tr ρ` is one — every
cubical bijection is a symmetry of the potential
(`map_cubicalTransformation_plaquettePotential`); the translations are symmetries for every energy
(`map_translation_plaquettePotential`). The transformation preserves a prior `μ` on every link when
`μ` is invariant under inversion, and with no hypothesis when `s = 1`.

**Gauge transformations.** For `g : X → G`, `(τ_g U)⟨x, μ⟩ = g x U⟨x, μ⟩ g(x + e μ)⁻¹`
(`gaugeTransformation`) conjugates every holonomy by `g` at its base point
(`squareHolonomy_gaugeTransformation`), so it is a symmetry of the potential of every class
function (`map_gaugeTransformation_plaquettePotential`), and it preserves a prior which is left and
right invariant (`measurePreserving_gaugeTransformation_spin`). The Haar probability of a compact
group is right invariant and invariant under inversion
(`MeasureTheory.Measure.IsHaarMeasure.isMulRightInvariant_of_compactSpace`,
`MeasureTheory.Measure.IsHaarMeasure.isInvInvariant_of_compactSpace`), so it is a prior for both
kinds of symmetry.
-/

@[expose] public section

open MeasureTheory MeasureTheory.GibbsMeasure Potential

noncomputable section

namespace LatticeGauge

variable {X ι G : Type*}

/-! ### Plaquettes spanned by two directions -/

namespace LatticePlaquette

variable [LinearOrder ι]

/-- The plaquette at `x` spanned by two distinct directions, listed increasingly. -/
def ofNe (x : X) {α β : ι} (h : α ≠ β) : LatticePlaquette X ι :=
  if hlt : α < β then ⟨x, α, β, hlt⟩ else ⟨x, β, α, lt_of_le_of_ne (not_lt.1 hlt) h.symm⟩

@[simp]
theorem site_ofNe (x : X) {α β : ι} (h : α ≠ β) : (ofNe x h).site = x := by
  unfold ofNe
  split_ifs <;> rfl

theorem ofNe_eq_of_lt {x x' : X} {α β α' β' : ι} (h : α ≠ β) (h' : α' < β') (hx : x = x')
    (hα : α = α') (hβ : β = β') : ofNe x h = ⟨x', α', β', h'⟩ := by
  subst hx hα hβ
  simp [ofNe, h']

theorem ofNe_eq_of_gt {x x' : X} {α β α' β' : ι} (h : α ≠ β) (h' : β' < α') (hx : x = x')
    (hα : α = α') (hβ : β = β') : ofNe x h = ⟨x', β', α', h'⟩ := by
  subst hx hα hβ
  simp [ofNe, h'.not_gt]

end LatticePlaquette

/-! ### Edges and square loops -/

section Loops

variable [AddCommGroup X] (e : ι → X)

/-- The link carrying the edge from `y` to `y + t e α`, `t = ±1`: the link `⟨y, α⟩`, traversed
forwards, for `t = 1`; the link `⟨y - e α, α⟩`, traversed backwards, for `t = -1`. -/
def edgeLink (y : X) (α : ι) (t : ℤˣ) : LatticeLink X ι :=
  if t = 1 then ⟨y, α⟩ else ⟨y - e α, α⟩

/-- The parallel transport of the gauge field `V` along the edge from `y` to `y + t e α`. -/
def edgeTransport [Group G] (V : LatticeLink X ι → G) (y : X) (α : ι) (t : ℤˣ) : G :=
  if t = 1 then V ⟨y, α⟩ else (V ⟨y - e α, α⟩)⁻¹

/-- The holonomy of `V` around the square at `y` with first edge `t e α` and second edge `u e β`,
`y → y + t e α → y + t e α + u e β → y + u e β → y`; for `t = u = 1` it is `squareHolonomy`
(`loopHolonomy_one_one`). -/
def loopHolonomy [Group G] (V : LatticeLink X ι → G) (y : X) (α : ι) (t : ℤˣ) (β : ι)
    (u : ℤˣ) : G :=
  edgeTransport e V y α t * edgeTransport e V (y + (t : ℤ) • e α) β u *
    (edgeTransport e V (y + (u : ℤ) • e β) α t)⁻¹ * (edgeTransport e V y β u)⁻¹

/-- The links of the square at `y` with edges `t e α` and `u e β`. -/
def loopLinks [DecidableEq X] [DecidableEq ι] (y : X) (α : ι) (t : ℤˣ) (β : ι) (u : ℤˣ) :
    Finset (LatticeLink X ι) :=
  {edgeLink e y α t, edgeLink e (y + (t : ℤ) • e α) β u, edgeLink e (y + (u : ℤ) • e β) α t,
    edgeLink e y β u}

/-- The lowest corner of the square at `y` with edges `t e α` and `u e β`. -/
def loopCorner (y : X) (α : ι) (t : ℤˣ) (β : ι) (u : ℤˣ) : X :=
  y - (if t = 1 then 0 else e α) - if u = 1 then 0 else e β

theorem neg_one_ne_one_units : (-1 : ℤˣ) ≠ 1 := by decide

theorem loopHolonomy_one_one [Group G] (V : LatticeLink X ι → G) (y : X) (α β : ι) :
    loopHolonomy e V y α 1 β 1 = squareHolonomy e V y α β := by
  simp [loopHolonomy, edgeTransport, squareHolonomy]

/-- Traversing the square the other way round inverts its holonomy. -/
theorem loopHolonomy_swap [Group G] (V : LatticeLink X ι → G) (y : X) (α : ι) (t : ℤˣ) (β : ι)
    (u : ℤˣ) : loopHolonomy e V y β u α t = (loopHolonomy e V y α t β u)⁻¹ := by
  simp only [loopHolonomy]
  group

theorem loopLinks_swap [DecidableEq X] [DecidableEq ι] (y : X) (α : ι) (t : ℤˣ) (β : ι)
    (u : ℤˣ) : loopLinks e y β u α t = loopLinks e y α t β u := by
  ext l
  simp only [loopLinks, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem loopCorner_swap (y : X) (α : ι) (t : ℤˣ) (β : ι) (u : ℤˣ) :
    loopCorner e y β u α t = loopCorner e y α t β u :=
  sub_right_comm _ _ _

/-- **The holonomy around a square from any corner, in either direction, is conjugate to its
holonomy from the lowest corner or to its inverse**:
`loopHolonomy V y α t β u = c (U_□)^{t u} c⁻¹`, `U_□` the holonomy of the square at its lowest
corner `loopCorner y α t β u` spanned by `α` then `β`. -/
theorem exists_loopHolonomy_eq [Group G] (V : LatticeLink X ι → G) (y : X) (α : ι) (t : ℤˣ)
    (β : ι) (u : ℤˣ) : ∃ c : G, loopHolonomy e V y α t β u =
      c * squareHolonomy e V (loopCorner e y α t β u) α β ^ ((t * u : ℤˣ) : ℤ) * c⁻¹ := by
  rcases Int.units_eq_one_or t with rfl | rfl <;> rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, by simp [loopHolonomy, edgeTransport, loopCorner, squareHolonomy]⟩
  · refine ⟨(V ⟨y - e β, β⟩)⁻¹, ?_⟩
    simp only [loopHolonomy, edgeTransport, loopCorner, squareHolonomy, neg_one_ne_one_units,
      ↓reduceIte, mul_neg, mul_one, Units.val_neg, Units.val_one, zpow_neg, zpow_one]
    abel_nf
    group
  · refine ⟨(V ⟨y - e α, α⟩)⁻¹, ?_⟩
    simp only [loopHolonomy, edgeTransport, loopCorner, squareHolonomy, neg_one_ne_one_units,
      ↓reduceIte, neg_mul, one_mul, Units.val_neg, Units.val_one, zpow_neg, zpow_one]
    abel_nf
    group
  · refine ⟨(V ⟨y - e α, α⟩)⁻¹ * (V ⟨y - e α - e β, β⟩)⁻¹, ?_⟩
    simp only [loopHolonomy, edgeTransport, loopCorner, squareHolonomy, neg_one_ne_one_units,
      ↓reduceIte, neg_mul_neg, mul_one, Units.val_neg, Units.val_one, zpow_one]
    abel_nf
    group

/-- The links of a square are those of the plaquette at its lowest corner. -/
theorem loopLinks_eq_links [LinearOrder ι] [DecidableEq X] (y : X) {α β : ι} (t u : ℤˣ)
    (h : α < β) :
    loopLinks e y α t β u = (⟨loopCorner e y α t β u, α, β, h⟩ : LatticePlaquette X ι).links e := by
  rcases Int.units_eq_one_or t with rfl | rfl <;> rcases Int.units_eq_one_or u with rfl | rfl <;>
  · ext l
    simp only [loopLinks, edgeLink, loopCorner, LatticePlaquette.links, Finset.mem_insert,
      Finset.mem_singleton, neg_one_ne_one_units, ↓reduceIte, Units.val_neg, Units.val_one]
    try abel_nf
    all_goals tauto

end Loops

/-! ### Cubical bijections of the lattice -/

section Cubical

variable [AddCommGroup X] [LinearOrder ι] (e : ι → X)

/-- The links under a bijection `φ` of the sites with directions `σ` and signs `s`: `⟨x, i⟩` goes
to the link carrying the edge from `φ x` to `φ x + s i e (σ i)`. -/
def linkMap (φ : X ≃ X) (σ : Equiv.Perm ι) (s : ι → ℤˣ) :
    LatticeLink X ι ≃ LatticeLink X ι where
  toFun l := edgeLink e (φ l.site) (σ l.dir) (s l.dir)
  invFun l := if s (σ.symm l.dir) = 1 then ⟨φ.symm l.site, σ.symm l.dir⟩
    else ⟨φ.symm (l.site + e l.dir), σ.symm l.dir⟩
  left_inv l := by by_cases h : s l.dir = 1 <;> simp [edgeLink, h]
  right_inv l := by by_cases h : s (σ.symm l.dir) = 1 <;> simp [edgeLink, h]

omit [LinearOrder ι] in
theorem linkMap_apply (φ : X ≃ X) (σ : Equiv.Perm ι) (s : ι → ℤˣ) (l : LatticeLink X ι) :
    linkMap e φ σ s l = edgeLink e (φ l.site) (σ l.dir) (s l.dir) :=
  rfl

variable [Group G] [MeasurableSpace G] [MeasurableInv G]

/-- **A bijection `φ` of the sites with directions `σ` and signs `s` acting on gauge fields**
(Georgii (5.1)): the links move by `linkMap`, and the transports on the links of reversed
direction (`s i = -1`) are inverted. -/
def cubicalTransformation (φ : X ≃ X) (σ : Equiv.Perm ι) (s : ι → ℤˣ) :
    Transformation (LatticeLink X ι) G where
  sites := linkMap e φ σ s
  spin l := if s (σ.symm l.dir) = 1 then MeasurableEquiv.refl G else MeasurableEquiv.inv G

omit [LinearOrder ι] in
/-- The transport of the transformed field along the image of the edge `x → x + e i` is the
transport of the field along the edge. -/
theorem edgeTransport_cubicalTransformation (φ : X ≃ X) (σ : Equiv.Perm ι) (s : ι → ℤˣ)
    (U : LatticeLink X ι → G) (x : X) (i : ι) :
    edgeTransport e ((cubicalTransformation (G := G) e φ σ s).toFun U) (φ x) (σ i) (s i) =
      U ⟨x, i⟩ := by
  by_cases h : s i = 1
  · simp [edgeTransport, cubicalTransformation, Transformation.toFun, linkMap, h]
  · simp [edgeTransport, cubicalTransformation, Transformation.toFun, linkMap, h]

variable {e}

omit [LinearOrder ι] in
/-- **The holonomy of the transformed field around the image of a square** is the holonomy of the
field around the square, for a cubical bijection. -/
theorem loopHolonomy_cubicalTransformation {φ : X ≃ X} {σ : Equiv.Perm ι} {s : ι → ℤˣ}
    (hφ : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i)) (U : LatticeLink X ι → G) (x : X)
    (i j : ι) :
    loopHolonomy e ((cubicalTransformation (G := G) e φ σ s).toFun U) (φ x) (σ i) (s i) (σ j)
      (s j) = squareHolonomy e U x i j := by
  simp only [loopHolonomy, ← hφ, edgeTransport_cubicalTransformation, squareHolonomy]

/-- The links of the image square are the images of the links. -/
theorem map_links_linkMap [DecidableEq X] {φ : X ≃ X} {σ : Equiv.Perm ι} {s : ι → ℤˣ}
    (hφ : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i)) (p : LatticePlaquette X ι) :
    (p.links e).map (linkMap e φ σ s).toEmbedding =
      loopLinks e (φ p.site) (σ p.dir1) (s p.dir1) (σ p.dir2) (s p.dir2) := by
  simp only [LatticePlaquette.links, Finset.map_insert, Finset.map_singleton,
    Equiv.coe_toEmbedding, linkMap_apply, loopLinks, ← hφ]

variable (e) in
/-- The plaquettes under a bijection `φ` of the sites with directions `σ` and signs `s`: the
plaquette at `x` spanned by `i < j` goes to the plaquette at
`loopCorner (φ x) (σ i) (s i) (σ j) (s j)` spanned by `σ i` and `σ j`, the image square when `φ` is
cubical. -/
def plaquetteMap (φ : X ≃ X) (σ : Equiv.Perm ι) (s : ι → ℤˣ) :
    LatticePlaquette X ι ≃ LatticePlaquette X ι where
  toFun p := .ofNe (loopCorner e (φ p.site) (σ p.dir1) (s p.dir1) (σ p.dir2) (s p.dir2))
    (σ.injective.ne p.dir1_lt_dir2.ne)
  invFun q := .ofNe (φ.symm (q.site + (if s (σ.symm q.dir1) = 1 then 0 else e q.dir1) +
      if s (σ.symm q.dir2) = 1 then 0 else e q.dir2)) (σ.symm.injective.ne q.dir1_lt_dir2.ne)
  left_inv := by
    rintro ⟨x, i, j, hij⟩
    have hx : φ.symm (loopCorner e (φ x) (σ i) (s i) (σ j) (s j) +
        (if s (σ.symm (σ i)) = 1 then 0 else e (σ i)) +
          if s (σ.symm (σ j)) = 1 then 0 else e (σ j)) = x := by
      simp only [loopCorner, Equiv.symm_apply_apply]
      rw [show ∀ a b c : X, a - b - c + b + c = a from fun a b c ↦ by abel,
        Equiv.symm_apply_apply]
    rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with h | h
    · simp only [LatticePlaquette.ofNe_eq_of_lt _ h rfl rfl rfl]
      exact LatticePlaquette.ofNe_eq_of_lt _ hij hx (σ.symm_apply_apply i)
        (σ.symm_apply_apply j)
    · simp only [LatticePlaquette.ofNe_eq_of_gt _ h rfl rfl rfl]
      refine LatticePlaquette.ofNe_eq_of_gt _ hij ?_ (σ.symm_apply_apply j)
        (σ.symm_apply_apply i)
      rw [add_right_comm (loopCorner e (φ x) (σ i) (s i) (σ j) (s j))]
      exact hx
  right_inv := by
    rintro ⟨y, α, β, hαβ⟩
    have hy : loopCorner e (φ (φ.symm (y + (if s (σ.symm α) = 1 then 0 else e α) +
        if s (σ.symm β) = 1 then 0 else e β))) (σ (σ.symm α)) (s (σ.symm α)) (σ (σ.symm β))
          (s (σ.symm β)) = y := by
      simp only [loopCorner, Equiv.apply_symm_apply]
      abel
    rcases lt_or_gt_of_ne (σ.symm.injective.ne hαβ.ne) with h | h
    · simp only [LatticePlaquette.ofNe_eq_of_lt _ h rfl rfl rfl]
      exact LatticePlaquette.ofNe_eq_of_lt _ hαβ hy (σ.apply_symm_apply α)
        (σ.apply_symm_apply β)
    · simp only [LatticePlaquette.ofNe_eq_of_gt _ h rfl rfl rfl]
      refine LatticePlaquette.ofNe_eq_of_gt _ hαβ ?_ (σ.apply_symm_apply β)
        (σ.apply_symm_apply α)
      rw [loopCorner_swap]
      exact hy

theorem plaquetteMap_apply (φ : X ≃ X) (σ : Equiv.Perm ι) (s : ι → ℤˣ)
    (p : LatticePlaquette X ι) :
    plaquetteMap e φ σ s p =
      .ofNe (loopCorner e (φ p.site) (σ p.dir1) (s p.dir1) (σ p.dir2) (s p.dir2))
        (σ.injective.ne p.dir1_lt_dir2.ne) :=
  rfl

/-- **The image of a plaquette is bounded by the images of its links**, for a cubical
bijection. -/
theorem links_plaquetteMap [DecidableEq X] {φ : X ≃ X} {σ : Equiv.Perm ι} {s : ι → ℤˣ}
    (hφ : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i)) (p : LatticePlaquette X ι) :
    (plaquetteMap e φ σ s p).links e = (p.links e).map (linkMap e φ σ s).toEmbedding := by
  rw [map_links_linkMap hφ, plaquetteMap_apply]
  rcases lt_or_gt_of_ne (σ.injective.ne p.dir1_lt_dir2.ne) with h | h
  · rw [LatticePlaquette.ofNe_eq_of_lt _ h rfl rfl rfl]
    exact (loopLinks_eq_links e _ _ _ h).symm
  · rw [LatticePlaquette.ofNe_eq_of_gt _ h rfl rfl rfl, ← loopLinks_swap]
    rw [← loopCorner_swap]
    exact (loopLinks_eq_links e _ _ _ h).symm

/-- **The energy of the image plaquette in the transformed field is the energy of the plaquette**,
for a cubical bijection and a plaquette energy which is a class function invariant under
inversion. -/
theorem apply_plaquetteHolonomy_plaquetteMap {φ : X ≃ X} {σ : Equiv.Perm ι} {s : ι → ℤˣ}
    (hφ : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i)) {f : G → ℝ}
    (hconj : ∀ c g, f (c * g * c⁻¹) = f g) (hinv : ∀ g, f g⁻¹ = f g)
    (U : LatticeLink X ι → G) (p : LatticePlaquette X ι) :
    f (plaquetteHolonomy e ((cubicalTransformation (G := G) e φ σ s).toFun U)
      (plaquetteMap e φ σ s p)) = f (plaquetteHolonomy e U p) := by
  have hpow (g : G) (t : ℤˣ) : f (g ^ (t : ℤ)) = f g := by
    rcases Int.units_eq_one_or t with rfl | rfl <;> simp [hinv]
  set V := (cubicalTransformation (G := G) e φ σ s).toFun U
  rw [plaquetteMap_apply]
  rcases lt_or_gt_of_ne (σ.injective.ne p.dir1_lt_dir2.ne) with h | h
  · rw [LatticePlaquette.ofNe_eq_of_lt _ h rfl rfl rfl]
    obtain ⟨c, hc⟩ := exists_loopHolonomy_eq e V (φ p.site) (σ p.dir1) (s p.dir1) (σ p.dir2)
      (s p.dir2)
    rw [loopHolonomy_cubicalTransformation hφ] at hc
    have key : f (plaquetteHolonomy e U p) = f (squareHolonomy e V
        (loopCorner e (φ p.site) (σ p.dir1) (s p.dir1) (σ p.dir2) (s p.dir2)) (σ p.dir1)
          (σ p.dir2)) := by
      rw [show plaquetteHolonomy e U p = squareHolonomy e U p.site p.dir1 p.dir2 from rfl, hc,
        hconj, hpow]
    exact key.symm
  · rw [LatticePlaquette.ofNe_eq_of_gt _ h rfl rfl rfl]
    obtain ⟨c, hc⟩ := exists_loopHolonomy_eq e V (φ p.site) (σ p.dir2) (s p.dir2) (σ p.dir1)
      (s p.dir1)
    rw [loopHolonomy_swap, loopHolonomy_cubicalTransformation hφ, loopCorner_swap] at hc
    have key : f (plaquetteHolonomy e U p) = f (squareHolonomy e V
        (loopCorner e (φ p.site) (σ p.dir1) (s p.dir1) (σ p.dir2) (s p.dir2)) (σ p.dir2)
          (σ p.dir1)) := by
      rw [← hinv, show plaquetteHolonomy e U p = squareHolonomy e U p.site p.dir1 p.dir2 from rfl,
        hc, hconj, hpow]
    exact key.symm

variable [DecidableEq X]

/-- **Cubical bijections of the lattice are symmetries of the plaquette potential** of a class
function invariant under inversion: on `ℤⁱ`, the lattice isometries `x ↦ r x + a` with `r` a
signed permutation (`map_signedPerm_plaquettePotential`). -/
theorem map_cubicalTransformation_plaquettePotential {φ : X ≃ X} {σ : Equiv.Perm ι}
    {s : ι → ℤˣ} (hφ : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i)) {f : G → ℝ}
    (hconj : ∀ c g, f (c * g * c⁻¹) = f g) (hinv : ∀ g, f g⁻¹ = f g) :
    Potential.map (cubicalTransformation (G := G) e φ σ s) (plaquettePotential e f) =
      plaquettePotential e f :=
  map_ofLocal_eq _ (plaquetteMap e φ σ s) (links_plaquetteMap hφ)
    fun p U ↦ apply_plaquetteHolonomy_plaquetteMap hφ hconj hinv U p

omit [LinearOrder ι] [DecidableEq X] in
variable (e) in
/-- A cubical bijection preserves the prior on every link if the prior is invariant under
inversion. -/
theorem measurePreserving_cubicalTransformation_spin (φ : X ≃ X) (σ : Equiv.Perm ι)
    (s : ι → ℤˣ) (μ : Measure G) [μ.IsInvInvariant] (l : LatticeLink X ι) :
    MeasurePreserving ((cubicalTransformation (G := G) e φ σ s).spin l) μ μ := by
  by_cases h : s (σ.symm l.dir) = 1
  · rw [show (cubicalTransformation (G := G) e φ σ s).spin l = MeasurableEquiv.refl G by
      simp [cubicalTransformation, h]]
    exact MeasurePreserving.id μ
  · rw [show (cubicalTransformation (G := G) e φ σ s).spin l = MeasurableEquiv.inv G by
      simp [cubicalTransformation, h]]
    exact Measure.measurePreserving_inv μ

end Cubical

/-! ### Translations and the signed permutations of `ℤⁱ` -/

section Translation

variable [AddCommGroup X] [LinearOrder ι] [DecidableEq X] (e : ι → X) [Group G]
  [MeasurableSpace G] [MeasurableInv G]

/-- **The translations are symmetries of the plaquette potential**, for every plaquette energy:
the translation `x ↦ x + a` is cubical with `σ = 1`, `s = 1`. -/
theorem map_translation_plaquettePotential (f : G → ℝ) (a : X) :
    Potential.map (cubicalTransformation (G := G) e (Equiv.addRight a) 1 1)
      (plaquettePotential e f) = plaquettePotential e f := by
  have hφ : ∀ x i, Equiv.addRight a (x + e i) =
      Equiv.addRight a x + ((1 : ι → ℤˣ) i : ℤ) • e ((1 : Equiv.Perm ι) i) := fun x i ↦ by
    simp [add_right_comm]
  refine map_ofLocal_eq _ (plaquetteMap e (Equiv.addRight a) 1 1) (links_plaquetteMap hφ)
    fun p U ↦ ?_
  have h := loopHolonomy_cubicalTransformation (G := G) hφ U p.site p.dir1 p.dir2
  simp only [Pi.one_apply, Equiv.Perm.one_apply, loopHolonomy_one_one] at h
  rw [plaquetteMap_apply, LatticePlaquette.ofNe_eq_of_lt _ p.dir1_lt_dir2
    (x' := Equiv.addRight a p.site) (by simp [loopCorner]) (Equiv.Perm.one_apply _)
    (Equiv.Perm.one_apply _)]
  exact congrArg f h

omit [LinearOrder ι] [DecidableEq X] in
/-- A translation preserves every prior. -/
theorem measurePreserving_translation_spin (a : X) (μ : Measure G) (l : LatticeLink X ι) :
    MeasurePreserving ((cubicalTransformation (G := G) e (Equiv.addRight a) 1 1).spin l) μ μ := by
  rw [show (cubicalTransformation (G := G) e (Equiv.addRight a) 1 1).spin l =
    MeasurableEquiv.refl G by simp [cubicalTransformation]]
  exact MeasurePreserving.id μ

/-- **The lattice isometries of `ℤⁱ` are symmetries of the plaquette potential** of a class
function invariant under inversion: `x ↦ r x + a` with `r = CubicalCochain.signedPerm σ s` a
signed permutation of the axes — the hypercubic group with the translations. -/
theorem map_signedPerm_plaquettePotential [Fintype ι] (σ : Equiv.Perm ι) (s : ι → ℤˣ)
    (a : ι → ℤ) {f : G → ℝ} (hconj : ∀ c g, f (c * g * c⁻¹) = f g)
    (hinv : ∀ g, f g⁻¹ = f g) :
    Potential.map (cubicalTransformation (G := G) (fun i : ι ↦ Pi.single i (1 : ℤ))
        ((CubicalCochain.signedPerm σ s).toEquiv.trans (Equiv.addRight a)) σ s)
      (plaquettePotential (fun i : ι ↦ Pi.single i (1 : ℤ)) f) =
      plaquettePotential (fun i : ι ↦ Pi.single i (1 : ℤ)) f :=
  map_cubicalTransformation_plaquettePotential (fun x i ↦ by
    simp only [Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv,
      Equiv.coe_addRight, _root_.map_add, CubicalCochain.signedPerm_single]
    abel) hconj hinv

end Translation

/-! ### Gauge transformations -/

section Gauge

variable [AddCommGroup X] (e : ι → X) [Group G] [MeasurableSpace G] [MeasurableMul G]

/-- **The gauge transformation** by `g : X → G`: `(τ_g U)⟨x, μ⟩ = g x U⟨x, μ⟩ g(x + e μ)⁻¹`. -/
def gaugeTransformation (g : X → G) : Transformation (LatticeLink X ι) G where
  sites := Equiv.refl _
  spin l := (MeasurableEquiv.mulLeft (g l.site)).trans
    (MeasurableEquiv.mulRight (g (l.site + e l.dir))⁻¹)

theorem gaugeTransformation_toFun (g : X → G) (U : LatticeLink X ι → G) (l : LatticeLink X ι) :
    (gaugeTransformation e g).toFun U l = g l.site * U l * (g (l.site + e l.dir))⁻¹ :=
  rfl

/-- **A gauge transformation conjugates the holonomy by its value at the base point.** -/
theorem squareHolonomy_gaugeTransformation (g : X → G) (U : LatticeLink X ι → G) (x : X)
    (μ ν : ι) :
    squareHolonomy e ((gaugeTransformation e g).toFun U) x μ ν =
      g x * squareHolonomy e U x μ ν * (g x)⁻¹ := by
  simp only [squareHolonomy, gaugeTransformation_toFun]
  rw [add_right_comm x (e ν) (e μ)]
  group

/-- **Gauge transformations are symmetries of the plaquette potential of a class function.** -/
theorem map_gaugeTransformation_plaquettePotential [LinearOrder ι] [DecidableEq X] {f : G → ℝ}
    (hconj : ∀ c g, f (c * g * c⁻¹) = f g) (g : X → G) :
    Potential.map (gaugeTransformation e g) (plaquettePotential e f) = plaquettePotential e f :=
  map_ofLocal_eq _ (Equiv.refl _) (fun p ↦ by simp [gaugeTransformation]) fun p U ↦ by
    simp only [Equiv.refl_apply, plaquetteHolonomy, squareHolonomy_gaugeTransformation, hconj]

/-- A gauge transformation preserves a left and right invariant prior on every link. -/
theorem measurePreserving_gaugeTransformation_spin (μ : Measure G) [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] (g : X → G) (l : LatticeLink X ι) :
    MeasurePreserving ((gaugeTransformation e g).spin l) μ μ :=
  (measurePreserving_mul_right μ _).comp (measurePreserving_mul_left μ _)

end Gauge

end LatticeGauge
