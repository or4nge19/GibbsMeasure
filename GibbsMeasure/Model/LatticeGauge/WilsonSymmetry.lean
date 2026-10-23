/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Wilson
public import GibbsMeasure.Model.LatticeGauge.GaugeTransform
public import GibbsMeasure.Model.LatticeGauge.ReflectionPositivity
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Pullback
public import GibbsMeasure.Mathlib.GroupTheory.SignedPerm.Affine
public import GibbsMeasure.Potential.GibbsTransformation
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
`CubicalCochain.pullback`): the translations, and on `ℤⁱ` and on the tori `(ℤ/N)ⁱ` every lattice
isometry `x ↦ r x + a`, `r` a signed permutation (the hypercubic group). It carries the edge
`x → x + t e i`, `t = ±1`, onto the edge `φ x → φ x + s i t e (σ i)` (`cubical_add_zsmul`), whose
link is `linkMap e φ σ s` of the link of the edge, traversed forwards or backwards
(`linkMap_edgeLink`). On gauge fields it acts by `cubicalTransformation e φ σ s`: the links move by
`linkMap` and the transports on the reversed links are inverted, so the transport along the image
of an edge in either orientation is the transport along the edge
(`edgeTransport_cubicalTransformation_mul`), and so is the holonomy around the image of a square
loop from any corner in either direction (`loopHolonomy_cubicalTransformation_mul`). Reversing the
first edge of a loop conjugates the inverse holonomy by that edge (`loopHolonomy_add_zsmul_neg`).
These transformations compose as the bijections do (`cubicalTransformation_mul`,
`cubicalTransformation_one`), so the affine signed permutations act on gauge fields through the
homomorphism `latticeIsometry`. The image of the square at `x` spanned by `i < j` is the square
with lowest corner `loopCorner …` spanned by `σ i`, `σ j` (`plaquetteMap`); the plaquettes through a
link move with the link (`plaquetteMap_plaquette`), and translating a plaquette by `t e ρ`
translates its image by `s ρ t e (σ ρ)` (`plaquetteMap_translate`). The holonomy of the image
plaquette is conjugate to the old one or to its inverse (`exists_loopHolonomy_eq`). Hence for a
plaquette energy which is a class function invariant under inversion — Wilson's `n − re tr ρ` is
one — every cubical bijection is a symmetry of the potential
(`map_cubicalTransformation_plaquettePotential`), of the action on a finite lattice
(`sum_apply_plaquetteHolonomy_cubicalTransformation`) and of the Gibbsian specification at every
coupling (`isInvariant_cubicalTransformation_gibbsSpecification`); the translations are symmetries
for every energy (`map_translation_plaquettePotential`). The transformation preserves a prior `μ`
on every link when `μ` is invariant under inversion (`measurePreserving_cubicalTransformation_spin`,
and the product prior on a finite lattice, `measurePreserving_cubicalTransformation_pi`), and
with no hypothesis when `s = 1`.

**Gauge transformations.** For `u : X → G` the gauge transformation of the lattice graph,
`LatticeGauge.gaugeTransformation LatticeLink.site (LatticeLink.target e) u`, acting as
`gaugeTransform` (`(u • U)⟨x, μ⟩ = u x U⟨x, μ⟩ u(x + e μ)⁻¹`), conjugates every plaquette holonomy
by `u` at its base point (`plaquetteHolonomy_gaugeTransform`), so it is a symmetry of the
potential of every class function (`map_gaugeTransformation_plaquettePotential`) and of its
specification (`isInvariant_gaugeTransformation_gibbsSpecification`), and it preserves a prior
which is left and right invariant (`measurePreserving_gaugeTransformation_spin`). The lattice
motions normalize the gauge group, `τ_φ ∘ u = (u ∘ φ⁻¹) ∘ τ_φ`
(`cubicalTransformation_mul_gaugeTransformation`, `cubicalTransformation_toFun_gaugeTransform`).
The reflection positivity of Osterwalder–Seiler on the cubic torus uses the same action: the link
reflection across `x_k = -1/2` is the lattice isometry of the mirror reflection in `2 x_k = -1`
(`gaugeReflectionAt_eq_latticeIsometry`).
The Haar probability of a compact group is right invariant and invariant under inversion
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

/-- The plaquette spanned by two directions does not depend on their order. -/
theorem ofNe_comm (x : X) {α β : ι} (h : α ≠ β) : ofNe x h.symm = ofNe x h := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [ofNe_eq_of_gt _ h' rfl rfl rfl, ofNe_eq_of_lt _ h' rfl rfl rfl]
  · rw [ofNe_eq_of_lt _ h' rfl rfl rfl, ofNe_eq_of_gt _ h' rfl rfl rfl]

theorem ofNe_congr {x x' : X} {α β α' β' : ι} (h : α ≠ β) (h' : α' ≠ β') (hx : x = x')
    (hα : α = α') (hβ : β = β') : ofNe x h = ofNe x' h' := by
  subst hx hα hβ
  rfl

end LatticePlaquette

/-- The plaquette through `l` spanned with `ν` on the side `b` is spanned at
`cond b (l.site - e ν) l.site` by `l.dir` and `ν`. -/
theorem LatticeLink.plaquette_eq_ofNe [AddGroup X] [LinearOrder ι] (e : ι → X)
    (l : LatticeLink X ι) (ν : {ν // ν ≠ l.dir}) (b : Bool) :
    l.plaquette e ν b = .ofNe (cond b (l.site - e ν) l.site) (Ne.symm ν.2) := by
  unfold LatticeLink.plaquette LatticePlaquette.ofNe
  split_ifs <;> rfl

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
  have h1 : (-1 : ℤˣ) ≠ 1 := Int.units_ne_iff_eq_neg.2 rfl
  rcases Int.units_eq_one_or t with rfl | rfl <;> rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, by simp [loopHolonomy, edgeTransport, loopCorner, squareHolonomy]⟩
  · refine ⟨(V ⟨y - e β, β⟩)⁻¹, ?_⟩
    simp only [loopHolonomy, edgeTransport, loopCorner, squareHolonomy, h1,
      ↓reduceIte, mul_neg, mul_one, Units.val_neg, Units.val_one, zpow_neg, zpow_one]
    abel_nf
    group
  · refine ⟨(V ⟨y - e α, α⟩)⁻¹, ?_⟩
    simp only [loopHolonomy, edgeTransport, loopCorner, squareHolonomy, h1,
      ↓reduceIte, neg_mul, one_mul, Units.val_neg, Units.val_one, zpow_neg, zpow_one]
    abel_nf
    group
  · refine ⟨(V ⟨y - e α, α⟩)⁻¹ * (V ⟨y - e α - e β, β⟩)⁻¹, ?_⟩
    simp only [loopHolonomy, edgeTransport, loopCorner, squareHolonomy, h1,
      ↓reduceIte, neg_mul_neg, mul_one, Units.val_neg, Units.val_one, zpow_one]
    abel_nf
    group

/-- The links of a square are those of the plaquette at its lowest corner. -/
theorem loopLinks_eq_links [LinearOrder ι] [DecidableEq X] (y : X) {α β : ι} (t u : ℤˣ)
    (h : α < β) :
    loopLinks e y α t β u = (⟨loopCorner e y α t β u, α, β, h⟩ : LatticePlaquette X ι).links e := by
  have h1 : (-1 : ℤˣ) ≠ 1 := Int.units_ne_iff_eq_neg.2 rfl
  rcases Int.units_eq_one_or t with rfl | rfl <;> rcases Int.units_eq_one_or u with rfl | rfl <;>
  · ext l
    simp only [loopLinks, edgeLink, loopCorner, LatticePlaquette.links, Finset.mem_insert,
      Finset.mem_singleton, h1, ↓reduceIte, Units.val_neg, Units.val_one]
    try abel_nf
    all_goals tauto

/-- The same edge seen from its other end: the edge from `y + t e α` to `y` is carried by the
link of the edge from `y` to `y + t e α`. -/
theorem edgeLink_add_zsmul_neg (y : X) (α : ι) (t : ℤˣ) :
    edgeLink e (y + (t : ℤ) • e α) α (-t) = edgeLink e y α t := by
  have h1 : (-1 : ℤˣ) ≠ 1 := Int.units_ne_iff_eq_neg.2 rfl
  rcases Int.units_eq_one_or t with rfl | rfl <;> simp [edgeLink, h1, sub_eq_add_neg]

/-- **The transport back along an edge is the inverse transport.** -/
theorem edgeTransport_add_zsmul_neg [Group G] (V : LatticeLink X ι → G) (y : X) (α : ι)
    (t : ℤˣ) : edgeTransport e V (y + (t : ℤ) • e α) α (-t) = (edgeTransport e V y α t)⁻¹ := by
  have h1 : (-1 : ℤˣ) ≠ 1 := Int.units_ne_iff_eq_neg.2 rfl
  rcases Int.units_eq_one_or t with rfl | rfl <;> simp [edgeTransport, h1, sub_eq_add_neg]

/-- **Reversing the first edge of a square loop**: the holonomy from the far end `y + t e α` of
the first edge, through that edge backwards first, is `A⁻¹ W⁻¹ A`, `W` the holonomy from `y` and
`A` the transport along the first edge. -/
theorem loopHolonomy_add_zsmul_neg [Group G] (V : LatticeLink X ι → G) (y : X) (α : ι)
    (t : ℤˣ) (β : ι) (u : ℤˣ) :
    loopHolonomy e V (y + (t : ℤ) • e α) α (-t) β u =
      (edgeTransport e V y α t)⁻¹ * (loopHolonomy e V y α t β u)⁻¹ * edgeTransport e V y α t := by
  have h₁ : y + (t : ℤ) • e α + ((-t : ℤˣ) : ℤ) • e α = y := by simp
  have h₂ : edgeTransport e V (y + (t : ℤ) • e α + (u : ℤ) • e β) α (-t) =
      (edgeTransport e V (y + (u : ℤ) • e β) α t)⁻¹ := by
    rw [add_right_comm, edgeTransport_add_zsmul_neg]
  simp only [loopHolonomy, h₁, h₂, edgeTransport_add_zsmul_neg]
  group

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

/-! ### Edges in either orientation, composition, finite volume -/

section Motion

variable [AddCommGroup X] [Group G] [MeasurableSpace G] [MeasurableInv G] {e : ι → X}
  {φ : X ≃ X} {σ : Equiv.Perm ι} {s : ι → ℤˣ}

/-- A cubical bijection moves every edge `t e i`, `t = ±1`, to the edge `s i t e (σ i)`. -/
theorem cubical_add_zsmul (hφ : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i)) (x : X) (i : ι)
    (t : ℤˣ) : φ (x + (t : ℤ) • e i) = φ x + ((s i * t : ℤˣ) : ℤ) • e (σ i) := by
  rcases Int.units_eq_one_or t with rfl | rfl
  · simpa using hφ x i
  · have h := hφ (x + ((-1 : ℤˣ) : ℤ) • e i) i
    simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, neg_add_cancel_right] at h
    simp only [mul_neg, mul_one, Units.val_neg, neg_smul, Units.val_one, one_smul]
    rw [h]
    abel

theorem dir_linkMap (e : ι → X) (φ : X ≃ X) (σ : Equiv.Perm ι) (s : ι → ℤˣ)
    (l : LatticeLink X ι) : (linkMap e φ σ s l).dir = σ l.dir := by
  rw [linkMap_apply, edgeLink]
  split_ifs <;> rfl

theorem dir_linkMap_symm (e : ι → X) (φ : X ≃ X) (σ : Equiv.Perm ι) (s : ι → ℤˣ)
    (l : LatticeLink X ι) : ((linkMap e φ σ s).symm l).dir = σ.symm l.dir := by
  change (if s (σ.symm l.dir) = 1 then (⟨φ.symm l.site, σ.symm l.dir⟩ : LatticeLink X ι)
    else ⟨φ.symm (l.site + e l.dir), σ.symm l.dir⟩).dir = _
  split_ifs <;> rfl

/-- **The action on gauge fields**: the transformed field on the image of a link is the field on
the link, inverted when the image link is traversed backwards (`s` negative on its direction),
`(τ U)(τ l) = U(l)^{±1}`. -/
theorem cubicalTransformation_toFun_linkMap (e : ι → X) (φ : X ≃ X) (σ : Equiv.Perm ι)
    (s : ι → ℤˣ) (U : LatticeLink X ι → G) (l : LatticeLink X ι) :
    (cubicalTransformation (G := G) e φ σ s).toFun U (linkMap e φ σ s l) =
      if s l.dir = 1 then U l else (U l)⁻¹ := by
  simp only [Transformation.toFun, cubicalTransformation, dir_linkMap, Equiv.symm_apply_apply]
  split_ifs <;> rfl

/-- **A cubical bijection maps the link of an edge to the link of the image edge**, in either
orientation: the edge `y → y + t e α` goes to `φ y → φ y + s α t e (σ α)`. -/
theorem linkMap_edgeLink (hφ : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i)) (y : X) (α : ι)
    (t : ℤˣ) : linkMap e φ σ s (edgeLink e y α t) = edgeLink e (φ y) (σ α) (s α * t) := by
  have h1 : (-1 : ℤˣ) ≠ 1 := Int.units_ne_iff_eq_neg.2 rfl
  rcases Int.units_eq_one_or t with rfl | rfl
  · simp [edgeLink, linkMap_apply]
  · have hy : φ (y - e α) = φ y + ((s α * -1 : ℤˣ) : ℤ) • e (σ α) := by
      rw [← cubical_add_zsmul hφ]
      simp [sub_eq_add_neg]
    rw [show edgeLink e y α (-1) = ⟨y - e α, α⟩ by simp [edgeLink, h1], linkMap_apply]
    dsimp only
    rw [hy, ← edgeLink_add_zsmul_neg e (φ y) (σ α) (s α * -1), mul_neg_one, neg_neg]

/-- **The transport of the transformed field along the image of an edge in either orientation**
is the transport of the field along the edge. -/
theorem edgeTransport_cubicalTransformation_mul
    (hφ : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i)) (U : LatticeLink X ι → G) (y : X)
    (α : ι) (t : ℤˣ) :
    edgeTransport e ((cubicalTransformation (G := G) e φ σ s).toFun U) (φ y) (σ α) (s α * t) =
      edgeTransport e U y α t := by
  have h1 : (-1 : ℤˣ) ≠ 1 := Int.units_ne_iff_eq_neg.2 rfl
  rcases Int.units_eq_one_or t with rfl | rfl
  · rw [mul_one]
    exact edgeTransport_cubicalTransformation e φ σ s U y α
  · have hy : φ y = φ (y - e α) + (s α : ℤ) • e (σ α) := by rw [← hφ, sub_add_cancel]
    rw [hy, mul_neg_one, edgeTransport_add_zsmul_neg, edgeTransport_cubicalTransformation]
    simp [edgeTransport, h1]

/-- **The holonomy of the transformed field around the image of a square loop**, from any corner
and in either direction, is the holonomy of the field around the loop. -/
theorem loopHolonomy_cubicalTransformation_mul
    (hφ : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i)) (U : LatticeLink X ι → G) (y : X)
    (α : ι) (t : ℤˣ) (β : ι) (u : ℤˣ) :
    loopHolonomy e ((cubicalTransformation (G := G) e φ σ s).toFun U) (φ y) (σ α) (s α * t) (σ β)
      (s β * u) = loopHolonomy e U y α t β u := by
  simp only [loopHolonomy, ← cubical_add_zsmul hφ, edgeTransport_cubicalTransformation_mul hφ]

variable (e) in
/-- The identity of the lattice acts trivially. -/
theorem cubicalTransformation_one :
    cubicalTransformation (G := G) e (Equiv.refl X) 1 1 = 1 :=
  Transformation.ext (Equiv.ext fun l ↦ by
      simp [cubicalTransformation, linkMap_apply, edgeLink, Transformation.id])
    (funext fun l ↦ by simp [cubicalTransformation, Transformation.id])

/-- **Cubical bijections compose**: transforming by `(φ', σ', s')` and then by `(φ, σ, s)` is
transforming by the composite bijection, with directions `σ σ'` and signs `s (σ' i) s' i`. This
makes the cubical bijections act on gauge fields as a group (`latticeIsometry`). -/
theorem cubicalTransformation_mul (hφ : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i))
    (φ' : X ≃ X) (σ' : Equiv.Perm ι) (s' : ι → ℤˣ) :
    cubicalTransformation (G := G) e φ σ s * cubicalTransformation e φ' σ' s' =
      cubicalTransformation e (φ'.trans φ) (σ * σ') fun i ↦ s (σ' i) * s' i := by
  have h1 : (-1 : ℤˣ) ≠ 1 := Int.units_ne_iff_eq_neg.2 rfl
  refine Transformation.ext (Equiv.ext fun l ↦ ?_) (funext fun l ↦ ?_)
  · change linkMap e φ σ s (linkMap e φ' σ' s' l) =
      linkMap e (φ'.trans φ) (σ * σ') (fun i ↦ s (σ' i) * s' i) l
    rw [linkMap_apply e φ' σ' s', linkMap_edgeLink hφ, linkMap_apply]
    rfl
  · refine MeasurableEquiv.ext (funext fun g ↦ ?_)
    change ((cubicalTransformation (G := G) e φ' σ' s').spin ((linkMap e φ σ s).symm l)).trans
      ((cubicalTransformation (G := G) e φ σ s).spin l) g = _
    simp only [cubicalTransformation, dir_linkMap_symm, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
      Equiv.apply_symm_apply]
    rcases Int.units_eq_one_or (s (σ.symm l.dir)) with h | h <;>
      rcases Int.units_eq_one_or (s' (σ'.symm (σ.symm l.dir))) with h' | h' <;>
      simp [h, h', h1]

variable [LinearOrder ι]

theorem plaquetteMap_ofNe (e : ι → X) (φ : X ≃ X) (σ : Equiv.Perm ι) (s : ι → ℤˣ) (x : X)
    {α β : ι} (h : α ≠ β) :
    plaquetteMap e φ σ s (.ofNe x h) =
      .ofNe (loopCorner e (φ x) (σ α) (s α) (σ β) (s β)) (σ.injective.ne h) := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [LatticePlaquette.ofNe_eq_of_lt _ h' rfl rfl rfl, plaquetteMap_apply]
  · rw [LatticePlaquette.ofNe_eq_of_gt _ h' rfl rfl rfl, plaquetteMap_apply, loopCorner_swap,
      ← LatticePlaquette.ofNe_comm]

/-- **The plaquette map intertwines the translations**: translating a plaquette by `t e ρ`
translates its image by `s ρ t e (σ ρ)`. -/
theorem plaquetteMap_translate (hφ : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i))
    (p : LatticePlaquette X ι) (ρ : ι) (t : ℤˣ) :
    plaquetteMap e φ σ s (LatticePlaquette.translate ((t : ℤ) • e ρ) p) =
      LatticePlaquette.translate (((s ρ * t : ℤˣ) : ℤ) • e (σ ρ)) (plaquetteMap e φ σ s p) := by
  have hc (y : X) : loopCorner e (y + ((s ρ * t : ℤˣ) : ℤ) • e (σ ρ)) (σ p.dir1) (s p.dir1)
      (σ p.dir2) (s p.dir2) =
      loopCorner e y (σ p.dir1) (s p.dir1) (σ p.dir2) (s p.dir2) + ((s ρ * t : ℤˣ) : ℤ) • e (σ ρ) :=
    by simp only [loopCorner]; abel
  simp only [plaquetteMap_apply, LatticePlaquette.translate_apply, cubical_add_zsmul hφ, hc]
  rcases lt_or_gt_of_ne (σ.injective.ne p.dir1_lt_dir2.ne) with h | h
  · simp only [LatticePlaquette.ofNe_eq_of_lt _ h rfl rfl rfl]
  · simp only [LatticePlaquette.ofNe_eq_of_gt _ h rfl rfl rfl]

/-- **The plaquettes through a link move with the link**: the plaquette through `l` spanned with
`ν` on the side `b` goes to the plaquette through `linkMap l` spanned with `σ ν`, on the side `b`
if `s ν = 1` and on the other side if `s ν = -1` — whatever the orientation of the image link. -/
theorem plaquetteMap_plaquette (hφ : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i))
    (l : LatticeLink X ι) (ν : {ν // ν ≠ l.dir}) (b : Bool) :
    plaquetteMap e φ σ s (l.plaquette e ν b) =
      (linkMap e φ σ s l).plaquette e ⟨σ ν, by rw [dir_linkMap]; exact σ.injective.ne ν.2⟩
        (if s ν = 1 then b else !b) := by
  have h1 : (-1 : ℤˣ) ≠ 1 := Int.units_ne_iff_eq_neg.2 rfl
  have hν : φ (l.site - e ν) = φ l.site - (s ν : ℤ) • e (σ ν) := by
    rw [eq_sub_iff_add_eq, ← hφ, sub_add_cancel]
  rw [LatticeLink.plaquette_eq_ofNe, LatticeLink.plaquette_eq_ofNe, plaquetteMap_ofNe]
  refine LatticePlaquette.ofNe_congr _ _ ?_ (dir_linkMap e φ σ s l).symm rfl
  dsimp only
  rw [linkMap_apply]
  rcases Int.units_eq_one_or (s l.dir) with hl | hl <;>
    rcases Int.units_eq_one_or (s ν) with hs | hs <;> cases b <;>
    simp [loopCorner, edgeLink, hν, hl, hs, h1] <;> abel

end Motion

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

/-- **Gauge transformations are symmetries of the plaquette potential of a class function**:
`gaugeTransformation LatticeLink.site (LatticeLink.target e) u` conjugates every plaquette holonomy
by `u` at its base site (`plaquetteHolonomy_gaugeTransform`). -/
theorem map_gaugeTransformation_plaquettePotential [LinearOrder ι] [DecidableEq X] {f : G → ℝ}
    (hconj : ∀ c g, f (c * g * c⁻¹) = f g) (u : X → G) :
    Potential.map (gaugeTransformation LatticeLink.site (LatticeLink.target e) u)
      (plaquettePotential e f) = plaquettePotential e f :=
  map_ofLocal_eq _ (Equiv.refl _) (fun p ↦ by simp [gaugeTransformation]) fun p U ↦ by
    simp only [Equiv.refl_apply, gaugeTransformation_toFun, plaquetteHolonomy_gaugeTransform,
      hconj]

variable [MeasurableInv G] {e} {φ : X ≃ X} {σ : Equiv.Perm ι} {s : ι → ℤˣ}

/-- **The lattice motions normalize the gauge group**: transforming by the gauge transformation
`u` and then by a cubical bijection `φ` is transforming by `φ` and then by the gauge
transformation `u ∘ φ⁻¹`, the frames carried along by `φ`. -/
theorem cubicalTransformation_mul_gaugeTransformation
    (hφ : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i)) (u : X → G) :
    cubicalTransformation (G := G) e φ σ s *
        gaugeTransformation LatticeLink.site (LatticeLink.target e) u =
      gaugeTransformation LatticeLink.site (LatticeLink.target e) (u ∘ φ.symm) *
        cubicalTransformation e φ σ s := by
  have h1 : (-1 : ℤˣ) ≠ 1 := Int.units_ne_iff_eq_neg.2 rfl
  refine Transformation.ext (Equiv.ext fun l ↦ rfl)
    (funext fun l ↦ MeasurableEquiv.ext (funext fun g ↦ ?_))
  obtain ⟨⟨y, i⟩, rfl⟩ := (linkMap e φ σ s).surjective l
  have hy : φ.symm (φ y + (s i : ℤ) • e (σ i)) = y + e i := by
    rw [← hφ, Equiv.symm_apply_apply]
  change (cubicalTransformation (G := G) e φ σ s).spin (linkMap e φ σ s ⟨y, i⟩)
      ((gaugeTransformation LatticeLink.site (LatticeLink.target e) u).spin
        ((linkMap e φ σ s).symm (linkMap e φ σ s ⟨y, i⟩)) g) =
    (gaugeTransformation LatticeLink.site (LatticeLink.target e) (u ∘ φ.symm)).spin
      (linkMap e φ σ s ⟨y, i⟩) ((cubicalTransformation (G := G) e φ σ s).spin
        (linkMap e φ σ s ⟨y, i⟩) g)
  rw [Equiv.symm_apply_apply]
  simp only [cubicalTransformation, gaugeTransformation, MeasurableEquiv.trans_apply,
    MeasurableEquiv.coe_mulLeft, MeasurableEquiv.coe_mulRight, LatticeLink.target,
    Function.comp_apply, linkMap_apply, edgeLink]
  rcases Int.units_eq_one_or (s i) with h | h
  · simp only [h, Units.val_one, one_smul] at hy
    simp [h, hy]
  · simp only [h, Units.val_neg, Units.val_one, neg_smul, one_smul, ← sub_eq_add_neg] at hy
    simp [h, h1, hy, mul_assoc]

/-- The lattice motions normalize the gauge group, on gauge fields. -/
theorem cubicalTransformation_toFun_gaugeTransform
    (hφ : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i)) (u : X → G)
    (U : LatticeLink X ι → G) :
    (cubicalTransformation (G := G) e φ σ s).toFun
        (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) =
      gaugeTransform LatticeLink.site (LatticeLink.target e) (u ∘ φ.symm)
        ((cubicalTransformation (G := G) e φ σ s).toFun U) := by
  have h := congrArg (fun τ : Transformation (LatticeLink X ι) G ↦ τ.toFun U)
    (cubicalTransformation_mul_gaugeTransformation hφ u)
  simpa only [Transformation.mul_def, Transformation.comp_toFun, gaugeTransformation_toFun]
    using h

end Gauge

/-! ### Finite volume -/

section FiniteVolume

variable [AddCommGroup X] [LinearOrder ι] [Group G] [MeasurableSpace G] [MeasurableInv G]

/-- **The action is invariant**: on a finite lattice, a cubical bijection preserves
`∑ₚ f (U_p)` for a plaquette energy which is a class function invariant under inversion, the
plaquettes being permuted (`plaquetteMap`). -/
theorem sum_apply_plaquetteHolonomy_cubicalTransformation [Fintype (LatticePlaquette X ι)]
    {e : ι → X} {φ : X ≃ X} {σ : Equiv.Perm ι} {s : ι → ℤˣ}
    (hφ : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i)) {f : G → ℝ}
    (hconj : ∀ c g, f (c * g * c⁻¹) = f g) (hinv : ∀ g, f g⁻¹ = f g) (U : LatticeLink X ι → G) :
    ∑ p, f (plaquetteHolonomy e ((cubicalTransformation (G := G) e φ σ s).toFun U) p) =
      ∑ p, f (plaquetteHolonomy e U p) := by
  rw [← (plaquetteMap e φ σ s).sum_comp]
  exact Finset.sum_congr rfl fun p _ ↦ apply_plaquetteHolonomy_plaquetteMap hφ hconj hinv U p

omit [LinearOrder ι] in
/-- On a finite lattice, a cubical bijection preserves the product prior `μ^{links}` of a measure
invariant under inversion (a Haar probability of a compact group). -/
theorem measurePreserving_cubicalTransformation_pi [Fintype (LatticeLink X ι)] (e : ι → X)
    (φ : X ≃ X) (σ : Equiv.Perm ι) (s : ι → ℤˣ) (μ : Measure G) [SigmaFinite μ]
    [μ.IsInvInvariant] :
    MeasurePreserving (cubicalTransformation (G := G) e φ σ s).toFun
      (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ) :=
  Transformation.measurePreserving_pi _ (measurePreserving_cubicalTransformation_spin e φ σ s μ)

end FiniteVolume

/-! ### The lattice isometries of `ℤⁱ` and of the tori as a group -/

section Isometry

variable {R : Type*} [Ring R] [DecidableEq ι] [Group G] [MeasurableSpace G] [MeasurableInv G]

variable (R G) in
/-- **The lattice isometries act on gauge fields.** The affine signed permutation
`g : x ↦ k + r x` of `ι → R` (`R = ℤ`, or `R = ZMod N` for the torus `(ℤ/N)ⁱ`) is a cubical
bijection with directions `σ = g.right.right` and signs `s i = g.right.left (σ i)`
(`AffineSignedPerm.smul_add_single`); its transformation of the gauge fields is
`cubicalTransformation`, and `g ↦ ·` is a group homomorphism into the transformations, by
`cubicalTransformation_mul`. -/
def latticeIsometry : AffineSignedPerm ι →* Transformation (LatticeLink (ι → R) ι) G where
  toFun g := cubicalTransformation (fun i ↦ Pi.single i 1) (MulAction.toPerm g) g.right.right
    fun i ↦ g.right.left (g.right.right i)
  map_one' := by
    rw [show MulAction.toPerm (1 : AffineSignedPerm ι) = Equiv.refl (ι → R) from
      Equiv.ext fun x ↦ one_smul (AffineSignedPerm ι) x]
    exact cubicalTransformation_one _
  map_mul' g h := by
    rw [cubicalTransformation_mul fun x i ↦ AffineSignedPerm.smul_add_single g x i]
    congr 1
    · exact Equiv.ext fun x ↦ mul_smul g h x
    · funext i
      simp [SignedPerm.mul_left_apply]

theorem latticeIsometry_apply (g : AffineSignedPerm ι) :
    latticeIsometry (R := R) (G := G) g = cubicalTransformation (fun i ↦ Pi.single i 1)
      (MulAction.toPerm g) g.right.right fun i ↦ g.right.left (g.right.right i) :=
  rfl

/-- **The image of a link under `x ↦ r x + s` is the translate by `s` of its image under `r`.** -/
theorem linkMap_affineSignedPerm (g : AffineSignedPerm ι) (c : LatticeLink (ι → R) ι) :
    linkMap (fun i ↦ (Pi.single i 1 : ι → R)) (MulAction.toPerm g) g.right.right
        (fun i ↦ g.right.left (g.right.right i)) c =
      ⟨(linkMap (fun i ↦ (Pi.single i 1 : ι → R))
          (MulAction.toPerm (SemidirectProduct.inr g.right : AffineSignedPerm ι)) g.right.right
          (fun i ↦ g.right.left (g.right.right i)) c).site +
          fun i ↦ (AffineSignedPerm.translationPart g i : R),
        (linkMap (fun i ↦ (Pi.single i 1 : ι → R))
          (MulAction.toPerm (SemidirectProduct.inr g.right : AffineSignedPerm ι)) g.right.right
          (fun i ↦ g.right.left (g.right.right i)) c).dir⟩ := by
  simp only [linkMap_apply, edgeLink, MulAction.toPerm_apply, AffineSignedPerm.inr_smul]
  simp only [AffineSignedPerm.smul_def]
  split_ifs <;> congr 1
  · exact add_comm _ _
  · exact (add_sub_assoc _ _ _).trans (add_comm _ _)

/-- **The image of a link under a signed permutation `r`**: the link at the image of its base
point along the image direction, moved back one step along that direction when `r` reverses it. -/
theorem linkMap_inr (r : SignedPerm ι) (c : LatticeLink (ι → R) ι) :
    linkMap (fun i ↦ (Pi.single i 1 : ι → R))
        (MulAction.toPerm (SemidirectProduct.inr r : AffineSignedPerm ι)) r.right
        (fun i ↦ r.left (r.right i)) c =
      ⟨r • c.site - if r.left (r.right c.dir) = 1 then 0 else Pi.single (r.right c.dir) 1,
        r.right c.dir⟩ := by
  simp only [linkMap_apply, edgeLink, MulAction.toPerm_apply, AffineSignedPerm.inr_smul]
  split_ifs <;> simp

end Isometry

/-! ### The link reflection of the cubic torus is a lattice isometry -/

section Reflection

variable [Group G] [MeasurableSpace G] [MeasurableInv G] {d N : ℕ}

/-- The reflection `x_k ↦ -1 - x_k` of `(ℤ/2N)ᵈ` across `x_k = -1/2` is the mirror reflection of
the affine signed permutations in the mirror `2 x_k = -1`. -/
theorem torusReflAt_eq_mirrorReflection_smul (k : Fin d)
    (hk : Pi.single k (1 : ℤ) ⬝ᵥ Pi.single k 1 ∣ 2) (x : Fin d → ZMod (2 * N)) :
    MeasureTheory.GibbsMeasure.torusReflAt N k x =
      AffineSignedPerm.mirrorReflection (Pi.single k 1) hk (-1) • x := by
  rw [AffineSignedPerm.mirrorReflection_smul, AffineSignedPerm.dotProduct_single_one_self]
  ext i
  by_cases hi : i = k
  · subst hi
    simp [MeasureTheory.GibbsMeasure.torusReflAt_apply_self, dotProduct, Pi.single_apply]
    ring
  · simp [MeasureTheory.GibbsMeasure.torusReflAt_apply_of_ne hi, Pi.single_apply, hi]

/-- **The Osterwalder–Seiler link reflection is a lattice isometry**: the reflection of the gauge
fields of `(ℤ/2N)ᵈ` across the plane `x_k = -1/2` (`gaugeReflectionAt`, acting as `gaugeReflAt`),
which moves the links by `linkReflAt` and reverses those of direction `k`, is the action
`latticeIsometry` of the mirror reflection in `2 x_k = -1`. -/
theorem gaugeReflectionAt_eq_latticeIsometry (k : Fin d)
    (hk : Pi.single k (1 : ℤ) ⬝ᵥ Pi.single k 1 ∣ 2) :
    gaugeReflectionAt G N k = latticeIsometry G (ZMod (2 * N))
      (AffineSignedPerm.mirrorReflection (Pi.single k 1) hk (-1)) := by
  have h1 : (-1 : ℤˣ) ≠ 1 := by decide
  have hr : (AffineSignedPerm.mirrorReflection (Pi.single k 1) hk (-1)).right =
      SemidirectProduct.inl (Pi.mulSingle k (-1)) := SignedPerm.reflection_single k hk
  have hφ (x : Fin d → ZMod (2 * N)) :
      MulAction.toPerm (AffineSignedPerm.mirrorReflection (Pi.single k 1) hk (-1)) x =
        MeasureTheory.GibbsMeasure.torusReflAt N k x :=
    (torusReflAt_eq_mirrorReflection_smul k hk x).symm
  rw [latticeIsometry_apply, hr]
  refine Transformation.ext (Equiv.ext fun l ↦ ?_) (funext fun l ↦ ?_)
  · obtain ⟨x, μ⟩ := l
    change linkReflAt N k ⟨x, μ⟩ = linkMap _ _ _ _ ⟨x, μ⟩
    rw [linkMap_apply, hφ]
    by_cases hμ : μ = k
    · subst hμ
      simp [linkReflAt, edgeLink, h1, Function.Involutive.coe_toPerm]
    · simp [linkReflAt, edgeLink, hμ, Function.Involutive.coe_toPerm]
  · by_cases hμ : l.dir = k
    · simp [gaugeReflectionAt, cubicalTransformation, hμ, h1]
    · simp [gaugeReflectionAt, cubicalTransformation, hμ, Pi.mulSingle_apply]

/-- The reflection of gauge fields across `x_k = -1/2` acts as the lattice isometry. -/
theorem gaugeReflAt_eq_latticeIsometry_toFun (k : Fin d)
    (hk : Pi.single k (1 : ℤ) ⬝ᵥ Pi.single k 1 ∣ 2)
    (U : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G) :
    gaugeReflAt N k U = (latticeIsometry G (ZMod (2 * N))
      (AffineSignedPerm.mirrorReflection (Pi.single k 1) hk (-1))).toFun U := by
  rw [← gaugeReflectionAt_eq_latticeIsometry, gaugeReflectionAt_toFun]

end Reflection

/-! ### The plaquette specification -/

section Specification

variable [AddCommGroup X] [LinearOrder ι] [DecidableEq X] [Countable X] [Countable ι] [Group G]
  [MeasurableSpace G] (e : ι → X) (μ : Measure G) [IsProbabilityMeasure μ] {f : G → ℝ}
  [IsPotential (plaquettePotential e f)] [IsAbsolutelySummable (plaquettePotential e f)] (β : ℝ)

/-- **The plaquette specification is invariant under the lattice motions** (Georgii (5.9)(b)), at
every coupling, on `ℤⁱ` and on every torus: a cubical bijection, for a plaquette energy which is a
class function invariant under inversion (Wilson's) and a prior invariant under inversion. -/
theorem isInvariant_cubicalTransformation_gibbsSpecification [MeasurableInv G] [μ.IsInvInvariant]
    {φ : X ≃ X} {σ : Equiv.Perm ι} {s : ι → ℤˣ}
    (hφ : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i)) (hconj : ∀ c g, f (c * g * c⁻¹) = f g)
    (hinv : ∀ g, f g⁻¹ = f g) :
    Specification.IsInvariant (cubicalTransformation (G := G) e φ σ s)
      (gibbsSpecificationOfAbsolutelySummable (Φ := plaquettePotential e f) μ β) :=
  isInvariant_gibbsSpecification _ _ μ β (measurePreserving_cubicalTransformation_spin e φ σ s μ)
    (map_cubicalTransformation_plaquettePotential hφ hconj hinv)

/-- **The plaquette specification is gauge invariant** (Georgii (5.9)(b)), at every coupling, for
a plaquette energy which is a class function and a left and right invariant prior. -/
theorem isInvariant_gaugeTransformation_gibbsSpecification [MeasurableMul G]
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (hconj : ∀ c g, f (c * g * c⁻¹) = f g)
    (u : X → G) :
    Specification.IsInvariant (gaugeTransformation LatticeLink.site (LatticeLink.target e) u)
      (gibbsSpecificationOfAbsolutelySummable (Φ := plaquettePotential e f) μ β) :=
  isInvariant_gibbsSpecification _ _ μ β
    (measurePreserving_gaugeTransformation_spin LatticeLink.site (LatticeLink.target e) μ u)
    (map_gaugeTransformation_plaquettePotential e hconj u)

end Specification

/-! ### The corners of a plaquette -/

section Corners

variable [AddCommGroup X] [LinearOrder ι] [DecidableEq X] (e : ι → X)

/-- The corners of a plaquette: the end points of its links. -/
def LatticePlaquette.corners (p : LatticePlaquette X ι) : Set X :=
  {x | ∃ l ∈ p.links e, x = l.site ∨ x = l.site + e l.dir}

variable {e}

omit [LinearOrder ι] [DecidableEq X] in
/-- The end points of the image of a link under a cubical bijection are the images of its end
points. -/
theorem eq_or_eq_linkMap_iff {φ : X ≃ X} {σ : Equiv.Perm ι} {s : ι → ℤˣ}
    (hφ : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i)) (l : LatticeLink X ι) (y : X) :
    (y = (linkMap e φ σ s l).site ∨ y = (linkMap e φ σ s l).site + e (linkMap e φ σ s l).dir) ↔
      (y = φ l.site ∨ y = φ (l.site + e l.dir)) := by
  have h1 : (-1 : ℤˣ) ≠ 1 := Int.units_ne_iff_eq_neg.2 rfl
  rw [linkMap_apply, hφ]
  rcases Int.units_eq_one_or (s l.dir) with h | h
  · simp [edgeLink, h]
  · simp only [edgeLink, h, h1, ↓reduceIte, Units.val_neg, Units.val_one, neg_smul, one_smul,
      sub_add_cancel, ← sub_eq_add_neg]
    tauto

/-- **The corners of the image of a plaquette** under a cubical bijection are the images of its
corners. -/
theorem corners_plaquetteMap {φ : X ≃ X} {σ : Equiv.Perm ι} {s : ι → ℤˣ}
    (hφ : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i)) (p : LatticePlaquette X ι) :
    (plaquetteMap e φ σ s p).corners e = φ '' p.corners e := by
  ext y
  simp only [LatticePlaquette.corners, links_plaquetteMap hφ, Finset.mem_map,
    Equiv.coe_toEmbedding, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, hy⟩
    rcases (eq_or_eq_linkMap_iff hφ l y).1 hy with hy | hy
    · exact ⟨l.site, ⟨l, hl, .inl rfl⟩, hy.symm⟩
    · exact ⟨l.site + e l.dir, ⟨l, hl, .inr rfl⟩, hy.symm⟩
  · rintro ⟨x, ⟨l, hl, hx⟩, rfl⟩
    refine ⟨_, ⟨l, hl, rfl⟩, (eq_or_eq_linkMap_iff hφ l _).2 ?_⟩
    rcases hx with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl

/-- **The corners of a plaquette** at `y` spanned by `α < β`:
`y, y + e_α, y + e_β, y + e_α + e_β`. -/
theorem corners_eq (p : LatticePlaquette X ι) :
    p.corners e = {p.site, p.site + e p.dir1, p.site + e p.dir2, p.site + e p.dir1 + e p.dir2} := by
  ext z
  simp only [LatticePlaquette.corners, LatticePlaquette.mem_links, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨l, hl, hz⟩
    rcases hl with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl <;> simp [add_right_comm]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨p.site, p.dir1⟩, .inl rfl, .inl rfl⟩
    · exact ⟨⟨p.site, p.dir1⟩, .inl rfl, .inr rfl⟩
    · exact ⟨⟨p.site, p.dir2⟩, .inr (.inr (.inr rfl)), .inr rfl⟩
    · exact ⟨⟨p.site + e p.dir1, p.dir2⟩, .inr (.inl rfl), .inr rfl⟩

end Corners

end LatticeGauge
