/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CoarsePlaquette
public import GibbsMeasure.Model.LatticeGauge.CubePartition
public import GibbsMeasure.Model.LatticeGauge.Multiscale
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Covariant
public import GibbsMeasure.Mathlib.GroupTheory.GroupAction.ConjAct
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.Torus
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.LieAlgebra

/-!
# Regular configurations: the small-field set and the regularity classes

The configuration spaces of T. Bałaban, *Renormalization group approach to lattice gauge field
theories I*, CMP 109 (1987), §1, on a lattice `X` with unit steps `e : ι → X`, for fields with
values in the unitary group of a C⋆-algebra `A`, all fields at spacing `ξ = L^{-j}` on the fine
lattice in the units of level `j`. The gauge group is a closed subgroup `G` of the unitary group
(Bałaban: `G ⊆ U(N)` compact); its complexification `G^c` and complexified Lie algebra `𝔤^c` are
`Unitary.complexification G hG` and `Unitary.complexLieAlgebra G hG`, so that the regularity
conditions take `(G, hG)` only.

* **Reading on a set of sites.** The links meeting a set of sites `Ξ` (`LatticeLink.Meets`, one
  endpoint in `Ξ`: the bonds intersecting a union of cubes, CMP 109 p. 250); the plaquettes
  meeting `Ξ` (`LatticePlaquette.Meets`, a corner in `Ξ`: CMP 99 p. 77); plaquettes and
  gradient cells are read on `Ξ` when all their links meet `Ξ` (`LatticePlaquette.IsOn`,
  `GradCellOn`, the instance of `GradCellOnLinks` for a set of available links), so that every
  condition reads the configuration on the links meeting `Ξ` only
  (`plaquetteHolonomy_congr_of_isOn`, `mem_regularSet_congr`). The inner links of `Ξ`, both
  endpoints in `Ξ` (`LatticeLink.IsInner`). Boxes of sites: `latticeBox`, injective boxes
  (`IsInjectiveBox`).
* **The current** (1.8) `J = D_U^{ξ *} ξ⁻² π Im ∂U` (`current`): `ξ⁻³ ∑_{ν, ±} π (Im W^±_ν)` over
  the plaquette loops through the link, read along the link first (`stapleWord`), for a projection
  `proj` onto `𝔤^c`. It is gauge covariant, `J(U^u) = R(u) J(U)` (`current_gaugeTransform`), and
  continuous (`continuous_current`).
* **The small-field set** (1.2) `U_k(ε₀)`: `|∂U - 1| < ε₀ η²`, `|J| < ε₀` (`smallFieldSet`);
  gauge invariant (`gaugeTransform_mem_smallFieldSet_iff`), open on a finite lattice
  (`isOpen_smallFieldSet`), monotone in `ε₀`, inside the small plaquette set, containing the flat
  field (`one_mem_smallFieldSet`).
* **The layers** of links and plaquettes for domains `Ω_j` (`linkLayer`, `plaquetteLayer`: the
  largest layer of an end point, a corner) and **the spacing** `L^{-j}` of a level
  (`levelSpacing`), at which the current grows by `L³` per level
  (`norm_current_levelSpacing_succ`).
* **The regularity class of a domain sequence** `𝔘_k({Ω_j})` of CMP 99 (1985), 75,
  (1.7)–(1.9), CMP 102b (2), at the per-layer thresholds of CMP 119 (2.17), on a region, with a
  link observable `S` (`domainRegularSet`; the current of CMP 109 (1.8), `current e proj 1`, or
  `D⋆ ∂U`, `plaquetteDivergence e 1`): plaquettes of layer `j` meeting the region within
  `ε_j L^{-2j}` of `1`, links of layer `j` meeting it with `|S| < εl_j L^{-3j}` (for the current:
  at the spacing `L^{-j}` below `εl_j`, `norm_current_lt_iff`); CMP 99's "every `j ≤ k`" form
  (`mem_domainRegularSet_iff`), gauge invariance (`gaugeTransform_mem_domainRegularSet_iff`), the
  threshold shift of one step (`domainRegularSet_subset_succ`, CMP 102b (13)), the small-field
  set at the full domains (`domainRegularSet_univ`).
* **Complexified pairs** `(𝐔, 𝐉)`, `𝐔` with values in `Aˣ`, and their gauge transformations (1.10)
  `(u₋ 𝐔 u₊⁻¹, u₋ 𝐉 u₋⁻¹)` (`pairGaugeTransform`, a left action: `pairGaugeTransform_one`,
  `pairGaugeTransform_mul`); the twisted fields `𝐔 = exp (i ξ A′) U` (`twistedField`,
  `expUnit`).
* **The regularity conditions (i)–(iii)** (1.11)–(1.14): the plaquette clause
  (`PlaquettesNearOne`), the cube gauge condition (1.12) in the reading (ρ1) of [CA] — on every
  box of side at most `side` a `G`-valued gauge with `U^u = exp (i ξ Y)`, `Y` with values in the
  Lie algebra of `G`, `|Y|, |∇^ξ Y| < b` (`HasCubeGauge`; Bałaban: side `O(1) L M`,
  `b = O(1) L M B α₀`) — and the twist condition (1.13)
  with the covariant gradient (`IsSmallTwist`, `covariantGrad`, `latticeGrad`). The cube gauge
  condition and the decompositions are the instances, at the links meeting each box, of
  `HasCubeGaugeOn` and `IsRegularDecompositionOn`, which read the cube gauge at a box policy
  (YM3_main.tex II-16-12: the inner links of the injective boxes, L37154–37165); both are
  antitone in the policy (`HasCubeGaugeOn.of_le`, `IsRegularDecompositionOn.of_le`). The
  representatives (`IsRegularRepresentative`, the existential closure of the decompositions
  `IsRegularDecomposition`) and the union of their `G^c`-orbits, **the
  regularity set** (`regularSet`). Proved: gauge invariance
  (`pairGaugeTransform_mem_regularSet_iff`), monotonicity in the domain (restriction), the cube
  side and the constants (`regularSet_mono`), locality (`mem_regularSet_congr`), real points
  (`mk_mem_regularSet`), and the chart at a real background: the pairs `(A′, 𝐉)` satisfying (ii),
  (iii) form an open set on a finite lattice (`twistChart`, `isOpen_twistChart`) which the
  twisted fields map into the regularity set (`twistedField_mem_regularSet`).
* **Block averages.** The plaquette condition `|∂U - 1| < α₀ ξ²` passes under the double-contour
  average (0.4) to `|∂Ū - 1| < (4 + 2 π (d + 1)²) α₀ (L ξ)²` on the coarse lattice
  (`torusBlockAverageMap_mem_smallPlaquetteSet`; CMP 98 Propositions 1–2, our constant), and
  under (0.12) up to `4 π η`
  (`eventually_norm_plaquetteHolonomy_torusBarycentricBlockAverageMap_sub_one_le_mul`).
* **Cube lattices on the torus** `(ℤ/n)^ι`: the cubes of `π_j` (side `s = M L^j`, corners on the
  multiples of `s`, `cubeIndex`, `cubeSites` of `CubePartition`), the localisation domains `𝒟_j`
  (`IsLocalizationDomain`, wall-connected), the linear size `d_j` (`linearSize`, the continuum
  tree length `EuclideanSpace.torusTreeLength`; CMP 109's "equivalent definition" by cube-edge
  trees is false as an equality and is not used), the interiors `X̃^{-k}` (`cubeInterior`) and
  the neighbourhoods `X̃^k` (`cubeNbhd`; `□̃^k` for a cube): adjoint to the interiors
  (`cubeNbhd_subset_iff`) and composing additively (`cubeNbhd_cubeNbhd`), so that `X ⊆ □̃²` gives
  `X̃³ ⊆ □̃⁵` (`cubeNbhd_subset_cubeNbhd_add`), the read set of CMP 109 §3.

Condition (iv) of CMP 109 (1.15)–(1.16) (the tower condition) is `TowerCondition`, and
Bałaban's space `𝒰^c_j(X, α₀, α₁, γ₀)` is `balabanSet` / `balabanDomains`
(`GibbsMeasure.Model.LatticeGauge.LargeField.BalabanDomains`): `regularSet` cut down by (iv).

**Owed** (not formalized, and not assumed anywhere):
* the existence of the analytic continuations `IsAxialContinuation` of the axial-gauge minimisers
  `U_n(M′(𝐔))` that (iv) reads (Divergences D2: register HT-C, N1; the minimisers on nested
  domains and the sufficient condition (1.17) are CMP 102b (1985), 277, Theorem 1 (p. 279) and
  Proposition 9 (§G));
* the one-power tower clause `(iv)^{Σ¹}` of [CA] (Def. 4.215, `4.8:def-one-power-class`:
  labels `(p, Z)`, `1 ≤ p ≤ j`, `Z ∈ 𝒟_{p-1}`, `Z ⊆ X`, both tower rules, constant
  `a₀ L^{-(j-p)}` on the two-layer interior `Z^{≀p}`), which reads the same minimisers. [CA]'s
  `U^{Σ¹}_j(X; a₀, a₁, γ₀)` is `regularSet` (with `b = c₁₂ L M B a₀`, side `o L M L^j`,
  `X ∈ 𝒟_{j-1}`) cut down by `(iv)^{Σ¹}`; it is relatively open there
  ([CA] `4.8:lem-class-properties` (c));
* the inclusion (1.17) of the classes with smaller constants (CMP 102b Proposition 9), the
  inclusion of the small-field set (1.2) in the regularity set (the cube gauge (1.12) needs the
  local coordinates of CMP 102b §F), and the regularity of complexified block averages;
* extension of local configurations: only restriction is proved; the original form of (U1) is
  false, and its corrected form is owed.
-/

@[expose] public section

open Complex Filter Topology ComplexStarModule
open scoped Real

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LatticeGauge

variable {X ι A : Type*}

/-! ### Links, plaquettes and gradient cells of a set of sites -/

section PlaquetteMeets

variable [Add X] [LT ι] (e : ι → X)

/-- A plaquette **meets** a set of sites `Ξ` if one of its corners lies in `Ξ`: with T. Bałaban's
convention (CMP 99 (1985), 75, p. 77) a set of sites stands for the plaquettes of the stars of its
sites, the plaquette analogue of `LatticeLink.Meets`. -/
def LatticePlaquette.Meets (Ξ : Set X) (p : LatticePlaquette X ι) : Prop :=
  p.site ∈ Ξ ∨ p.site + e p.dir1 ∈ Ξ ∨ p.site + e p.dir2 ∈ Ξ ∨ p.site + e p.dir1 + e p.dir2 ∈ Ξ

theorem LatticePlaquette.meets_univ (p : LatticePlaquette X ι) : p.Meets e Set.univ :=
  Or.inl (Set.mem_univ _)

variable {e} in
/-- A plaquette meeting a set meets every larger set. -/
theorem LatticePlaquette.Meets.mono {Ξ Ξ' : Set X} (h : Ξ ⊆ Ξ') {p : LatticePlaquette X ι}
    (hp : p.Meets e Ξ) : p.Meets e Ξ' :=
  hp.imp (fun hx ↦ h hx) (Or.imp (fun hx ↦ h hx) (Or.imp (fun hx ↦ h hx) fun hx ↦ h hx))

end PlaquetteMeets

section Support

variable [AddCommGroup X] (e : ι → X)

/-- A link **meets** the set of sites `Ξ` if one of its endpoints lies in `Ξ`: the bonds which
intersect a union of cubes, T. Bałaban, CMP 109 (1987), p. 250. These are the links on which the
configurations of a domain are read. -/
def LatticeLink.Meets (Ξ : Set X) (l : LatticeLink X ι) : Prop :=
  l.site ∈ Ξ ∨ l.site + e l.dir ∈ Ξ

/-- A plaquette **lies on** the set of sites `Ξ` if its four boundary links meet `Ξ`, so that its
holonomy reads the configuration on the links meeting `Ξ` only. -/
def LatticePlaquette.IsOn [LT ι] (Ξ : Set X) (p : LatticePlaquette X ι) : Prop :=
  (⟨p.site, p.dir1⟩ : LatticeLink X ι).Meets e Ξ ∧
    (⟨p.site + e p.dir1, p.dir2⟩ : LatticeLink X ι).Meets e Ξ ∧
    (⟨p.site + e p.dir2, p.dir1⟩ : LatticeLink X ι).Meets e Ξ ∧
    (⟨p.site, p.dir2⟩ : LatticeLink X ι).Meets e Ξ

/-- A link is **inner** to the set of sites `Ξ` if both of its endpoints lie in `Ξ` (YM3_main.tex
L1216–1218: "an inner bond has both endpoints in the region"). -/
def LatticeLink.IsInner (Ξ : Set X) (l : LatticeLink X ι) : Prop :=
  l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ

/-- The **gradient cell** of the link `l` in the direction `ν` lies on the set of available links
`S` if the links `l`, `l + e ν` and the transport link `⟨l.site, ν⟩` are available: the stencil of
the covariant gradient `∇^ξ_{U, ν}` at `l`. -/
def GradCellOnLinks (S : LatticeLink X ι → Prop) (l : LatticeLink X ι) (ν : ι) : Prop :=
  S l ∧ S ⟨l.site + e ν, l.dir⟩ ∧ S ⟨l.site, ν⟩

/-- The **gradient cell** of the link `l` in the direction `ν` lies on `Ξ` if the links `l`,
`l + e ν` and the transport link `⟨l.site, ν⟩` meet `Ξ` (`GradCellOnLinks` at the links meeting
`Ξ`). -/
def GradCellOn (Ξ : Set X) (l : LatticeLink X ι) (ν : ι) : Prop :=
  GradCellOnLinks e (·.Meets e Ξ) l ν

variable {e}

theorem LatticeLink.Meets.mono {Ξ Ξ' : Set X} (h : Ξ ⊆ Ξ') {l : LatticeLink X ι}
    (hl : l.Meets e Ξ) : l.Meets e Ξ' :=
  hl.imp (fun hx ↦ h hx) fun hx ↦ h hx

/-- An inner link meets the set. -/
theorem LatticeLink.IsInner.meets {Ξ : Set X} {l : LatticeLink X ι} (hl : l.IsInner e Ξ) :
    l.Meets e Ξ :=
  Or.inl hl.1

theorem LatticeLink.IsInner.mono {Ξ Ξ' : Set X} (h : Ξ ⊆ Ξ') {l : LatticeLink X ι}
    (hl : l.IsInner e Ξ) : l.IsInner e Ξ' :=
  ⟨h hl.1, h hl.2⟩

variable (e) in
/-- **Witness of the inner links** (`LatticeLink.IsInner`): every link is inner to the whole
lattice. -/
theorem LatticeLink.isInner_univ (l : LatticeLink X ι) : l.IsInner e Set.univ :=
  ⟨Set.mem_univ _, Set.mem_univ _⟩

/-- A gradient cell on the available links `S` is one on every larger set of available links. -/
theorem GradCellOnLinks.mono {S S' : LatticeLink X ι → Prop} (h : ∀ l, S l → S' l)
    {l : LatticeLink X ι} {ν : ι} (hl : GradCellOnLinks e S l ν) : GradCellOnLinks e S' l ν :=
  ⟨h _ hl.1, h _ hl.2.1, h _ hl.2.2⟩

/-- **The transport link of a gradient cell of inner links is inner**: if `l` and `l + e ν` are
inner to `Ξ`, so is `⟨l.site, ν⟩` (its endpoints are the first endpoints of the two links). The
gradient cells on the inner links are the stencils `{l, l + e ν}` of the plain lattice
gradient. -/
theorem gradCellOnLinks_isInner_iff {Ξ : Set X} {l : LatticeLink X ι} {ν : ι} :
    GradCellOnLinks e (·.IsInner e Ξ) l ν ↔
      l.IsInner e Ξ ∧ (⟨l.site + e ν, l.dir⟩ : LatticeLink X ι).IsInner e Ξ :=
  ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, h.1.1, h.2.1⟩⟩

theorem LatticePlaquette.IsOn.mono [LT ι] {Ξ Ξ' : Set X} (h : Ξ ⊆ Ξ')
    {p : LatticePlaquette X ι} (hp : p.IsOn e Ξ) : p.IsOn e Ξ' :=
  ⟨hp.1.mono h, hp.2.1.mono h, hp.2.2.1.mono h, hp.2.2.2.mono h⟩

theorem GradCellOn.mono {Ξ Ξ' : Set X} (h : Ξ ⊆ Ξ') {l : LatticeLink X ι} {ν : ι}
    (hl : GradCellOn e Ξ l ν) : GradCellOn e Ξ' l ν :=
  GradCellOnLinks.mono (fun _ hl' ↦ LatticeLink.Meets.mono h hl') hl

/-- The holonomy of a plaquette lying on `Ξ` reads the field on the links meeting `Ξ` only. -/
theorem plaquetteHolonomy_congr_of_isOn {G : Type*} [Group G] [LT ι] {Ξ : Set X}
    {V V' : LatticeLink X ι → G} (h : ∀ l, l.Meets e Ξ → V l = V' l)
    {p : LatticePlaquette X ι} (hp : p.IsOn e Ξ) :
    plaquetteHolonomy e V p = plaquetteHolonomy e V' p := by
  simp only [plaquetteHolonomy, squareHolonomy, h _ hp.1, h _ hp.2.1, h _ hp.2.2.1,
    h _ hp.2.2.2]

variable (e) in
/-- The box of sites `x₀ + ∑ tᵢ e i`, `0 ≤ tᵢ ≤ s`: the lattice points of a cube of side `s`
with lowest corner `x₀`. -/
def latticeBox [Fintype ι] (x₀ : X) (s : ℕ) : Set X :=
  {x | ∃ t : ι → ℕ, (∀ i, t i ≤ s) ∧ x = x₀ + ∑ i, t i • e i}

theorem latticeBox_mono [Fintype ι] (x₀ : X) {s s' : ℕ} (h : s ≤ s') :
    latticeBox e x₀ s ⊆ latticeBox e x₀ s' :=
  fun _ ⟨t, ht, hx⟩ ↦ ⟨t, fun i ↦ (ht i).trans h, hx⟩

variable (e) in
/-- The box of side `s` at `x₀` is **injective** if its lift `{0, …, s}^ι → X`,
`t ↦ x₀ + ∑ tᵢ e i`, is injective: no two sites of the lifted box are identified (the boxes of
YM3_main.tex L37164–37165, "with an injective rectangular lift of equal side lengths"). -/
def IsInjectiveBox [Fintype ι] (x₀ : X) (s : ℕ) : Prop :=
  Function.Injective fun t : ι → Fin (s + 1) ↦ x₀ + ∑ i, ((t i : ℕ) • e i)

variable (e) in
/-- **A box of side `0` is injective** (its lift is the single site `x₀`). -/
theorem isInjectiveBox_zero [Fintype ι] (x₀ : X) : IsInjectiveBox e x₀ 0 :=
  fun t t' _ ↦ funext fun i ↦ Subsingleton.elim (α := Fin 1) (t i) (t' i)

end Support

/-! ### The current -/

section Current

variable [AddCommGroup X] [CStarAlgebra A] (e : ι → X)

/-- The word of the elementary loop from `x` along `μ`, then along `ν` forwards (`b = true`) or
backwards (`b = false`), back along `μ`, and back along `ν`. -/
def stapleWord (μ ν : ι) (b : Bool) : List (ι × Bool) :=
  [(μ, true), (ν, b), (μ, false), (ν, !b)]

theorem pathEnd_stapleWord (x : X) (μ ν : ι) (b : Bool) : pathEnd e x (stapleWord μ ν b) = x := by
  cases b <;> simp [stapleWord, pathEnd, stepTarget] <;> abel

/-- The imaginary part `(u - u⋆) / 2i` commutes with the adjoint action of a unitary. -/
theorem imaginaryPart_unitary_mul_mul_star (v : unitary A) (a : A) :
    (ℑ ((v : A) * a * star (v : A)) : A) = (v : A) * (ℑ a : A) * star (v : A) := by
  simp only [imaginaryPart_apply_coe, star_mul, star_star, mul_sub, sub_mul, mul_assoc,
    mul_smul_comm, smul_mul_assoc]

/-- **The holomorphic imaginary part** `(W - W⁻¹) / 2i` of an element `W` of a group `Γ` acting on
`A`, read through `W ↦ W • 1`: on the units `Aˣ` it is `(W - W⁻¹) / 2i` (`unitsImPart_units`),
on a unitary the imaginary part `(W - W⋆) / 2i` (`unitsImPart_unitary`). -/
noncomputable def unitsImPart {Γ : Type*} [Group Γ] [MulAction Γ A] (W : Γ) : A :=
  (2 * I)⁻¹ • (W • (1 : A) - W⁻¹ • (1 : A))

theorem unitsImPart_units (W : Aˣ) :
    unitsImPart W = (2 * I)⁻¹ • ((W : A) - ((W⁻¹ : Aˣ) : A)) := by
  simp only [unitsImPart, Units.smul_def, smul_eq_mul, mul_one]

theorem unitsImPart_unitary (u : unitary A) : unitsImPart u = (ℑ (u : A) : A) := by
  have h : (2 * I)⁻¹ = -I * ((2⁻¹ : ℝ) : ℂ) := by
    rw [mul_inv, Complex.inv_I]
    push_cast
    ring
  rw [unitsImPart, imaginaryPart_apply_coe, Submonoid.smul_def, Submonoid.smul_def, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one, ← Unitary.star_eq_inv, Unitary.coe_star, h, mul_smul,
    Complex.coe_smul]

/-- `unitsImPart` reads `W` through `W • 1` only: it is invariant under a hom `φ` with
`φ g • 1 = g • 1` (`Unitary.toUnits`, the inclusion of a subgroup). -/
theorem unitsImPart_map {Γ Γ' F : Type*} [Group Γ] [MulAction Γ A] [Group Γ'] [MulAction Γ' A]
    [FunLike F Γ Γ'] [MonoidHomClass F Γ Γ'] (φ : F) (hφ : ∀ g, φ g • (1 : A) = g • (1 : A))
    (W : Γ) : unitsImPart (A := A) (φ W) = unitsImPart W := by
  rw [unitsImPart, unitsImPart, ← map_inv, hφ, hφ]

theorem unitsImPart_conj {Γ : Type*} [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A]
    (g W : Γ) :
    unitsImPart (g * W * g⁻¹) = g • (1 : A) * unitsImPart W * (g⁻¹ • (1 : A)) := by
  have h (W : Γ) :
      (g * W * g⁻¹) • (1 : A) = g • (1 : A) * (W • (1 : A)) * (g⁻¹ • (1 : A)) := by
    rw [smul_one_mul, smul_mul_assoc, smul_one_mul, mul_smul, mul_smul]
  have hinv : (g * W * g⁻¹)⁻¹ = g * W⁻¹ * g⁻¹ := by group
  rw [unitsImPart, unitsImPart, hinv, h, h]
  simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]

@[simp]
theorem unitsImPart_one {Γ : Type*} [Group Γ] [MulAction Γ A] :
    unitsImPart (A := A) (1 : Γ) = 0 := by
  simp [unitsImPart]

theorem norm_unitsImPart_le {Γ : Type*} [Group Γ] [MulAction Γ A] (W : Γ) :
    ‖unitsImPart (A := A) W‖ ≤ (‖W • (1 : A) - 1‖ + ‖W⁻¹ • (1 : A) - 1‖) / 2 := by
  have h : W • (1 : A) - W⁻¹ • (1 : A) = (W • (1 : A) - 1) - (W⁻¹ • (1 : A) - 1) := by abel
  rw [unitsImPart, h, norm_smul, norm_inv, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_two, inv_mul_eq_div]
  gcongr
  exact norm_sub_le _ _

variable [Fintype ι]

/-- **The current** (T. Bałaban, CMP 109 (1987), (1.8)), `J = D_U^{ξ *} ξ⁻² π Im ∂U`: at the
link `⟨x, μ⟩`, `ξ⁻³ ∑_{ν, ±} π (Im W^±_ν)`, with `π = proj` the projection onto `𝔤^c`, `W^±_ν`
the holonomies of the plaquettes through the link, each read from `x` along `⟨x, μ⟩` first, and
`Im W = (W - W⁻¹) / 2i` (`unitsImPart`). The configuration takes values in a group `Γ` acting on
`A` by left multiplication: the unitary group (`current_unitary`, `Im W = (W - W⋆) / 2i`), or
the units `Aˣ`, on which it is the holomorphic continuation of the current to `G^c`-valued
configurations (`current_toUnits`, `analyticAt_current_expField`). This reads `D_U^ξ` (CMP 99a
(1.1)–(1.2), CMP 102b (2)) as `ξ⁻¹` times the right-trivialised linearisation of the plaquette
holonomies, whose adjoint transports each plaquette loop back to start along the link. It is the
gradient of the Wilson action for the trace pairing
(`hasDerivAt_plaquetteAction_twistField_current`, `CurrentGradient.lean`; at a general complex
increment `fderiv_wilsonActionC_apply`). The terms with `ν = μ` vanish. -/
noncomputable def current {Γ : Type*} [Group Γ] [MulAction Γ A] (proj : A →L[ℂ] A) (ξ : ℝ)
    (U : LatticeLink X ι → Γ) (l : LatticeLink X ι) : A :=
  (ξ ^ 3)⁻¹ • ∑ ν, ∑ b : Bool,
    proj (unitsImPart (pathHolonomy e U l.site (stapleWord l.dir ν b)))

variable {e} (proj : A →L[ℂ] A) (ξ : ℝ)

/-- **The current of a unitary configuration**, `Im W = (W - W⋆) / 2i`. -/
theorem current_unitary (U : LatticeLink X ι → unitary A) (l : LatticeLink X ι) :
    current e proj ξ U l = (ξ ^ 3)⁻¹ • ∑ ν, ∑ b : Bool,
      proj (ℑ ((pathHolonomy e U l.site (stapleWord l.dir ν b) : unitary A) : A) : A) := by
  simp only [current, unitsImPart_unitary]

/-- **The current reads the configuration through `W ↦ W • 1`**: it is invariant under a hom `φ`
with `φ g • 1 = g • 1`; on unitary configurations the holomorphic current is the current. -/
theorem current_map {Γ Γ' F : Type*} [Group Γ] [MulAction Γ A] [Group Γ'] [MulAction Γ' A]
    [FunLike F Γ Γ'] [MonoidHomClass F Γ Γ'] (φ : F) (hφ : ∀ g, φ g • (1 : A) = g • (1 : A))
    (U : LatticeLink X ι → Γ) : current e proj ξ (φ ∘ U) = current e proj ξ U := by
  funext l
  simp only [current, ← map_pathHolonomy (φ := φ), unitsImPart_map φ hφ]

/-- The current of the flat field vanishes. -/
@[simp]
theorem current_one {Γ : Type*} [Group Γ] [MulAction Γ A] (l : LatticeLink X ι) :
    current e proj ξ (1 : LatticeLink X ι → Γ) l = 0 := by
  have hp (x : X) (w : List (ι × Bool)) :
      pathHolonomy e (1 : LatticeLink X ι → Γ) x w = 1 := by
    induction w generalizing x with
    | nil => rfl
    | cons s w ih =>
      rw [pathHolonomy_cons, ih]
      obtain ⟨μ, _ | _⟩ := s <;> simp [stepTransport]
  simp [current, unitsImPart, hp]

/-- **On unitary configurations the holomorphic current is the current.** -/
theorem current_toUnits (U : LatticeLink X ι → unitary A) :
    current e proj ξ (Unitary.toUnits ∘ U) = current e proj ξ U :=
  current_map proj ξ Unitary.toUnits (fun g ↦ by
    rw [Units.smul_def, Submonoid.smul_def, Unitary.val_toUnits_apply]) U

/-- **Gauge covariance of the current**: for a projection `proj` commuting with the conjugation
`a ↦ (g • 1) a (g⁻¹ • 1)`, `J(U^u) = R(u) J(U)` at the start of every link, the action (1.10). -/
theorem current_gaugeTransform_smul {Γ : Type*} [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A]
    (hproj : ∀ (g : Γ) (a : A),
      proj (g • (1 : A) * a * (g⁻¹ • (1 : A))) = g • (1 : A) * proj a * (g⁻¹ • (1 : A)))
    (u : X → Γ) (U : LatticeLink X ι → Γ) (l : LatticeLink X ι) :
    current e proj ξ (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) l =
      u l.site • (1 : A) * current e proj ξ U l * ((u l.site)⁻¹ • (1 : A)) := by
  simp only [current, pathHolonomy_gaugeTransform, pathEnd_stapleWord, unitsImPart_conj, hproj,
    mul_smul_comm (ξ ^ 3)⁻¹, smul_mul_assoc (ξ ^ 3)⁻¹, Finset.mul_sum, Finset.sum_mul]

/-- **Gauge covariance of the current** at a unitary configuration: for a projection `proj`
commuting with the adjoint action, `J(U^u) = R(u) J(U)`,
`(R(u) J)(⟨x, μ⟩) = u(x) J(⟨x, μ⟩) u(x)⋆`, the action (1.10). -/
theorem current_gaugeTransform
    (hproj : ∀ (v : unitary A) (a : A), proj ((v : A) * a * star (v : A)) =
      v * proj a * star (v : A))
    (u : X → unitary A) (U : LatticeLink X ι → unitary A) (l : LatticeLink X ι) :
    current e proj ξ (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) l =
      (u l.site : A) * current e proj ξ U l * star (u l.site : A) := by
  have h (v : unitary A) : v • (1 : A) = v ∧ v⁻¹ • (1 : A) = star (v : A) := by
    rw [Submonoid.smul_def, Submonoid.smul_def, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← Unitary.star_eq_inv, Unitary.coe_star]
    exact ⟨rfl, rfl⟩
  have := current_gaugeTransform_smul (e := e) proj ξ (fun v a ↦ by
    rw [(h v).1, (h v).2]; exact hproj v a) u U l
  rwa [(h _).1, (h _).2] at this

/-- The norm of the current is gauge invariant. -/
theorem norm_current_gaugeTransform
    (hproj : ∀ (v : unitary A) (a : A), proj ((v : A) * a * star (v : A)) =
      v * proj a * star (v : A))
    (u : X → unitary A) (U : LatticeLink X ι → unitary A) (l : LatticeLink X ι) :
    ‖current e proj ξ (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) l‖ =
      ‖current e proj ξ U l‖ := by
  rw [current_gaugeTransform proj ξ hproj, mul_assoc, CStarRing.norm_coe_unitary_mul,
    ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary]

/-- The current is a continuous function of the field. -/
theorem continuous_current (l : LatticeLink X ι) :
    Continuous fun U : LatticeLink X ι → unitary A ↦ current e proj ξ U l := by
  simp only [current_unitary]
  refine continuous_const.smul (continuous_finsetSum _ fun ν _ ↦
    continuous_finsetSum _ fun b _ ↦ proj.continuous.comp ?_)
  simp only [imaginaryPart_apply_coe]
  have h := continuous_subtype_val.comp (continuous_pathHolonomy (e := e) (G := unitary A)
    l.site (stapleWord l.dir ν b))
  exact (continuous_const.smul (continuous_const.smul (h.sub h.star)))

end Current

/-! ### The small-field set -/

section SmallField

variable [AddCommGroup X] [Fintype ι] [LinearOrder ι] [CStarAlgebra A] (e : ι → X)
  (proj : A →L[ℂ] A)

/-- **The small-field set** (T. Bałaban, CMP 109 (1987), (1.2)) `U_k(ε₀)` at spacing `η`: the
fields with every plaquette holonomy within `ε₀ η²` of `1` and current `‖J‖ < ε₀`. -/
def smallFieldSet (ε₀ η : ℝ) : Set (LatticeLink X ι → unitary A) :=
  {U | (∀ p : LatticePlaquette X ι, ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ <
    ε₀ * η ^ 2) ∧ ∀ l, ‖current e proj η U l‖ < ε₀}

variable {e proj}

theorem smallFieldSet_subset_smallPlaquetteSet (ε₀ η : ℝ) :
    smallFieldSet e proj ε₀ η ⊆ smallPlaquetteSet e (ε₀ * η ^ 2) :=
  fun _ hU ↦ hU.1

theorem smallFieldSet_mono {ε₀ ε₀' : ℝ} (h : ε₀ ≤ ε₀') (η : ℝ) :
    smallFieldSet e proj ε₀ η ⊆ smallFieldSet e proj ε₀' η :=
  fun _ hU ↦ ⟨fun p ↦ (hU.1 p).trans_le (by gcongr), fun l ↦ (hU.2 l).trans_le h⟩

/-- **The small-field set is gauge invariant**, for a projection commuting with the adjoint
action. -/
theorem gaugeTransform_mem_smallFieldSet_iff
    (hproj : ∀ (v : unitary A) (a : A), proj ((v : A) * a * star (v : A)) =
      v * proj a * star (v : A)) {ε₀ η : ℝ} (u : X → unitary A) (U : LatticeLink X ι → unitary A) :
    gaugeTransform LatticeLink.site (LatticeLink.target e) u U ∈ smallFieldSet e proj ε₀ η ↔
      U ∈ smallFieldSet e proj ε₀ η := by
  have h := gaugeTransform_mem_smallPlaquetteSet_iff (e := e) (ε := ε₀ * η ^ 2) u U
  simp only [smallFieldSet, smallPlaquetteSet, Set.mem_ofPred_eq] at h ⊢
  simp only [norm_current_gaugeTransform proj η hproj, h]

/-- On a finite lattice the small-field set is open. -/
theorem isOpen_smallFieldSet [Finite X] (ε₀ η : ℝ) : IsOpen (smallFieldSet e proj ε₀ η) := by
  have h₁ : IsOpen (smallPlaquetteSet (A := A) e (ε₀ * η ^ 2)) := isOpen_smallPlaquetteSet e _
  have h₂ : IsOpen {U : LatticeLink X ι → unitary A | ∀ l, ‖current e proj η U l‖ < ε₀} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun l ↦
      isOpen_lt (continuous_current proj η l).norm continuous_const
  exact h₁.inter h₂

/-- **The flat field is small**: for `0 < ε₀` and `0 < η` the field `1` lies in the small-field
set. -/
theorem one_mem_smallFieldSet (e : ι → X) (proj : A →L[ℂ] A) {ε₀ η : ℝ} (hε₀ : 0 < ε₀)
    (hη : 0 < η) :
    (1 : LatticeLink X ι → unitary A) ∈ smallFieldSet e proj ε₀ η := by
  refine ⟨fun q ↦ ?_, fun l ↦ ?_⟩
  · simp only [plaquetteHolonomy, squareHolonomy, Pi.one_apply, mul_one, inv_one,
      OneMemClass.coe_one, sub_self, norm_zero]
    positivity
  · simp [hε₀]

end SmallField

/-! ### The layers of links and plaquettes -/

section Layers

variable [DecidableEq X] [Add X] {k : ℕ} {Ω : ℕ → Finset X}

/-- **The layer of a link** (CMP 99 (1985) 75, (1.9); CMP 102b (1985) (2)): the larger layer of
its end points. With Bałaban's convention that a set of sites is the set of the bonds with an end
point in it, a link lies in `Ω_j` iff `j` is at most its layer (`le_linkLayer_iff`). -/
def linkLayer (e : ι → X) (k : ℕ) (Ω : ℕ → Finset X) (l : LatticeLink X ι) : ℕ :=
  max (Multiscale.layer k Ω l.site) (Multiscale.layer k Ω (l.site + e l.dir))

/-- **The layer of a plaquette** (CMP 99 (1985) 75, (1.7); CMP 102b (1985) (2)): the largest
layer of its corners. A plaquette lies in `Ω_j` (has a corner in `Ω_j`) iff `j` is at most its
layer (`le_plaquetteLayer_iff`). -/
def plaquetteLayer [LT ι] (e : ι → X) (k : ℕ) (Ω : ℕ → Finset X) (p : LatticePlaquette X ι) :
    ℕ :=
  max (max (Multiscale.layer k Ω p.site) (Multiscale.layer k Ω (p.site + e p.dir1)))
    (max (Multiscale.layer k Ω (p.site + e p.dir2))
      (Multiscale.layer k Ω (p.site + e p.dir1 + e p.dir2)))

theorem linkLayer_le (e : ι → X) (k : ℕ) (Ω : ℕ → Finset X) (l : LatticeLink X ι) :
    linkLayer e k Ω l ≤ k :=
  max_le (Multiscale.layer_le k Ω _) (Multiscale.layer_le k Ω _)

theorem plaquetteLayer_le [LT ι] (e : ι → X) (k : ℕ) (Ω : ℕ → Finset X)
    (p : LatticePlaquette X ι) : plaquetteLayer e k Ω p ≤ k :=
  max_le (max_le (Multiscale.layer_le k Ω _) (Multiscale.layer_le k Ω _))
    (max_le (Multiscale.layer_le k Ω _) (Multiscale.layer_le k Ω _))

/-- **A link with an end point in `Ω_j`, `j ≤ k`, has layer at least `j`.** -/
theorem le_linkLayer_of_mem (e : ι → X) {j : ℕ} (hjk : j ≤ k) {l : LatticeLink X ι}
    (h : l.site ∈ Ω j ∨ l.site + e l.dir ∈ Ω j) : j ≤ linkLayer e k Ω l := by
  rcases h with h | h
  · exact le_max_of_le_left (Nat.le_findGreatest hjk h)
  · exact le_max_of_le_right (Nat.le_findGreatest hjk h)

/-- **A plaquette with a corner in `Ω_j`, `j ≤ k`, has layer at least `j`.** -/
theorem le_plaquetteLayer_of_mem [LT ι] (e : ι → X) {j : ℕ} (hjk : j ≤ k)
    {p : LatticePlaquette X ι}
    (h : p.site ∈ Ω j ∨ p.site + e p.dir1 ∈ Ω j ∨ p.site + e p.dir2 ∈ Ω j ∨
      p.site + e p.dir1 + e p.dir2 ∈ Ω j) : j ≤ plaquetteLayer e k Ω p := by
  simp only [plaquetteLayer, le_max_iff]
  rcases h with h | h | h | h
  · exact Or.inl (Or.inl (Nat.le_findGreatest hjk h))
  · exact Or.inl (Or.inr (Nat.le_findGreatest hjk h))
  · exact Or.inr (Or.inl (Nat.le_findGreatest hjk h))
  · exact Or.inr (Or.inr (Nat.le_findGreatest hjk h))

/-- **A link of positive layer has an end point in the domain of its layer.** -/
theorem mem_of_linkLayer_ne_zero (e : ι → X) {l : LatticeLink X ι} (h : linkLayer e k Ω l ≠ 0) :
    l.site ∈ Ω (linkLayer e k Ω l) ∨ l.site + e l.dir ∈ Ω (linkLayer e k Ω l) := by
  unfold linkLayer at h ⊢
  rcases max_choice (Multiscale.layer k Ω l.site) (Multiscale.layer k Ω (l.site + e l.dir))
    with h' | h' <;> rw [h'] at h ⊢
  · exact Or.inl (Nat.findGreatest_of_ne_zero rfl h)
  · exact Or.inr (Nat.findGreatest_of_ne_zero rfl h)

/-- **A plaquette of positive layer has a corner in the domain of its layer.** -/
theorem mem_of_plaquetteLayer_ne_zero [LT ι] (e : ι → X) {p : LatticePlaquette X ι}
    (h : plaquetteLayer e k Ω p ≠ 0) :
    p.site ∈ Ω (plaquetteLayer e k Ω p) ∨ p.site + e p.dir1 ∈ Ω (plaquetteLayer e k Ω p) ∨
      p.site + e p.dir2 ∈ Ω (plaquetteLayer e k Ω p) ∨
      p.site + e p.dir1 + e p.dir2 ∈ Ω (plaquetteLayer e k Ω p) := by
  unfold plaquetteLayer at h ⊢
  rcases max_choice (max (Multiscale.layer k Ω p.site) (Multiscale.layer k Ω (p.site + e p.dir1)))
    (max (Multiscale.layer k Ω (p.site + e p.dir2))
      (Multiscale.layer k Ω (p.site + e p.dir1 + e p.dir2))) with h' | h' <;> rw [h'] at h ⊢
  · rcases max_choice (Multiscale.layer k Ω p.site) (Multiscale.layer k Ω (p.site + e p.dir1))
      with h'' | h'' <;> rw [h''] at h ⊢
    · exact Or.inl (Nat.findGreatest_of_ne_zero rfl h)
    · exact Or.inr (Or.inl (Nat.findGreatest_of_ne_zero rfl h))
  · rcases max_choice (Multiscale.layer k Ω (p.site + e p.dir2))
      (Multiscale.layer k Ω (p.site + e p.dir1 + e p.dir2)) with h'' | h'' <;> rw [h''] at h ⊢
    · exact Or.inr (Or.inr (Or.inl (Nat.findGreatest_of_ne_zero rfl h)))
    · exact Or.inr (Or.inr (Or.inr (Nat.findGreatest_of_ne_zero rfl h)))

/-- **A link lies in `Ω_j` iff `j` is at most its layer**, for nested domains and `1 ≤ j ≤ k`. -/
theorem le_linkLayer_iff (e : ι → X) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) {j : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) (l : LatticeLink X ι) :
    j ≤ linkLayer e k Ω l ↔ l.site ∈ Ω j ∨ l.site + e l.dir ∈ Ω j := by
  rw [linkLayer, le_max_iff, Multiscale.mem_iff_le_layer hΩ hj hjk,
    Multiscale.mem_iff_le_layer hΩ hj hjk]

/-- **A plaquette lies in `Ω_j` iff `j` is at most its layer**, for nested domains and
`1 ≤ j ≤ k`. -/
theorem le_plaquetteLayer_iff [LT ι] (e : ι → X) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    {j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (p : LatticePlaquette X ι) :
    j ≤ plaquetteLayer e k Ω p ↔ p.site ∈ Ω j ∨ p.site + e p.dir1 ∈ Ω j ∨
      p.site + e p.dir2 ∈ Ω j ∨ p.site + e p.dir1 + e p.dir2 ∈ Ω j := by
  simp only [plaquetteLayer, le_max_iff, Multiscale.mem_iff_le_layer hΩ hj hjk, or_assoc]

omit [Add X] in
theorem layer_univ_eq [Fintype X] (k : ℕ) (x : X) :
    Multiscale.layer k (fun _ ↦ (Finset.univ : Finset X)) x = k :=
  Nat.findGreatest_eq (P := fun j ↦ x ∈ (fun _ ↦ (Finset.univ : Finset X)) j) (Finset.mem_univ x)

@[simp]
theorem linkLayer_univ [Fintype X] (e : ι → X) (k : ℕ) (l : LatticeLink X ι) :
    linkLayer e k (fun _ ↦ (Finset.univ : Finset X)) l = k := by
  simp [linkLayer, layer_univ_eq]

@[simp]
theorem plaquetteLayer_univ [LT ι] [Fintype X] (e : ι → X) (k : ℕ) (p : LatticePlaquette X ι) :
    plaquetteLayer e k (fun _ ↦ (Finset.univ : Finset X)) p = k := by
  simp [plaquetteLayer, layer_univ_eq]

omit [Add X] in
/-- **One more step moves only `Ω_{k+1}`**: for `Ω_{k+1} ⊆ Ω_k`, the layer after `k + 1` steps
is the layer after `k` steps, or it is `k + 1` and the layer after `k` steps is `k`. -/
theorem layer_succ_eq_or (hΩ : Ω (k + 1) ⊆ Ω k) (x : X) :
    Multiscale.layer (k + 1) Ω x = Multiscale.layer k Ω x ∨
      Multiscale.layer (k + 1) Ω x = k + 1 ∧ Multiscale.layer k Ω x = k := by
  unfold Multiscale.layer
  rw [Nat.findGreatest_succ]
  split_ifs with h
  · exact Or.inr ⟨rfl, Nat.findGreatest_eq (hΩ h)⟩
  · exact Or.inl rfl

/-- **One more step moves only the links meeting `Ω_{k+1}`** (`layer_succ_eq_or`). -/
theorem linkLayer_succ_eq_or (e : ι → X) (hΩ : Ω (k + 1) ⊆ Ω k) (l : LatticeLink X ι) :
    linkLayer e (k + 1) Ω l = linkLayer e k Ω l ∨
      linkLayer e (k + 1) Ω l = k + 1 ∧ linkLayer e k Ω l = k := by
  have h₁ := layer_succ_eq_or hΩ l.site
  have h₂ := layer_succ_eq_or hΩ (l.site + e l.dir)
  have h₃ := Multiscale.layer_le k Ω l.site
  have h₄ := Multiscale.layer_le k Ω (l.site + e l.dir)
  simp only [linkLayer]
  omega

/-- **One more step moves only the plaquettes meeting `Ω_{k+1}`** (`layer_succ_eq_or`). -/
theorem plaquetteLayer_succ_eq_or [LT ι] (e : ι → X) (hΩ : Ω (k + 1) ⊆ Ω k)
    (p : LatticePlaquette X ι) :
    plaquetteLayer e (k + 1) Ω p = plaquetteLayer e k Ω p ∨
      plaquetteLayer e (k + 1) Ω p = k + 1 ∧ plaquetteLayer e k Ω p = k := by
  have h₁ := layer_succ_eq_or hΩ p.site
  have h₂ := layer_succ_eq_or hΩ (p.site + e p.dir1)
  have h₃ := layer_succ_eq_or hΩ (p.site + e p.dir2)
  have h₄ := layer_succ_eq_or hΩ (p.site + e p.dir1 + e p.dir2)
  have h₅ := Multiscale.layer_le k Ω p.site
  have h₆ := Multiscale.layer_le k Ω (p.site + e p.dir1)
  have h₇ := Multiscale.layer_le k Ω (p.site + e p.dir2)
  have h₈ := Multiscale.layer_le k Ω (p.site + e p.dir1 + e p.dir2)
  simp only [plaquetteLayer]
  omega

end Layers

/-! ### The spacing of a level -/

section Spacing

variable [AddCommGroup X] [Fintype ι] [CStarAlgebra A] {L : ℕ}

/-- The spacing `ξ_j = L^{-j}` of the fine lattice in the units of level `j`. -/
noncomputable def levelSpacing (L j : ℕ) : ℝ :=
  ((L : ℝ) ^ j)⁻¹

theorem levelSpacing_pos (hL : 0 < L) (j : ℕ) : 0 < levelSpacing L j := by
  unfold levelSpacing
  positivity

theorem levelSpacing_nonneg (L j : ℕ) : 0 ≤ levelSpacing L j := by
  unfold levelSpacing
  positivity

/-- **The spacing decreases along the layers.** -/
theorem levelSpacing_anti (hL : 1 ≤ L) {a b : ℕ} (h : a ≤ b) :
    levelSpacing L b ≤ levelSpacing L a := by
  unfold levelSpacing
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  exact inv_anti₀ (pow_pos (by linarith) a) (pow_le_pow_right₀ hL' h)

/-- **The thresholds of CMP 102b (2) are non-increasing in the layer**: for `L ≥ 1` and
`ε₀ ≥ 0`, `j ↦ ε₀ L^{-nj}` is antitone (the witnesses of the hypotheses of
`mem_domainRegularSet_iff` at a constant sequence: `n = 2` for the plaquettes, `n = 3` for the
links). -/
theorem antitone_const_mul_levelSpacing_pow (hL : 1 ≤ L) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (n : ℕ) :
    Antitone fun j ↦ ε₀ * levelSpacing L j ^ n := fun _ _ h ↦ by
  have hL0 : 0 < L := hL
  dsimp only
  gcongr
  · exact (levelSpacing_pos hL0 _).le
  · exact levelSpacing_anti hL h

/-- **The current is smaller at a coarser spacing**: `‖J_{ξ'}‖ ≤ ‖J_ξ‖` for `0 < ξ ≤ ξ'` (the
current is `ξ⁻³` times a sum of plaquette terms). -/
theorem norm_current_le_of_le (e : ι → X) (proj : A →L[ℂ] A) {ξ ξ' : ℝ} (hξ : 0 < ξ)
    (h : ξ ≤ ξ') (U : LatticeLink X ι → unitary A) (l : LatticeLink X ι) :
    ‖current e proj ξ' U l‖ ≤ ‖current e proj ξ U l‖ := by
  simp only [current, norm_smul, norm_inv, norm_pow, Real.norm_eq_abs, abs_of_pos hξ,
    abs_of_pos (hξ.trans_le h)]
  gcongr

/-- **The current at a spacing `ξ > 0` is `ξ⁻³` times the current at the unit spacing**:
`|J_ξ| < α` iff `|J_1| < α ξ³`. -/
theorem norm_current_lt_iff (e : ι → X) (proj : A →L[ℂ] A) {ξ : ℝ} (hξ : 0 < ξ) (α : ℝ)
    (U : LatticeLink X ι → unitary A) (l : LatticeLink X ι) :
    ‖current e proj ξ U l‖ < α ↔ ‖current e proj 1 U l‖ < α * ξ ^ 3 := by
  simp only [current, one_pow, inv_one, one_smul, norm_smul, norm_inv, norm_pow,
    Real.norm_eq_abs, abs_of_pos hξ]
  rw [inv_mul_lt_iff₀ (pow_pos hξ 3), mul_comm]

/-- **The current bound at the layer spacing at any spacing**: the current scales as `ξ⁻³`, so
`|J_1| < α₀ L^{-3j}` (`|J_{L^{-j}}| < α₀`, `norm_current_lt_iff`) iff `|J_η| < α₀ (L^j η)⁻³`
(CMP 99 (1985) 75, (1.9), at the spacing `η`). -/
theorem norm_current_levelSpacing_lt_iff (hL : 0 < L) (e : ι → X) (proj : A →L[ℂ] A) {η : ℝ}
    (hη : 0 < η) (α₀ : ℝ) (j : ℕ) (U : LatticeLink X ι → unitary A) (l : LatticeLink X ι) :
    ‖current e proj 1 U l‖ < α₀ * levelSpacing L j ^ 3 ↔
      ‖current e proj η U l‖ < α₀ * ((L : ℝ) ^ j * η)⁻¹ ^ 3 := by
  have hq : (0 : ℝ) < (L : ℝ) ^ j := by positivity
  rw [norm_current_lt_iff e proj hη, levelSpacing]
  have h : α₀ * ((L : ℝ) ^ j * η)⁻¹ ^ 3 * η ^ 3 = α₀ * ((L : ℝ) ^ j)⁻¹ ^ 3 := by
    field_simp
  rw [h]

/-- **One level finer, the current is `L³` times larger**: `‖J_{L^{-(j+1)}}‖ = L³ ‖J_{L^{-j}}‖`
(the current is `ξ⁻³` times a sum of plaquette terms). -/
theorem norm_current_levelSpacing_succ (e : ι → X) (proj : A →L[ℂ] A) (j : ℕ)
    (U : LatticeLink X ι → unitary A) (l : LatticeLink X ι) :
    ‖current e proj (levelSpacing L (j + 1)) U l‖ =
      (L : ℝ) ^ 3 * ‖current e proj (levelSpacing L j) U l‖ := by
  simp only [current, norm_smul, levelSpacing, inv_pow, inv_inv, norm_pow, Real.norm_natCast]
  ring

end Spacing

/-! ### The regularity class of a domain sequence -/

section Domain

variable [AddCommGroup X] [DecidableEq X] [LinearOrder ι] [CStarAlgebra A] (e : ι → X)

/-- **The regularity class of a domain sequence** `𝔘_k({Ω_j})` (T. Bałaban, CMP 99 (1985), 75,
(1.7)–(1.9), p. 77; CMP 102b (1985), 277, (2); with the running plaquette threshold of CMP 119
(1988), 243, (2.17)) on a region `Y`, at the block factor `L`, the plaquette thresholds `ε`, the
link thresholds `εl` and the link observable `S` (read at the unit spacing): after `k` steps,
`|U(∂p) - 1| < ε_j L^{-2j}` on the plaquettes `p` meeting `Y` (a corner in `Y`,
`LatticePlaquette.Meets`) and `|S(U)(b)| < εl_j L^{-3j}` on the links `b` meeting `Y` (an end
point in `Y`), `j` the layer of the plaquette (`plaquetteLayer`, the largest layer of its
corners) or of the link (`linkLayer`). The link observable is the current `J` of CMP 109 (1.8)
(`current e proj 1`; CMP 109, CMP 119), where the link bound is `|J_{L^{-j}}(U)(b)| < εl_j`
(`norm_current_lt_iff`), or Bałaban's `D⋆ ∂U` (`plaquetteDivergence e 1`; CMP 99 (1.9),
CMP 102b (2)); the two classes are compared in `mem_domainRegularSet_of_plaquetteDivergence`
and `norm_plaquetteDivergence_lt_of_mem_domainRegularSet`. CMP 99's `𝔘_k({Ω_j}, α₀)` is the
constant pair `(fun _ ↦ α₀, fun _ ↦ α₀)`, and its form "for every `j ≤ k`, on the plaquettes and
links of `Ω_j`" (a corner, an end point in `Ω_j`, p. 77) is `mem_domainRegularSet_iff`, for
thresholds with `ε_j L^{-2j}` and `εl_j L^{-3j}` non-increasing. At `Y = Ω_0` the region guard
is the printed form of CMP 102b (2); at `j = 0` it reads plaquettes with one corner in `Ω_0`
whose far links are not links of `Ω_0`, through the links of a configuration on the whole torus:
CMP 99a p. 77 defines `𝔘_k({Ω_j})` as "a set of all gauge field configurations U on T_η", so
nothing in (1.7) is undefined (Divergences DUP-𝔘; the silent side is CMP 102b (7) at `j = 0`).
CMP 119 (2.17) restricts the plaquettes of the level `j` by `ε_j = g_j p₀(g_j)`
(`smallFieldThreshold`), the links keeping CMP 102b's `ε₀`. On a region it is the constraint of
the local background `U_{k,□}` of CMP 119 (2.16); it shrinks as the region grows
(`domainRegularSet_anti`). -/
def domainRegularSet (S : (LatticeLink X ι → unitary A) → LatticeLink X ι → A) (L : ℕ)
    (ε εl : ℕ → ℝ) (Ω : ℕ → Finset X) (k : ℕ) (Y : Set X) : Set (LatticeLink X ι → unitary A) :=
  {U | (∀ p : LatticePlaquette X ι, p.Meets e Y →
      ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ <
        ε (plaquetteLayer e k Ω p) * levelSpacing L (plaquetteLayer e k Ω p) ^ 2) ∧
    ∀ l : LatticeLink X ι, l.Meets e Y →
      ‖S U l‖ < εl (linkLayer e k Ω l) * levelSpacing L (linkLayer e k Ω l) ^ 3}

/-- **The regularity class is gauge invariant** (CMP 99 (1985), 75, p. 77, through (1.11)), for a
link observable of gauge invariant norm (the current, for a projection commuting with the adjoint
action: `norm_current_gaugeTransform`). -/
theorem gaugeTransform_mem_domainRegularSet_iff
    {S : (LatticeLink X ι → unitary A) → LatticeLink X ι → A}
    (hS : ∀ (u : X → unitary A) (U : LatticeLink X ι → unitary A) (l : LatticeLink X ι),
      ‖S (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) l‖ = ‖S U l‖)
    {L : ℕ} {ε εl : ℕ → ℝ} {Ω : ℕ → Finset X} {k : ℕ} {Y : Set X}
    (u : X → unitary A) (U : LatticeLink X ι → unitary A) :
    gaugeTransform LatticeLink.site (LatticeLink.target e) u U ∈
        domainRegularSet e S L ε εl Ω k Y ↔ U ∈ domainRegularSet e S L ε εl Ω k Y := by
  have hp (p : LatticePlaquette X ι) :
      ‖((plaquetteHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) p :
        unitary A) : A) - 1‖ = ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ := by
    exact norm_plaquetteHolonomy_gaugeTransform_sub_one u U p
  simp only [domainRegularSet, Set.mem_ofPred_eq, hp, hS]

/-- **The flat field is in the regularity class** at positive thresholds, for a link observable
vanishing at the flat field (the current: `current_one`). -/
theorem one_mem_domainRegularSet {S : (LatticeLink X ι → unitary A) → LatticeLink X ι → A}
    (hS : ∀ l, S 1 l = 0) {L : ℕ} (hL : 0 < L) {ε εl : ℕ → ℝ} (Ω : ℕ → Finset X) (k : ℕ)
    (Y : Set X) (hε : ∀ j ≤ k, 0 < ε j) (hεl : ∀ j ≤ k, 0 < εl j) :
    (1 : LatticeLink X ι → unitary A) ∈ domainRegularSet e S L ε εl Ω k Y :=
  ⟨fun p _ ↦ by
      simp only [plaquetteHolonomy, squareHolonomy, Pi.one_apply, mul_one, inv_one,
        OneMemClass.coe_one, sub_self, norm_zero]
      exact mul_pos (hε _ (plaquetteLayer_le e k Ω p)) (pow_pos (levelSpacing_pos hL _) 2),
    fun l _ ↦ by
      rw [hS, norm_zero]
      exact mul_pos (hεl _ (linkLayer_le e k Ω l)) (pow_pos (levelSpacing_pos hL _) 3)⟩

variable {e}

/-- **The regularity class shrinks as the region grows.** -/
theorem domainRegularSet_anti {S : (LatticeLink X ι → unitary A) → LatticeLink X ι → A} {L : ℕ}
    {ε εl : ℕ → ℝ} {Ω : ℕ → Finset X} {k : ℕ} {Y Y' : Set X} (h : Y ⊆ Y') :
    domainRegularSet e S L ε εl Ω k Y' ⊆ domainRegularSet e S L ε εl Ω k Y :=
  fun _ hU ↦ ⟨fun p hp ↦ hU.1 p (hp.mono h), fun l hl ↦ hU.2 l (hl.mono h)⟩

/-- **The regularity class grows with the thresholds.** -/
theorem domainRegularSet_mono {S : (LatticeLink X ι → unitary A) → LatticeLink X ι → A} {L : ℕ}
    {ε εl ε' εl' : ℕ → ℝ} {Ω : ℕ → Finset X} {k : ℕ} (hε : ∀ j, ε j ≤ ε' j)
    (hεl : ∀ j, εl j ≤ εl' j) (Y : Set X) :
    domainRegularSet e S L ε εl Ω k Y ⊆ domainRegularSet e S L ε' εl' Ω k Y :=
  fun _ hU ↦ ⟨fun p hp ↦ (hU.1 p hp).trans_le (mul_le_mul_of_nonneg_right (hε _) (sq_nonneg _)),
    fun l hl ↦ (hU.2 l hl).trans_le
      (mul_le_mul_of_nonneg_right (hεl _) (pow_nonneg (levelSpacing_nonneg L _) 3))⟩

/-- **The regularity class on the whole lattice, unfolded**: every plaquette and every link at
its layer. -/
theorem mem_domainRegularSet_univ {S : (LatticeLink X ι → unitary A) → LatticeLink X ι → A}
    {L : ℕ} {ε εl : ℕ → ℝ} {Ω : ℕ → Finset X} {k : ℕ} {U : LatticeLink X ι → unitary A} :
    U ∈ domainRegularSet e S L ε εl Ω k Set.univ ↔
      (∀ p : LatticePlaquette X ι, ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ <
        ε (plaquetteLayer e k Ω p) * levelSpacing L (plaquetteLayer e k Ω p) ^ 2) ∧
      ∀ l : LatticeLink X ι,
        ‖S U l‖ < εl (linkLayer e k Ω l) * levelSpacing L (linkLayer e k Ω l) ^ 3 := by
  simp [domainRegularSet, LatticePlaquette.meets_univ, LatticeLink.Meets]

/-- **Within the regularity class, another plaquette threshold is a plaquette bound alone**: if
`U` lies in the class at `(ε', εl)`, it lies in the class at `(ε, εl)` iff
`|U(∂p) - 1| < ε_j L^{-2j}` on every plaquette meeting `Y`, `j` its layer. At
`ε' = εl = fun _ ↦ ε₀` (CMP 102b (2)) and `ε_j = g_j p₀(g_j)` this is the plaquette bound of
CMP 119 (2.17). -/
theorem mem_domainRegularSet_iff_of_mem
    {S : (LatticeLink X ι → unitary A) → LatticeLink X ι → A} {L : ℕ} {ε ε' εl : ℕ → ℝ}
    {Ω : ℕ → Finset X} {k : ℕ} {Y : Set X} {U : LatticeLink X ι → unitary A}
    (hU : U ∈ domainRegularSet e S L ε' εl Ω k Y) :
    U ∈ domainRegularSet e S L ε εl Ω k Y ↔
      ∀ p : LatticePlaquette X ι, p.Meets e Y →
        ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ <
          ε (plaquetteLayer e k Ω p) * levelSpacing L (plaquetteLayer e k Ω p) ^ 2 :=
  ⟨And.left, fun h ↦ ⟨h, hU.2⟩⟩

/-- **The condition of every `Ω_j` gives the regularity class** (CMP 99 (1985) 75,
(1.7)–(1.9), p. 77): if for every `j ≤ k`, `|U(∂p) - 1| < ε_j L^{-2j}` on the plaquettes meeting
`Y` and `Ω_j` and `|S(U)(b)| < εl_j L^{-3j}` on the links meeting `Y` and `Ω_j` (all those
meeting `Y` at `j = 0`), then `U` is in the class: each plaquette and link is read at its layer
`j`, where it meets `Ω_j` (or `j = 0`). No hypothesis on the thresholds or the domains. -/
theorem mem_domainRegularSet_of_forall
    {S : (LatticeLink X ι → unitary A) → LatticeLink X ι → A} {L : ℕ} {ε εl : ℕ → ℝ}
    {Ω : ℕ → Finset X} {k : ℕ} {Y : Set X} {U : LatticeLink X ι → unitary A}
    (h : ∀ j ≤ k, (∀ p : LatticePlaquette X ι, p.Meets e Y →
        (j = 0 ∨ p.Meets e (Ω j : Set X)) →
        ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ < ε j * levelSpacing L j ^ 2) ∧
      ∀ l : LatticeLink X ι, l.Meets e Y → (j = 0 ∨ l.Meets e (Ω j : Set X)) →
        ‖S U l‖ < εl j * levelSpacing L j ^ 3) :
    U ∈ domainRegularSet e S L ε εl Ω k Y := by
  refine ⟨fun p hpY ↦ (h _ (plaquetteLayer_le e k Ω p)).1 p hpY ?_,
    fun l hlY ↦ (h _ (linkLayer_le e k Ω l)).2 l hlY ?_⟩
  · by_cases h0 : plaquetteLayer e k Ω p = 0
    · exact Or.inl h0
    · exact Or.inr (mem_of_plaquetteLayer_ne_zero e h0)
  · by_cases h0 : linkLayer e k Ω l = 0
    · exact Or.inl h0
    · exact Or.inr (mem_of_linkLayer_ne_zero e h0)

/-- **The regularity class is the condition of every `Ω_j`** (CMP 99 (1985) 75, (1.7)–(1.9),
p. 77; CMP 102b (1985) (2)): for thresholds with `ε_j L^{-2j}` and `εl_j L^{-3j}`
non-increasing in `j ≤ k` (constant thresholds: `antitone_const_mul_levelSpacing_pow`; the
running thresholds of CMP 119 (2.17) along `k` steps of the flow:
`antitoneOn_smallFieldThreshold_mul_levelSpacing_sq`), `U` is in it iff for every `j ≤ k`,
`|U(∂p) - 1| < ε_j L^{-2j}` on the plaquettes meeting `Y` and `Ω_j` (a corner in `Ω_j`,
`LatticePlaquette.Meets`) and `|S(U)(b)| < εl_j L^{-3j}` on the links meeting `Y` and `Ω_j`
(every plaquette and link meeting `Y` at `j = 0`). The binding `j` is the layer; no nesting of
the domains is used. At the evaluation set of CMP 119 (2.17), `(fun j ↦ g_j p₀(g_j), fun _ ↦ ε₀)`,
the plaquette hypothesis is `g_{j+1} p₀(g_{j+1}) ≤ L² g_j p₀(g_j)`, a condition on the coupling
sequence. -/
theorem mem_domainRegularSet_iff {S : (LatticeLink X ι → unitary A) → LatticeLink X ι → A}
    {L : ℕ} {ε εl : ℕ → ℝ} {k : ℕ}
    (hεp : AntitoneOn (fun j ↦ ε j * levelSpacing L j ^ 2) (Set.Iic k))
    (hεl : AntitoneOn (fun j ↦ εl j * levelSpacing L j ^ 3) (Set.Iic k)) {Ω : ℕ → Finset X}
    {Y : Set X} (U : LatticeLink X ι → unitary A) :
    U ∈ domainRegularSet e S L ε εl Ω k Y ↔
      ∀ j ≤ k, (∀ p : LatticePlaquette X ι, p.Meets e Y →
        (j = 0 ∨ p.Meets e (Ω j : Set X)) →
        ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ < ε j * levelSpacing L j ^ 2) ∧
      ∀ l : LatticeLink X ι, l.Meets e Y → (j = 0 ∨ l.Meets e (Ω j : Set X)) →
        ‖S U l‖ < εl j * levelSpacing L j ^ 3 := by
  refine ⟨fun ⟨hp, hl⟩ j hj ↦ ⟨fun p hpY hpj ↦ ?_, fun l hlY hlj ↦ ?_⟩,
    mem_domainRegularSet_of_forall⟩
  · have hle : j ≤ plaquetteLayer e k Ω p := by
      rcases hpj with rfl | hpj
      · exact Nat.zero_le _
      · exact le_plaquetteLayer_of_mem e hj hpj
    exact (hp p hpY).trans_le
      (hεp (Set.mem_Iic.2 hj) (Set.mem_Iic.2 (plaquetteLayer_le e k Ω p)) hle)
  · have hle : j ≤ linkLayer e k Ω l := by
      rcases hlj with rfl | hlj
      · exact Nat.zero_le _
      · exact le_linkLayer_of_mem e hj hlj
    exact (hl l hlY).trans_le
      (hεl (Set.mem_Iic.2 hj) (Set.mem_Iic.2 (linkLayer_le e k Ω l)) hle)

/-- **The threshold shift of one step** (the small-field clause of CMP 102b (1985), (13), from
the form (2)): for `Ω_{k+1} ⊆ Ω_k`, a field of the class after `k` steps at the thresholds
`(ε', εl')` is in the class after `k + 1` steps at `(ε, εl)` when `ε'_j ≤ ε_j`, `εl'_j ≤ εl_j` for
`j ≤ k`, `L²ε'_k ≤ ε_{k+1}` and `L³εl'_k ≤ εl_{k+1}`. One more step moves only `Ω_{k+1}`, from the
layer `k` to the layer `k + 1` (`plaquetteLayer_succ_eq_or`, `linkLayer_succ_eq_or`): there the
plaquette threshold `ε_j L^{-2j}` shrinks by `L²` and the link threshold `εl_j L^{-3j}` by `L³`.
Constant thresholds: `domainRegularSet_const_subset_succ`. -/
theorem domainRegularSet_subset_succ {S : (LatticeLink X ι → unitary A) → LatticeLink X ι → A}
    {L : ℕ} (hL : 0 < L) {ε εl ε' εl' : ℕ → ℝ} {Ω : ℕ → Finset X} {k : ℕ}
    (hΩ : Ω (k + 1) ⊆ Ω k) (hε : ∀ j ≤ k, ε' j ≤ ε j) (hεl : ∀ j ≤ k, εl' j ≤ εl j)
    (hεk : (L : ℝ) ^ 2 * ε' k ≤ ε (k + 1)) (hεlk : (L : ℝ) ^ 3 * εl' k ≤ εl (k + 1))
    (Y : Set X) :
    domainRegularSet e S L ε' εl' Ω k Y ⊆ domainRegularSet e S L ε εl Ω (k + 1) Y := by
  have hs : levelSpacing L k = L * levelSpacing L (k + 1) := by
    have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    simp only [levelSpacing, pow_succ, mul_inv]
    field_simp
  intro U hU
  refine ⟨fun p hp ↦ ?_, fun l hl ↦ ?_⟩
  · have h := hU.1 p hp
    rcases plaquetteLayer_succ_eq_or e hΩ p with h' | ⟨ha, hb⟩
    · rw [h']
      exact h.trans_le
        (mul_le_mul_of_nonneg_right (hε _ (plaquetteLayer_le _ _ _ _)) (sq_nonneg _))
    · rw [ha]
      rw [hb] at h
      refine h.trans_le ?_
      calc ε' k * levelSpacing L k ^ 2 = (L ^ 2 * ε' k) * levelSpacing L (k + 1) ^ 2 := by
            rw [hs]; ring
        _ ≤ ε (k + 1) * levelSpacing L (k + 1) ^ 2 :=
            mul_le_mul_of_nonneg_right hεk (sq_nonneg _)
  · have h := hU.2 l hl
    have h3 (j : ℕ) : 0 ≤ levelSpacing L j ^ 3 := pow_nonneg (levelSpacing_nonneg L j) 3
    rcases linkLayer_succ_eq_or e hΩ l with h' | ⟨ha, hb⟩
    · rw [h']
      exact h.trans_le (mul_le_mul_of_nonneg_right (hεl _ (linkLayer_le _ _ _ _)) (h3 _))
    · rw [ha]
      rw [hb] at h
      refine h.trans_le ?_
      calc εl' k * levelSpacing L k ^ 3 = (L ^ 3 * εl' k) * levelSpacing L (k + 1) ^ 3 := by
            rw [hs]; ring
        _ ≤ εl (k + 1) * levelSpacing L (k + 1) ^ 3 := mul_le_mul_of_nonneg_right hεlk (h3 _)

/-- **The threshold shift of one step at a constant threshold** (the small-field clause of
CMP 102b (1985), (13), `C₁ = L³`): for `L ≥ 1`, `Ω_{k+1} ⊆ Ω_k` and `0 ≤ c`, a field of
`𝔘_k({Ω_j}, c)` on a region lies in `𝔘_{k+1}({Ω_j}, L³c)` on it
(`domainRegularSet_subset_succ`). -/
theorem domainRegularSet_const_subset_succ
    {S : (LatticeLink X ι → unitary A) → LatticeLink X ι → A} {L : ℕ} (hL : 1 ≤ L) {c : ℝ}
    (hc : 0 ≤ c) {Ω : ℕ → Finset X} {k : ℕ} (hΩ : Ω (k + 1) ⊆ Ω k) (Y : Set X) :
    domainRegularSet e S L (fun _ ↦ c) (fun _ ↦ c) Ω k Y ⊆
      domainRegularSet e S L (fun _ ↦ (L : ℝ) ^ 3 * c) (fun _ ↦ (L : ℝ) ^ 3 * c) Ω (k + 1)
        Y := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h3 : c ≤ (L : ℝ) ^ 3 * c := le_mul_of_one_le_left hc (one_le_pow₀ hL')
  refine domainRegularSet_subset_succ hL hΩ (fun _ _ ↦ h3) (fun _ _ ↦ h3) ?_ le_rfl Y
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL' (by norm_num)) hc

/-- **At the full domains the regularity class with the current is the small-field set**
(CMP 109 (1.2)) at the spacing `L^{-k}` of the last layer: every site has layer `k`, and
`|J_1| < ε₀ L^{-3k}` iff `|J_{L^{-k}}| < ε₀` (`norm_current_lt_iff`). -/
theorem domainRegularSet_univ [Fintype X] [Fintype ι] (proj : A →L[ℂ] A) {L : ℕ} (hL : 0 < L)
    (ε₀ : ℝ) (k : ℕ) :
    domainRegularSet e (current e proj 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) k
        Set.univ = smallFieldSet e proj ε₀ (levelSpacing L k) := by
  ext U
  simp [domainRegularSet, smallFieldSet, LatticePlaquette.meets_univ, LatticeLink.Meets,
    norm_current_lt_iff e proj (levelSpacing_pos hL k)]

end Domain

/-! ### Complexified configurations and their gauge transformations -/

section Pair

variable [AddCommGroup X] [CStarAlgebra A] (e : ι → X)

omit [AddCommGroup X] in
/-- The exponential of a C⋆-algebra element is a unit. -/
theorem isUnit_exp_cstar (a : A) : IsUnit (NormedSpace.exp a) :=
  NormedSpace.isUnit_exp_of_mem_ball (𝕂 := ℂ)
    ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _)

omit [AddCommGroup X] in
theorem exp_neg_mul_exp_cstar (a : A) : NormedSpace.exp (-a) * NormedSpace.exp a = 1 := by
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (Commute.neg_left (Commute.refl a))
    ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _), neg_add_cancel,
    NormedSpace.exp_zero]

omit [AddCommGroup X] in
theorem continuous_exp_cstar : Continuous (NormedSpace.exp : A → A) :=
  continuous_iff_continuousAt.2 fun x ↦ (NormedSpace.exp_analytic (𝕂 := ℂ) x).continuousAt

/-- The exponential of an element of a C⋆-algebra, as a unit. -/
noncomputable def expUnit (a : A) : Aˣ :=
  (isUnit_exp_cstar a).unit

omit [AddCommGroup X] in
@[simp]
theorem coe_expUnit (a : A) : (expUnit a : A) = NormedSpace.exp a :=
  IsUnit.unit_spec _

omit [AddCommGroup X] in
@[simp]
theorem coe_expUnit_inv (a : A) : ((expUnit a)⁻¹ : Aˣ) = NormedSpace.exp (-a) :=
  Units.inv_eq_of_mul_eq_one_left (by rw [coe_expUnit, exp_neg_mul_exp_cstar])

omit [AddCommGroup X] in
@[simp]
theorem expUnit_zero : expUnit (0 : A) = 1 :=
  Units.ext (by simp)

/-- **The gauge transformation of a pair** (CMP 109 (1.10)) of a complexified configuration `𝐔`
and a current `𝐉` by `u : X → Aˣ`: `(u₋ 𝐔 u₊⁻¹, u₋ 𝐉 u₋⁻¹)`. -/
def pairGaugeTransform (u : X → Aˣ) (P : (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)) :
    (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A) :=
  (gaugeTransform LatticeLink.site (LatticeLink.target e) u P.1,
    fun l ↦ (u l.site : A) * P.2 l * ((u l.site)⁻¹ : Aˣ))

@[simp]
theorem pairGaugeTransform_one (P : (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)) :
    pairGaugeTransform e 1 P = P := by
  ext l <;> simp [pairGaugeTransform]

/-- The gauge transformations of pairs act on the left. -/
theorem pairGaugeTransform_mul (u v : X → Aˣ)
    (P : (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)) :
    pairGaugeTransform e (u * v) P = pairGaugeTransform e u (pairGaugeTransform e v P) := by
  refine Prod.ext (gaugeTransform_mul _ _ u v P.1) (funext fun l ↦ ?_)
  simp only [pairGaugeTransform, Pi.mul_apply, Units.val_mul, mul_inv_rev, mul_assoc]

/-- The twisted configuration `𝐔 = U′ U`, `U′ = exp (i ξ A′)` (CMP 109 (1.10)–(1.13)). -/
noncomputable def twistedField (ξ : ℝ) (A' : LatticeLink X ι → A)
    (U : LatticeLink X ι → unitary A) : LatticeLink X ι → Aˣ :=
  fun l ↦ expUnit ((ξ : ℂ) • I • A' l) * Unitary.toUnits (U l)

omit [AddCommGroup X] in
@[simp]
theorem twistedField_zero (ξ : ℝ) (U : LatticeLink X ι → unitary A) :
    twistedField ξ 0 U = Unitary.toUnits ∘ U := by
  ext l
  simp [twistedField]

omit [AddCommGroup X] in
theorem continuous_twistedField (ξ : ℝ) (U : LatticeLink X ι → unitary A) :
    Continuous fun A' : LatticeLink X ι → A ↦ twistedField ξ A' U := by
  refine continuous_pi fun l ↦ Continuous.mul ?_ continuous_const
  have h : Continuous fun A' : LatticeLink X ι → A ↦ (ξ : ℂ) • I • A' l :=
    continuous_const.smul (continuous_const.smul (continuous_apply l))
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact (continuous_exp_cstar.comp h).congr fun A' ↦ (coe_expUnit _).symm
  · exact (continuous_exp_cstar.comp h.neg).congr fun A' ↦ (coe_expUnit_inv _).symm

end Pair

/-! ### The regularity conditions (i)–(iii) -/

section Regular

variable [AddCommGroup X] [Fintype ι] [LinearOrder ι] [CStarAlgebra A] (e : ι → X)
  {Γ : Type*} [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A]

/-- **The plaquette clause** of CMP 109 (1.11) and (1.14): every plaquette lying on `Ξ` has
holonomy within `c` of `1`. -/
def PlaquettesNearOne (Ξ : Set X) (c : ℝ) (V : LatticeLink X ι → Aˣ) : Prop :=
  ∀ p : LatticePlaquette X ι, p.IsOn e Ξ → ‖((plaquetteHolonomy e V p : Aˣ) : A) - 1‖ < c

/-- The lattice gradient `∇^ξ_ν Y(l) = ξ⁻¹ (Y(l + e ν) - Y(l))` of a field on the links. -/
noncomputable def latticeGrad (ξ : ℝ) (Y : LatticeLink X ι → A) (ν : ι) (l : LatticeLink X ι) :
    A :=
  ξ⁻¹ • fwdDiff (e ν) (fun x ↦ Y ⟨x, l.dir⟩) l.site

/-- The covariant gradient in the background `U`,
`∇^ξ_{U, ν} Y(l) = ξ⁻¹ (U(x, ν) Y(l + e ν) U(x, ν)⁻¹ - Y(l))`, `x = l.site`, for a background
with values in a group `Γ` acting on `A` by left multiplication (`IsScalarTower Γ A A`): the
unitary group (`covariantGrad_apply`, `U(x, ν)⁻¹ = U(x, ν)⋆`), the units `Aˣ` (the complexified
backgrounds), or a subgroup of either. The transport is Mathlib's conjugation action
(`ConjAct.smulOneHom`). -/
noncomputable def covariantGrad (ξ : ℝ) (U : LatticeLink X ι → Γ)
    (Y : LatticeLink X ι → A) (ν : ι) (l : LatticeLink X ι) : A :=
  ξ⁻¹ • CubicalCochain.covariantFwdDiff (e ν) (fun x ↦ ConjAct.smulOneHom A (U ⟨x, ν⟩))
    (fun x ↦ Y ⟨x, l.dir⟩) l.site

omit [Fintype ι] [LinearOrder ι] in
theorem latticeGrad_apply (ξ : ℝ) (Y : LatticeLink X ι → A) (ν : ι)
    (l : LatticeLink X ι) :
    latticeGrad e ξ Y ν l = ξ⁻¹ • (Y ⟨l.site + e ν, l.dir⟩ - Y l) := rfl

omit [Fintype ι] [LinearOrder ι] in
theorem covariantGrad_apply_smul (ξ : ℝ) (U : LatticeLink X ι → Γ)
    (Y : LatticeLink X ι → A) (ν : ι) (l : LatticeLink X ι) :
    covariantGrad e ξ U Y ν l = ξ⁻¹ • (ConjAct.smulOneHom A (U ⟨l.site, ν⟩) •
      Y ⟨l.site + e ν, l.dir⟩ - Y l) := rfl

omit [Fintype ι] [LinearOrder ι] in
theorem covariantGrad_apply (ξ : ℝ) (U : LatticeLink X ι → unitary A)
    (Y : LatticeLink X ι → A) (ν : ι) (l : LatticeLink X ι) :
    covariantGrad e ξ U Y ν l =
      ξ⁻¹ • ((U ⟨l.site, ν⟩ : A) * Y ⟨l.site + e ν, l.dir⟩ * star (U ⟨l.site, ν⟩ : A) - Y l) := by
  rw [covariantGrad_apply_smul, ConjAct.smulOneHom_unitary_smul]

omit [Fintype ι] [LinearOrder ι] in
theorem covariantGrad_one (ξ : ℝ) (Y : LatticeLink X ι → A) (ν : ι) (l : LatticeLink X ι) :
    covariantGrad e ξ (1 : LatticeLink X ι → Γ) Y ν l = latticeGrad e ξ Y ν l := by
  simp [covariantGrad_apply_smul, latticeGrad_apply]

omit [Fintype ι] [LinearOrder ι] in
@[simp]
theorem covariantGrad_zero (ξ : ℝ) (U : LatticeLink X ι → Γ) (ν : ι)
    (l : LatticeLink X ι) : covariantGrad e ξ U (0 : LatticeLink X ι → A) ν l = 0 := by
  simp [covariantGrad_apply_smul]

/-- **The cube gauge condition at a box policy** `B`: on every box of side at most `side` in `Ξ`
there are a `G`-valued gauge transformation `u` and a field `Y` with values in the Lie algebra of
`G` (Hermitian, `i Y ∈ Unitary.lieAlgebra G hG`) with `U^u = exp (i ξ Y)` on the links `B x₀ s`
of the box `latticeBox e x₀ s` and `|Y|, |∇^ξ Y| < b` there (on the gradient cells of those
links). Bałaban's policy is the links meeting the box (`HasCubeGauge`); YM3_main.tex II-16-12
(L37154–37157, L37162–37165) takes the inner links of the injective boxes. -/
def HasCubeGaugeOn (B : X → ℕ → LatticeLink X ι → Prop) (G : Subgroup (unitary A))
    (hG : IsClosed (G : Set (unitary A))) (Ξ : Set X) (ξ : ℝ) (side : ℕ) (b : ℝ)
    (U : LatticeLink X ι → unitary A) : Prop :=
  ∀ (x₀ : X) (s : ℕ), s ≤ side → latticeBox e x₀ s ⊆ Ξ →
    ∃ (u : X → unitary A) (Y : LatticeLink X ι → selfAdjoint A), (∀ x, u x ∈ G) ∧
      (∀ l, B x₀ s l →
        gaugeTransform LatticeLink.site (LatticeLink.target e) u U l =
          selfAdjoint.expUnitary (ξ • Y l) ∧ ‖Y l‖ < b ∧
            I • (Y l : A) ∈ Unitary.lieAlgebra G hG) ∧
      ∀ l ν, GradCellOnLinks e (B x₀ s) l ν →
        ‖latticeGrad e ξ (fun l ↦ (Y l : A)) ν l‖ < b

/-- **The cube gauge condition** (CMP 109 (1.12), in the reading of [CA] (ρ1), Def. 4.4): on
every box of side at most `side` in `Ξ` there are a `G`-valued gauge transformation `u` and a
field `Y` with values in the Lie algebra of `G` (Hermitian, `i Y ∈ Unitary.lieAlgebra G hG`) with
`U^u = exp (i ξ Y)` on the links meeting the box and `|Y|, |∇^ξ Y| < b` there
(Bałaban: boxes of side `O(1) L M` and `b = O(1) L M B α₀`): `HasCubeGaugeOn` at the links
meeting the box. -/
def HasCubeGauge (G : Subgroup (unitary A)) (hG : IsClosed (G : Set (unitary A))) (Ξ : Set X)
    (ξ : ℝ) (side : ℕ) (b : ℝ) (U : LatticeLink X ι → unitary A) : Prop :=
  HasCubeGaugeOn e (fun x₀ s l ↦ l.Meets e (latticeBox e x₀ s)) G hG Ξ ξ side b U

/-- **The twist condition** (CMP 109 (1.13)): `|A′|, |∇^ξ_U A′| < α₁` on `Ξ`. -/
def IsSmallTwist (Ξ : Set X) (ξ α₁ : ℝ) (U : LatticeLink X ι → unitary A)
    (A' : LatticeLink X ι → A) : Prop :=
  (∀ l, l.Meets e Ξ → ‖A' l‖ < α₁) ∧
    ∀ l ν, GradCellOn e Ξ l ν → ‖covariantGrad e ξ U A' ν l‖ < α₁

/-- **A decomposition of a representative** of the regularity conditions (i)–(iii) (CMP 109
(1.11)–(1.14)) on the set of sites `Ξ` at spacing `ξ`, for the closed subgroup `G` of the unitary
group with complexified Lie algebra `𝔤^c = Unitary.complexLieAlgebra G hG`: the pair `(𝐔, 𝐉)` has
`𝐔 = U′ U` on the links meeting `Ξ`, with `U` `G`-valued and `U′ = exp (i ξ A′)`, `A′`
`𝔤^c`-valued, such that
(i) `|∂U - 1| < α₀ ξ²` and the cube gauge condition (1.12) hold,
(ii) `|A′|, |∇^ξ_U A′| < α₁`,
(iii) `|∂𝐔 - 1| < α₀ ξ²` and `𝐉` is `𝔤^c`-valued with `|𝐉| < γ₀`.
The tower condition (iv) reads the same `U` (CMP 109 p. 262, "the same bounds hold for `U`"),
hence the decomposition is a notion of its own (`LargeField.balabanSet`).

The cube gauge condition is read at the box policy `B` (`HasCubeGaugeOn`); every other condition
reads the stencils whose links meet `Ξ`. Bałaban's policy is `IsRegularDecomposition`. -/
def IsRegularDecompositionOn (B : X → ℕ → LatticeLink X ι → Prop) (G : Subgroup (unitary A))
    (hG : IsClosed (G : Set (unitary A))) (Ξ : Set X) (ξ α₀ α₁ γ₀ : ℝ) (side : ℕ) (b : ℝ)
    (U : LatticeLink X ι → unitary A) (A' : LatticeLink X ι → A)
    (P : (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)) : Prop :=
  (∀ l, U l ∈ G) ∧
    (∀ l, l.Meets e Ξ → A' l ∈ Unitary.complexLieAlgebra G hG ∧ P.1 l = twistedField ξ A' U l) ∧
    (PlaquettesNearOne e Ξ (α₀ * ξ ^ 2) (Unitary.toUnits ∘ U) ∧
      HasCubeGaugeOn e B G hG Ξ ξ side b U) ∧
    IsSmallTwist e Ξ ξ α₁ U A' ∧ PlaquettesNearOne e Ξ (α₀ * ξ ^ 2) P.1 ∧
    ∀ l, l.Meets e Ξ → P.2 l ∈ Unitary.complexLieAlgebra G hG ∧ ‖P.2 l‖ < γ₀

/-- **A decomposition of a representative** of the regularity conditions (i)–(iii) (CMP 109
(1.11)–(1.14)) in Bałaban's reading: `IsRegularDecompositionOn` with the cube gauge on the links
meeting each box (`HasCubeGauge`). -/
def IsRegularDecomposition (G : Subgroup (unitary A)) (hG : IsClosed (G : Set (unitary A)))
    (Ξ : Set X) (ξ α₀ α₁ γ₀ : ℝ) (side : ℕ) (b : ℝ) (U : LatticeLink X ι → unitary A)
    (A' : LatticeLink X ι → A) (P : (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)) : Prop :=
  IsRegularDecompositionOn e (fun x₀ s l ↦ l.Meets e (latticeBox e x₀ s)) G hG Ξ ξ α₀ α₁ γ₀ side
    b U A' P

/-- **A representative of the regularity conditions (i)–(iii)** (CMP 109 (1.11)–(1.14)) on the
set of sites `Ξ` at spacing `ξ`: a pair `(𝐔, 𝐉)` with a decomposition `𝐔 = exp (i ξ A′) U`
satisfying (i)–(iii) (`IsRegularDecomposition`). -/
def IsRegularRepresentative (G : Subgroup (unitary A)) (hG : IsClosed (G : Set (unitary A)))
    (Ξ : Set X) (ξ α₀ α₁ γ₀ : ℝ) (side : ℕ) (b : ℝ)
    (P : (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)) : Prop :=
  ∃ (U : LatticeLink X ι → unitary A) (A' : LatticeLink X ι → A),
    IsRegularDecomposition e G hG Ξ ξ α₀ α₁ γ₀ side b U A' P

/-- **The regularity set** of CMP 109 (1.10)–(1.14) on the set of sites `Ξ`: the union of the
orbits, under the gauge transformations (1.10) with values in the complexification
`G^c = Unitary.complexification G hG`, of the representatives of conditions (i)–(iii).
Bałaban's space `𝒰^c_j(X, α₀, α₁, γ₀)` and the one-power class `U^{Σ¹}_j(X; α₀, α₁, γ₀)` of
[CA] are the subsets cut out by their tower conditions (iv)
(`balabanSet`; the one-power clause `(iv)^{Σ¹}` is owed, see the module documentation). -/
def regularSet (G : Subgroup (unitary A)) (hG : IsClosed (G : Set (unitary A))) (Ξ : Set X)
    (ξ α₀ α₁ γ₀ : ℝ) (side : ℕ) (b : ℝ) :
    Set ((LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)) :=
  {P | ∃ u : X → Aˣ, (∀ x, u x ∈ Unitary.complexification G hG) ∧
    IsRegularRepresentative e G hG Ξ ξ α₀ α₁ γ₀ side b (pairGaugeTransform e u P)}

omit [Fintype ι] in
/-- **The flat field has trivial plaquettes.** -/
theorem plaquettesNearOne_one {Ξ : Set X} {c : ℝ} (hc : 0 < c) :
    PlaquettesNearOne e Ξ c (Unitary.toUnits ∘ (1 : LatticeLink X ι → unitary A)) := by
  intro p _
  have h : (Unitary.toUnits ∘ (1 : LatticeLink X ι → unitary A)) = 1 :=
    funext fun _ ↦ map_one _
  simpa [h, plaquetteHolonomy, squareHolonomy] using hc

omit [LinearOrder ι] in
/-- **The flat field is in every cube gauge**, at every box policy. -/
theorem hasCubeGaugeOn_one {B : X → ℕ → LatticeLink X ι → Prop} {G : Subgroup (unitary A)}
    {Ξ : Set X} {ξ : ℝ} {side : ℕ} {b : ℝ} {hG : IsClosed (G : Set (unitary A))} (hb : 0 < b) :
    HasCubeGaugeOn e B G hG Ξ ξ side b 1 :=
  fun _ _ _ _ ↦ ⟨1, 0, fun _ ↦ G.one_mem, fun _ _ ↦
    ⟨by simp [selfAdjoint.expUnitary_zero], by simpa using hb, by simp [zero_mem]⟩,
    fun _ _ _ ↦ by simpa [latticeGrad_apply] using hb⟩

omit [LinearOrder ι] in
/-- **The flat field is in every cube gauge.** -/
theorem hasCubeGauge_one {G : Subgroup (unitary A)} {Ξ : Set X} {ξ : ℝ} {side : ℕ} {b : ℝ}
    {hG : IsClosed (G : Set (unitary A))} (hb : 0 < b) : HasCubeGauge e G hG Ξ ξ side b 1 :=
  hasCubeGaugeOn_one e hb

variable {e} {G : Subgroup (unitary A)} {hG : IsClosed (G : Set (unitary A))} {Ξ : Set X}
  {ξ α₀ α₁ γ₀ : ℝ} {side : ℕ} {b : ℝ}

omit [LinearOrder ι] in
/-- **The cube gauge condition is antitone in the box policy**: a gauge on the links `B x₀ s` of
every box is one on fewer links. -/
theorem HasCubeGaugeOn.of_le {B B' : X → ℕ → LatticeLink X ι → Prop}
    (hB : ∀ x₀ s l, B' x₀ s l → B x₀ s l) {U : LatticeLink X ι → unitary A}
    (h : HasCubeGaugeOn e B G hG Ξ ξ side b U) : HasCubeGaugeOn e B' G hG Ξ ξ side b U := by
  intro x₀ s hs hsub
  obtain ⟨u, Y, hu, hY, hgrad⟩ := h x₀ s hs hsub
  exact ⟨u, Y, hu, fun l hl ↦ hY l (hB x₀ s l hl),
    fun l ν hl ↦ hgrad l ν (GradCellOnLinks.mono (hB x₀ s) hl)⟩

/-- **The regular decompositions are antitone in the box policy.** -/
theorem IsRegularDecompositionOn.of_le {B B' : X → ℕ → LatticeLink X ι → Prop}
    (hB : ∀ x₀ s l, B' x₀ s l → B x₀ s l) {U : LatticeLink X ι → unitary A}
    {A' : LatticeLink X ι → A} {P : (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)}
    (h : IsRegularDecompositionOn e B G hG Ξ ξ α₀ α₁ γ₀ side b U A' P) :
    IsRegularDecompositionOn e B' G hG Ξ ξ α₀ α₁ γ₀ side b U A' P :=
  ⟨h.1, h.2.1, ⟨h.2.2.1.1, h.2.2.1.2.of_le hB⟩, h.2.2.2⟩

theorem mem_regularSet_of_isRegularRepresentative
    {P : (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)}
    (hP : IsRegularRepresentative e G hG Ξ ξ α₀ α₁ γ₀ side b P) :
    P ∈ regularSet e G hG Ξ ξ α₀ α₁ γ₀ side b :=
  ⟨1, fun _ ↦ Subgroup.one_mem _, by rwa [pairGaugeTransform_one]⟩

/-- **The regularity set is gauge invariant** (CMP 109, p. 263): it is a union of orbits of the
`G^c`-valued gauge transformations. -/
theorem pairGaugeTransform_mem_regularSet_iff {u : X → Aˣ}
    (hu : ∀ x, u x ∈ Unitary.complexification G hG)
    {P : (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)} :
    pairGaugeTransform e u P ∈ regularSet e G hG Ξ ξ α₀ α₁ γ₀ side b ↔
      P ∈ regularSet e G hG Ξ ξ α₀ α₁ γ₀ side b := by
  constructor
  · rintro ⟨v, hv, hP⟩
    refine ⟨v * u, fun x ↦ Subgroup.mul_mem _ (hv x) (hu x), ?_⟩
    rwa [pairGaugeTransform_mul]
  · rintro ⟨v, hv, hP⟩
    refine ⟨v * u⁻¹, fun x ↦ Subgroup.mul_mem _ (hv x) (Subgroup.inv_mem _ (hu x)), ?_⟩
    rwa [pairGaugeTransform_mul, ← pairGaugeTransform_mul e u⁻¹, inv_mul_cancel,
      pairGaugeTransform_one]

/-- **The regularity set is monotone** in the domain (restriction to a smaller set of sites), in
the cube side, and in the constants. -/
theorem regularSet_mono {Ξ' : Set X} {α₀' α₁' γ₀' b' : ℝ} {side' : ℕ} (hΞ : Ξ' ⊆ Ξ)
    (hα₀ : α₀ ≤ α₀') (hα₁ : α₁ ≤ α₁') (hγ₀ : γ₀ ≤ γ₀') (hside : side' ≤ side) (hb : b ≤ b') :
    regularSet e G hG Ξ ξ α₀ α₁ γ₀ side b ⊆ regularSet e G hG Ξ' ξ α₀' α₁' γ₀' side' b' := by
  rintro P ⟨u, hu, U, A', hU, hdec, ⟨h11, h12⟩, ⟨h13a, h13b⟩, h14, hJ⟩
  have hc : α₀ * ξ ^ 2 ≤ α₀' * ξ ^ 2 := by gcongr
  refine ⟨u, hu, U, A', hU, fun l hl ↦ hdec l (hl.mono hΞ),
    ⟨fun p hp ↦ (h11 p (hp.mono hΞ)).trans_le hc, fun x₀ s hs hsub ↦ ?_⟩,
    ⟨fun l hl ↦ (h13a l (hl.mono hΞ)).trans_le hα₁,
      fun l ν hl ↦ (h13b l ν (hl.mono hΞ)).trans_le hα₁⟩,
    fun p hp ↦ (h14 p (hp.mono hΞ)).trans_le hc,
    fun l hl ↦ ⟨(hJ l (hl.mono hΞ)).1, (hJ l (hl.mono hΞ)).2.trans_le hγ₀⟩⟩
  obtain ⟨v, Y, hv, hY, hgrad⟩ := h12 x₀ s (hs.trans hside) (hsub.trans hΞ)
  exact ⟨v, Y, hv, fun l hl ↦ ⟨(hY l hl).1, (hY l hl).2.1.trans_le hb, (hY l hl).2.2⟩,
    fun l ν hl ↦ (hgrad l ν hl).trans_le hb⟩

/-- **Real points**: a `G`-valued field satisfying (i), with a `𝔤^c`-valued current `𝐉` with
`|𝐉| < γ₀` on `Ξ`, is in the regularity set for every `α₁ > 0` (with `A′ = 0`). -/
theorem mk_mem_regularSet {U : LatticeLink X ι → unitary A} {J : LatticeLink X ι → A}
    (hU : ∀ l, U l ∈ G) (h11 : PlaquettesNearOne e Ξ (α₀ * ξ ^ 2) (Unitary.toUnits ∘ U))
    (h12 : HasCubeGauge e G hG Ξ ξ side b U) (hα₁ : 0 < α₁)
    (hJ : ∀ l, l.Meets e Ξ → J l ∈ Unitary.complexLieAlgebra G hG ∧ ‖J l‖ < γ₀) :
    (Unitary.toUnits ∘ U, J) ∈ regularSet e G hG Ξ ξ α₀ α₁ γ₀ side b :=
  mem_regularSet_of_isRegularRepresentative ⟨U, 0, hU,
    fun l _ ↦ ⟨LieSubalgebra.zero_mem _, by rw [twistedField_zero]⟩, ⟨h11, h12⟩,
    ⟨fun l _ ↦ by simpa using hα₁, fun l ν _ ↦ by simpa using hα₁⟩, h11, hJ⟩

/-- **The regularity set reads the pair on the links meeting `Ξ` only.** -/
theorem mem_regularSet_congr {P P' : (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)}
    (h : ∀ l, l.Meets e Ξ → P.1 l = P'.1 l ∧ P.2 l = P'.2 l)
    (hP : P ∈ regularSet e G hG Ξ ξ α₀ α₁ γ₀ side b) :
    P' ∈ regularSet e G hG Ξ ξ α₀ α₁ γ₀ side b := by
  obtain ⟨u, hu, U, A', hU, hdec, hi, hii, h14, hJ⟩ := hP
  have h₁ (l : LatticeLink X ι) (hl : l.Meets e Ξ) :
      (pairGaugeTransform e u P).1 l = (pairGaugeTransform e u P').1 l := by
    simp [pairGaugeTransform, (h l hl).1]
  have h₂ (l : LatticeLink X ι) (hl : l.Meets e Ξ) :
      (pairGaugeTransform e u P).2 l = (pairGaugeTransform e u P').2 l := by
    simp [pairGaugeTransform, (h l hl).2]
  refine ⟨u, hu, U, A', hU, fun l hl ↦ ⟨(hdec l hl).1, (h₁ l hl).symm.trans (hdec l hl).2⟩,
    hi, hii, fun p hp ↦ ?_, fun l hl ↦ h₂ l hl ▸ hJ l hl⟩
  rw [← plaquetteHolonomy_congr_of_isOn h₁ hp]
  exact h14 p hp

end Regular

/-! ### The chart of the regularity set at a real background -/

section Chart

variable [AddCommGroup X] [Fintype ι] [LinearOrder ι] [CStarAlgebra A] (e : ι → X)
  (𝔤c : Submodule ℂ A) (Ξ : Set X) (ξ α₀ α₁ γ₀ : ℝ)

/-- **The chart of the regularity set at a real background `U`**: the pairs `(A′, 𝐉)` of
`𝔤^c`-valued fields for which `(exp (i ξ A′) U, 𝐉)` satisfies conditions (ii) and (iii). The
regularity set is the union of the gauge orbits of these pairs over the backgrounds `U` satisfying
(i) (`twistedField_mem_regularSet`), and Bałaban's analyticity in `(𝐔, 𝐉)` is analyticity in
these coordinates. -/
def twistChart (U : LatticeLink X ι → unitary A) :
    Set ((LatticeLink X ι → 𝔤c) × (LatticeLink X ι → 𝔤c)) :=
  {q | IsSmallTwist e Ξ ξ α₁ U (fun l ↦ (q.1 l : A)) ∧
    PlaquettesNearOne e Ξ (α₀ * ξ ^ 2) (twistedField ξ (fun l ↦ (q.1 l : A)) U) ∧
    ∀ l, l.Meets e Ξ → ‖(q.2 l : A)‖ < γ₀}

variable {e 𝔤c Ξ ξ α₀ α₁ γ₀}

omit [Fintype ι] in
/-- **The chart is open** on a finite lattice. -/
theorem isOpen_twistChart [Finite X] [Finite ι] (U : LatticeLink X ι → unitary A) :
    IsOpen (twistChart e 𝔤c Ξ ξ α₀ α₁ γ₀ U) := by
  have hc₁ : Continuous fun q : (LatticeLink X ι → 𝔤c) × (LatticeLink X ι → 𝔤c) ↦
      fun l ↦ (q.1 l : A) :=
    continuous_pi fun l ↦ continuous_subtype_val.comp ((continuous_apply l).comp continuous_fst)
  have hc₂ (l : LatticeLink X ι) :
      Continuous fun q : (LatticeLink X ι → 𝔤c) × (LatticeLink X ι → 𝔤c) ↦ (q.2 l : A) :=
    continuous_subtype_val.comp ((continuous_apply l).comp continuous_snd)
  have hgrad (l : LatticeLink X ι) (ν : ι) :
      Continuous fun q : (LatticeLink X ι → 𝔤c) × (LatticeLink X ι → 𝔤c) ↦
        covariantGrad e ξ U (fun l ↦ (q.1 l : A)) ν l := by
    simp only [covariantGrad_apply]
    exact continuous_const.smul ((continuous_const.mul ((continuous_apply _).comp hc₁)).mul
      continuous_const |>.sub ((continuous_apply _).comp hc₁))
  have hhol (p : LatticePlaquette X ι) :
      Continuous fun q : (LatticeLink X ι → 𝔤c) × (LatticeLink X ι → 𝔤c) ↦
        ((plaquetteHolonomy e (twistedField ξ (fun l ↦ (q.1 l : A)) U) p : Aˣ) : A) := by
    simp only [plaquetteHolonomy, squareHolonomy_eq_pathHolonomy]
    exact Units.continuous_val.comp ((continuous_pathHolonomy (e := e) (G := Aˣ) p.site
      [(p.dir1, true), (p.dir2, true), (p.dir1, false), (p.dir2, false)]).comp
        ((continuous_twistedField ξ U).comp hc₁))
  have o₁ : IsOpen {q : (LatticeLink X ι → 𝔤c) × (LatticeLink X ι → 𝔤c) |
      ∀ l, l.Meets e Ξ → ‖(q.1 l : A)‖ < α₁} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun l ↦ isOpen_iInter_of_finite fun _ ↦
      (isOpen_lt ((continuous_apply l).comp hc₁).norm continuous_const)
  have o₂ : IsOpen {q : (LatticeLink X ι → 𝔤c) × (LatticeLink X ι → 𝔤c) |
      ∀ l ν, GradCellOn e Ξ l ν → ‖covariantGrad e ξ U (fun l ↦ (q.1 l : A)) ν l‖ < α₁} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun l ↦ isOpen_iInter_of_finite fun ν ↦
      isOpen_iInter_of_finite fun _ ↦
      (isOpen_lt (hgrad l ν).norm continuous_const)
  have o₃ : IsOpen {q : (LatticeLink X ι → 𝔤c) × (LatticeLink X ι → 𝔤c) |
      PlaquettesNearOne e Ξ (α₀ * ξ ^ 2) (twistedField ξ (fun l ↦ (q.1 l : A)) U)} := by
    simp only [PlaquettesNearOne, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun p ↦ isOpen_iInter_of_finite fun _ ↦
      (isOpen_lt ((hhol p).sub continuous_const).norm continuous_const)
  have o₄ : IsOpen {q : (LatticeLink X ι → 𝔤c) × (LatticeLink X ι → 𝔤c) |
      ∀ l, l.Meets e Ξ → ‖(q.2 l : A)‖ < γ₀} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun l ↦ isOpen_iInter_of_finite fun _ ↦
      (isOpen_lt (hc₂ l).norm continuous_const)
  exact (o₁.inter o₂).inter (o₃.inter o₄)

/-- **The chart parametrises the regularity set**: for a `G`-valued background `U` satisfying
(i), every point of the chart at `𝔤^c = Unitary.complexLieAlgebra G hG` gives a pair in the
regularity set. -/
theorem twistedField_mem_regularSet {G : Subgroup (unitary A)}
    {hG : IsClosed (G : Set (unitary A))} {side : ℕ} {b : ℝ} {U : LatticeLink X ι → unitary A}
    (hU : ∀ l, U l ∈ G) (h11 : PlaquettesNearOne e Ξ (α₀ * ξ ^ 2) (Unitary.toUnits ∘ U))
    (h12 : HasCubeGauge e G hG Ξ ξ side b U)
    {q : (LatticeLink X ι → (Unitary.complexLieAlgebra G hG).toSubmodule) ×
      (LatticeLink X ι → (Unitary.complexLieAlgebra G hG).toSubmodule)}
    (hq : q ∈ twistChart e (Unitary.complexLieAlgebra G hG).toSubmodule Ξ ξ α₀ α₁ γ₀ U) :
    (twistedField ξ (fun l ↦ (q.1 l : A)) U, fun l ↦ (q.2 l : A)) ∈
      regularSet e G hG Ξ ξ α₀ α₁ γ₀ side b :=
  mem_regularSet_of_isRegularRepresentative ⟨U, fun l ↦ (q.1 l : A), hU,
    fun l _ ↦ ⟨(q.1 l).2, rfl⟩, ⟨h11, h12⟩, hq.1, hq.2.1, fun l hl ↦ ⟨(q.2 l).2, hq.2.2 l hl⟩⟩

end Chart

/-! ### The plaquette condition under the block averages -/

section BlockAverage

variable [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-- **The plaquette condition passes to the coarse lattice under the average (0.4)** (CMP 98,
Propositions 1–2, our constant): on the torus `(ℤ/LN)^ι`, `d = |ι|`, if every plaquette holonomy
is within `α₀ ξ²` of `1`, every coarse plaquette holonomy of the block average is within
`(4 + 2 π (d + 1)²) α₀ (L ξ)²` of `1`: the condition (1.11) at spacing `ξ` with constant `α₀`
becomes the condition at the coarse spacing `L ξ` with constant `(4 + 2 π (d + 1)²) α₀`. -/
theorem torusBlockAverageMap_mem_smallPlaquetteSet {L N : ℕ} [NeZero L] [NeZero N] {α₀ ξ : ℝ}
    (hα : 0 < α₀ * ξ ^ 2) {U : LatticeLink (ι → ZMod (L * N)) ι → unitary A}
    (hU : U ∈ smallPlaquetteSet (Pi.single · 1) (α₀ * ξ ^ 2)) :
    torusBlockAverageMap L N U ∈ smallPlaquetteSet (Pi.single · 1)
      ((4 + 2 * π * (Fintype.card ι + 1) ^ 2) * α₀ * (L * ξ) ^ 2) := by
  obtain ⟨δ, hδ0, hδ, hle⟩ : ∃ δ, 0 ≤ δ ∧ δ < α₀ * ξ ^ 2 ∧
      ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ := by
    rcases isEmpty_or_nonempty (LatticePlaquette (ι → ZMod (L * N)) ι) with h | h
    · exact ⟨0, le_rfl, hα, fun p ↦ (IsEmpty.false p).elim⟩
    · obtain ⟨p₀, hp₀⟩ := Finite.exists_max fun p : LatticePlaquette (ι → ZMod (L * N)) ι ↦
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖
      exact ⟨_, norm_nonneg _, hU p₀, hp₀⟩
  intro p'
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hC : 0 < (4 + 2 * π * (Fintype.card ι + 1) ^ 2) * (L : ℝ) ^ 2 := by positivity
  calc _ ≤ (4 + 2 * π * (Fintype.card ι + 1) ^ 2) * L ^ 2 * δ :=
        norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_le hδ0 hle p'
    _ < (4 + 2 * π * (Fintype.card ι + 1) ^ 2) * L ^ 2 * (α₀ * ξ ^ 2) :=
        mul_lt_mul_of_pos_left hδ hC
    _ = _ := by ring

/-- **The plaquette condition under the average (0.12)**: for every `η > 0`, for all small
barycenter radii `r` and contour diameters `ε`, the condition (1.11) at spacing `ξ` with constant
`α₀` (with `(d L)² α₀ ξ² < ε`) gives coarse plaquette holonomies within
`(4 + 2 π (d + 1)²) α₀ (L ξ)² + 4 π η` of `1`. -/
theorem eventually_norm_plaquetteHolonomy_torusBarycentricBlockAverageMap_sub_one_le_mul
    {L N : ℕ} [NeZero L] [NeZero N] {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ α₀ ξ : ℝ, 0 ≤ α₀ →
      ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (α₀ * ξ ^ 2) < ε →
      ∀ U ∈ smallPlaquetteSet (A := A) (Pi.single · (1 : ZMod (L * N))) (α₀ * ξ ^ 2),
        ∀ p' : LatticePlaquette (ι → ZMod N) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) (torusBarycentricBlockAverageMap r ε L N U) p' :
            unitary A) : A) - 1‖ ≤
            (4 + 2 * π * (Fintype.card ι + 1) ^ 2) * α₀ * (L * ξ) ^ 2 + 4 * π * η := by
  filter_upwards [eventually_norm_plaquetteHolonomy_torusBarycentricBlockAverageMap_sub_one_le
    (A := A) (ι := ι) (L := L) (N := N) hη] with r hr
  filter_upwards [hr] with ε h α₀ ξ hα₀ hε U hU p'
  refine (h _ (by positivity) hε U hU p').trans_eq ?_
  ring

end BlockAverage

/-! ### Cube lattices and localisation domains on the torus -/

section Cubes

variable {n : ℕ}

/-- **Localisation domains** (CMP 109, p. 257, `𝒟_j`): finite wall-connected nonempty sets of
cubes, connected in the wall graph of the torus of cubes `(ℤ/N)^ι`. -/
def IsLocalizationDomain [DecidableEq ι] (N : ℕ) (Xc : Finset (ι → ZMod N)) : Prop :=
  ((SimpleGraph.addCayley (Set.range fun i : ι ↦ Pi.single i (1 : ZMod N))).induce
    (Xc : Set (ι → ZMod N))).Connected

/-- **The linear size `d_j(X)`** of a set of cubes (CMP 109, p. 257): the length of a shortest
tree graph of the continuum contained in `X` and meeting all its cubes, in units of the cube side
(`EuclideanSpace.torusTreeLength`). The "equivalent definition" by trees of cube edges asserted
there is false as an equality and is not used. -/
noncomputable def linearSize [Fintype ι] (N : ℕ) (Xc : Finset (ι → ZMod N)) : ℝ :=
  (EuclideanSpace.torusTreeLength N Xc).toReal

theorem linearSize_nonneg [Fintype ι] (N : ℕ) (Xc : Finset (ι → ZMod N)) :
    0 ≤ linearSize N Xc :=
  ENNReal.toReal_nonneg

/-- **The `k`-layer interior** of a set of cubes: the cubes all of whose cubes within sup
distance `k` lie in the set. For `k = 2` it is `X̃^{-2}` of CMP 109 (1.16): the two layers of
cubes closest to the boundary (the cubes meeting the boundary, then those meeting them) are
removed. -/
def cubeInterior {N : ℕ} (k : ℕ) (Xc : Set (ι → ZMod N)) : Set (ι → ZMod N) :=
  {c | ∀ t : ι → ℤ, (∀ i, |t i| ≤ k) → (c + fun i ↦ (t i : ZMod N)) ∈ Xc}

theorem cubeInterior_subset {N : ℕ} (k : ℕ) (Xc : Set (ι → ZMod N)) : cubeInterior k Xc ⊆ Xc :=
  fun c hc ↦ by
    convert hc 0 (by simp)
    ext
    simp

theorem cubeInterior_mono {N : ℕ} (k : ℕ) {Xc Xc' : Set (ι → ZMod N)} (h : Xc ⊆ Xc') :
    cubeInterior k Xc ⊆ cubeInterior k Xc' :=
  fun _ hc t ht ↦ h (hc t ht)

theorem cubeInterior_anti {N : ℕ} {k k' : ℕ} (hk : k ≤ k') (Xc : Set (ι → ZMod N)) :
    cubeInterior k' Xc ⊆ cubeInterior k Xc :=
  fun _ hc t ht ↦ hc t fun i ↦ (ht i).trans (by exact_mod_cast hk)

/-- **The `k`-layer neighbourhood** `X̃^k` of a set of cubes: the cubes within sup distance `k` of
a cube of the set. For a cube `□` of `π_j` it is `□̃^k`, the cube of side `(1 + 2k) M` with the
same centre (CMP 109, p. 257). -/
def cubeNbhd {N : ℕ} (k : ℕ) (Xc : Set (ι → ZMod N)) : Set (ι → ZMod N) :=
  {c | ∃ t : ι → ℤ, (∀ i, |t i| ≤ k) ∧ (c + fun i ↦ (t i : ZMod N)) ∈ Xc}

theorem subset_cubeNbhd {N : ℕ} (k : ℕ) (Xc : Set (ι → ZMod N)) : Xc ⊆ cubeNbhd k Xc :=
  fun c hc ↦ ⟨0, by simp, by
    convert hc using 1
    ext i
    simp⟩

theorem cubeNbhd_mono {N : ℕ} (k : ℕ) {Xc Xc' : Set (ι → ZMod N)} (h : Xc ⊆ Xc') :
    cubeNbhd k Xc ⊆ cubeNbhd k Xc' :=
  fun _ ⟨t, ht, hc⟩ ↦ ⟨t, ht, h hc⟩

theorem cubeNbhd_mono_left {N : ℕ} {k k' : ℕ} (hk : k ≤ k') (Xc : Set (ι → ZMod N)) :
    cubeNbhd k Xc ⊆ cubeNbhd k' Xc :=
  fun _ ⟨t, ht, hc⟩ ↦ ⟨t, fun i ↦ (ht i).trans (by exact_mod_cast hk), hc⟩

/-- **Neighbourhoods and interiors are adjoint**: `Ỹ^k ⊆ X` iff `Y ⊆ X̃^{-k}`. In particular
`X̃^{-k}` is the largest `X'` with `X̃'^k ⊆ X` (CMP 109, after (1.16)). -/
theorem cubeNbhd_subset_iff {N : ℕ} (k : ℕ) {Xc Yc : Set (ι → ZMod N)} :
    cubeNbhd k Yc ⊆ Xc ↔ Yc ⊆ cubeInterior k Xc := by
  constructor
  · intro h c hc t ht
    refine h ⟨-t, fun i ↦ by simpa using ht i, ?_⟩
    convert hc using 1
    ext i
    simp
  · rintro h c ⟨t, ht, hc⟩
    have := h hc (-t) fun i ↦ by simpa using ht i
    convert this using 1
    ext i
    simp

/-- **Neighbourhoods compose**: `(X̃^b)̃^a = X̃^{a + b}`. -/
theorem cubeNbhd_cubeNbhd {N : ℕ} (a b : ℕ) (Xc : Set (ι → ZMod N)) :
    cubeNbhd a (cubeNbhd b Xc) = cubeNbhd (a + b) Xc := by
  ext c
  constructor
  · rintro ⟨t, ht, t', ht', hc⟩
    refine ⟨t + t', fun i ↦ ?_, ?_⟩
    · have h₁ := ht i
      have h₂ := ht' i
      simp only [Pi.add_apply]
      push_cast
      exact (abs_add_le _ _).trans (by linarith)
    · convert hc using 1
      ext i
      simp [add_assoc]
  · rintro ⟨t, ht, hc⟩
    set t₁ : ι → ℤ := fun i ↦ max (-(a : ℤ)) (min a (t i))
    refine ⟨t₁, fun i ↦ ?_, t - t₁, fun i ↦ ?_, ?_⟩
    · have := ht i
      simp only [t₁]
      rw [abs_le]
      constructor <;> omega
    · have := ht i
      simp only [t₁, Pi.sub_apply]
      push_cast at this
      rw [abs_le] at this ⊢
      constructor <;> omega
    · convert hc using 1
      ext i
      simp

/-- **The read set of the terms localised near a cube** (CMP 109 §3, ruling R13): a set of cubes
inside `□̃²` has its `3`-layer neighbourhood inside `□̃⁵`. -/
theorem cubeNbhd_subset_cubeNbhd_add {N : ℕ} (a b : ℕ) {Xc Yc : Set (ι → ZMod N)}
    (h : Xc ⊆ cubeNbhd b Yc) : cubeNbhd a Xc ⊆ cubeNbhd (a + b) Yc :=
  (cubeNbhd_mono a h).trans (cubeNbhd_cubeNbhd a b Yc).le

end Cubes

end LatticeGauge
