/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CoarsePlaquette
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.Torus

/-!
# Regular configurations: the small-field set and the regularity classes

The configuration spaces of T. Bałaban, *Renormalization group approach to lattice gauge field
theories I*, CMP 109 (1987), §1, on a lattice `X` with unit steps `e : ι → X`, for fields with
values in the unitary group of a C⋆-algebra `A` (Bałaban: `G ⊆ U(N)` compact, `G^c` its
complexification, `𝔤^c` the complexified Lie algebra, all fields at spacing `ξ = L^{-j}` on the
fine lattice in the units of level `j`).

* **Reading on a set of sites.** The links meeting a set of sites `Ξ` (`LatticeLink.Meets`, one
  endpoint in `Ξ`: the bonds intersecting a union of cubes, CMP 109 p. 250); plaquettes and
  gradient cells are read on `Ξ` when all their links meet `Ξ` (`LatticePlaquette.IsOn`,
  `GradCellOn`), so that every condition reads the configuration on the links meeting `Ξ` only
  (`plaquetteHolonomy_congr_of_isOn`, `mem_regularSet_congr`). Boxes of sites: `latticeBox`.
* **The current** (1.8) `J = D_U^{ξ *} ξ⁻² π Im ∂U` (`current`): `ξ⁻³ ∑_{ν, ±} π (Im W^±_ν)` over
  the plaquette loops through the link, read along the link first (`stapleWord`), for a projection
  `proj` onto `𝔤^c`. It is gauge covariant, `J(U^u) = R(u) J(U)` (`current_gaugeTransform`), and
  continuous (`continuous_current`).
* **The small-field set** (1.2) `U_k(ε₀)`: `|∂U - 1| < ε₀ η²`, `|J| < ε₀` (`smallFieldSet`);
  gauge invariant (`gaugeTransform_mem_smallFieldSet_iff`), open on a finite lattice
  (`isOpen_smallFieldSet`), monotone in `ε₀`, inside the small plaquette set, containing the flat
  field (`one_mem_smallFieldSet`).
* **The regularity class of a domain sequence** `𝔘_k({Ω_j}, α₀)` of CMP 99 (1985), 75,
  (1.7)–(1.9), with the current for `D⋆ ∂U` (`domainRegularSet`): plaquettes on `Ω_j` within
  `α₀ L^{-2j}` of `1`, current below `α₀ (L^j η)⁻³`; gauge invariant
  (`gaugeTransform_mem_domainRegularSet_iff`).
* **Complexified pairs** `(𝐔, 𝐉)`, `𝐔` with values in `Aˣ`, and their gauge transformations (1.10)
  `(u₋ 𝐔 u₊⁻¹, u₋ 𝐉 u₋⁻¹)` (`pairGaugeTransform`, a left action: `pairGaugeTransform_one`,
  `pairGaugeTransform_mul`); the twisted fields `𝐔 = exp (i ξ A′) U` (`twistedField`,
  `expUnit`).
* **The regularity conditions (i)–(iii)** (1.11)–(1.14): the plaquette clause
  (`PlaquettesNearOne`), the cube gauge condition (1.12) in the reading (ρ1) of [CA] — on every
  box of side at most `side` a `G`-valued gauge with `U^u = exp (i ξ Y)`, `|Y|, |∇^ξ Y| < b`
  (`HasCubeGauge`; Bałaban: side `O(1) L M`, `b = O(1) L M B α₀`) — and the twist condition (1.13)
  with the covariant gradient (`IsSmallTwist`, `covariantGrad`, `latticeGrad`). The
  representatives (`IsRegularRepresentative`) and the union of their `G^c`-orbits, **the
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
  multiples of `s`, `cubeIndex`, `cubeSites`), the localisation domains `𝒟_j`
  (`IsLocalizationDomain`, wall-connected), the linear size `d_j` (`linearSize`, the continuum
  tree length `EuclideanSpace.torusTreeLength`; CMP 109's "equivalent definition" by cube-edge
  trees is false as an equality and is not used), the interiors `X̃^{-k}` (`cubeInterior`) and
  the neighbourhoods `X̃^k` (`cubeNbhd`; `□̃^k` for a cube): adjoint to the interiors
  (`cubeNbhd_subset_iff`) and composing additively (`cubeNbhd_cubeNbhd`), so that `X ⊆ □̃²` gives
  `X̃³ ⊆ □̃⁵` (`cubeNbhd_subset_cubeNbhd_add`), the read set of CMP 109 §3.

**Owed** (not formalized, and not assumed anywhere):
* condition (iv) of CMP 109 (1.15)–(1.16) (the tower condition), which reads the axial-gauge
  minimisers `U_n(M′(𝐔))` of the maximal domains `Ω_n` of CMP 99 (1985), 75, (1.3)–(1.6) (p. 77;
  the minimisers on nested domains and the sufficient condition (1.17) are CMP 102b (1985), 277,
  Theorem 1 (p. 279) and Proposition 9 (§G), not yet formalized on nested domains). Bałaban's
  space `𝒰^c_j(X, α₀, α₁, γ₀)` is `regularSet` cut down by (iv);
* the one-power tower clause `(iv)^{Σ¹}` of [CA] (Def. 4.215, `4.8:def-one-power-class`:
  labels `(p, Z)`, `1 ≤ p ≤ j`, `Z ∈ 𝒟_{p-1}`, `Z ⊆ X`, both tower rules, constant
  `a₀ L^{-(j-p)}` on the two-layer interior `Z^{≀p}`), which reads the same minimisers. [CA]'s
  `U^{Σ¹}_j(X; a₀, a₁, γ₀)` is `regularSet` (with `b = c₁₂ L M B a₀`, side `o L M L^j`,
  `X ∈ 𝒟_{j-1}`) cut down by `(iv)^{Σ¹}`; it is relatively open there
  ([CA] `4.8:lem-class-properties` (c));
* the inclusion (1.17) of the classes with smaller constants (CMP 102b Proposition 9), the
  inclusion of the small-field set (1.2) in the regularity set (the cube gauge (1.12) needs the
  local coordinates of CMP 102b §F), the regularity of complexified block averages, and the
  identification of `J` with the gradient of the Wilson action;
* extension of local configurations: only restriction is proved; the original form of (U1) is
  false, and its corrected form is owed.
-/

@[expose] public section

open Complex Filter Topology ComplexStarModule
open scoped Real

namespace LatticeGauge

variable {X ι A : Type*}

/-! ### Links, plaquettes and gradient cells of a set of sites -/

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

/-- The **gradient cell** of the link `l` in the direction `ν` lies on `Ξ` if the links `l`,
`l + e ν` and the transport link `⟨l.site, ν⟩` meet `Ξ`. -/
def GradCellOn (Ξ : Set X) (l : LatticeLink X ι) (ν : ι) : Prop :=
  l.Meets e Ξ ∧ (⟨l.site + e ν, l.dir⟩ : LatticeLink X ι).Meets e Ξ ∧
    (⟨l.site, ν⟩ : LatticeLink X ι).Meets e Ξ

variable {e}

theorem LatticeLink.Meets.mono {Ξ Ξ' : Set X} (h : Ξ ⊆ Ξ') {l : LatticeLink X ι}
    (hl : l.Meets e Ξ) : l.Meets e Ξ' :=
  hl.imp (fun hx ↦ h hx) fun hx ↦ h hx

theorem LatticePlaquette.IsOn.mono [LT ι] {Ξ Ξ' : Set X} (h : Ξ ⊆ Ξ')
    {p : LatticePlaquette X ι} (hp : p.IsOn e Ξ) : p.IsOn e Ξ' :=
  ⟨hp.1.mono h, hp.2.1.mono h, hp.2.2.1.mono h, hp.2.2.2.mono h⟩

theorem GradCellOn.mono {Ξ Ξ' : Set X} (h : Ξ ⊆ Ξ') {l : LatticeLink X ι} {ν : ι}
    (hl : GradCellOn e Ξ l ν) : GradCellOn e Ξ' l ν :=
  ⟨hl.1.mono h, hl.2.1.mono h, hl.2.2.mono h⟩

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

variable [Fintype ι]

/-- **The current** (T. Bałaban, CMP 109 (1987), (1.8)), `J = D_U^{ξ *} ξ⁻² π Im ∂U`: at the
link `⟨x, μ⟩`, `ξ⁻³ ∑_{ν, ±} π (Im W^±_ν)`, with `π = proj` the projection onto `𝔤^c`, `W^±_ν`
the holonomies of the plaquettes through the link, each read from `x` along `⟨x, μ⟩` first, and
`Im W = (W - W⋆) / 2i`. This reads `D_U^ξ` (CMP 99a (1.1)–(1.2), CMP 102b (2)) as `ξ⁻¹` times the
right-trivialised linearisation of the plaquette holonomies, whose adjoint transports each
plaquette loop back to start along the link; the identification of `J` with the gradient of the
Wilson action is not formalized here. The terms with `ν = μ` vanish. -/
noncomputable def current (proj : A →L[ℂ] A) (ξ : ℝ) (U : LatticeLink X ι → unitary A)
    (l : LatticeLink X ι) : A :=
  (ξ ^ 3)⁻¹ • ∑ ν, ∑ b : Bool,
    proj (ℑ ((pathHolonomy e U l.site (stapleWord l.dir ν b) : unitary A) : A) : A)

variable {e} (proj : A →L[ℂ] A) (ξ : ℝ)

/-- **Gauge covariance of the current**: for a projection `proj` commuting with the adjoint action,
`J(U^u) = R(u) J(U)`, `(R(u) J)(⟨x, μ⟩) = u(x) J(⟨x, μ⟩) u(x)⋆`, the action (1.10). -/
theorem current_gaugeTransform
    (hproj : ∀ (v : unitary A) (a : A), proj ((v : A) * a * star (v : A)) =
      v * proj a * star (v : A))
    (u : X → unitary A) (U : LatticeLink X ι → unitary A) (l : LatticeLink X ι) :
    current e proj ξ (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) l =
      (u l.site : A) * current e proj ξ U l * star (u l.site : A) := by
  simp only [current, pathHolonomy_gaugeTransform, pathEnd_stapleWord, Submonoid.coe_mul,
    ← Unitary.star_eq_inv, Unitary.coe_star, imaginaryPart_unitary_mul_mul_star, hproj,
    Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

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
  unfold current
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
  have h0 : imaginaryPart (1 : A) = 0 := imaginaryPart_eq_zero_iff.2 (IsSelfAdjoint.one A)
  have hp (x : X) (w : List (ι × Bool)) :
      pathHolonomy e (1 : LatticeLink X ι → unitary A) x w = 1 := by
    induction w generalizing x with
    | nil => rfl
    | cons s w ih =>
      rw [pathHolonomy_cons, ih]
      obtain ⟨μ, _ | _⟩ := s <;> simp [stepTransport]
  refine ⟨fun q ↦ ?_, fun l ↦ ?_⟩
  · simp only [plaquetteHolonomy, squareHolonomy, Pi.one_apply, mul_one, inv_one,
      OneMemClass.coe_one, sub_self, norm_zero]
    positivity
  · simp [current, hp, h0, hε₀]

end SmallField

/-! ### The regularity class of a domain sequence -/

section Domain

variable [AddCommGroup X] [Fintype ι] [LinearOrder ι] [CStarAlgebra A] (e : ι → X)

/-- **The regularity class of a domain sequence** `𝔘_k({Ω_j}, α₀)` (T. Bałaban, CMP 99 (1985),
75, (1.7)–(1.9), p. 77), at spacing `η` and block factor `L`, with the current
`J = D⋆ η⁻² π Im ∂U` of CMP 109 (1.8) (`current`) in place of `D⋆ ∂U`: for `j ≤ k`, the
plaquettes on `Ω_j` (`LatticePlaquette.IsOn`) are within `α₀ L^{-2j}` of `1` and the current on
the links meeting `Ω_j` (`LatticeLink.Meets`) is below `α₀ (L^j η)⁻³`. -/
def domainRegularSet (proj : A →L[ℂ] A) (η : ℝ) (L k : ℕ) (Ω : ℕ → Set X) (α₀ : ℝ) :
    Set (LatticeLink X ι → unitary A) :=
  {U | ∀ j ≤ k, (∀ p : LatticePlaquette X ι, p.IsOn e (Ω j) →
      ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ < α₀ * ((L : ℝ) ^ j)⁻¹ ^ 2) ∧
    ∀ l : LatticeLink X ι, l.Meets e (Ω j) →
      ‖current e proj η U l‖ < α₀ * ((L : ℝ) ^ j * η)⁻¹ ^ 3}

/-- **The regularity class is gauge invariant** (CMP 99 (1985), 75, p. 77, through (1.11)), for a
projection commuting with the adjoint action. -/
theorem gaugeTransform_mem_domainRegularSet_iff (proj : A →L[ℂ] A)
    (hproj : ∀ (v : unitary A) (a : A), proj ((v : A) * a * star (v : A)) =
      v * proj a * star (v : A)) {η : ℝ} {L k : ℕ} {Ω : ℕ → Set X} {α₀ : ℝ}
    (u : X → unitary A) (U : LatticeLink X ι → unitary A) :
    gaugeTransform LatticeLink.site (LatticeLink.target e) u U ∈
        domainRegularSet e proj η L k Ω α₀ ↔ U ∈ domainRegularSet e proj η L k Ω α₀ := by
  have hp (p : LatticePlaquette X ι) :
      ‖((plaquetteHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) p :
        unitary A) : A) - 1‖ = ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ := by
    exact norm_plaquetteHolonomy_gaugeTransform_sub_one u U p
  simp only [domainRegularSet, Set.mem_ofPred_eq, hp, norm_current_gaugeTransform proj η hproj]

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

/-- **The plaquette clause** of CMP 109 (1.11) and (1.14): every plaquette lying on `Ξ` has
holonomy within `c` of `1`. -/
def PlaquettesNearOne (Ξ : Set X) (c : ℝ) (V : LatticeLink X ι → Aˣ) : Prop :=
  ∀ p : LatticePlaquette X ι, p.IsOn e Ξ → ‖((plaquetteHolonomy e V p : Aˣ) : A) - 1‖ < c

/-- The lattice gradient `∇^ξ_ν Y(l) = ξ⁻¹ (Y(l + e ν) - Y(l))` of a field on the links. -/
noncomputable def latticeGrad (ξ : ℝ) (Y : LatticeLink X ι → A) (ν : ι) (l : LatticeLink X ι) :
    A :=
  ξ⁻¹ • (Y ⟨l.site + e ν, l.dir⟩ - Y l)

/-- The covariant gradient in the background `U`,
`∇^ξ_{U, ν} Y(l) = ξ⁻¹ (U(x, ν) Y(l + e ν) U(x, ν)⋆ - Y(l))`, `x = l.site`. -/
noncomputable def covariantGrad (ξ : ℝ) (U : LatticeLink X ι → unitary A)
    (Y : LatticeLink X ι → A) (ν : ι) (l : LatticeLink X ι) : A :=
  ξ⁻¹ • ((U ⟨l.site, ν⟩ : A) * Y ⟨l.site + e ν, l.dir⟩ * star (U ⟨l.site, ν⟩ : A) - Y l)

omit [Fintype ι] [LinearOrder ι] in
theorem covariantGrad_one (ξ : ℝ) (Y : LatticeLink X ι → A) (ν : ι) (l : LatticeLink X ι) :
    covariantGrad e ξ 1 Y ν l = latticeGrad e ξ Y ν l := by
  simp [covariantGrad, latticeGrad]

omit [Fintype ι] [LinearOrder ι] in
@[simp]
theorem covariantGrad_zero (ξ : ℝ) (U : LatticeLink X ι → unitary A) (ν : ι)
    (l : LatticeLink X ι) : covariantGrad e ξ U 0 ν l = 0 := by
  simp [covariantGrad]

/-- **The cube gauge condition** (CMP 109 (1.12), in the reading of [CA] (ρ1)): on every box of
side at most `side` in `Ξ` there are a `G`-valued gauge transformation `u` and a field `Y` with
`U^u = exp (i ξ Y)` on the links meeting the box and `|Y|, |∇^ξ Y| < b` there
(Bałaban: boxes of side `O(1) L M` and `b = O(1) L M B α₀`). -/
def HasCubeGauge (G : Subgroup (unitary A)) (Ξ : Set X) (ξ : ℝ) (side : ℕ) (b : ℝ)
    (U : LatticeLink X ι → unitary A) : Prop :=
  ∀ (x₀ : X) (s : ℕ), s ≤ side → latticeBox e x₀ s ⊆ Ξ →
    ∃ (u : X → unitary A) (Y : LatticeLink X ι → selfAdjoint A), (∀ x, u x ∈ G) ∧
      (∀ l, l.Meets e (latticeBox e x₀ s) →
        gaugeTransform LatticeLink.site (LatticeLink.target e) u U l =
          selfAdjoint.expUnitary (ξ • Y l) ∧ ‖Y l‖ < b) ∧
      ∀ l ν, GradCellOn e (latticeBox e x₀ s) l ν →
        ‖latticeGrad e ξ (fun l ↦ (Y l : A)) ν l‖ < b

/-- **The twist condition** (CMP 109 (1.13)): `|A′|, |∇^ξ_U A′| < α₁` on `Ξ`. -/
def IsSmallTwist (Ξ : Set X) (ξ α₁ : ℝ) (U : LatticeLink X ι → unitary A)
    (A' : LatticeLink X ι → A) : Prop :=
  (∀ l, l.Meets e Ξ → ‖A' l‖ < α₁) ∧
    ∀ l ν, GradCellOn e Ξ l ν → ‖covariantGrad e ξ U A' ν l‖ < α₁

/-- **A representative of the regularity conditions (i)–(iii)** (CMP 109 (1.11)–(1.14)) on the
set of sites `Ξ` at spacing `ξ`: a pair `(𝐔, 𝐉)` with `𝐔 = U′ U` on the links meeting `Ξ`, `U`
`G`-valued and `U′ = exp (i ξ A′)`, `A′` `𝔤^c`-valued, such that
(i) `|∂U - 1| < α₀ ξ²` and the cube gauge condition (1.12) hold,
(ii) `|A′|, |∇^ξ_U A′| < α₁`,
(iii) `|∂𝐔 - 1| < α₀ ξ²` and `𝐉` is `𝔤^c`-valued with `|𝐉| < γ₀`. -/
def IsRegularRepresentative (G : Subgroup (unitary A)) (𝔤c : Submodule ℂ A) (Ξ : Set X)
    (ξ α₀ α₁ γ₀ : ℝ) (side : ℕ) (b : ℝ) (P : (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)) :
    Prop :=
  ∃ (U : LatticeLink X ι → unitary A) (A' : LatticeLink X ι → A),
    (∀ l, U l ∈ G) ∧ (∀ l, l.Meets e Ξ → A' l ∈ 𝔤c ∧ P.1 l = twistedField ξ A' U l) ∧
    (PlaquettesNearOne e Ξ (α₀ * ξ ^ 2) (Unitary.toUnits ∘ U) ∧ HasCubeGauge e G Ξ ξ side b U) ∧
    IsSmallTwist e Ξ ξ α₁ U A' ∧
    PlaquettesNearOne e Ξ (α₀ * ξ ^ 2) P.1 ∧ ∀ l, l.Meets e Ξ → P.2 l ∈ 𝔤c ∧ ‖P.2 l‖ < γ₀

/-- **The regularity set** of CMP 109 (1.10)–(1.14) on the set of sites `Ξ`: the union of the
orbits, under the `G^c`-valued gauge transformations (1.10), of the representatives of
conditions (i)–(iii). Bałaban's space `𝒰^c_j(X, α₀, α₁, γ₀)` and the one-power class
`U^{Σ¹}_j(X; α₀, α₁, γ₀)` of [CA] are the subsets cut out by their tower conditions (iv), which
are owed (see the module documentation). -/
def regularSet (G : Subgroup (unitary A)) (Gc : Subgroup Aˣ) (𝔤c : Submodule ℂ A) (Ξ : Set X)
    (ξ α₀ α₁ γ₀ : ℝ) (side : ℕ) (b : ℝ) :
    Set ((LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)) :=
  {P | ∃ u : X → Aˣ, (∀ x, u x ∈ Gc) ∧
    IsRegularRepresentative e G 𝔤c Ξ ξ α₀ α₁ γ₀ side b (pairGaugeTransform e u P)}

omit [Fintype ι] in
/-- **The flat field has trivial plaquettes.** -/
theorem plaquettesNearOne_one {Ξ : Set X} {c : ℝ} (hc : 0 < c) :
    PlaquettesNearOne e Ξ c (Unitary.toUnits ∘ (1 : LatticeLink X ι → unitary A)) := by
  intro p _
  have h : (Unitary.toUnits ∘ (1 : LatticeLink X ι → unitary A)) = 1 :=
    funext fun _ ↦ map_one _
  simpa [h, plaquetteHolonomy, squareHolonomy] using hc

omit [LinearOrder ι] in
/-- **The flat field is in every cube gauge.** -/
theorem hasCubeGauge_one {G : Subgroup (unitary A)} {Ξ : Set X} {ξ : ℝ} {side : ℕ} {b : ℝ}
    (hb : 0 < b) : HasCubeGauge e G Ξ ξ side b 1 := fun _ _ _ _ ↦
  ⟨1, 0, fun _ ↦ G.one_mem, fun _ _ ↦
    ⟨by simp [selfAdjoint.expUnitary_zero], by simpa using hb⟩,
    fun _ _ _ ↦ by simpa [latticeGrad] using hb⟩

variable {e} {G : Subgroup (unitary A)} {Gc : Subgroup Aˣ} {𝔤c : Submodule ℂ A} {Ξ : Set X}
  {ξ α₀ α₁ γ₀ : ℝ} {side : ℕ} {b : ℝ}

theorem mem_regularSet_of_isRegularRepresentative
    {P : (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)}
    (hP : IsRegularRepresentative e G 𝔤c Ξ ξ α₀ α₁ γ₀ side b P) :
    P ∈ regularSet e G Gc 𝔤c Ξ ξ α₀ α₁ γ₀ side b :=
  ⟨1, fun _ ↦ Gc.one_mem, by rwa [pairGaugeTransform_one]⟩

/-- **The regularity set is gauge invariant** (CMP 109, p. 263): it is a union of orbits of the
`G^c`-valued gauge transformations. -/
theorem pairGaugeTransform_mem_regularSet_iff {u : X → Aˣ} (hu : ∀ x, u x ∈ Gc)
    {P : (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)} :
    pairGaugeTransform e u P ∈ regularSet e G Gc 𝔤c Ξ ξ α₀ α₁ γ₀ side b ↔
      P ∈ regularSet e G Gc 𝔤c Ξ ξ α₀ α₁ γ₀ side b := by
  constructor
  · rintro ⟨v, hv, hP⟩
    refine ⟨v * u, fun x ↦ Gc.mul_mem (hv x) (hu x), ?_⟩
    rwa [pairGaugeTransform_mul]
  · rintro ⟨v, hv, hP⟩
    refine ⟨v * u⁻¹, fun x ↦ Gc.mul_mem (hv x) (Gc.inv_mem (hu x)), ?_⟩
    rwa [pairGaugeTransform_mul, ← pairGaugeTransform_mul e u⁻¹, inv_mul_cancel,
      pairGaugeTransform_one]

/-- **The regularity set is monotone** in the domain (restriction to a smaller set of sites), in
the cube side, and in the constants. -/
theorem regularSet_mono {Ξ' : Set X} {α₀' α₁' γ₀' b' : ℝ} {side' : ℕ} (hΞ : Ξ' ⊆ Ξ)
    (hα₀ : α₀ ≤ α₀') (hα₁ : α₁ ≤ α₁') (hγ₀ : γ₀ ≤ γ₀') (hside : side' ≤ side) (hb : b ≤ b') :
    regularSet e G Gc 𝔤c Ξ ξ α₀ α₁ γ₀ side b ⊆ regularSet e G Gc 𝔤c Ξ' ξ α₀' α₁' γ₀' side' b' := by
  rintro P ⟨u, hu, U, A', hG, hdec, ⟨h11, h12⟩, ⟨h13a, h13b⟩, h14, hJ⟩
  have hc : α₀ * ξ ^ 2 ≤ α₀' * ξ ^ 2 := by gcongr
  refine ⟨u, hu, U, A', hG, fun l hl ↦ hdec l (hl.mono hΞ),
    ⟨fun p hp ↦ (h11 p (hp.mono hΞ)).trans_le hc, fun x₀ s hs hsub ↦ ?_⟩,
    ⟨fun l hl ↦ (h13a l (hl.mono hΞ)).trans_le hα₁,
      fun l ν hl ↦ (h13b l ν (hl.mono hΞ)).trans_le hα₁⟩,
    fun p hp ↦ (h14 p (hp.mono hΞ)).trans_le hc,
    fun l hl ↦ ⟨(hJ l (hl.mono hΞ)).1, (hJ l (hl.mono hΞ)).2.trans_le hγ₀⟩⟩
  obtain ⟨v, Y, hv, hY, hgrad⟩ := h12 x₀ s (hs.trans hside) (hsub.trans hΞ)
  exact ⟨v, Y, hv, fun l hl ↦ ⟨(hY l hl).1, (hY l hl).2.trans_le hb⟩,
    fun l ν hl ↦ (hgrad l ν hl).trans_le hb⟩

/-- **Real points**: a `G`-valued field satisfying (i), with a `𝔤^c`-valued current `𝐉` with
`|𝐉| < γ₀` on `Ξ`, is in the regularity set for every `α₁ > 0` (with `A′ = 0`). -/
theorem mk_mem_regularSet {U : LatticeLink X ι → unitary A} {J : LatticeLink X ι → A}
    (hG : ∀ l, U l ∈ G) (h11 : PlaquettesNearOne e Ξ (α₀ * ξ ^ 2) (Unitary.toUnits ∘ U))
    (h12 : HasCubeGauge e G Ξ ξ side b U) (hα₁ : 0 < α₁)
    (hJ : ∀ l, l.Meets e Ξ → J l ∈ 𝔤c ∧ ‖J l‖ < γ₀) :
    (Unitary.toUnits ∘ U, J) ∈ regularSet e G Gc 𝔤c Ξ ξ α₀ α₁ γ₀ side b :=
  mem_regularSet_of_isRegularRepresentative ⟨U, 0, hG,
    fun l _ ↦ ⟨𝔤c.zero_mem, by rw [twistedField_zero]⟩, ⟨h11, h12⟩,
    ⟨fun l _ ↦ by simpa using hα₁, fun l ν _ ↦ by simpa using hα₁⟩, h11, hJ⟩

/-- **The regularity set reads the pair on the links meeting `Ξ` only.** -/
theorem mem_regularSet_congr {P P' : (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)}
    (h : ∀ l, l.Meets e Ξ → P.1 l = P'.1 l ∧ P.2 l = P'.2 l)
    (hP : P ∈ regularSet e G Gc 𝔤c Ξ ξ α₀ α₁ γ₀ side b) :
    P' ∈ regularSet e G Gc 𝔤c Ξ ξ α₀ α₁ γ₀ side b := by
  obtain ⟨u, hu, U, A', hG, hdec, hi, hii, h14, hJ⟩ := hP
  have h₁ (l : LatticeLink X ι) (hl : l.Meets e Ξ) :
      (pairGaugeTransform e u P).1 l = (pairGaugeTransform e u P').1 l := by
    simp [pairGaugeTransform, (h l hl).1]
  have h₂ (l : LatticeLink X ι) (hl : l.Meets e Ξ) :
      (pairGaugeTransform e u P).2 l = (pairGaugeTransform e u P').2 l := by
    simp [pairGaugeTransform, (h l hl).2]
  refine ⟨u, hu, U, A', hG, fun l hl ↦ ⟨(hdec l hl).1, (h₁ l hl).symm.trans (hdec l hl).2⟩,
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
    unfold covariantGrad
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
(i), every point of the chart gives a pair in the regularity set. -/
theorem twistedField_mem_regularSet {G : Subgroup (unitary A)} {Gc : Subgroup Aˣ} {side : ℕ}
    {b : ℝ} {U : LatticeLink X ι → unitary A} (hG : ∀ l, U l ∈ G)
    (h11 : PlaquettesNearOne e Ξ (α₀ * ξ ^ 2) (Unitary.toUnits ∘ U))
    (h12 : HasCubeGauge e G Ξ ξ side b U) {q : (LatticeLink X ι → 𝔤c) × (LatticeLink X ι → 𝔤c)}
    (hq : q ∈ twistChart e 𝔤c Ξ ξ α₀ α₁ γ₀ U) :
    (twistedField ξ (fun l ↦ (q.1 l : A)) U, fun l ↦ (q.2 l : A)) ∈
      regularSet e G Gc 𝔤c Ξ ξ α₀ α₁ γ₀ side b :=
  mem_regularSet_of_isRegularRepresentative ⟨U, fun l ↦ (q.1 l : A), hG,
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

/-- The index `⌊xᵢ / s⌋ mod N` of the cube of side `s` containing the site `x` of the fine torus
`(ℤ/n)^ι`: the cubes of `π_j` have side `s = M L^j` fine steps and their corners on the
multiples of `s` (CMP 109, pp. 250, 257). -/
def cubeIndex (s N : ℕ) (x : ι → ZMod n) : ι → ZMod N :=
  fun i ↦ (((x i).val / s : ℕ) : ZMod N)

/-- The sites of a set of cubes of side `s`. -/
def cubeSites (s N : ℕ) (Xc : Set (ι → ZMod N)) : Set (ι → ZMod n) :=
  cubeIndex s N ⁻¹' Xc

theorem cubeSites_mono (s N : ℕ) {Xc Xc' : Set (ι → ZMod N)} (h : Xc ⊆ Xc') :
    cubeSites (n := n) s N Xc ⊆ cubeSites s N Xc' :=
  Set.preimage_mono h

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
