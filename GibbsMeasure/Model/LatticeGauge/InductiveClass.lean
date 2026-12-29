/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RegularClass
public import GibbsMeasure.Model.LatticeGauge.WilsonSymmetry
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The inductive class of effective actions

The inductive description of the effective actions of T. Bałaban, *Renormalization group approach
to lattice gauge field theories I*, CMP 109 (1987), (1.1)–(1.22), on the fine torus `(ℤ/n)^ι`
with cubes of side `M L^j` at level `j` (`cubeCount`, `domainSites`) and spacing `ξ_j = L^{-j}`
(`levelSpacing`), as a set of data with constants.

* **Data** (`EffectiveActionData`): couplings `g_j`, β-functions `β_j`, and local terms
  `E^{(j)}(X, g, 𝐔, 𝐉)` indexed by the sets of cubes `X` of level `j`. The term
  `E^{(j)}(g, 𝐔, 𝐉) = ∑_{X ∈ 𝒟_j} E^{(j)}(X, g, 𝐔, 𝐉)` (1.7) (`termSum`), evaluated at the pairs
  `(U, J_j(U))` (1.9) (`realPair`), and the **effective action** (1.6)
  `A_k(U) = -g_k⁻² A(U) + ∑_{j < k} {-β_{j+1}(g_j) A(U) + [E^{(j+1)}(g_j, U) - E^{(j+1)}(g_j, 1)]}`
  (`action`) with the plaquette action `A(U) = ∑_p f(U(∂p))` (`plaquetteAction`; (0.2) is
  `f = 1 - Re tr`, normalised trace, `d = 4`).
* **The conditions**, at every level `1 ≤ j ≤ k`, for domains `𝒰_j(X)` of pairs given as a
  parameter: localisation (1.7), (1.9) (`IsLocalAt`); analyticity on `𝒰_j(X)` in the coordinates
  `(B, K) ↦ (exp (i B) 𝐔, 𝐉 + K)` (`IsAnalyticAt`, `IsAnalyticOnPairs`, `pairTwist`); `C^∞` in
  the coupling on `[0, γ]` (`IsSmoothAt`); the bound (1.18)
  `|E^{(j)}(X, g, 𝐔, 𝐉)| ≤ E₀ exp (-κ d_j(X))` with the continuum linear size `d_j` (`IsBoundedAt`,
  `linearSize`); gauge invariance (1.19) under the `G^c`-valued transformations (1.10)
  (`IsGaugeInvariantAt`, `G^c = Unitary.complexification G hG`); lattice symmetry of
  `E^{(j)}(g, ·)` under the cubical bijections preserving the blocks of side `L^j`
  (`IsSymmetricAt`, `cubicalFieldMap`, which is the action `cubicalTransformation`:
  `cubicalTransformation_toFun_eq`); and `β_j` `C^∞` on `[0, γ]`. The
  couplings satisfy `0 < g_j ≤ γ` for `j ≤ k` (CMP 109 Theorem 3). **The inductive class** is
  `inductiveClass G hG proj 𝒰 κ E₀ γ k` of a closed subgroup `G` of the unitary group, with
  `G^c = Unitary.complexification G hG` and `𝔤^c = Unitary.complexLieAlgebra G hG`; for
  `G = SU(n)` these are `SL(n, ℂ)` and `𝔰𝔩(n, ℂ)` (`complexification_specialUnitarySubgroup`,
  `toSubmodule_complexLieAlgebra_specialUnitarySubgroup` in `SmallFieldStep`).
* **Proved**: the class is not empty (`bare_mem_inductiveClass`: couplings `γ`, no corrections),
  it grows when the domains shrink or `E₀` grows (`inductiveClass_mono`), the action at `k = 0` is
  `-g₀⁻² A(U)` (`EffectiveActionData.action_zero`), the action of data in the class is gauge
  invariant at the real configurations whose pairs lie in the domains
  (`EffectiveActionData.action_gaugeTransform`, CMP 109 p. 263; `G`-valued transformations),
  and the bound (1.18) sums over the localisation domains to the extensive bound
  `|E^{(j)}(g, ·)| ≤ N_j^d E₀ K(d)` for
  `κ ≥ 5ᵈ (2 log 2d + 1)` (`EffectiveActionData.norm_termSum_le`, CMP 109 (0.26), with the domain
  count `EuclideanSpace.tsum_exp_neg_mul_torusTreeLength_le`).
* **The β-coefficient** (1.22) of a kernel on `ℤ^ι`, `∑_x F(x) x_μ x_ν` (`betaCoefficient`), is
  `-∂²F̃/∂p_μ∂p_ν(0)` for the lattice Fourier transform (`latticeFourier`,
  `hasDerivAt_deriv_latticeFourier`), when `∑_x |F(x)| (1 + |x_μ|) (1 + |x_ν|) < ∞`; for a family
  of kernels invariant under the permutations of the directions it does not depend on the pair
  `μ ≠ ν` (`betaCoefficient_eq_of_perm_invariant`, the "`μ, ν` arbitrary" of (1.22)).

**The domains.** Bałaban's domains are his spaces `𝒰^c_j(X, α₀, α₁)`, the regularity set
of conditions (i)–(iii) on the sites of `X` (`regularDomains`, from `regularSet`) cut down by the
tower condition (iv) (`balabanDomains`, `LargeField.BalabanDomains`). Smaller
domains give a larger class: with `𝒰_j(X)` the regularity set of (i)–(iii) the class asks for
analyticity and the bound (1.18) on a larger set than CMP 109, whose Theorem 3 is stated for the
spaces with (iv).

**Owed** (not formalized, and not assumed anywhere; Divergences DEF-B (B2)): the defining
relation (1.20)–(1.22) of `β_{j+1}` (the vacuum polarisation
`δ²E^{(j+1)}(g, U_{j+1}(e^{iB}))/δB δB′` at `B = 0`, for every `g ∈ [0, γ]`) needs the minimiser
`U_{j+1}(V)` of CMP 102b Theorem 1 (W3.3), its reduction to `δ^{ab} Π_{μν}(x - x′)` needs
semisimplicity and Euclidean covariance (W4.5), and the limit `T^{(j+1)} ↗ ℤ^d`, so it is stated
on a family of tori (`inductiveClass`). Until then the β-functions of the class are data, `C^∞`
on `[0, γ]`, and (0.20) imposed on them defines `β_{k+1}` only at the point `g_k`: it does not pin
Bałaban's flow. The Gaussian normalisations `Z^{(j)}`
of (1.3)–(1.5) need CMP 102a §D. That the class is preserved by the renormalisation step (CMP 109
Theorem 3, completed in CMP 116) is W4.2–W4.7.
-/

@[expose] public section

open Complex Filter Topology
open scoped ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LatticeGauge

variable {X ι A : Type*}

/-- A pair `(𝐔, 𝐉)` of a complexified configuration and a current on the links of `X`. -/
abbrev ConfigPair (X ι A : Type*) [Monoid A] : Type _ :=
  (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)

/-! ### Analyticity on sets of pairs -/

section Analytic

variable [CStarAlgebra A] (𝔤c : Submodule ℂ A)

/-- The pair `(exp (i B) 𝐔, 𝐉 + K)` for `𝔤^c`-valued fields `B`, `K`: the coordinates of the
`G^c`-valued configurations and currents near `(𝐔, 𝐉)`. -/
noncomputable def pairTwist (q : (LatticeLink X ι → 𝔤c) × (LatticeLink X ι → 𝔤c))
    (P : ConfigPair X ι A) : ConfigPair X ι A :=
  (fun l ↦ expUnit (I • (q.1 l : A)) * P.1 l, fun l ↦ P.2 l + q.2 l)

@[simp]
theorem pairTwist_zero (P : ConfigPair X ι A) : pairTwist 𝔤c 0 P = P := by
  ext l <;> simp [pairTwist]

variable [Fintype X] [Fintype ι]

/-- **Analyticity on a set of pairs**: at every pair of the set the function is analytic in the
coordinates `(B, K) ↦ (exp (i B) 𝐔, 𝐉 + K)`, `B, K` `𝔤^c`-valued. -/
def IsAnalyticOnPairs (F : ConfigPair X ι A → ℂ) (S : Set (ConfigPair X ι A)) : Prop :=
  ∀ P ∈ S, AnalyticAt ℂ (fun q : (LatticeLink X ι → 𝔤c) × (LatticeLink X ι → 𝔤c) ↦
    F (pairTwist 𝔤c q P)) 0

variable {𝔤c}

theorem IsAnalyticOnPairs.mono {F : ConfigPair X ι A → ℂ} {S S' : Set (ConfigPair X ι A)}
    (h : IsAnalyticOnPairs 𝔤c F S) (hS : S' ⊆ S) : IsAnalyticOnPairs 𝔤c F S' :=
  fun P hP ↦ h P (hS hP)

theorem isAnalyticOnPairs_const (c : ℂ) (S : Set (ConfigPair X ι A)) :
    IsAnalyticOnPairs 𝔤c (fun _ ↦ c) S :=
  fun _ _ ↦ analyticAt_const

end Analytic

/-! ### Lattice motions acting on fields -/

section Motion

variable [AddCommGroup X] (e : ι → X) {G : Type*} [Group G]

/-- **A cubical bijection acting on gauge fields** (the action `cubicalTransformation`, without a
measurable structure on the group): the links move by `linkMap e φ σ s`, and the transports on the
links of reversed direction are inverted. -/
def cubicalFieldMap (φ : X ≃ X) (σ : Equiv.Perm ι) (s : ι → ℤˣ) (U : LatticeLink X ι → G) :
    LatticeLink X ι → G :=
  fun l ↦ if s (σ.symm l.dir) = 1 then U ((linkMap e φ σ s).symm l)
    else (U ((linkMap e φ σ s).symm l))⁻¹

theorem cubicalTransformation_toFun_eq [MeasurableSpace G] [MeasurableInv G] (φ : X ≃ X)
    (σ : Equiv.Perm ι) (s : ι → ℤˣ) (U : LatticeLink X ι → G) :
    (cubicalTransformation (G := G) e φ σ s).toFun U = cubicalFieldMap e φ σ s U := by
  funext l
  by_cases h : s (σ.symm l.dir) = 1 <;>
    simp [cubicalFieldMap, cubicalTransformation, MeasureTheory.GibbsMeasure.Transformation.toFun,
      h]

/-- A bijection of the sites is **cubical** along the permutation `σ` of the directions and the
signs `s` if `φ (x + e i) = φ x + s i • e (σ i)`. -/
def IsCubical (φ : X ≃ X) (σ : Equiv.Perm ι) (s : ι → ℤˣ) : Prop :=
  ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i)

end Motion

/-! ### The levels -/

section Levels

variable [Fintype ι] [DecidableEq ι] (n M L : ℕ)

/-- The number `n / (M L^j)` of cubes of `π_j` along each direction of the fine torus `(ℤ/n)^ι`:
the cubes of level `j` have side `M L^j` fine steps. -/
def cubeCount (j : ℕ) : ℕ :=
  n / (M * L ^ j)

/-- The sites of a set of cubes of level `j`. -/
def domainSites (j : ℕ) (Xc : Finset (ι → ZMod (cubeCount n M L j))) : Set (ι → ZMod n) :=
  cubeSites (M * L ^ j) (cubeCount n M L j) Xc

variable [CStarAlgebra A] (proj : A →L[ℂ] A)

/-- The pair `(U, J_j(U))` of a real configuration and its current (1.8) at level `j`, at which
the terms of the effective action are evaluated (CMP 109 (1.9)). -/
noncomputable def realPair (j : ℕ) (U : LatticeLink (ι → ZMod n) ι → unitary A) :
    ConfigPair (ι → ZMod n) ι A :=
  (Unitary.toUnits ∘ U, current (Pi.single · 1) proj (levelSpacing L j) U)

/-- **The regularity domains of level `j`**: the regularity set of conditions (i)–(iii)
(`regularSet`) on the sites of `X` at spacing `ξ_j`, with constants `α₀`, `α₁`, `γ₀ = α₀`, boxes
of side `side j` and cube-gauge bound `b` in (1.12). Bałaban's spaces `𝒰^c_j(X, α₀, α₁)` are these
sets cut down by the tower condition (iv) (`balabanDomains`). -/
noncomputable def regularDomains [LinearOrder ι] (G : Subgroup (unitary A))
    (hG : IsClosed (G : Set (unitary A))) (α₀ α₁ : ℝ) (side : ℕ → ℕ) (b : ℝ) (j : ℕ)
    (Xc : Finset (ι → ZMod (cubeCount n M L j))) : Set (ConfigPair (ι → ZMod n) ι A) :=
  regularSet (Pi.single · 1) G hG (domainSites n M L j Xc) (levelSpacing L j) α₀ α₁ α₀
    (side j) b

end Levels

/-! ### Effective actions -/

/-- **The data of an effective action** of the form CMP 109 (1.6), on the fine torus `(ℤ/n)^ι`
with cubes of side `M L^j` at level `j`: the couplings `g_j`, the β-functions `β_j`, and the local
terms `E^{(j)}(X, g, 𝐔, 𝐉)` (CMP 109 (1.7), (1.9)) indexed by the sets `X` of cubes of level `j`. -/
structure EffectiveActionData (ι A : Type*) [Fintype ι] [CStarAlgebra A] (n M L : ℕ) where
  /-- The couplings `g_j`. -/
  coupling : ℕ → ℝ
  /-- The β-functions `β_j(g)`. -/
  beta : ℕ → ℝ → ℝ
  /-- The local terms `E^{(j)}(X, g, 𝐔, 𝐉)`. -/
  term : (j : ℕ) → Finset (ι → ZMod (cubeCount n M L j)) → ℝ →
    ConfigPair (ι → ZMod n) ι A → ℂ

namespace EffectiveActionData

variable [Fintype ι] [DecidableEq ι] [LinearOrder ι] [CStarAlgebra A] {n M L : ℕ}
  (D : EffectiveActionData ι A n M L)

/-- The term `E^{(j)}(g, 𝐔, 𝐉) = ∑_{X ∈ 𝒟_j} E^{(j)}(X, g, 𝐔, 𝐉)` (CMP 109 (1.7)), the sum over the
localisation domains of level `j`. -/
noncomputable def termSum (j : ℕ) (g : ℝ) (P : ConfigPair (ι → ZMod n) ι A) : ℂ :=
  ∑ᶠ (Xc : Finset (ι → ZMod (cubeCount n M L j))) (_ : IsLocalizationDomain _ Xc),
    D.term j Xc g P

variable [NeZero n] (proj : A →L[ℂ] A) (f : unitary A → ℝ)

/-- The plaquette action `A(U) = ∑_p f(U(∂p))` of a plaquette energy `f` (CMP 109 (0.2):
`f = 1 - Re tr`, with the normalised trace, in `d = 4`). -/
noncomputable def plaquetteAction (U : LatticeLink (ι → ZMod n) ι → unitary A) : ℝ :=
  ∑ p : LatticePlaquette (ι → ZMod n) ι, f (plaquetteHolonomy (Pi.single · 1) U p)

/-- **The effective action** (CMP 109 (1.6)) at step `k`:
`A_k(U) = -g_k⁻² A(U) + ∑_{j < k} {-β_{j+1}(g_j) A(U) + [E^{(j+1)}(g_j, U) - E^{(j+1)}(g_j, 1)]}`,
the terms evaluated at the pairs `(U, J_{j+1}(U))` (CMP 109 (1.9)). -/
noncomputable def action (k : ℕ) (U : LatticeLink (ι → ZMod n) ι → unitary A) : ℂ :=
  (-((D.coupling k ^ 2)⁻¹ * plaquetteAction f U) : ℝ) + ∑ j ∈ Finset.range k,
    ((-(D.beta (j + 1) (D.coupling j) * plaquetteAction f U) : ℝ) +
      (D.termSum (j + 1) (D.coupling j) (realPair n L proj (j + 1) U) -
        D.termSum (j + 1) (D.coupling j) (realPair n L proj (j + 1) 1)))

@[simp]
theorem action_zero (U : LatticeLink (ι → ZMod n) ι → unitary A) :
    D.action proj f 0 U = (-((D.coupling 0 ^ 2)⁻¹ * plaquetteAction f U) : ℝ) := by
  simp [action]

end EffectiveActionData

/-! ### The inductive class -/

section Class

variable [Fintype ι] [DecidableEq ι] [LinearOrder ι] [CStarAlgebra A] {n M L : ℕ} [NeZero n]
  (proj : A →L[ℂ] A)
  (𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount n M L j)) → Set (ConfigPair (ι → ZMod n) ι A))

/-- The real configurations whose pairs at level `j` lie in the domains of all the localisation
domains of level `j`. -/
def IsAdmissibleAt (j : ℕ) (U : LatticeLink (ι → ZMod n) ι → unitary A) : Prop :=
  ∀ Xc, IsLocalizationDomain _ Xc → realPair n L proj j U ∈ 𝒰 j Xc

end Class

namespace EffectiveActionData

variable [Fintype ι] [DecidableEq ι] [LinearOrder ι] [CStarAlgebra A] {n M L : ℕ} [NeZero n]
  (D : EffectiveActionData ι A n M L) (G : Subgroup (unitary A))
  (hG : IsClosed (G : Set (unitary A))) (proj : A →L[ℂ] A)
  (𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount n M L j)) → Set (ConfigPair (ι → ZMod n) ι A))
  (κ E₀ γ : ℝ)

/-- **Localisation** (CMP 109 (1.7), (1.9)): the term of a domain `X` of level `j` reads the pair
on the links meeting `X` only. -/
def IsLocalAt (j : ℕ) : Prop :=
  ∀ (Xc : Finset (ι → ZMod (cubeCount n M L j))) (g : ℝ) (P P' : ConfigPair (ι → ZMod n) ι A),
    (∀ l, l.Meets (Pi.single · 1) (domainSites n M L j Xc) → P.1 l = P'.1 l ∧ P.2 l = P'.2 l) →
      D.term j Xc g P = D.term j Xc g P'

/-- **Analyticity** (CMP 109, p. 263): for every coupling `g ∈ [0, γ]` the term of every
localisation domain `X` of level `j` is analytic on the domain `𝒰_j(X)`, in the coordinates
`(B, K)` valued in `𝔤^c = Unitary.complexLieAlgebra G hG`. -/
def IsAnalyticAt (j : ℕ) : Prop :=
  ∀ Xc, IsLocalizationDomain _ Xc → ∀ g ∈ Set.Icc (0 : ℝ) γ,
    IsAnalyticOnPairs (Unitary.complexLieAlgebra G hG).toSubmodule (D.term j Xc g) (𝒰 j Xc)

/-- **Smoothness in the coupling** (CMP 109, p. 263): `C^∞` in `g ∈ [0, γ]` on `𝒰_j(X)`. -/
def IsSmoothAt (j : ℕ) : Prop :=
  ∀ Xc, IsLocalizationDomain _ Xc → ∀ P ∈ 𝒰 j Xc,
    ContDiffOn ℝ ∞ (fun g ↦ D.term j Xc g P) (Set.Icc 0 γ)

/-- **The bound** (CMP 109 (1.18)): `|E^{(j)}(X, g, 𝐔, 𝐉)| ≤ E₀ exp (-κ d_j(X))` on `𝒰_j(X)` for
`g ∈ [0, γ]`, with the linear size `d_j` of continuum trees (`linearSize`). -/
def IsBoundedAt (j : ℕ) : Prop :=
  ∀ Xc, IsLocalizationDomain _ Xc → ∀ g ∈ Set.Icc (0 : ℝ) γ, ∀ P ∈ 𝒰 j Xc,
    ‖D.term j Xc g P‖ ≤ E₀ * Real.exp (-κ * linearSize _ Xc)

/-- **Gauge invariance** (CMP 109 (1.19)) under all `G^c`-valued gauge transformations (1.10),
`G^c = Unitary.complexification G hG`. -/
def IsGaugeInvariantAt (j : ℕ) : Prop :=
  ∀ Xc, IsLocalizationDomain _ Xc → ∀ g ∈ Set.Icc (0 : ℝ) γ, ∀ P ∈ 𝒰 j Xc,
    ∀ u : (ι → ZMod n) → Aˣ, (∀ x, u x ∈ Unitary.complexification G hG) →
      D.term j Xc g (pairGaugeTransform (Pi.single · 1) u P) = D.term j Xc g P

/-- **Lattice symmetry** (CMP 109, p. 263): the term `E^{(j)}(g, ·)` at the real configurations
is invariant under the cubical bijections of the fine torus preserving the blocks of side `L^j`
(the Euclidean transformations of the lattice `T^{(j)}`). -/
def IsSymmetricAt (j : ℕ) : Prop :=
  ∀ (φ : (ι → ZMod n) ≃ (ι → ZMod n)) (σ : Equiv.Perm ι) (s : ι → ℤˣ),
    IsCubical (Pi.single · 1) φ σ s →
    (∀ x y, cubeIndex (L ^ j) (n / L ^ j) x = cubeIndex (L ^ j) (n / L ^ j) y ↔
      cubeIndex (L ^ j) (n / L ^ j) (φ x) = cubeIndex (L ^ j) (n / L ^ j) (φ y)) →
    ∀ g ∈ Set.Icc (0 : ℝ) γ, ∀ U, IsAdmissibleAt proj 𝒰 j U →
      IsAdmissibleAt proj 𝒰 j (cubicalFieldMap (Pi.single · 1) φ σ s U) →
      D.termSum j g (realPair n L proj j (cubicalFieldMap (Pi.single · 1) φ σ s U)) =
        D.termSum j g (realPair n L proj j U)

end EffectiveActionData

section Properties

variable [Fintype ι] [DecidableEq ι] [CStarAlgebra A] {n M L : ℕ} [NeZero n]

/-- **The inductive class** (T. Bałaban, CMP 109 (1987), (1.1)–(1.22)) at step `k`, for the gauge
group a closed subgroup `G` of the unitary group, with the domains `𝒰_j(X)` of the local terms,
the decay rate `κ`, the constant `E₀` and the coupling bound `γ`: the effective-action data with
couplings `0 < g_j ≤ γ` for `j ≤ k` and, at every level `1 ≤ j ≤ k`, local terms which are
local, analytic, `C^∞` in the coupling, bounded by `E₀ exp (-κ d_j(X))`, gauge invariant and
lattice symmetric, and a β-function `C^∞` on `[0, γ]`.

**β is data here, not Bałaban's β.** The class asks of `β_j` only that it be `C^∞` on `[0, γ]`;
it does not define it. Imposing (0.20), `g_k⁻² = g_{k+1}⁻² + β_{k+1}(g_k)`, on data of the class
(as `SmallFieldStepOnDomains` does) only fixes the value of `β_{k+1}` at
the one point `g_k`: it relates no two couplings, so it does not pin Bałaban's coupling flow, and
under it the coefficient of the Wilson action is `g₀⁻²` at every layer
(`layerCoupling_eq_of_flow`). Bałaban's `β_{j+1}` is DEFINED by (1.20)–(1.22): for every
`g ∈ [0, γ]`, `β_{j+1}(g) = ∑_{x ∈ ℤ^d} Π_{j+1,μν}(g, x) x_μ x_ν` (`betaCoefficient`), `Π` the
limit `T^{(j+1)} ↗ ℤ^d` of the vacuum polarisation (1.20) of `E^{(j+1)}(g, ·)` at the minimal
configurations. That definition is owed on a FAMILY of tori (the limit is not statable on one
torus): the conjunct of `IsBalabanRepresentation` on the kernels `couplingKernelOnTorus`,
generalised in place from `g = g_j` to every `g ∈ [0, γ]` and from `SU(N)`, `d = 4` to `(ι, G)`
(Divergences DEF-B (B2)). -/
def inductiveClass (G : Subgroup (unitary A)) (hG : IsClosed (G : Set (unitary A)))
    (proj : A →L[ℂ] A)
    (𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount n M L j)) → Set (ConfigPair (ι → ZMod n) ι A))
    (κ E₀ γ : ℝ) (k : ℕ) : Set (EffectiveActionData ι A n M L) :=
  {D | (∀ j ≤ k, 0 < D.coupling j ∧ D.coupling j ≤ γ) ∧
    ∀ j, 1 ≤ j → j ≤ k → D.IsLocalAt j ∧ D.IsAnalyticAt G hG 𝒰 γ j ∧ D.IsSmoothAt 𝒰 γ j ∧
      D.IsBoundedAt 𝒰 κ E₀ γ j ∧ D.IsGaugeInvariantAt G hG 𝒰 γ j ∧
      D.IsSymmetricAt proj 𝒰 γ j ∧ ContDiffOn ℝ ∞ (D.beta j) (Set.Icc 0 γ)}

variable {G : Subgroup (unitary A)} {hG : IsClosed (G : Set (unitary A))} {proj : A →L[ℂ] A}
  {𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount n M L j)) → Set (ConfigPair (ι → ZMod n) ι A)}
  {κ E₀ γ : ℝ} {k : ℕ}

variable (ι A n M L) in
/-- The bare data: couplings `γ`, no β-functions and no local terms; its action is the plaquette
action at coupling `γ`. -/
def EffectiveActionData.bare (γ : ℝ) : EffectiveActionData ι A n M L :=
  ⟨fun _ ↦ γ, fun _ _ ↦ 0, fun _ _ _ _ ↦ 0⟩

/-- **The inductive class is not empty**: the bare data belong to it for `γ > 0`, `E₀ ≥ 0`. -/
theorem bare_mem_inductiveClass (hγ : 0 < γ) (hE₀ : 0 ≤ E₀) :
    EffectiveActionData.bare ι A n M L γ ∈ inductiveClass G hG proj 𝒰 κ E₀ γ k := by
  refine ⟨fun j _ ↦ ⟨hγ, le_rfl⟩, fun j _ _ ↦ ⟨fun _ _ _ _ _ ↦ rfl,
    fun _ _ _ _ ↦ isAnalyticOnPairs_const 0 _, fun _ _ _ _ ↦ contDiffOn_const,
    fun _ _ _ _ _ _ ↦ ?_, fun _ _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ _ _ _ ↦ ?_,
    contDiffOn_const⟩⟩
  · simp only [EffectiveActionData.bare, norm_zero]
    positivity
  · simp [EffectiveActionData.termSum, EffectiveActionData.bare]

/-- **The inductive class is monotone**: smaller domains `𝒰_j(X)` and a larger constant `E₀` give
a larger class. -/
theorem inductiveClass_mono {𝒰' : (j : ℕ) → Finset (ι → ZMod (cubeCount n M L j)) →
      Set (ConfigPair (ι → ZMod n) ι A)} {E₀' : ℝ}
    (h𝒰 : ∀ j Xc, 𝒰' j Xc ⊆ 𝒰 j Xc) (hE₀ : E₀ ≤ E₀') :
    inductiveClass G hG proj 𝒰 κ E₀ γ k ⊆ inductiveClass G hG proj 𝒰' κ E₀' γ k := by
  rintro D ⟨hg, hD⟩
  refine ⟨hg, fun j hj hjk ↦ ?_⟩
  obtain ⟨hloc, han, hsm, hbd, hgauge, hsym, hβ⟩ := hD j hj hjk
  have hadm (U : LatticeLink (ι → ZMod n) ι → unitary A) (hU : IsAdmissibleAt proj 𝒰' j U) :
      IsAdmissibleAt proj 𝒰 j U :=
    fun Xc hX ↦ h𝒰 j Xc (hU Xc hX)
  exact ⟨hloc, fun Xc hX g hg ↦ (han Xc hX g hg).mono (h𝒰 j Xc),
    fun Xc hX P hP ↦ hsm Xc hX P (h𝒰 j Xc hP),
    fun Xc hX g hg P hP ↦ (hbd Xc hX g hg P (h𝒰 j Xc hP)).trans (by gcongr),
    fun Xc hX g hg P hP ↦ hgauge Xc hX g hg P (h𝒰 j Xc hP),
    fun φ σ s hφ hb g hg U hU hU' ↦ hsym φ σ s hφ hb g hg U (hadm U hU) (hadm _ hU'), hβ⟩

omit [NeZero n] in
/-- The real pair of a gauge transformed field is the gauge transformed real pair (1.10), for a
projection commuting with the adjoint action. -/
theorem realPair_gaugeTransform
    (hproj : ∀ (v : unitary A) (a : A), proj ((v : A) * a * star (v : A)) =
      v * proj a * star (v : A)) (j : ℕ) (u : (ι → ZMod n) → unitary A)
    (U : LatticeLink (ι → ZMod n) ι → unitary A) :
    realPair n L proj j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      pairGaugeTransform (Pi.single · 1) (Unitary.toUnits ∘ u) (realPair n L proj j U) := by
  refine Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_)
  · simp [realPair, pairGaugeTransform]
  · simp only [realPair, pairGaugeTransform, current_gaugeTransform proj _ hproj,
      Function.comp_apply, Unitary.val_toUnits_apply, ← map_inv]
    rfl

/-- **The effective action is gauge invariant** (CMP 109, p. 263): for data in the inductive
class, a projection commuting with the adjoint action and a class function `f`, the action `A_k`
is invariant under the `G`-valued gauge transformations, at every real configuration whose pairs
lie in the domains of all levels `1 ≤ j ≤ k`. -/
theorem EffectiveActionData.action_gaugeTransform [LinearOrder ι]
    {D : EffectiveActionData ι A n M L}
    (hD : D ∈ inductiveClass G hG proj 𝒰 κ E₀ γ k)
    (hproj : ∀ (v : unitary A) (a : A), proj ((v : A) * a * star (v : A)) =
      v * proj a * star (v : A)) {f : unitary A → ℝ} (hf : ∀ c g, f (c * g * c⁻¹) = f g)
    {u : (ι → ZMod n) → unitary A} (hu : ∀ x, u x ∈ G)
    {U : LatticeLink (ι → ZMod n) ι → unitary A}
    (hU : ∀ j, 1 ≤ j → j ≤ k → IsAdmissibleAt proj 𝒰 j U) :
    D.action proj f k (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      D.action proj f k U := by
  have hA : EffectiveActionData.plaquetteAction f
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
        EffectiveActionData.plaquetteAction f U := by
    simp only [EffectiveActionData.plaquetteAction, plaquetteHolonomy_gaugeTransform, hf]
  have hT (j : ℕ) (hj : j < k) :
      D.termSum (j + 1) (D.coupling j) (realPair n L proj (j + 1)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)) =
        D.termSum (j + 1) (D.coupling j) (realPair n L proj (j + 1) U) := by
    obtain ⟨-, -, -, -, hgauge, -, -⟩ := hD.2 (j + 1) (by omega) (by omega)
    have hg : D.coupling j ∈ Set.Icc (0 : ℝ) γ :=
      ⟨(hD.1 j hj.le).1.le, (hD.1 j hj.le).2⟩
    rw [realPair_gaugeTransform hproj]
    refine finsum_congr fun Xc ↦ finsum_congr fun hX ↦ ?_
    exact hgauge Xc hX _ hg _ (hU (j + 1) (by omega) (by omega) Xc hX) _ fun x ↦
      Unitary.toUnits_mem_complexification (hu x)
  simp only [EffectiveActionData.action, hA]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hT j (Finset.mem_range.1 hj)]

end Properties

/-! ### The domain count -/

section DomainCount

variable [CStarAlgebra A] {n M L : ℕ}

/-- **The bound (1.18) sums over the localisation domains** (CMP 109 (0.26), with the domain
count of the carrier, `EuclideanSpace.tsum_exp_neg_mul_torusTreeLength_le`): in `d ≥ 1`
dimensions, for `κ ≥ κ(d) = 5ᵈ (2 log 2d + 1)` and at a pair lying in the domains of all the
localisation domains of level `j`, `|E^{(j)}(g, 𝐔, 𝐉)| ≤ N_j^d E₀ e^{κ(d)} / (4 d² (e - 1))`,
`N_j` the number of cubes of level `j` along each direction: the vacuum energy is extensive. -/
theorem EffectiveActionData.norm_termSum_le {d : ℕ} (hd : 1 ≤ d)
    {𝒰 : (j : ℕ) → Finset (Fin d → ZMod (cubeCount n M L j)) →
      Set (ConfigPair (Fin d → ZMod n) (Fin d) A)}
    {D : EffectiveActionData (Fin d) A n M L} {κ E₀ γ : ℝ} {j : ℕ}
    [NeZero (cubeCount n M L j)] (hD : D.IsBoundedAt 𝒰 κ E₀ γ j)
    (hκ : 5 ^ d * (2 * Real.log (2 * d) + 1) ≤ κ) (hE₀ : 0 ≤ E₀) {g : ℝ}
    (hg : g ∈ Set.Icc 0 γ) {P : ConfigPair (Fin d → ZMod n) (Fin d) A}
    (hP : ∀ Xc, IsLocalizationDomain _ Xc → P ∈ 𝒰 j Xc) :
    ‖D.termSum j g P‖ ≤ (cubeCount n M L j : ℝ) ^ d * E₀ *
      (Real.exp (5 ^ d * (2 * Real.log (2 * d) + 1)) / (4 * d ^ 2 * (Real.exp 1 - 1))) := by
  classical
  set N := cubeCount n M L j
  set K := Real.exp (5 ^ d * (2 * Real.log (2 * d) + 1)) / (4 * d ^ 2 * (Real.exp 1 - 1))
  set w : Finset (Fin d → ZMod N) → ℝ := fun Xc ↦ E₀ * Real.exp (-κ * linearSize N Xc)
  set T := Finset.univ.filter (IsLocalizationDomain (ι := Fin d) N)
  have hw (Xc : Finset (Fin d → ZMod N)) : 0 ≤ w Xc := mul_nonneg hE₀ (Real.exp_pos _).le
  have hsum : D.termSum j g P = ∑ Xc ∈ T, D.term j Xc g P :=
    finsum_cond_eq_sum_of_cond_iff _ fun {Xc} _ ↦ by
      rw [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨Finset.mem_univ _, h⟩, fun h ↦ h.2⟩
  have hc (c : Fin d → ZMod N) : ∑ Xc ∈ T.filter (c ∈ ·), w Xc ≤ E₀ * K := by
    have hsumm := EuclideanSpace.summable_exp_neg_mul_torusTreeLength hd c hκ
    have htsum := EuclideanSpace.tsum_exp_neg_mul_torusTreeLength_le hd c hκ
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
      ((hsumm.sum_le_tsum Finset.univ fun _ _ ↦ (Real.exp_pos _).le).trans htsum)) hE₀
    refine Finset.sum_subtype _ (fun Xc ↦ ?_) (fun Xc ↦ Real.exp (-κ * linearSize N Xc))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, T]
    exact And.comm
  rw [hsum]
  calc ‖∑ Xc ∈ T, D.term j Xc g P‖ ≤ ∑ Xc ∈ T, ‖D.term j Xc g P‖ := norm_sum_le _ _
    _ ≤ ∑ Xc ∈ T, w Xc := Finset.sum_le_sum fun Xc hX ↦
        hD Xc (Finset.mem_filter.1 hX).2 g hg P (hP Xc (Finset.mem_filter.1 hX).2)
    _ ≤ ∑ Xc ∈ T, ∑ c ∈ Xc, w Xc := Finset.sum_le_sum fun Xc hX ↦ by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hne : Xc.Nonempty := by
          obtain ⟨⟨c, hc⟩⟩ := (Finset.mem_filter.1 hX).2.nonempty
          exact ⟨c, hc⟩
        have h1 : (1 : ℝ) ≤ Xc.card := by exact_mod_cast hne.card_pos
        nlinarith [hw Xc]
    _ = ∑ c : Fin d → ZMod N, ∑ Xc ∈ T.filter (c ∈ ·), w Xc := by
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Xc _ ↦ ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ ≤ ∑ _c : Fin d → ZMod N, E₀ * K := Finset.sum_le_sum fun c _ ↦ hc c
    _ = (N : ℝ) ^ d * E₀ * K := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

end DomainCount

/-! ### The β-coefficient of a polarisation kernel -/

section Beta

variable [Fintype ι]

/-- The Fourier transform `F̃(p) = ∑_x F(x) e^{-i ⟨p, x⟩}` of a kernel on `ℤ^ι`. -/
noncomputable def latticeFourier (F : (ι → ℤ) → ℝ) (p : ι → ℝ) : ℂ :=
  ∑' x, (F x : ℂ) * Complex.exp (-(I * ((∑ i, p i * x i : ℝ) : ℂ)))

/-- **The β-coefficient** (CMP 109 (1.22)) of a kernel `F` on `ℤ^ι` in the directions `μ`, `ν`:
`∑_x F(x) x_μ x_ν`; for the vacuum polarisation `F = Π_{j+1, μν}(g_j, ·)`, `μ ≠ ν`, it is
`β_{j+1}(g_j)` (`hasDerivAt_deriv_latticeFourier`: it is `-∂²F̃/∂p_μ∂p_ν(0)`). -/
noncomputable def betaCoefficient (F : (ι → ℤ) → ℝ) (μ ν : ι) : ℝ :=
  ∑' x, F x * x μ * x ν

/-- **The two forms of the β-coefficient agree** (CMP 109 (1.22)): if `∑_x |F(x)| (1 + |x_μ|)
(1 + |x_ν|) < ∞`, the mixed second derivative of the Fourier transform at `0` along `e_μ`, `e_ν`
is `-∑_x F(x) x_μ x_ν`. -/
theorem hasDerivAt_deriv_latticeFourier [DecidableEq ι] {F : (ι → ℤ) → ℝ} {μ ν : ι}
    (hF : Summable fun x ↦ |F x| * (1 + |(x μ : ℝ)|) * (1 + |(x ν : ℝ)|)) :
    HasDerivAt (fun s : ℝ ↦ deriv (fun t : ℝ ↦
        latticeFourier F (s • Pi.single μ 1 + t • Pi.single ν 1)) 0)
      (-(betaCoefficient F μ ν : ℂ)) 0 := by
  -- the phase along the plane
  have hph (s t : ℝ) (x : ι → ℤ) :
      (∑ i, (s • Pi.single μ (1 : ℝ) + t • Pi.single ν 1 : ι → ℝ) i * x i) = s * x μ + t * x ν := by
    simp [add_mul, Finset.sum_add_distrib, Pi.single_apply]
  set e : ℝ → ℝ → (ι → ℤ) → ℂ := fun s t x ↦ Complex.exp (-(I * ((s * x μ + t * x ν : ℝ) : ℂ)))
  have he (s t : ℝ) (x : ι → ℤ) : ‖e s t x‖ = 1 := by
    simp only [e, Complex.norm_exp, neg_re, mul_re, I_re, ofReal_re, zero_mul, I_im,
      ofReal_im, mul_zero, sub_self, neg_zero, Real.exp_zero]
  have hF0 : Summable fun x ↦ |F x| := hF.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun x ↦ by
    have h1 : (1 : ℝ) ≤ (1 + |(x μ : ℝ)|) * (1 + |(x ν : ℝ)|) := by
      nlinarith [abs_nonneg (x μ : ℝ), abs_nonneg (x ν : ℝ)]
    nlinarith [abs_nonneg (F x)]
  have hF1 : Summable fun x ↦ |F x| * |(x ν : ℝ)| := hF.of_nonneg_of_le (fun _ ↦ by positivity)
    fun x ↦ by nlinarith [abs_nonneg (F x), abs_nonneg (x μ : ℝ), abs_nonneg (x ν : ℝ),
      mul_nonneg (abs_nonneg (F x)) (abs_nonneg (x μ : ℝ))]
  have hF2 : Summable fun x ↦ |F x| * (|(x μ : ℝ)| * |(x ν : ℝ)|) :=
    hF.of_nonneg_of_le (fun _ ↦ by positivity) fun x ↦ by
      nlinarith [abs_nonneg (F x), abs_nonneg (x μ : ℝ), abs_nonneg (x ν : ℝ),
        mul_nonneg (abs_nonneg (F x)) (abs_nonneg (x μ : ℝ)),
        mul_nonneg (abs_nonneg (F x)) (abs_nonneg (x ν : ℝ))]
  -- the derivative in `t`
  have hd (s t : ℝ) (x : ι → ℤ) : HasDerivAt (fun t ↦ (F x : ℂ) * e s t x)
      ((F x : ℂ) * (-(I * (x ν : ℂ))) * e s t x) t := by
    have h : HasDerivAt (fun t : ℝ ↦ -(I * ((s * x μ + t * x ν : ℝ) : ℂ)))
        (-(I * (x ν : ℂ))) t := by
      have := ((hasDerivAt_id t).ofReal_comp.mul_const ((x ν : ℝ) : ℂ)).const_add
        ((s * x μ : ℝ) : ℂ)
      simpa using (this.const_mul I).fun_neg
    simpa [e, mul_comm, mul_left_comm, mul_assoc] using (h.cexp).const_mul (F x : ℂ)
  have hderiv (s : ℝ) :
      deriv (fun t : ℝ ↦ latticeFourier F (s • Pi.single μ 1 + t • Pi.single ν 1)) 0 =
        ∑' x, (F x : ℂ) * (-(I * (x ν : ℂ))) * e s 0 x := by
    have h := hasDerivAt_tsum hF1 (fun x t ↦ hd s t x) (fun x t ↦ by
      rw [norm_mul, norm_mul, he, norm_neg, norm_mul, norm_I, one_mul, mul_one, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_intCast]) (y₀ := 0)
      (hF0.of_norm_bounded fun x ↦ by rw [norm_mul, he, mul_one, Complex.norm_real,
        Real.norm_eq_abs]) 0
    refine (HasDerivAt.deriv ?_)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    simp only [latticeFourier, hph, e]
  -- the derivative in `s` of the derivative in `t` at `0`
  have hd2 (s : ℝ) (x : ι → ℤ) : HasDerivAt (fun s ↦ (F x : ℂ) * (-(I * (x ν : ℂ))) * e s 0 x)
      ((F x : ℂ) * (-(I * (x ν : ℂ))) * (-(I * (x μ : ℂ))) * e s 0 x) s := by
    have h : HasDerivAt (fun s : ℝ ↦ -(I * ((s * x μ + 0 * x ν : ℝ) : ℂ)))
        (-(I * (x μ : ℂ))) s := by
      have := (hasDerivAt_id s).ofReal_comp.mul_const ((x μ : ℝ) : ℂ)
      simpa using (this.const_mul I).fun_neg
    simpa [e, mul_comm, mul_left_comm, mul_assoc] using
      (h.cexp).const_mul ((F x : ℂ) * (-(I * (x ν : ℂ))))
  have h := hasDerivAt_tsum hF2 (fun x s ↦ hd2 s x) (fun x s ↦ by
    rw [norm_mul, norm_mul, norm_mul, he, norm_neg, norm_neg, norm_mul, norm_mul, norm_I,
      one_mul, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, Complex.norm_intCast,
      Complex.norm_intCast, mul_assoc, mul_comm |((x ν : ℤ) : ℝ)|])
    (y₀ := 0) (hF1.of_norm_bounded fun x ↦ by
      rw [norm_mul, norm_mul, he, mul_one, norm_neg, norm_mul, norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_intCast]) 0
  refine (h.congr_of_eventuallyEq (Eventually.of_forall hderiv)).congr_deriv ?_
  have hx (x : ι → ℤ) : (F x : ℂ) * (-(I * (x ν : ℂ))) * (-(I * (x μ : ℂ))) * e 0 0 x =
      -((F x * x μ * x ν : ℝ) : ℂ) := by
    simp only [e, zero_mul, add_zero, ofReal_zero, mul_zero, neg_zero, Complex.exp_zero,
      mul_one]
    push_cast
    linear_combination ((F x : ℂ) * (x ν : ℂ) * (x μ : ℂ)) * I_sq
  rw [tsum_congr hx, tsum_neg, betaCoefficient, Complex.ofReal_tsum]

omit [Fintype ι] in
/-- **Relabelling the directions**: for a permutation `σ` of the directions, the β-coefficient of
the relabelled kernel `x ↦ F (x ∘ σ)` in the directions `σ μ`, `σ ν` is the β-coefficient of `F`
in `μ`, `ν`. -/
theorem betaCoefficient_comp_perm (F : (ι → ℤ) → ℝ) (σ : Equiv.Perm ι) (μ ν : ι) :
    betaCoefficient (fun x ↦ F (x ∘ σ)) (σ μ) (σ ν) = betaCoefficient F μ ν := by
  unfold betaCoefficient
  set e : (ι → ℤ) ≃ (ι → ℤ) := Equiv.arrowCongr σ (Equiv.refl ℤ) with he
  rw [← e.tsum_eq]
  refine tsum_congr fun y ↦ ?_
  have h₁ : e y ∘ σ = y := by
    funext i
    simp [he, Equiv.arrowCongr_apply]
  have h₂ (i : ι) : e y (σ i) = y i := by
    simp [he, Equiv.arrowCongr_apply]
  simp only [h₁, h₂]

omit [Fintype ι] in
/-- **The β-coefficient of a permutation-invariant family of kernels does not depend on the
pair of distinct directions** (CMP 109 (1.22): "for `μ, ν` arbitrary, `μ ≠ ν`"): if
`F (σ μ) (σ ν) (x ∘ σ⁻¹) = F μ ν x` for every permutation `σ`, the β-coefficients of
`F μ ν` in `μ, ν` and of `F μ′ ν′` in `μ′, ν′` agree for `μ ≠ ν`, `μ′ ≠ ν′`. -/
theorem betaCoefficient_eq_of_perm_invariant (F : ι → ι → (ι → ℤ) → ℝ)
    (hF : ∀ (σ : Equiv.Perm ι) μ ν x, F (σ μ) (σ ν) (x ∘ σ.symm) = F μ ν x)
    {μ ν μ' ν' : ι} (hμν : μ ≠ ν) (hμν' : μ' ≠ ν') :
    betaCoefficient (F μ' ν') μ' ν' = betaCoefficient (F μ ν) μ ν := by
  classical
  -- a permutation taking `(μ, ν)` to `(μ′, ν′)`
  set σ₁ := Equiv.swap μ μ'
  set ν₁ := σ₁ ν
  have hν₁ : ν₁ ≠ μ' := by
    intro h
    exact hμν (σ₁.injective (h.trans (Equiv.swap_apply_left μ μ').symm)).symm
  set σ : Equiv.Perm ι := σ₁.trans (Equiv.swap ν₁ ν')
  have hσμ : σ μ = μ' := by
    simp only [σ, Equiv.trans_apply, σ₁, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hν₁.symm hμν'
  have hσν : σ ν = ν' := Equiv.swap_apply_left ν₁ ν'
  have hF' : F μ' ν' = fun x ↦ F μ ν (x ∘ σ) := by
    funext x
    have h := hF σ μ ν (x ∘ σ)
    rw [hσμ, hσν] at h
    rw [← h]
    congr 1
    funext i
    simp
  rw [hF', ← hσμ, ← hσν, betaCoefficient_comp_perm]

end Beta

end LatticeGauge
