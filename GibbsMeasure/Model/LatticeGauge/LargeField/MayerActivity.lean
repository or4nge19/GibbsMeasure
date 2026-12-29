/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.SharpRegion
public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalizedHessian
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.Conditioning
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Insertion
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.CubeWallGraph

/-!
# The Mayer activities and the local cluster sums of a step

`YM3/YM3_main.tex` @5d883a6 (YM3), §"The local activities and their bounds", L35645–35760, and the
insertion II-19-33/34, L36339–36375, at a renormalisation step `k → k + 1` of the tower of depth
`K` (fine cubes of level `k`, big cubes of level `k + 1`, the nonpivot bonds `𝔛` of the level-`k`
torus, positive bonds as coordinates). The data are a decoupled Gaussian structure (II-19-15,
L35541–35614): for every fine region `Z₀` and parameter `s` on the big cubes the conditional
Gaussian data `(C(Z₀, s), Γ(Z₀, s))` on the incident nonpivot coordinates of `Z₀`
(`ConditionalGaussianData`), and potential families `𝕍^o(Y; B)` indexed by origins `o` with
their sorts (`Σ_v` when `valued o`, else `Σ_q`), a threshold `𝔟 ∈ (0, ∞]` and bond parameters
`t_b`. The construction is the source's for every such structure; the step instantiates it at
the local Gaussian data (II-38-15) and the potentials of the step.

* `regionWallGraph ι c`: the incompatibility of domains (L35055–35057): a cube of one equals or
  shares a wall with a cube of the other (`cubeWallGraph`); the host cluster graph adds equality.
* `MayerIndex L N K M k O`: `ι = (𝐃, 𝔢)`, vertices `(Y, o)` and positive large-field bonds.
* `testedRegion`, `mayerSupport`: `Y^v` and `Z_∘(ι) = ⋃ Y ∪ ⋃ □(b)` (II-19-29).
* `extendCoord`, `restrictCoord`, `bondNorm`: a field on the incident coordinates of `Z₀`
  extended by zero, read on the inner coordinates of `Y`, and `|B(b)|`, the operator norm of
  `∑_a B(b, a) t_a` (YM3: "Use operator norms", L30147).
* `SmallTest`, `LargeTest`: `in_𝔢(B)`, `out_𝔢(B)` (L35704–35710).
* `mayerIntegrandOn`: the test first, then the factor: zero where the test fails, so no potential
  is evaluated outside its domain (L35726–35728).
* `mayerIntegrand`: `F_ι` (II-19-29); `MayerIndexAdmissible`: `ι ≠ (∅, ∅)`, vertex domains
  `Y ∈ 𝒟_k` with `Y^♯ ⊂ R`, nonpivot large bonds with `b^♯ ⊂ R` and `𝔢 ∩ 𝔛⟨Y^v⟩ = ∅`.
* `activityTerm`: `T(γ, ι) = ∑_{𝒦' ⊂ 𝒦} (-1)^{#𝒦 - #𝒦'} 𝕁(Z_∘; 𝟏_{𝒦'})[F]`,
  `𝒦 = γ ∖ Z_∘^♯` (II-19-30); `mayerIndices`, `mayerActivity`: `𝓘(γ)` and `𝗓(γ)` (II-19-30).
* `domainPolymers`, `localInteraction`: the polymers `γ ∈ 𝒟_{k+1}`, `γ ⊂ R`, and
  `E(X) = localClusterSum` (II-19-31).
* `InsertionIndex`, `insertionIntegrand`, `InsertionIndexAdmissible`, `insertionIndices`,
  `insertionActivity`, `localInsertion`: `ι' = (𝐃, 𝔢, Y')`, `F'_{ι'}`, `𝗓'` and
  `E'[𝕍; 𝕎] = localClusterInsertion` (II-19-33/34, factor `1/(n-1)!`).

Witnesses and identities: `mayerIntegrandOn_of_not` (a failed test gives `0`),
`activityTerm_of_subset` (`𝒦 = ∅`: the integral at `s = 0`), `domainPolymers_empty` (the empty big
region has no polymer).

NOT here (owed): the finiteness and convergence assertions of II-20-33/II-20-54 (absolute
convergence of the refined series), the factorisation of the conditioning integral over wall
components, and the identification of the insertion series with the derivative of `E`
(the termwise form is `hasDerivAt_localClusterTerm`).
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator ENNReal

namespace LatticeGauge.LargeField

/-! ### The incompatibility of domains -/

variable (ι : Type*) [DecidableEq ι] in
/-- **The incompatibility graph of domains** (YM3 L35055–35057: "Domains `γ, γ'` are incompatible
if a cube of one is equal or adjacent to a cube of the other"; adjacency = a shared wall,
L34979–34980, `cubeWallGraph`): distinct sets of cubes of `(ℤ/c)^ι` are adjacent if a cube of
one equals or is wall-adjacent to a cube of the other. The host cluster graph adds the equality
of repeated labels (reflexivity). -/
def regionWallGraph (c : ℕ) : SimpleGraph (Finset (ι → ZMod c)) :=
  SimpleGraph.fromRel fun γ γ' ↦
    ∃ q ∈ γ, ∃ q' ∈ γ', q = q' ∨ (SimpleGraph.cubeWallGraph ι (ZMod c)).Adj q q'

theorem regionWallGraph_adj_iff {ι : Type*} [DecidableEq ι] {c : ℕ}
    {γ γ' : Finset (ι → ZMod c)} : (regionWallGraph ι c).Adj γ γ' ↔ γ ≠ γ' ∧
      ∃ q ∈ γ, ∃ q' ∈ γ', q = q' ∨ (SimpleGraph.cubeWallGraph ι (ZMod c)).Adj q q' := by
  rw [regionWallGraph, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ ↦ ⟨?_, Or.inl⟩
  rintro (h | ⟨q', hq', q, hq, h⟩)
  · exact h
  · exact ⟨q, hq, q', hq', h.elim (fun e ↦ Or.inl e.symm) fun a ↦ Or.inr a.symm⟩

/-! ### Mayer indices and their supports -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- **A Mayer index** `ι = (𝐃, 𝔢)` (YM3 L35711–35714): a finite set of vertices `(Y, o)` (a region
of level `k` and an origin) and a finite set of positive large-field bonds of the level-`k`
torus (the reversal-invariant set is recovered from its positive bonds). -/
abbrev MayerIndex (L N K M k : ℕ) (O : Type*) : Type _ :=
  Finset (Region ι L N K M k × O) × Finset (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι)

section Index

variable {L N K M k : ℕ} {O : Type*}

/-- **The tested region** `Y^v` (L35714–35716): the union of the vertex domains of sort `Σ_v`. -/
def testedRegion (valued : O → Prop) [DecidablePred valued]
    (V : Finset (Region ι L N K M k × O)) : Region ι L N K M k :=
  (V.filter fun v ↦ valued v.2).biUnion Prod.fst

variable [NeZero L] [NeZero N]

variable (L N K M k) in
/-- **The support** `Z_∘(ι) = ⋃_{(Y, o) ∈ 𝐃} Y ∪ ⋃_{b ∈ 𝔢} □(b)` (II-19-29, L35719–35721). -/
def mayerSupport (i : MayerIndex ι L N K M k O) : Region ι L N K M k :=
  i.1.biUnion Prod.fst ∪ i.2.biUnion (linkCubes L N K M k)

end Index

/-! ### Fields, bond norms and tests -/

variable {O : Type*} {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]

variable (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]

/-- **A field on the incident coordinates of `Z₀`** read on every level-`k` link, by zero off
`𝔛⟨Z₀⟩` (rs113 §1: restriction of existing functions, extension by zero for forms). -/
def extendCoord (Z₀ : Region ι D.L N K D.M k)
    (B : NonpivotIncidentCoord κ D N K k Z₀ → ℝ)
    (l : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι) (a : κ) : ℝ :=
  if h : l ∈ nonpivotIncidentLinks D.L N K D.M k Z₀ then B (⟨l, h⟩, a) else 0

/-- **The restriction to the inner coordinates of `Y`** of a field on the incident coordinates of
`Z₀`, as complex coordinates: `𝕍(Y; B)` reads `B` on `𝔛°⟨Y⟩` (L35650–35652). -/
def restrictCoord (Z₀ Y : Region ι D.L N K D.M k) (B : NonpivotIncidentCoord κ D N K k Z₀ → ℝ) :
    NonpivotCoord κ D N K k Y → ℂ :=
  fun c ↦ (extendCoord D N K k Z₀ B c.1.1 c.2 : ℂ)

/-- **The size of a field at a bond** `|B(b)|`: the operator norm (YM3 L30147) of
`∑_a B(b, a) t_a`, `t_a` the colour basis (`colourVector`). -/
def bondNorm (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (Z₀ : Region ι D.L N K D.M k)
    (B : NonpivotIncidentCoord κ D N K k Z₀ → ℝ)
    (l : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι) : ℝ :=
  ‖∑ a, (extendCoord D N K k Z₀ B l a : ℂ) • ((colourVector b a : tracelessSubmodule n) :
    Matrix n n ℂ)‖

/-- **The small-field test** `in_𝔢(B) = ∏_{b ∈ 𝔢⁺} 𝟏{t_b |B(b)| < 𝔟}` (L35704–35706). -/
def SmallTest (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 : ℝ≥0∞)
    (t : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι → ℝ) (Z₀ : Region ι D.L N K D.M k)
    (B : NonpivotIncidentCoord κ D N K k Z₀ → ℝ)
    (e : Finset (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι)) : Prop :=
  ∀ l ∈ e, ENNReal.ofReal (t l * bondNorm D N K k b Z₀ B l) < 𝔟

/-- **The large-field test** `out_𝔢(B) = ∏_{b ∈ 𝔢⁺} 𝟏{t_b |B(b)| ≥ 𝔟}` (L35707–35710). -/
def LargeTest (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 : ℝ≥0∞)
    (t : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι → ℝ) (Z₀ : Region ι D.L N K D.M k)
    (B : NonpivotIncidentCoord κ D N K k Z₀ → ℝ)
    (e : Finset (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι)) : Prop :=
  ∀ l ∈ e, 𝔟 ≤ ENNReal.ofReal (t l * bondNorm D N K k b Z₀ B l)

open Classical in
/-- **A tested Mayer integrand** (II-19-29, L35721–35728): on the field `B` of `Z₀`,
`(-1)^{#𝔢⁺} Φ(B)` if the small-field test on `𝔛⟨Y^v⟩` and the large-field test on `𝔢` pass,
and `0` otherwise ("The function is defined to be zero when its small-field test vanishes, so no
potential is evaluated outside its domain"). -/
def mayerIntegrandOn (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 : ℝ≥0∞)
    (t : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι → ℝ)
    (Z₀ Yv : Region ι D.L N K D.M k)
    (e : Finset (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι))
    (Φ : (NonpivotIncidentCoord κ D N K k Z₀ → ℝ) → ℂ)
    (B : NonpivotIncidentCoord κ D N K k Z₀ → ℝ) : ℂ :=
  if SmallTest D N K k b 𝔟 t Z₀ B (nonpivotIncidentLinks D.L N K D.M k Yv) ∧
      LargeTest D N K k b 𝔟 t Z₀ B e then (-1) ^ e.card * Φ B else 0

omit [DecidableEq κ] in
/-- **Where a test fails the integrand is zero.** -/
theorem mayerIntegrandOn_of_not {b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)}
    {𝔟 : ℝ≥0∞} {t : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι → ℝ}
    {Z₀ Yv : Region ι D.L N K D.M k}
    {e : Finset (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι)}
    {Φ : (NonpivotIncidentCoord κ D N K k Z₀ → ℝ) → ℂ}
    {B : NonpivotIncidentCoord κ D N K k Z₀ → ℝ}
    (h : ¬ (SmallTest D N K k b 𝔟 t Z₀ B (nonpivotIncidentLinks D.L N K D.M k Yv) ∧
      LargeTest D N K k b 𝔟 t Z₀ B e)) :
    mayerIntegrandOn D N K k b 𝔟 t Z₀ Yv e Φ B = 0 := by
  classical
  simp only [mayerIntegrandOn, h, ite_false]

/-! ### The Mayer activities (II-19-29, II-19-30) -/

/-- **The Mayer integrand** `F_ι(B) = (-1)^{#𝔢⁺} in_{𝔛⟨Y^v⟩}(B) out_𝔢(B)
∏_{(Y, o) ∈ 𝐃} (e^{𝕍^o(Y; B)} - 1)` (II-19-29, L35721–35726) on the fields of `Z_∘(ι)`, tested
first (`mayerIntegrandOn`). -/
def mayerIntegrand (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 : ℝ≥0∞)
    (t : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι → ℝ)
    (valued : O → Prop) [DecidablePred valued]
    (V : O → (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (i : MayerIndex ι D.L N K D.M k O) :
    (NonpivotIncidentCoord κ D N K k (mayerSupport D.L N K D.M k i) → ℝ) → ℂ :=
  mayerIntegrandOn D N K k b 𝔟 t (mayerSupport D.L N K D.M k i) (testedRegion valued i.1) i.2
    fun B ↦ ∏ v ∈ i.1,
      (Complex.exp (V v.2 v.1 (restrictCoord D N K k (mayerSupport D.L N K D.M k i) v.1 B)) - 1)

/-- **The admissible Mayer indices** of the big region `R` (YM3 L35711–35716 and the index set of
the potential families, L35649–35652): `ι = (𝐃, 𝔢) ≠ (∅, ∅)`; every vertex domain is a
localisation domain `Y ∈ 𝒟_k` with `Y^♯ ⊂ R`; every large bond is a nonpivot bond with
`b^♯ ⊂ R` and avoids `𝔛⟨Y^v⟩`. -/
def MayerIndexAdmissible (valued : O → Prop) [DecidablePred valued]
    (R : Region ι D.L N K D.M (k + 1)) (i : MayerIndex ι D.L N K D.M k O) : Prop :=
  i ≠ (∅, ∅) ∧
    (∀ v ∈ i.1, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) v.1 ∧
      sharpRegion D.L N K D.M k v.1 ⊆ R) ∧
    ∀ l ∈ i.2, l ∉ levelPivotLinks D.L N K k ∧ linkSharp D.L N K D.M k l ⊆ R ∧
      l ∉ nonpivotIncidentLinks D.L N K D.M k (testedRegion valued i.1)

variable {J : Type*} [Fintype J]

open Classical in
/-- **The decoupling finite difference** `T(γ, ι) = ∑_{𝒦' ⊂ 𝒦} (-1)^{#𝒦 - #𝒦'} f(𝟏_{𝒦'})`,
`𝒦 = γ ∖ Z_∘^♯` (big cubes), `f(s) = 𝕁(Z_∘; s)[F] = 𝔍(C(Z_∘, s), Γ(Z_∘, s))[F]`
(II-19-30, L35731–35741; the conditioning integral `conditioningIntegral`, II-19-83), for an
integrand `F` on the fields of `Z_∘` and the Gaussian structure `G`. -/
def activityTerm
    (G : (Z₀ : Region ι D.L N K D.M k) → (Cubes ι D.L N K D.M (k + 1) → ℂ) →
      ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀) J)
    (γ : Region ι D.L N K D.M (k + 1)) (Z₀ : Region ι D.L N K D.M k)
    (F : (NonpivotIncidentCoord κ D N K k Z₀ → ℝ) → ℂ) : ℂ :=
  ∑ K' ∈ (γ \ sharpRegion D.L N K D.M k Z₀).powerset,
    (-1) ^ ((γ \ sharpRegion D.L N K D.M k Z₀).card - K'.card) *
      (G Z₀ fun Δ ↦ if Δ ∈ K' then 1 else 0).conditioningIntegral F

omit [Fintype n] [DecidableEq n] in
/-- With `𝒦` empty (`γ ⊂ Z_∘^♯`) the finite difference is the integral at `s = 0`. -/
theorem activityTerm_of_subset
    {G : (Z₀ : Region ι D.L N K D.M k) → (Cubes ι D.L N K D.M (k + 1) → ℂ) →
      ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀) J}
    {γ : Region ι D.L N K D.M (k + 1)} {Z₀ : Region ι D.L N K D.M k}
    (F : (NonpivotIncidentCoord κ D N K k Z₀ → ℝ) → ℂ)
    (h : γ ⊆ sharpRegion D.L N K D.M k Z₀) :
    activityTerm D N K k G γ Z₀ F = (G Z₀ fun _ ↦ 0).conditioningIntegral F := by
  classical
  rw [activityTerm, sdiff_eq_empty_iff_subset.2 h, powerset_empty, sum_singleton]
  simp

variable [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)] [Fintype O]

open Classical in
/-- **The index set** `𝓘(γ)` (II-19-30, L35731–35733): the admissible Mayer indices of `R` with
`Z_∘(ι)^♯ ⊂ γ`. -/
def mayerIndices (valued : O → Prop) [DecidablePred valued]
    (R γ : Region ι D.L N K D.M (k + 1)) : Finset (MayerIndex ι D.L N K D.M k O) :=
  univ.filter fun i ↦ MayerIndexAdmissible D N K k valued R i ∧
    sharpRegion D.L N K D.M k (mayerSupport D.L N K D.M k i) ⊆ γ

/-- **The Mayer activity** `𝗓(γ) = ∑_{ι ∈ 𝓘(γ)} T(γ, ι)` (II-19-30, L35734–35741) of the
Gaussian structure `G` and the potential families `𝕍` (sorts `valued`), at the threshold `𝔟`
and the bond parameters `t`. -/
def mayerActivity (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 : ℝ≥0∞)
    (t : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι → ℝ)
    (valued : O → Prop) [DecidablePred valued]
    (V : O → (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (G : (Z₀ : Region ι D.L N K D.M k) → (Cubes ι D.L N K D.M (k + 1) → ℂ) →
      ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀) J)
    (R γ : Region ι D.L N K D.M (k + 1)) : ℂ :=
  ∑ i ∈ mayerIndices D N K k valued R γ,
    activityTerm D N K k G γ (mayerSupport D.L N K D.M k i)
      (mayerIntegrand D N K k b 𝔟 t valued V i)

open Classical in
/-- **The polymers of a big region** `R`: the domains `γ ∈ 𝒟_{k+1}` with `γ ⊂ R` (II-19-31,
L35752–35756). -/
def domainPolymers (R : Region ι D.L N K D.M (k + 1)) :
    Finset (Region ι D.L N K D.M (k + 1)) :=
  R.powerset.filter (IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L (k + 1)))

/-- **The connected local interaction** `E(X) = ∑_{n ≥ 1} (1/n!) ∑_{γ_i ⊂ R, γ_i ∈ 𝒟_{k+1},
⋃ γ_i = X} ρ^T(γ_1, …, γ_n) ∏ 𝗓(γ_i)` (II-19-31, L35750–35759): the carrier's local cluster sum
(`localClusterSum`) of the Mayer activities on `domainPolymers R`, supports `γ ↦ γ`, under the
incompatibility of domains (`regionWallGraph`). -/
def localInteraction (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 : ℝ≥0∞)
    (t : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι → ℝ)
    (valued : O → Prop) [DecidablePred valued]
    (V : O → (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (G : (Z₀ : Region ι D.L N K D.M k) → (Cubes ι D.L N K D.M (k + 1) → ℂ) →
      ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀) J)
    (R X : Region ι D.L N K D.M (k + 1)) : ℂ :=
  (regionWallGraph ι (cubeCount (towerSize D.L N K) D.M D.L (k + 1))).localClusterSum id
    (mayerActivity D N K k b 𝔟 t valued V G R) (domainPolymers D N K k R) X

/-! ### One insertion (II-19-33, II-19-34) -/

variable (ι) in
/-- **A Mayer index with an insertion** `ι' = (𝐃, 𝔢, Y')` (L36343–36346): a Mayer index and the
domain `Y'` of the inserted family. -/
abbrev InsertionIndex (L N K M k : ℕ) (O : Type*) : Type _ :=
  MayerIndex ι L N K M k O × Region ι L N K M k

/-- **The support with an insertion** `Z_∘(ι') = Z_∘(𝐃, 𝔢) ∪ Y'` (II-19-33, L36352–36354). -/
def insertionSupport (i : InsertionIndex ι D.L N K D.M k O) : Region ι D.L N K D.M k :=
  mayerSupport D.L N K D.M k i.1 ∪ i.2

open Classical in
/-- **The tested region with an insertion** (L36346–36347): `Y^v`, and `Y'` if the inserted family
has sort `Σ_v`. -/
def insertionTestedRegion (valued : O → Prop) [DecidablePred valued] (valuedW : Prop)
    (i : InsertionIndex ι D.L N K D.M k O) : Region ι D.L N K D.M k :=
  testedRegion valued i.1.1 ∪ if valuedW then i.2 else ∅

/-- **The Mayer integrand with an insertion** `F'_{ι'}(B) = (-1)^{#𝔢⁺} in(B) out_𝔢(B)
∏_{(Y, o) ∈ 𝐃} (e^{𝕍^o(Y; B)} - 1) 𝕎(Y'; B)` (II-19-33, L36355–36360), tested first. -/
def insertionIntegrand (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 : ℝ≥0∞)
    (t : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι → ℝ)
    (valued : O → Prop) [DecidablePred valued]
    (V : O → (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (valuedW : Prop) (W : (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (i : InsertionIndex ι D.L N K D.M k O) :
    (NonpivotIncidentCoord κ D N K k (insertionSupport D N K k i) → ℝ) → ℂ :=
  mayerIntegrandOn D N K k b 𝔟 t (insertionSupport D N K k i)
    (insertionTestedRegion D N K k valued valuedW i) i.1.2 fun B ↦
      (∏ v ∈ i.1.1, (Complex.exp
        (V v.2 v.1 (restrictCoord D N K k (insertionSupport D N K k i) v.1 B)) - 1)) *
        W i.2 (restrictCoord D N K k (insertionSupport D N K k i) i.2 B)

/-- **The admissible indices with an insertion** (L36341–36351): the vertex and large-bond
conditions of `MayerIndexAdmissible`, the inserted domain `Y' ∈ 𝒟_k` with `Y'^♯ ⊂ R`, and `𝔢`
avoids the bonds incident to the whole tested region; `(𝐃, 𝔢)` may be empty. -/
def InsertionIndexAdmissible (valued : O → Prop) [DecidablePred valued] (valuedW : Prop)
    (R : Region ι D.L N K D.M (k + 1)) (i : InsertionIndex ι D.L N K D.M k O) : Prop :=
  (∀ v ∈ i.1.1, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) v.1 ∧
      sharpRegion D.L N K D.M k v.1 ⊆ R) ∧
    IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) i.2 ∧
    sharpRegion D.L N K D.M k i.2 ⊆ R ∧
    ∀ l ∈ i.1.2, l ∉ levelPivotLinks D.L N K k ∧ linkSharp D.L N K D.M k l ⊆ R ∧
      l ∉ nonpivotIncidentLinks D.L N K D.M k (insertionTestedRegion D N K k valued valuedW i)

open Classical in
/-- **The index set with an insertion**: the admissible `ι'` with `Z_∘(ι')^♯ ⊂ γ` (L36362–36364). -/
def insertionIndices (valued : O → Prop) [DecidablePred valued] (valuedW : Prop)
    (R γ : Region ι D.L N K D.M (k + 1)) : Finset (InsertionIndex ι D.L N K D.M k O) :=
  univ.filter fun i ↦ InsertionIndexAdmissible D N K k valued valuedW R i ∧
    sharpRegion D.L N K D.M k (insertionSupport D N K k i) ⊆ γ

/-- **The inserted activity** `𝗓'[𝕍; 𝕎](γ) = ∑_{ι'} T'(γ, ι')` (L36360–36364): the finite
difference of the conditioning integral of `F'_{ι'}` (`activityTerm`). -/
def insertionActivity (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 : ℝ≥0∞)
    (t : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι → ℝ)
    (valued : O → Prop) [DecidablePred valued]
    (V : O → (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (valuedW : Prop) (W : (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (G : (Z₀ : Region ι D.L N K D.M k) → (Cubes ι D.L N K D.M (k + 1) → ℂ) →
      ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀) J)
    (R γ : Region ι D.L N K D.M (k + 1)) : ℂ :=
  ∑ i ∈ insertionIndices D N K k valued valuedW R γ,
    activityTerm D N K k G γ (insertionSupport D N K k i)
      (insertionIntegrand D N K k b 𝔟 t valued V valuedW W i)

/-- **The cluster sum with one insertion** `E'[𝕍; 𝕎](X)` (II-19-34, L36366–36375): the
carrier's local cluster sum with one insertion (`localClusterInsertion`, factor `1/(n-1)!`) of
the activities `𝗓` and the inserted activity `𝗓'`. -/
def localInsertion (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 : ℝ≥0∞)
    (t : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι → ℝ)
    (valued : O → Prop) [DecidablePred valued]
    (V : O → (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (valuedW : Prop) (W : (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (G : (Z₀ : Region ι D.L N K D.M k) → (Cubes ι D.L N K D.M (k + 1) → ℂ) →
      ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀) J)
    (R X : Region ι D.L N K D.M (k + 1)) : ℂ :=
  (regionWallGraph ι (cubeCount (towerSize D.L N K) D.M D.L (k + 1))).localClusterInsertion id
    (mayerActivity D N K k b 𝔟 t valued V G R)
    (insertionActivity D N K k b 𝔟 t valued V valuedW W G R) (domainPolymers D N K k R) X

omit [Fintype ι] [Fintype n] [DecidableEq n] [NeZero D.L] [NeZero N]
  [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)] in
/-- **Witness: with no polymers the interaction vanishes**: `E(X) = 0` for the empty big region
(every cluster has at least one polymer and there is none). -/
theorem domainPolymers_empty :
    domainPolymers D N K k (∅ : Region ι D.L N K D.M (k + 1)) = ∅ := by
  classical
  refine eq_empty_of_forall_notMem fun γ hγ ↦ ?_
  rw [domainPolymers, mem_filter, mem_powerset, subset_empty] at hγ
  obtain ⟨rfl, h⟩ := hγ
  obtain ⟨x⟩ := h.nonempty
  simpa using x.2

end LatticeGauge.LargeField
