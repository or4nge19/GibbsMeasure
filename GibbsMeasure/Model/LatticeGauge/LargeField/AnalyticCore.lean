/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepInterface
public import GibbsMeasure.Model.LatticeGauge.LargeField.ComplexTowerDomain
public import GibbsMeasure.Model.LatticeGauge.RegularGlue
public import GibbsMeasure.Model.LatticeGauge.LargeField.SeparatedTower
public import GibbsMeasure.Model.LatticeGauge.LargeField.SharpRegion
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalBackground

/-!
# The simple domains of the YM3 analytic cores

YM3_main.tex (upstream `5d883a6`) §"Analytic cores and restriction", L37120–37166: at level
`1 ≤ j ≤ K`, in level-`j` units (bare spacing `η_j = L^{-j}`), a triple `P = (U, A′, 𝐉)` on
`Bd(X)` has the pair `𝐩(P) = (e^{i η_j A′} U, 𝐉)` (II-16-9), and the simple domain
`𝒬_j(X; b₀, b₁, c₀)` (II-16-12) bounds its curvature, a local real gauge on the boxes, the
complex perturbation and the current.

* `triplePair η P`: the pair of a triple (II-16-9), `twistedField` at spacing `η`.
* `injectiveBoxInnerLinks e x₀ s`: the inner links of an injective box (L37154–37157,
  L37164–37165), the box policy of the cube gauge of II-16-12 (the witness of
  `LatticeLink.IsInner` is `LatticeLink.isInner_univ`, RegularClass).
* `simpleDomain D o B N K j Ξ b₀ b₁ c₀`: `𝒬_j(X; b₀, b₁, c₀)` on the bare-site region `Ξ` of `X`
  (rs113 §9 Lane A), the instance of the carrier's `IsRegularDecompositionOn` at spacing
  `levelSpacing L j`, the box policy `injectiveBoxInnerLinks`, boxes of bare side at most
  `𝔬 L M L^j` (`⌊𝔬 L M L^j⌋₊`) and gauge bound `𝔬 L M B^{(cg)} b₀`.
* `mem_simpleDomain_iff`: the clauses `U ∈ SU(n)`, `A′, 𝐉 ∈ 𝔰𝔩(n)` and `𝐔 = e^{iη A′} U` of the
  carrier predicate hold for every triple; membership is conditions (1)–(3).
* `trivialTriple_mem_simpleDomain` (witness): `(1, 0, 0)` lies in every simple domain with
  positive radii, `𝔬`, `B^{(cg)}`.
* `simpleDomain_mono` (II-16-46, first sentence): the simple domains increase with each radius
  and pass to smaller regions.
* `restrictTriple D N K j' j Ξ P`: the restriction `ρ_X^{j'→j}` of (II-16-16), `(U, λA′, λ³𝐉)` on
  the links meeting `Ξ`, `λ = L^{-(j'-j)}`; its pair keeps the configuration
  (`triplePair_restrictTriple_of_meets`), and `restrictTriple_mem_simpleDomain` is (II-16-48) for
  the simple domains: `𝒬_{j'}(Y; b₀, b₁, c₀) → 𝒬_j(X; λb₀, λb₁, λ³c₀)`.

## The source reading

* `Bd(X)` is the set of bonds incident to `X` (one endpoint in `X`): the trivial-pair chart reads
  `𝔙(X)`, the pairs "on its incident fine bonds" (L42678–42682), as triples on `Bd(X)` (II-17-20);
  "`Q` contains both endpoints of every bond of `Bd(X)`" (L59596–59598) and "the endpoints of
  bonds in `Bd(Y)`" (L52807) are not the sites of the region. `Bd°(Z)` is the inner bonds. Hence
  "each inequality is required wherever its stencil lies in `Bd(X)`" (L37162–37164) is the
  carrier's reading of plaquettes and gradient cells whose links meet `Ξ` (`IsOn`,
  `GradCellOn`), and only the cube gauge, "on its inner bonds" (L37155–37157), changes the policy.
* The box side `𝔬LM` is in level-`j` units: a box of bare side `s` has side `s η_j`, so the boxes
  are those of bare side `s ≤ 𝔬 L M L^j`, i.e. `s ≤ ⌊𝔬 L M L^j⌋₊` for `𝔬 ≥ 0`. The constants `𝔬`
  and `B^{(cg)}` are fixed choices of the construction (first used here, L37155–37157): the
  arguments `o`, `Bcg`, instantiated at the construction's `boxRatio`, `cubeGaugeBound`.
* The domain conditions `1 ≤ j ≤ K`, `m' < m + K - j + 1`, `X ∈ 𝒟_{j-1}` (L37120–37121) are
  hypotheses of the theorems about `𝒬_j`, not part of the set.

## The analytic core (II-16-12, second part, L37167–37204)

* `finestComplexAverage L N K i W b`, `finestComplexAverageDefined`: the complex datum
  `M'(𝐔) = M^C_{𝐁'}(𝐔)` on a link of level `i` (L3873–3876, the complex branch at every step) and
  its domain ("every average defining `M'(𝐔)` exists", L3883).
* `towerQuotient`, `towerLog`: `M'(W)_j(b) V_{0,j}(b)⁻¹` against the real datum
  `V₀ = M'(U) = M^R_{𝐁'}(U)` (`finestAverage` by the one-step real maps `A`), and
  `B = i⁻¹ log` of it (L37199–37201, L3889–3891), on the reduced rows (`reducedRows`);
  `coe_towerLog_of_det_eq_one`: on the source domain the traceless part is the identity.
* `IsTowerBackground L N K o A aorb Ω W U η c₁ c₂ Y`: the averages exist, the quotients lie in
  `|V′V⁻¹ - 1| < 1`, some radius `ρ > sup |B|` admits the continuation `Φ_{V₀}`
  (`backgroundContinuationDefined`, W118's I-58-22 object), and the continued background
  (`backgroundContinuation`, the tower configuration (I-3-119)) satisfies the bounds on `Y`
  (`TowerBounds`, the current (I-2-7) with no projection). Witness `isTowerBackground_empty`.
* `twoLayerInterior` (`Z^{≀p}`, L37183–37186), `coreTower` (the truncated tower of `Z` under a
  rule, `ruleTower` of `SeparatedTower.lean`).
* `analyticCoreTriple D oc aorb N K A j Ξ b₀ b₁ c₀`: `𝒰°_j(X; b₀, b₁, c₀)`, the simple
  domain cut by the tower condition for every `(p, Z, 𝔯, m)`, for the data of `𝐔` and of `U`;
  `analyticCore`: its pairs. `analyticCoreTriple_zero`, witness
  `trivialTriple_mem_analyticCoreTriple_zero`, monotonicity `analyticCoreTriple_mono`,
  `analyticCore_mono` (II-16-46, first sentence, at the same level).

The core reads the simple domain at the construction's `𝔬 = boxRatio` and
`B^{(cg)} = cubeGaugeBound`, and the towers at its power `𝔐 = L^{𝔐'}` (`D.𝔐`). The combs `oc`,
the class constant `a_orb` of I-58-22 and YM3's one-step real map `𝓜` (`A`; the Lie-mean map at
`ω_M = 1/(200 L²)`, owed by lane W118) are parameters until the construction data carry them;
`R₁ = L^{r₁'}`, `M₁ = L^{m₁'}` are the existing tower-condition powers of `BalabanParameters`.

(II-16-48) for the cores is `restrictTriple_mem_analyticCoreTriple` (`CoreRestriction`).
The carrier's current with no projection is YM3's `J(U) = D_Uᵀ F_U` of (I-2-7) at two colours:
`current_eq_regionCurlTranspose` (FieldStrength; `det = 1`, at the bonds all of whose plaquettes
have their corners in the region).

NOT here (owed): the independence of the continued background of the
radius (Proposition I-3-117, the identity theorem); `det = 1` of the quotients on the source
domain (then `coe_towerLog_of_det_eq_one` gives the printed `i⁻¹ log`).
-/

@[expose] public section

open Complex
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-! ### The pair of a triple -/

/-- **The pair of a triple** (YM3_main II-16-9, L37126–37129): `𝐩(U, A′, 𝐉) = (𝐔, 𝐉)`,
`𝐔 = e^{i η A′} U` (`twistedField`), at the bare spacing `η` (`η_j = L^{-j}` in level-`j` units),
the real configuration read in `U(n)`. -/
noncomputable def triplePair {X : Type*} [AddCommGroup X] (η : ℝ) (P : Triple ι n X) :
    Pair ι n X :=
  (twistedField η (fun l ↦ ((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ))
      (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l)),
    fun l ↦ ((P.2.2 l : tracelessSubmodule n) : Matrix n n ℂ))

/-- **The trivial triple** `(1, 0, 0)` has the trivial pair `(1, 0)`. -/
theorem triplePair_one_zero_zero {X : Type*} [AddCommGroup X] (η : ℝ) :
    triplePair η ((1, 0, 0) : Triple ι n X) = (1, 0) := by
  refine Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_)
  · have h0 : (fun l : LatticeLink X ι ↦
        (((0 : Form ι n X) l : tracelessSubmodule n) : Matrix n n ℂ)) = 0 := rfl
    simp only [triplePair, h0, twistedField_zero, Function.comp_apply]
    exact Units.ext (by simp)
  · rfl

/-! ### The box policy and the simple domain -/

variable [Fintype ι]

/-- **The links of a YM3 box**: the inner links of an injective box (YM3_main II-16-12,
L37154–37157: "a real gauge … on its inner bonds"; L37164–37165: "boxes … with an injective
rectangular lift of equal side lengths"). Non-injective boxes carry no links, so their cube gauge
condition is empty. -/
def injectiveBoxInnerLinks {X : Type*} [AddCommGroup X] (e : ι → X) (x₀ : X) (s : ℕ)
    (l : LatticeLink X ι) : Prop :=
  IsInjectiveBox e x₀ s ∧ l.IsInner e (latticeBox e x₀ s)

/-- An inner link of a box meets it: the YM3 box policy lies inside Bałaban's. -/
theorem injectiveBoxInnerLinks_meets {X : Type*} [AddCommGroup X] {e : ι → X} {x₀ : X}
    {s : ℕ} {l : LatticeLink X ι} (h : injectiveBoxInnerLinks e x₀ s l) :
    l.Meets e (latticeBox e x₀ s) :=
  h.2.meets

variable [LinearOrder ι]

/-- **The simple domain** `𝒬_j(X; b₀, b₁, c₀)` (YM3_main II-16-12, L37150–37166) on the bare-site
region `Ξ` of `X ∈ 𝒟_{j-1}`, in level-`j` units (bare spacing `η_j = L^{-j}`, `levelSpacing L j`):
the triples `(U, A′, 𝐉)` with
1. `|∂U - 1| < b₀ η_j²`, and every injective cubic box in `Ξ` of side at most `𝔬 L M` (bare side
   `⌊𝔬 L M L^j⌋₊`) admits a real gauge `U^w = e^{i η_j A}` on its inner bonds with
   `|A|, |∇^{η_j} A| < 𝔬 L M B^{(cg)} b₀`;
2. `|A′|, |∇_U^{η_j} A′| < b₁`;
3. `|∂𝐔 - 1| < b₀ η_j²` and `|𝐉| < c₀`, `𝐔 = e^{i η_j A′} U`;
every inequality except the box gauge on the stencils whose links meet `Ξ` (`Bd(X)`, see the
module documentation). This is `IsRegularDecompositionOn` at the box policy
`injectiveBoxInnerLinks`, the group `SU(n)` and the pair `triplePair`. The parameters `o` and
`Bcg` are the construction constants `𝔬` and `B^{(cg)}`. -/
def simpleDomain (D : ConstructionData ι n) (o Bcg : ℝ) (N K j : ℕ)
    (Ξ : Set (BareSite ι D.L N K)) (b₀ b₁ c₀ : ℝ) : Set (Triple ι n (BareSite ι D.L N K)) :=
  {P | IsRegularDecompositionOn (Pi.single · 1) (injectiveBoxInnerLinks (Pi.single · 1))
    (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n) Ξ (levelSpacing D.L j)
    b₀ b₁ c₀ ⌊o * D.L * D.M * (D.L : ℝ) ^ j⌋₊ (o * D.L * D.M * Bcg * b₀)
    (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l))
    (fun l ↦ ((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ)) (triplePair (levelSpacing D.L j) P)}

/-- **Membership in the simple domain is conditions (1)–(3)** of II-16-12: the clauses
`U ∈ SU(n)`, `A′, 𝐉 ∈ 𝔰𝔲(n)^c = 𝔰𝔩(n, ℂ)` and `𝐔 = e^{i η_j A′} U` of the carrier predicate hold
for every triple (the forms are traceless by type,
`mem_complexLieAlgebra_specialUnitarySubgroup_iff`, and `𝐔` is the pair of the triple). -/
theorem mem_simpleDomain_iff {D : ConstructionData ι n} {o Bcg : ℝ} {N K j : ℕ}
    {Ξ : Set (BareSite ι D.L N K)} {b₀ b₁ c₀ : ℝ} {P : Triple ι n (BareSite ι D.L N K)} :
    P ∈ simpleDomain D o Bcg N K j Ξ b₀ b₁ c₀ ↔
      (PlaquettesNearOne (Pi.single · 1) Ξ (b₀ * levelSpacing D.L j ^ 2)
          (Unitary.toUnits ∘ fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l)) ∧
        HasCubeGaugeOn (Pi.single · 1) (injectiveBoxInnerLinks (Pi.single · 1))
          (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n) Ξ (levelSpacing D.L j)
          ⌊o * D.L * D.M * (D.L : ℝ) ^ j⌋₊ (o * D.L * D.M * Bcg * b₀)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l))) ∧
      IsSmallTwist (Pi.single · 1) Ξ (levelSpacing D.L j) b₁
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l))
          (fun l ↦ ((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ)) ∧
      PlaquettesNearOne (Pi.single · 1) Ξ (b₀ * levelSpacing D.L j ^ 2)
          (triplePair (levelSpacing D.L j) P).1 ∧
      ∀ l, l.Meets (Pi.single · 1) Ξ →
        ‖((P.2.2 l : tracelessSubmodule n) : Matrix n n ℂ)‖ < c₀ := by
  constructor
  · rintro ⟨-, -, hi, hii, h14, hJ⟩
    exact ⟨hi, hii, h14, fun l hl ↦ (hJ l hl).2⟩
  · rintro ⟨hi, hii, h14, hJ⟩
    exact ⟨fun l ↦ ⟨P.1 l, rfl⟩,
      fun l _ ↦ ⟨mem_complexLieAlgebra_specialUnitarySubgroup_iff.2 (P.2.1 l).2, rfl⟩, hi, hii,
      h14, fun l hl ↦ ⟨mem_complexLieAlgebra_specialUnitarySubgroup_iff.2 (P.2.2 l).2, hJ l hl⟩⟩

/-- **The trivial triple lies in every simple domain** with positive radii and constants
(witness of II-16-12): `(1, 0, 0) ∈ 𝒬_j(X; b₀, b₁, c₀)` for `L, 𝔬, B^{(cg)}, b₀, b₁, c₀ > 0`. -/
theorem trivialTriple_mem_simpleDomain {D : ConstructionData ι n} {o Bcg : ℝ} {N K j : ℕ}
    {Ξ : Set (BareSite ι D.L N K)} {b₀ b₁ c₀ : ℝ} (hL : 0 < D.L) (ho : 0 < o) (hB : 0 < Bcg)
    (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) (hc₀ : 0 < c₀) :
    ((1, 0, 0) : Triple ι n (BareSite ι D.L N K)) ∈ simpleDomain D o Bcg N K j Ξ b₀ b₁ c₀ := by
  have hU : (fun l ↦ Matrix.specialUnitaryGroup.toUnitary
      (((1, 0, 0) : Triple ι n (BareSite ι D.L N K)).1 l)) = 1 :=
    funext fun _ ↦ map_one _
  have hη : 0 < b₀ * levelSpacing D.L j ^ 2 :=
    mul_pos hb₀ (pow_pos (levelSpacing_pos hL j) 2)
  have hM : (0 : ℝ) < D.M := by
    rw [ConstructionData.M_eq]
    exact_mod_cast pow_pos hL _
  have hb : 0 < o * D.L * D.M * Bcg * b₀ :=
    mul_pos (mul_pos (mul_pos (mul_pos ho (by exact_mod_cast hL)) hM) hB) hb₀
  have h1 : (Unitary.toUnits ∘ (1 : LatticeLink (BareSite ι D.L N K) ι →
      unitary (Matrix n n ℂ))) = 1 := funext fun _ ↦ map_one _
  refine mem_simpleDomain_iff.2 ⟨⟨?_, ?_⟩, ⟨fun l _ ↦ ?_, fun l ν _ ↦ ?_⟩, ?_, fun l _ ↦ ?_⟩
  · rw [hU]
    exact plaquettesNearOne_one _ hη
  · rw [hU]
    exact hasCubeGaugeOn_one _ hb
  · simpa using hb₁
  · simpa [covariantGrad_apply] using hb₁
  · rw [triplePair_one_zero_zero, ← h1]
    exact plaquettesNearOne_one _ hη
  · simpa using hc₀

/-- **The simple domains increase with each radius and pass to smaller regions** (YM3_main
II-16-46, first sentence, L37216–37218, at the same level): for `𝔬, B^{(cg)} ≥ 0`. -/
theorem simpleDomain_mono {D : ConstructionData ι n} {o Bcg : ℝ} {N K j : ℕ}
    {Ξ Ξ' : Set (BareSite ι D.L N K)} {b₀ b₁ c₀ b₀' b₁' c₀' : ℝ} (ho : 0 ≤ o) (hB : 0 ≤ Bcg)
    (hΞ : Ξ' ⊆ Ξ) (hb₀ : b₀ ≤ b₀') (hb₁ : b₁ ≤ b₁') (hc₀ : c₀ ≤ c₀') :
    simpleDomain D o Bcg N K j Ξ b₀ b₁ c₀ ⊆ simpleDomain D o Bcg N K j Ξ' b₀' b₁' c₀' := by
  intro P hP
  refine IsRegularDecompositionOn.mono hP hΞ hb₀ hb₁ hc₀ le_rfl ?_
  have : (0 : ℝ) ≤ o * D.L * D.M * Bcg :=
    mul_nonneg (mul_nonneg (mul_nonneg ho (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hB
  exact mul_le_mul_of_nonneg_left hb₀ this

/-! ### Restriction between levels (II-16-16, II-16-48) -/

omit [Fintype n] [DecidableEq n] in
/-- **The spacings of two levels**: `η_{j'} = η_j λ`, `λ = L^{-(j' - j)}`, for `j ≤ j'`. -/
theorem levelSpacing_mul_levelSpacing_sub (L : ℕ) {j j' : ℕ} (h : j ≤ j') :
    levelSpacing L j * levelSpacing L (j' - j) = levelSpacing L j' := by
  rw [levelSpacing, levelSpacing, levelSpacing, ← mul_inv, ← pow_add, Nat.add_sub_cancel' h]

omit [Fintype n] [DecidableEq n] in
/-- A bound `x < λ^k c` by a power `k ≥ 1` of `0 < λ ≤ 1` gives `x < λ c` for `x ≥ 0`. -/
theorem lt_mul_of_lt_pow_mul {x c lam : ℝ} {k : ℕ} (hx : 0 ≤ x) (hl0 : 0 < lam)
    (hl1 : lam ≤ 1) (hk : k ≠ 0) (h : x < lam ^ k * c) : x < lam * c := by
  have hc : 0 < c := by
    by_contra hc
    have : lam ^ k * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hl0.le k) (not_lt.1 hc)
    linarith
  exact h.trans_le (mul_le_mul_of_nonneg_right (pow_le_of_le_one hl0.le hl1 hk) hc.le)

/-- **The restriction of a triple** `ρ_X^{j' → j}(U, A′, 𝐉) = (U|_X, λ A′|_X, λ³ 𝐉|_X)`,
`λ = L^{-(j'-j)}` (YM3_main (II-16-16), L37219–37223): on the links meeting the bare-site region
`Ξ` of `X` (`Bd(X)`), extended by the identity and zero (rs113 §1). The pair keeps its
configuration (`triplePair_restrictTriple_of_meets`). -/
noncomputable def restrictTriple (D : ConstructionData ι n) (N K j' j : ℕ)
    (Ξ : Set (BareSite ι D.L N K)) (P : Triple ι n (BareSite ι D.L N K)) :
    Triple ι n (BareSite ι D.L N K) := by
  classical
  exact (fun l ↦ if l.Meets (Pi.single · 1) Ξ then P.1 l else 1,
    fun l ↦ if l.Meets (Pi.single · 1) Ξ then (levelSpacing D.L (j' - j) : ℂ) • P.2.1 l else 0,
    fun l ↦ if l.Meets (Pi.single · 1) Ξ then
      ((levelSpacing D.L (j' - j) ^ 3 : ℝ) : ℂ) • P.2.2 l else 0)

omit [Fintype ι] in
/-- **Restriction keeps the configuration of the pair** on the links meeting the region
(L37220–37221: "the pair has unchanged configuration"): `e^{i η_j λ A′} U = e^{i η_{j'} A′} U`. -/
theorem triplePair_restrictTriple_of_meets {D : ConstructionData ι n} {N K j' j : ℕ}
    (h : j ≤ j') {Ξ : Set (BareSite ι D.L N K)} {P : Triple ι n (BareSite ι D.L N K)}
    {l : LatticeLink (BareSite ι D.L N K) ι} (hl : l.Meets (Pi.single · 1) Ξ) :
    (triplePair (levelSpacing D.L j) (restrictTriple D N K j' j Ξ P)).1 l =
      (triplePair (levelSpacing D.L j') P).1 l := by
  classical
  simp only [triplePair, twistedField, restrictTriple, ite_eq_left hl, Submodule.coe_smul]
  congr 2
  rw [← levelSpacing_mul_levelSpacing_sub D.L h, Complex.ofReal_mul, smul_comm I, smul_smul]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **Restriction maps the simple domains into the simple domains** (YM3_main (II-16-48) for
`𝒬`, L37224–37249): for `j ≤ j'`, regions `Ξ ⊆ Ξ'` and `λ = L^{-(j'-j)}`,
`P ∈ 𝒬_{j'}(Y; b₀, b₁, c₀) ⇒ ρ_X^{j'→j} P ∈ 𝒬_j(X; λ b₀, λ b₁, λ³ c₀)`, for `𝔬 ≥ 0`. Boxes keep
their gauge with the potential `λ A`; potentials scale by `λ`, their differences by `λ²`
(L37241–37248). -/
theorem restrictTriple_mem_simpleDomain {D : ConstructionData ι n} {o Bcg : ℝ} {N K j j' : ℕ}
    {Ξ Ξ' : Set (BareSite ι D.L N K)} {b₀ b₁ c₀ : ℝ} (hL : 0 < D.L) (ho : 0 ≤ o) (h : j ≤ j')
    (hΞ : Ξ ⊆ Ξ') {P : Triple ι n (BareSite ι D.L N K)}
    (hP : P ∈ simpleDomain D o Bcg N K j' Ξ' b₀ b₁ c₀) :
    restrictTriple D N K j' j Ξ P ∈ simpleDomain D o Bcg N K j Ξ
      (levelSpacing D.L (j' - j) * b₀) (levelSpacing D.L (j' - j) * b₁)
      (levelSpacing D.L (j' - j) ^ 3 * c₀) := by
  classical
  obtain ⟨⟨h11, h12⟩, ⟨h13a, h13b⟩, h14, hJ⟩ := mem_simpleDomain_iff.1 hP
  set lam := levelSpacing D.L (j' - j) with hlam
  set R := restrictTriple D N K j' j Ξ P with hR
  have hl0 : 0 < lam := levelSpacing_pos hL _
  have hl1 : lam ≤ 1 := by
    rw [hlam, levelSpacing]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hL))
  have hη0 : 0 < levelSpacing D.L j := levelSpacing_pos hL j
  have hη : levelSpacing D.L j' = levelSpacing D.L j * lam :=
    (levelSpacing_mul_levelSpacing_sub D.L h).symm
  have hU (l : LatticeLink (BareSite ι D.L N K) ι) (hl : l.Meets (Pi.single · 1) Ξ) :
      R.1 l = P.1 l := by
    simp only [hR, restrictTriple, ite_eq_left hl]
  have hA (l : LatticeLink (BareSite ι D.L N K) ι) (hl : l.Meets (Pi.single · 1) Ξ) :
      ((R.2.1 l : tracelessSubmodule n) : Matrix n n ℂ) =
        (lam : ℂ) • ((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ) := by
    simp only [hR, restrictTriple, ite_eq_left hl, Submodule.coe_smul, ← hlam]
  have hJR (l : LatticeLink (BareSite ι D.L N K) ι) (hl : l.Meets (Pi.single · 1) Ξ) :
      ((R.2.2 l : tracelessSubmodule n) : Matrix n n ℂ) =
        ((lam ^ 3 : ℝ) : ℂ) • ((P.2.2 l : tracelessSubmodule n) : Matrix n n ℂ) := by
    simp only [hR, restrictTriple, ite_eq_left hl, Submodule.coe_smul, ← hlam]
  have hside : ⌊o * D.L * D.M * (D.L : ℝ) ^ j⌋₊ ≤ ⌊o * D.L * D.M * (D.L : ℝ) ^ j'⌋₊ := by
    refine Nat.floor_le_floor (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by exact_mod_cast hL) h) ?_)
    exact mul_nonneg (mul_nonneg ho (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  refine mem_simpleDomain_iff.2 ⟨⟨fun p hp ↦ ?_, fun x₀ s hs hsub ↦ ?_⟩,
    ⟨fun l hl ↦ ?_, fun l ν hl ↦ ?_⟩, fun p hp ↦ ?_, fun l hl ↦ ?_⟩
  · -- (1) the curvature of `U`
    have hpq : plaquetteHolonomy (Pi.single · 1)
        (Unitary.toUnits ∘ fun l ↦ Matrix.specialUnitaryGroup.toUnitary (R.1 l)) p =
        plaquetteHolonomy (Pi.single · 1)
          (Unitary.toUnits ∘ fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l)) p :=
      plaquetteHolonomy_congr_of_isOn (fun l hl ↦ by simp only [Function.comp_apply, hU l hl]) hp
    rw [hpq]
    have h' := (h11 p (hp.mono hΞ)).trans_eq
      (show b₀ * levelSpacing D.L j' ^ 2 = lam ^ 2 * (b₀ * levelSpacing D.L j ^ 2) by
        rw [hη]; ring)
    exact (lt_mul_of_lt_pow_mul (norm_nonneg _) hl0 hl1 two_ne_zero h').trans_eq (by ring)
  · -- (1) the box gauge: the gauge of the level `j'`, the potential `λ A`
    obtain ⟨u, Y, hu, hY, hgrad⟩ := h12 x₀ s (hs.trans hside) (hsub.trans hΞ)
    refine ⟨u, fun l ↦ lam • Y l, hu, fun l hl ↦ ⟨?_, ?_, ?_⟩, fun l ν hl ↦ ?_⟩
    · have hlm : l.Meets (Pi.single · 1) Ξ := Or.inl (hsub hl.2.1)
      have hgt : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (R.1 l)) l =
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
            (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l)) l := by
        simp only [gaugeTransform_apply, hU l hlm]
      rw [hgt, (hY l hl).1, smul_smul, ← hη]
    · change ‖((lam • Y l : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)‖ < _
      rw [selfAdjoint.val_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hl0,
        show o * D.L * D.M * Bcg * (lam * b₀) = lam * (o * D.L * D.M * Bcg * b₀) by ring]
      exact mul_lt_mul_of_pos_left (hY l hl).2.1 hl0
    · rw [selfAdjoint.val_smul, smul_comm]
      exact LieSubalgebra.smul_mem _ _ (hY l hl).2.2
    · have hg := hgrad l ν hl
      have heq : latticeGrad (Pi.single · 1) (levelSpacing D.L j)
          (fun l ↦ ((lam • Y l : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)) ν l =
          lam ^ 2 • latticeGrad (Pi.single · 1) (levelSpacing D.L j')
            (fun l ↦ ((Y l : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)) ν l := by
        simp only [latticeGrad_apply, selfAdjoint.val_smul, ← smul_sub, smul_smul, hη]
        congr 1
        have := hη0.ne'
        have := hl0.ne'
        field_simp
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hl0 2),
        show o * D.L * D.M * Bcg * (lam * b₀) = lam * (o * D.L * D.M * Bcg * b₀) by ring]
      exact lt_mul_of_lt_pow_mul (by positivity) hl0 hl1 two_ne_zero
        (mul_lt_mul_of_pos_left hg (pow_pos hl0 2))
  · -- (2) the perturbation
    beta_reduce
    rw [hA l hl, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl0]
    exact mul_lt_mul_of_pos_left (h13a l (hl.mono hΞ)) hl0
  · -- (2) its covariant difference
    have hcg : covariantGrad (Pi.single · 1) (levelSpacing D.L j)
        (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (R.1 l))
        (fun l ↦ ((R.2.1 l : tracelessSubmodule n) : Matrix n n ℂ)) ν l =
        lam ^ 2 • covariantGrad (Pi.single · 1) (levelSpacing D.L j')
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l))
          (fun l ↦ ((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ)) ν l := by
      rw [covariantGrad_apply, covariantGrad_apply, hU _ hl.2.2, hA _ hl.1, hA _ hl.2.1, hη,
        Complex.coe_smul, Complex.coe_smul, mul_smul_comm, smul_mul_assoc, ← smul_sub,
        smul_smul, smul_smul]
      congr 1
      have := hη0.ne'
      have := hl0.ne'
      field_simp
    rw [hcg, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hl0 2)]
    exact lt_mul_of_lt_pow_mul (by positivity) hl0 hl1 two_ne_zero
      (mul_lt_mul_of_pos_left (h13b l ν (hl.mono hΞ)) (pow_pos hl0 2))
  · -- (3) the curvature of `𝐔`
    have hpq : plaquetteHolonomy (Pi.single · 1) (triplePair (levelSpacing D.L j) R).1 p =
        plaquetteHolonomy (Pi.single · 1) (triplePair (levelSpacing D.L j') P).1 p :=
      plaquetteHolonomy_congr_of_isOn (fun l hl ↦ triplePair_restrictTriple_of_meets h hl) hp
    rw [hpq]
    have h' := (h14 p (hp.mono hΞ)).trans_eq
      (show b₀ * levelSpacing D.L j' ^ 2 = lam ^ 2 * (b₀ * levelSpacing D.L j ^ 2) by
        rw [hη]; ring)
    exact (lt_mul_of_lt_pow_mul (norm_nonneg _) hl0 hl1 two_ne_zero h').trans_eq (by ring)
  · -- (3) the current
    rw [hJR l hl, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hl0 3)]
    exact mul_lt_mul_of_pos_left (hJ l (hl.mono hΞ)) (pow_pos hl0 3)


/-! ### The averaged data of a tower (YM3 L3868–3903) -/

section TowerData

variable {L N K : ℕ}

variable [NeZero L] [NeZero N]

variable (L N K) in
/-- **The quotient of the averaged data** on a reduced row (YM3 II-16-12, L37174–37176, L37200;
L3883–3887): `M'(W)_j(b) V_{0,j}(b)⁻¹`, the complex average of `W` (`finestComplexAverage`)
against the real datum `V₀ = M'(U) = M^R_{𝐁'}(U)` of the global real averages of `U` by the
one-step maps `A` (`finestAverage`), on the reduced rows of `Ω` (`reducedRows`, inward bonds
omitted). -/
noncomputable def towerQuotient
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (Ω : ℕ → Finset (BareSite ι L N K))
    (W : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ) (U : LevelField ι n L N K)
    (r : RowIndex (reducedRows L N K Ω)) : (Matrix n n ℂ)ˣ :=
  finestComplexAverage L N K r.1 W r.2.1 *
    (Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (finestAverage L N r.1 U r.2.1 A)))⁻¹

variable (L N K) in
/-- **The logarithmic perturbation of the averaged data** (YM3 L37199–37201, L3889–3891):
`B_j(b) = i⁻¹ log [M'(W)_j(b) V_{0,j}(b)⁻¹]`, `log` the logarithmic series (`seriesLog`, YM3
L882–886), read through the traceless part (`toTraceless`) as in `oneStepConstraint`: on the
source domain (`SL(2, ℂ)` quotients in the ball `|V′V⁻¹ - 1| < 1`) the logarithm is traceless. -/
noncomputable def towerLog (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (Ω : ℕ → Finset (BareSite ι L N K))
    (W : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ) (U : LevelField ι n L N K) :
    RowField n (reducedRows L N K Ω) := fun r ↦
  toTraceless n ((-Complex.I) •
    NormedSpace.seriesLog ℂ (towerQuotient L N K A Ω W U r : Matrix n n ℂ))

/-- **On the source domain the perturbation is the printed `i⁻¹ log`** (L37199–37201): for at most
three colours, if the quotient has determinant one and lies in the logarithm ball, its series
logarithm is traceless (`Matrix.trace_seriesLog_eq_zero_of_det_eq_one`) and the traceless part is
the identity. -/
theorem coe_towerLog_of_det_eq_one
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    {Ω : ℕ → Finset (BareSite ι L N K)}
    {W : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ} {U : LevelField ι n L N K}
    (r : RowIndex (reducedRows L N K Ω))
    (hW : ‖(towerQuotient L N K A Ω W U r : Matrix n n ℂ) - 1‖ < 1)
    (hdet : (towerQuotient L N K A Ω W U r : Matrix n n ℂ).det = 1) (hn : Fintype.card n < 4) :
    (towerLog L N K A Ω W U r : Matrix n n ℂ) =
      (-Complex.I) • NormedSpace.seriesLog ℂ (towerQuotient L N K A Ω W U r : Matrix n n ℂ) := by
  rw [towerLog, coe_toTraceless, Matrix.tracelessPartCLM_of_trace_eq_zero]
  rw [Matrix.trace_smul, Matrix.trace_seriesLog_eq_zero_of_det_eq_one hW hdet hn, smul_zero]

variable (L N K) in
/-- **The tower condition of the analytic core** at a region sequence `Ω`, for the complex field
`W` over the real configuration `U` (YM3 II-16-12, L37172–37197, L37199–37204; the tower
configuration (I-3-119), L3868–3903): every complex average on the reduced rows of `Ω` exists,
every quotient lies in the logarithm ball `|V′V⁻¹ - 1| < 1`, and some radius `ρ > sup |B|` admits
the continuation `Φ_{V₀}` of the real background (`backgroundContinuationDefined`: `B` in the row
ball `𝓑_ρ`, and a continuation on `𝓑_ρ` with the combs `o`, the one-step maps `A` and the class
constant `a_orb`); the continued background `U_n(M'(W)) = Φ_{V₀}(B)` (`backgroundContinuation`)
satisfies the bounds on `Y` (`TowerBounds`: the plaquettes with a corner in `Y` within `c₁` of
`1`, the current `J = D_Uᵀ F_U` of (I-2-7), at the spacing `η` and with no projection, below `c₂`
on the links with an end point in `Y`). -/
def IsTowerBackground (o : List ι)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) (aorb : ℝ)
    (Ω : ℕ → Finset (BareSite ι L N K))
    (W : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ) (U : LevelField ι n L N K)
    (η c₁ c₂ : ℝ) (Y : Set (BareSite ι L N K)) : Prop :=
  (∀ r : RowIndex (reducedRows L N K Ω), finestComplexAverageDefined L N K r.1 W r.2.1 ∧
      ‖(towerQuotient L N K A Ω W U r : Matrix n n ℂ) - 1‖ < 1) ∧
    ∃ ρ : ℝ, backgroundContinuationDefined L N K o Ω A aorb ρ
        (fun r ↦ finestAverage L N r.1 U r.2.1 A) (towerLog L N K A Ω W U) ∧
      TowerBounds (Pi.single · 1) (ContinuousLinearMap.id ℂ (Matrix n n ℂ)) η c₁ c₂ Y
        (backgroundContinuation L N K o Ω A aorb ρ (fun r ↦ finestAverage L N r.1 U r.2.1 A)
          (towerLog L N K A Ω W U))

/-- **The tower condition increases with the bounds.** -/
theorem IsTowerBackground.mono {o : List ι}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} {aorb : ℝ}
    {Ω : ℕ → Finset (BareSite ι L N K)}
    {W : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ} {U : LevelField ι n L N K}
    {η c₁ c₂ c₁' c₂' : ℝ} {Y : Set (BareSite ι L N K)}
    (h : IsTowerBackground L N K o A aorb Ω W U η c₁ c₂ Y) (h₁ : c₁ ≤ c₁') (h₂ : c₂ ≤ c₂') :
    IsTowerBackground L N K o A aorb Ω W U η c₁' c₂' Y := by
  obtain ⟨h0, ρ, hρ, hb⟩ := h
  exact ⟨h0, ρ, hρ, fun p hp ↦ (hb.1 p hp).trans_le h₁, fun l hl ↦ (hb.2 l hl).trans_le h₂⟩

/-- **Witness of the tower condition**: over the empty region sequence (no reduced rows) every
field satisfies it at positive bounds, for `a_orb > 0`: the continuation there is the flat field
(`axialCritical_empty`). -/
theorem isTowerBackground_empty [Nonempty n] (o : List ι)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) {aorb : ℝ}
    (haorb : 0 < aorb) (W : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (U : LevelField ι n L N K) (η : ℝ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (Y : Set (BareSite ι L N K)) :
    IsTowerBackground L N K o A aorb (fun _ ↦ ∅) W U η c₁ c₂ Y := by
  have hR : ∀ r : RowIndex (reducedRows L N K fun _ ↦ (∅ : Finset (BareSite ι L N K))),
      False := fun r ↦
    (Finset.eq_empty_iff_forall_notMem.1 (reducedRows_empty r.1) r.2.1) r.2.2
  have hB : towerLog L N K A (fun _ ↦ ∅) W U = rowFieldOfReal 0 := funext fun r ↦ (hR r).elim
  have hB0 : (rowFieldOfReal 0 : RowField n (reducedRows L N K fun _ ↦
      (∅ : Finset (BareSite ι L N K)))) = 0 := funext fun r ↦ (hR r).elim
  have hball : rowFieldOfReal 0 ∈ Metric.ball (0 : RowField n (reducedRows L N K fun _ ↦
      (∅ : Finset (BareSite ι L N K)))) 1 := by
    rw [hB0]
    exact Metric.mem_ball_self one_pos
  have hex : ∃ Φ, IsBackgroundContinuation L N K o (fun _ ↦ ∅) A aorb 1
      (fun r ↦ finestAverage L N r.1 U r.2.1 A) Φ :=
    ⟨_, isBackgroundContinuation_one_empty o A haorb 1 _⟩
  have hΦ : backgroundContinuation L N K o (fun _ ↦ ∅) A aorb 1
      (fun r ↦ finestAverage L N r.1 U r.2.1 A) (towerLog L N K A (fun _ ↦ ∅) W U) = 1 := by
    funext l
    refine Units.ext ?_
    rw [hB, (isBackgroundContinuation_backgroundContinuation hex).2.2 0 hball l,
      axialCritical_empty o A haorb]
    simp
  refine ⟨fun r ↦ (hR r).elim, 1, ⟨by rw [hB]; exact hball, hex⟩, ?_⟩
  rw [hΦ]
  exact towerBounds_of_flat _ _ hc₁ hc₂ fun p _ ↦ by simp [plaquetteHolonomy, squareHolonomy]

end TowerData

/-! ### The analytic core (II-16-12, second part) -/

section Core

variable (L N K M q : ℕ) in
/-- **The two-layer interior** `Z^{≀p} = ⋃{□ ∈ π_{p-1} : □^{∼2} ⊂ Z}` (YM3 II-16-12,
L37183–37186) of a region `Z` of level `q = p - 1`: its cubes whose touching enlargement taken
twice (`touchRegion`) lies in `Z`. -/
def twoLayerInterior (Z : Region ι L N K M q) : Region ι L N K M q :=
  Z.filter fun c ↦ touchRegion L N K M q (touchRegion L N K M q {c}) ⊆ Z

/-- The two-layer interior lies in the region. -/
theorem twoLayerInterior_subset {L N K M q : ℕ} (Z : Region ι L N K M q) :
    twoLayerInterior L N K M q Z ⊆ Z :=
  Finset.filter_subset _ _

/-- **The truncated tower of a domain** (YM3 II-16-12, L37169–37172: "the tower of `Z`" under
the rule `r`, truncated at depth `m`): the tower `ruleTower` of the bare sites of the cubes `Z` of
level `q` (`domainSites`), from the bare level, with the powers `𝔐 = L^{𝔐'}`, `R₁ = L^{r₁'}`,
`M₁ = L^{m₁'}` of the construction (YM3 L2220–2221), truncated after depth `m`
(`truncatedDomains`: empty beyond). -/
noncomputable def coreTower (N K : ℕ) (D : ConstructionData ι n) [NeZero D.L] [NeZero N]
    (r : TowerRule) (q : ℕ) (Z : Region ι D.L N K D.M q) (m : ℕ) :
    ℕ → Finset (BareSite ι D.L N K) := by
  classical
  exact truncatedDomains (ruleTower r D.L D.𝔐 (D.L ^ D.r₁') (D.L ^ D.m₁') 0
    (Finset.univ.filter (· ∈ domainSites (towerSize D.L N K) D.M D.L q Z))) m

/-- **The analytic core** `𝒰°_j(X; b₀, b₁, c₀)` (YM3 II-16-12, second part, L37167–37197) on the
bare-site region `Ξ` of `X`: the triples of the simple domain `𝒬_j(X; b₀, b₁, c₀)`
(`simpleDomain`) such that for every `1 ≤ p ≤ j`, every `Z ∈ 𝒟_{p-1}` (`IsLocalizationDomain`)
with `Z ⊂ X`, both tower rules and every truncation `1 ≤ m ≤ p`, the tower condition
(`IsTowerBackground`) holds on the truncated tower of `Z` (`coreTower`) for the complex datum of
`𝐔 = e^{i η_j A′} U` and for the datum of `U` ("Require the same existence and bounds for the
datum from `U`", L37193–37194), with `c = b₀ L^{-(j-p)}`, the bounds `|∂U_m^𝔯 - 1| < c L^{-2p}`
and `|J_m^𝔯| < c L^{2(m-p)}` (current at the spacing `η_m`) on `Z^{≀p}` (`twoLayerInterior`,
eq:analytic-core-tower-bounds, L37187–37192). "When `c₀ = b₀`, omit the final radius" is the
notation `𝒰°_j(X; b₀, b₁)`. The simple domain is read at the construction's `𝔬`, `B^{(cg)}`
(`boxRatio`, `cubeGaugeBound`); the background data are the combs `oc`, the class constant
`a_orb` and the one-step real maps `A` (YM3's `𝓜`). -/
def analyticCoreTriple (D : ConstructionData ι n) [NeZero D.L] (oc : List ι)
    (aorb : ℝ) (N K : ℕ) [NeZero N]
    (A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i) (j : ℕ)
    (Ξ : Set (BareSite ι D.L N K)) (b₀ b₁ c₀ : ℝ) : Set (Triple ι n (BareSite ι D.L N K)) :=
  simpleDomain D D.boxRatio D.cubeGaugeBound N K j Ξ b₀ b₁ c₀ ∩
    {P | ∀ p, 1 ≤ p → p ≤ j → ∀ Z : Region ι D.L N K D.M (p - 1),
      IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L (p - 1)) Z →
      domainSites (towerSize D.L N K) D.M D.L (p - 1) Z ⊆ Ξ →
      ∀ (r : TowerRule) (m : ℕ), 1 ≤ m → m ≤ p →
        ∀ W ∈ ({(triplePair (levelSpacing D.L j) P).1,
            fun l ↦ Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (P.1 l))} :
              Set (LatticeLink (BareSite ι D.L N K) ι → (Matrix n n ℂ)ˣ)),
          IsTowerBackground D.L N K oc A aorb (coreTower N K D r (p - 1) Z m) W P.1
            (levelSpacing D.L m) (b₀ * levelSpacing D.L (j - p) * levelSpacing D.L p ^ 2)
            (b₀ * levelSpacing D.L (j - p) * levelSpacing D.L (p - m) ^ 2)
            (domainSites (towerSize D.L N K) D.M D.L (p - 1)
              (twoLayerInterior D.L N K D.M (p - 1) Z))}

/-- **The analytic core of pairs** (YM3 II-16-12, L37196–37197: "A pair lies in the core if it is
the pair of a triple in the core"): the image of `analyticCoreTriple` under `triplePair` at the
spacing `η_j`. -/
noncomputable def analyticCore (D : ConstructionData ι n) [NeZero D.L] (oc : List ι) (aorb : ℝ)
    (N K : ℕ) [NeZero N]
    (A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i) (j : ℕ)
    (Ξ : Set (BareSite ι D.L N K)) (b₀ b₁ c₀ : ℝ) : Set (Pair ι n (BareSite ι D.L N K)) :=
  triplePair (levelSpacing D.L j) '' analyticCoreTriple D oc aorb N K A j Ξ b₀ b₁ c₀

variable {D : ConstructionData ι n} [NeZero D.L] {oc : List ι} {aorb : ℝ}
  {N K : ℕ} [NeZero N] {A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i}

/-- The analytic core lies in the simple domain (YM3 II-16-12: "the subset satisfying the following
additional conditions"). -/
theorem analyticCoreTriple_subset_simpleDomain (j : ℕ) (Ξ : Set (BareSite ι D.L N K))
    (b₀ b₁ c₀ : ℝ) : analyticCoreTriple D oc aorb N K A j Ξ b₀ b₁ c₀ ⊆
      simpleDomain D D.boxRatio D.cubeGaugeBound N K j Ξ b₀ b₁ c₀ :=
  Set.inter_subset_left

/-- **At level `0` the analytic core is the simple domain** (no `1 ≤ p ≤ 0`). -/
theorem analyticCoreTriple_zero (Ξ : Set (BareSite ι D.L N K)) (b₀ b₁ c₀ : ℝ) :
    analyticCoreTriple D oc aorb N K A 0 Ξ b₀ b₁ c₀ =
      simpleDomain D D.boxRatio D.cubeGaugeBound N K 0 Ξ b₀ b₁ c₀ :=
  Set.inter_eq_left.2 fun _ _ _ hp hp0 ↦ absurd (hp.trans hp0) (by norm_num)

/-- **Witness of the analytic core**: the trivial triple `(1, 0, 0)` lies in the core of level `0`
for positive radii, `𝔬`, `B^{(cg)}`. -/
theorem trivialTriple_mem_analyticCoreTriple_zero (ho : 0 < D.boxRatio)
    (hB : 0 < D.cubeGaugeBound)
    (Ξ : Set (BareSite ι D.L N K)) {b₀ b₁ c₀ : ℝ} (hb₀ : 0 < b₀) (hb₁ : 0 < b₁)
    (hc₀ : 0 < c₀) :
    ((1, 0, 0) : Triple ι n (BareSite ι D.L N K)) ∈
      analyticCoreTriple D oc aorb N K A 0 Ξ b₀ b₁ c₀ := by
  rw [analyticCoreTriple_zero]
  exact trivialTriple_mem_simpleDomain (Nat.pos_of_ne_zero (NeZero.ne D.L)) ho hB hb₀ hb₁ hc₀

/-- **The analytic cores increase with each radius and pass to smaller regions** (YM3 II-16-46,
first sentence, L37216–37218, at the same level), for `𝔬, B^{(cg)} ≥ 0`. -/
theorem analyticCoreTriple_mono (ho : 0 ≤ D.boxRatio) (hB : 0 ≤ D.cubeGaugeBound) {j : ℕ}
    {Ξ Ξ' : Set (BareSite ι D.L N K)} {b₀ b₁ c₀ b₀' b₁' c₀' : ℝ} (hΞ : Ξ' ⊆ Ξ)
    (hb₀ : b₀ ≤ b₀') (hb₁ : b₁ ≤ b₁') (hc₀ : c₀ ≤ c₀') :
    analyticCoreTriple D oc aorb N K A j Ξ b₀ b₁ c₀ ⊆
      analyticCoreTriple D oc aorb N K A j Ξ' b₀' b₁' c₀' := by
  rintro P ⟨hP, hT⟩
  refine ⟨simpleDomain_mono ho hB hΞ hb₀ hb₁ hc₀ hP,
    fun p hp hpj Z hZ hZΞ r m hm hmp W hW ↦
      (hT p hp hpj Z hZ (hZΞ.trans hΞ) r m hm hmp W hW).mono ?_ ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb₀ (levelSpacing_nonneg _ _)) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb₀ (levelSpacing_nonneg _ _)) (sq_nonneg _)

/-- **The analytic cores of pairs increase with each radius and pass to smaller regions.** -/
theorem analyticCore_mono (ho : 0 ≤ D.boxRatio) (hB : 0 ≤ D.cubeGaugeBound) {j : ℕ}
    {Ξ Ξ' : Set (BareSite ι D.L N K)} {b₀ b₁ c₀ b₀' b₁' c₀' : ℝ} (hΞ : Ξ' ⊆ Ξ)
    (hb₀ : b₀ ≤ b₀') (hb₁ : b₁ ≤ b₁') (hc₀ : c₀ ≤ c₀') :
    analyticCore D oc aorb N K A j Ξ b₀ b₁ c₀ ⊆
      analyticCore D oc aorb N K A j Ξ' b₀' b₁' c₀' :=
  Set.image_mono (analyticCoreTriple_mono ho hB hΞ hb₀ hb₁ hc₀)

end Core

end LatticeGauge.LargeField
