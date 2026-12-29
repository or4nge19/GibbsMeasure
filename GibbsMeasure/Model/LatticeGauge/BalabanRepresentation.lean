/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SmallFieldStep
public import GibbsMeasure.Model.LatticeGauge.OneLoop
public import GibbsMeasure.Model.LatticeGauge.WilsonMeasure
public import GibbsMeasure.Model.LatticeGauge.LargeField.BalabanDomains
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Pow.WaitingAbsorption
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage

/-!
# Bałaban's representation of the Wilson torus and its running coupling

The statement of [CA] Theorem 0 reads its cutoff off Bałaban's run of inverse couplings:
`x₀ = g₀⁻²`, `x_{k+1} = x_k - β_{k+1}` with `β_{k+1}` Bałaban's coupling increment
(CMP 109 (1.20)–(1.22); [CA] Definition 1.2:def-couplings), and `K(g₀, g)` the first passage of
`x` below `g⁻² + B♯`. This file makes that run a property of a representation of the Wilson
measure, with nothing free.

* `BalabanParameters`: the letters of the order of choice ([CA] Notation 2.1, (H3), Notation 2.3)
  read by the statements: the Stage-0 exponent `r` of `R(g)`, `p₀`, `q`, and the exponent `κ₀`
  of CMP 119 (2.31); the barycentre tolerances of the
  averaged contour variables (CMP 109 (0.9)–(0.12), the carrier's `r`, `ε`); the one-loop
  constant `c₂`; the exponents of the large cubes `M₁ = L^{m'₁}` and of the gap number
  `R₁ = L^{r'₁}` of the maximal domains (CMP 99 (1985), 75, (1.3)–(1.4)), read by the tower
  condition (iv); the cube exponent `m'`, `M = L^{m'}`; the constants `O(1)`, `O(1) B` of the cube
  gauge condition (CMP 109 (1.12)) and the radii `α₁`, `α₀` of the analyticity domains
  (CMP 109 (1.11)–(1.14), Theorem 3); the bound `C_β` on the unmarked increments; the Stage-7
  constant `C′` of the large-field increment bound `ς̄(γ) = C′ γ^{κ₀ - 8}`
  (`largeFieldIncrementBound`, ceiling `EventuallyChosen.largeFieldIncrementBound_le`); the
  small-field thresholds `ε₀`, `ε₁`. The slopes of clause (0) are the printed
  `B♯ = C_β + ς̄(γ)` (`bSharp`) and `λ♯ = c₀/2 − ς̄(γ)` (`lambdaSharp`); `B̄ = C_β + 1` (`bBar`)
  is [CA]'s `γ`-free upper bound of `B♯` (1.2:eq-flow-constants-2), `m_𝕋` (`volumeFloor`) is
  [CA] (1.2:eq-flow-constants-3),
  and `analyticityDomains` are Bałaban's spaces `𝒰^c_j(X, α₀, α₁)` at these constants (conditions
  (i)–(iv), the carrier's `balabanDomains`); that the regular pairs at smaller radii lie in them
  (CMP 109 p. 262) is the statement `RegularPairsInDomains`, owed in lgt `Challenge`.
* `EventuallyChosen P`: `P` holds for every choice made far enough along the order of choice:
  every letter is chosen above (resp. below) a floor (resp. ceiling) depending on the earlier
  letters, `L` odd. All conditions of [CA]'s order of choice are one-sided ([CA] Notation 2.2, (H3);
  Definition 2.3:def-order-table; Lemma 2.4:lem-no-cycle), so this is the form in which the
  owed theorems are stated and combined (`EventuallyChosen.and`); a choice exists
  (`EventuallyChosen.exists_choice`).
* `blockFieldLaw`: the law of the block field `V_k = 𝓜^k U` of level `k` under the Wilson
  measure of the finest level, the image of the Wilson measure under the `k`-fold block average by
  [CA]'s extended map `𝓜` (`torusSpecialUnitaryExtendedBlockAverageMap`): the exact push-forward
  `𝐓^k ρ₀` of [CA] (1.5:eq-block-average-3). Bałaban's effective density is
  `ρ_k = (𝐑𝐓)^k ρ₀` ([CA] (1.5:eq-densities-2)); the large-field operation `𝐑` has no Lean
  object yet, and the two agree until `𝐑` first acts.
* `couplingKernelOnTorus`: [CA] (4.2:eq-increment-1)–(4.2:eq-increment-2) (CMP 109 (1.20)) on one
  torus: the kernel `Π_{01}(u)`, the second variation of the level-`j` terms of effective-action
  data at Bałaban's minimal configurations `U_j(e^{iB})` in the bonds `(u, 0)`, `(0, 1)`, in a
  colour direction of norm one for `⟨Y₁, Y₂⟩ = tr (Y₁ Y₂)`, `tr 𝟙 = 1` ([CA] L3881–3884,
  `colourNormSq`). The increment is the second moment `∑_u Π_{01}(u) u₀ u₁` of the limit kernel
  on `ℤ⁴` ([CA] (4.2:eq-increment-3), CMP 109 (1.22)), with no other normalisation.
* `runEffectiveAction`: the small-field effective actions (CMP 109 (0.17)–(0.19)) of the Wilson
  measure run with the couplings `x_k^{-1/2}`, the windows around the constructed critical
  configuration of the torus (2.2)–(2.3) (`LargeField.domainStepCritical` at `Ω_j = univ`). They
  read the couplings of the steps above their level only (`smallFieldSequence_congr`).
* `IsBalabanRepresentation N L 𝔭 γ g₀ x D`: the family `D p` of effective-action data on the
  tori `(ℤ/2L^p)⁴` represents these actions (CMP 109 Theorem 3 on the whole torus; the form on
  domains is `LargeField.SmallFieldStepOnDomains`): its couplings are `x_k^{-1/2}`, related by
  (0.20) `g_k⁻² = g_{k+1}⁻² + β_{k+1}(g_k)`, its terms satisfy the conclusions of Theorem 3 that the
  statements read (analyticity on the domains (1.12), gauge invariance (1.19) under
  `SL(N, ℂ) = SU(N)^c`, lattice symmetry, p. 263), and every action has
  a version, continuous on the fields of small Wilson action, equal to the real action (1.6) of
  `D p` through every minimal configuration up to a constant. The increment `x_k - x_{k+1}` is the
  second moment of the bondwise limit `T ↗ ℤ⁴` of the kernels `couplingKernelOnTorus` of the
  level-`(k+1)` terms ([CA] (4.2:eq-increment-3), CMP 109 (1.22)). The level `k + 1`
  is represented as soon as the steps `0, …, k` are in Bałaban's regime `g_j ≤ γ`: the step from
  level `k` runs at `g_k`, and with (0.20) the action of level `k + 1` reads no other coupling.
  That two representations have the same run up to and including its first exit from the regime
  is conditional on the existence and nesting of minimal configurations on the levels of the tower
  (register HT-C, owed); it is not proved here.
* `IsFirstPassageSequence`: the sequences of [CA] (ii-𝕋-b), (ii-ℝ⁴): bare couplings with their
  representations, first-passage cutoffs `K_j → ∞` and torus exponents `m_j → ∞` above `m_𝕋`.

**Which run Theorem 0 reads.** CMP 119 (2.18) writes the density as a sum over the admissible
sequences of domains, with the action (2.23) `A_k = -g_k⁻² A + E_k + R_k + B_k - ℰ_k`: `E_k` the
regular part, fully renormalised (p. 259), `R_k` the terms of the R-operations, renormalised for
the vacuum energy only (p. 259), `B_k` the terms near the large-field regions. At p. 271 the old
R-terms `R_k = ∑_{i ≤ k₁} R^{(i)}` are included into `E_k` ("we include it into `E_k`"), and in §3
the terms `R''^{(k+1)}` localised in `Λ_{k+1}` into `E^{(k+1)}`: from then on they belong to the
regular family, which carries the coupling renormalisation. [CA] reads the increment in the same
way (L3595–3601: off the whole-lattice small-field effective action "into which the large-field
remainders of earlier steps have been merged", the construction `𝒮₀` of L9788; Proposition
4.7:prop-coupling-increment (a): `β_{k+1} = β^𝔄_{k+1} + β^ℜ_{k+1}`, the coefficients (CMP 109
(5.42)) of the regular and of the large-field-descended sub-families). So CMP 119 and [CA] agree:
the cutoff `K(g₀, g)` of Theorem 0 is the first passage of this merged run.

`IsBalabanRepresentation` represents the term of (2.18) without large-field regions
(`Z_j = ∅`, `𝐓_k` the identity, `R_k = B_k = 0`), whose action is CMP 109's small-field action. Its
increments are those of the regular family alone, `β^𝔄`: **its run is the unmarked run, not
Theorem 0's**; the two differ by `∑ β^ℜ`, `|β^ℜ_{k+1}| ≤ C' g_k^{κ₀-7}` ([CA] Proposition 4.7).
The object that closes the gap (owner W118): the merged remainder family (CMP 119 (2.30)–(2.32),
p. 271; [CA]'s large-field-descended kernels) as local terms of the carrier's form
(`EffectiveActionData.term`: level, localisation domain, coupling, pair) on every torus,
analytic, gauge invariant and lattice symmetric on the domains `analyticityDomains`, such that
(a) the action of level `k` of the whole-lattice construction `𝒮₀`, a term of the actual
`ρ_k = (𝐑𝐓)^k ρ₀` (register W118-8), is
`D.action k + ∑_{j < k} (R^{(j+1)}(g_j, U) - R^{(j+1)}(g_j, 1))`, and (b) the increments are read
off `D.termSum + R.termSum`. The representation then takes `R` as data.

**The waiting depth and the threshold** (harvest R7; Divergences ER-194):
`BalabanParameters.lengthR` (`R(g′)`, with `volumeFloor_eq_log_lengthR`), `IsLongWaiting`
(`L^{-N_k} ≤ (log x_k)^{-ν}`, witness `isLongWaiting_ceil`), and `waitingThreshold` (`N₀(s)`, the
least `n` with `R_{s+1-n} ≤ L^{n-1}`, CMP 122a p. 177 repaired) with its window
`waitingThreshold_le` (RS18 (10.4)).

**What is not Bałaban's statement here.** The large-field half (the non-trivial sequences of
(2.18), the operations `𝐓_k`, `𝐑`, the terms `R_k`, `B_k`; [CA] clause (i)) has no Lean object.
The representation reads the conclusions of Theorem 3 on Bałaban's analyticity domains
`𝒰^c_j(X, α₀, α₁)` at the constants of `𝔭` (`analyticityDomains`, the carrier's
`balabanDomains`: conditions (i)–(iii) and the tower condition (iv)). The bound (1.18), locality
and smoothness in the coupling are not read by the statements and are not part of the
representation. That the minimal configurations lie in these domains (CMP 109 p. 262) is a
conjunct of `LargeField.SmallFieldStepOnDomains`.
The windows read the constructed critical configuration of the torus
(`LargeField.domainStepCritical` at `Ω_j = univ`, through `levelMixedField`; critical,
`LargeField.isDomainStepCritical_domainStepCritical`; its averaged contour variables are the means
(0.10) in `sl(n, ℂ)`, no tolerance), a selection among the minimal
configurations until the uniqueness of CMP 102b Theorem 1 (Divergences D2; [CA] J2; register
§21, RS14: not on the whole torus).

**The one-step maps.** `runEffectiveAction`, `atMinimalConfiguration`, `polarizationKernel`,
`couplingKernelOnTorus`, `IsBalabanRepresentation`, `representationRun`, `runningShift` and
`IsFirstPassageSequence` take the one-step maps `T` (and the run the domains `Dom` of its steps),
by default CMP 109's double-contour average (0.4) on its domain.
[CA]'s definitions are the instance `Dom = univ`, `T = 𝓜` (I:L808–881,
`torusSpecialUnitaryExtendedBlockAverageMap` at an admissible threshold,
`LargeField.IsBarycentricThreshold`), whose critical configurations are critical for small
tolerances of `𝓜` (`LargeField.eventually_isDomainStepCritical_extended`). The default is NOT [CA]'s
reading (Divergences DEF-AVERAGE-BRANCH).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-! ### The parameters and the order of choice -/

/-- **Bałaban's auxiliary parameters** read by the statement of [CA] Theorem 0 and by
`IsBalabanRepresentation`, in the order of choice of [CA] Notation 2.3 (`L` is chosen between
the Stage-0 letters `r`, `p₀`, `q`, `κ₀` and `rBary`). -/
structure BalabanParameters where
  /-- The Stage-0 exponent `r ≥ 2` of the length `R(g)` (CMP 119). -/
  r : ℕ
  /-- The Stage-0 exponent `p₀` of Bałaban's degree function `p₀(g') = A₀ (log g'⁻²)^{p₀}`
  ([CA] L345–351, L1351: free upward, `p₀ ≥ 5r` (CMP 119) among others). -/
  p₀ : ℕ
  /-- The Stage-0 exponent `q = q₀ = q₁` of CMP 119 (2.28) ([CA] L1364: free upward; clause (iv):
  `q ≥ 21 p₀ + 1`). -/
  q : ℕ
  /-- The Stage-0 exponent `κ₀ ≥ 17` of CMP 119 (2.31) ([CA] I:L1367–1368: "`κ₀` can be chosen
  arbitrarily large, similarly as `κ`"), the exponent of the bound `ς̄(γ) = C′ γ^{κ₀ - 8}`
  (`largeFieldIncrementBound`). -/
  κ₀ : ℕ
  /-- The radius tolerance of the carrier's barycentric averaged contour variables (CMP 109
  (0.9)–(0.12)), read by [CA]'s barycentric `𝓜` (`torusSpecialUnitaryExtendedBlockAverageMap`);
  the critical configurations, windows and fluctuation tests read the means (0.10) in
  `sl(n, ℂ)` and no tolerance. -/
  rBary : ℝ
  /-- The diameter tolerance of the carrier's barycentric averaged contour variables (CMP 109
  (0.9)–(0.12)), read as `rBary`. -/
  εBary : ℝ
  /-- The constant `c₂` of the finite part of the one-loop law (Stage 2). -/
  c₂ : ℝ
  /-- The exponent `m'₁` of the size `M₁ = L^{m'₁}` of the large cubes of the earlier papers
  ([CA] (H3), Stage 5: free upward, before `M`): the cube side of the maximal domain sequences
  of the tower condition (iv) (CMP 109 p. 262; CMP 99 (1985), 75, (1.3)–(1.4)). -/
  m₁' : ℕ
  /-- The exponent of the gap number `R₁ = L^{r'₁}` of CMP 99 (1985), 75, (1.4) (the length
  parameter `R₁` of CMP 102b; [CA] Stage 5, a power of `L` chosen upward after `M₁`): the
  separation `R₁ L^n` of the maximal domains in the tower condition (iv) (CMP 109 p. 262,
  "`R = R₁`"). -/
  r₁' : ℕ
  /-- The exponent `m'` of the cube size `M = L^{m'}` (Stage 6). -/
  m' : ℕ
  /-- The factor `O(1)` of the side `O(1) L M`, in the units of the level, of the cubes of the
  cube gauge condition (CMP 109 (1.12)). -/
  cubeSide : ℕ
  /-- The constant `O(1) B` of the bound `O(1) L M B α₀` of the cube gauge condition (CMP 109
  (1.12): "with a sufficiently large constant `B` (it will be determined later)"). -/
  cubeGauge : ℝ
  /-- The radius `α₁` of the twist condition (1.13) of the analyticity domains
  `𝒰^c_j(X, α₀, α₁)` (CMP 109 Theorem 3; [CA] Stage 7, free downward, chosen before `α₀`). -/
  α₁ : ℝ
  /-- The radius `α₀` of the conditions (1.11), (1.12), (1.14) of the analyticity domains, and the
  current radius `γ₀ = α₀` (CMP 109 Theorem 3; [CA] Stage 7, free downward). -/
  α₀ : ℝ
  /-- The bound `C_β` on the unmarked coupling increments (Stage 7). -/
  Cβ : ℝ
  /-- The Stage-7 constant `C′` of the bound `ς̄(γ) = C′ γ^{κ₀ - 8}` on the large-field part of
  the coupling increment ([CA] I:L1653–1659: "`C′` is a constant of Stage 7"; chosen here with
  the determined constants, after `C_β`). -/
  C' : ℝ
  /-- The small-field threshold `ε₀` (CMP 109 (1.2); [CA] `ε^I_0`, Stage 7). -/
  ε₀ : ℝ
  /-- The window `ε₁` (CMP 109 (2.9); [CA] `ε^I_1`, Stage 7). -/
  ε₁ : ℝ

namespace BalabanParameters

/-- **The bound on the large-field part of the coupling increment** `ς̄(γ) = C′ γ^{κ₀ - 8}`, valid
for couplings at most `γ` ([CA] I:L1653–1659, Chapter 4; `κ₀ ≥ 17` far enough along the order,
`EventuallyChosen.seventeen_le_κ₀`). [CA]'s slopes are `B♯ = C_β + ς̄(γ)` (`bSharp`) and
`λ♯ = c₀/2 − ς̄(γ)` (`lambdaSharp`); the ceiling `ς̄(γ) ≤ min(c₀/4, 1)` holds far enough along the
order (`EventuallyChosen.largeFieldIncrementBound_le`). -/
def largeFieldIncrementBound (𝔭 : BalabanParameters) (γ : ℝ) : ℝ :=
  𝔭.C' * γ ^ (𝔭.κ₀ - 8)

/-- **The slope `B♯ = C_β + ς̄(γ)` of clause (0) of Theorem 0** ([CA] I:L641–643: `B♯ > 0`
depends only on `L`, `𝔭`, `N` and `γ`; I:L1653–1659, L2150–2155: `B♯ = C_β + ς̄(γ)`), with
`ς̄(γ) = C′ γ^{κ₀ - 8}` (`largeFieldIncrementBound`). Far enough along the order `0 < B♯`
(`EventuallyChosen.bSharp_pos`) and `B♯ ≤ B̄ = C_β + 1` (`EventuallyChosen.bSharp_le_bBar`,
(1.2:eq-flow-constants-2)). -/
def bSharp (𝔭 : BalabanParameters) (γ : ℝ) : ℝ :=
  𝔭.Cβ + 𝔭.largeFieldIncrementBound γ

/-- **The `γ`-free bound `B̄ = C_β + 1` on the slope `B♯`** ([CA] (1.2:eq-flow-constants-2),
I:L648–651), the bound through which every constant fixed before `γ` and every ceiling on `γ`
reads the slope ([CA] I:L656–662). -/
def bBar (𝔭 : BalabanParameters) : ℝ :=
  𝔭.Cβ + 1

/-- **The slope `λ♯ = c₀/2 − ς̄(γ)` of clause (0) of Theorem 0** for `SU(N)` ([CA] I:L641–643,
L1653–1659, L2150–2155), `c₀ = (11 N² / 12 π²) log L` (`oneLoopConstant (2 N²) L`,
`oneLoopConstant_two_mul_sq`). Far enough along the order `c₀/4 ≤ λ♯`
(`EventuallyChosen.oneLoopConstant_div_four_le_lambdaSharp`, (1.2:eq-flow-constants-2)). -/
def lambdaSharp (𝔭 : BalabanParameters) (N L : ℕ) (γ : ℝ) : ℝ :=
  oneLoopConstant (2 * N ^ 2) L / 2 - 𝔭.largeFieldIncrementBound γ

theorem largeFieldIncrementBound_nonneg (𝔭 : BalabanParameters) {γ : ℝ} (hC' : 0 ≤ 𝔭.C')
    (hγ : 0 ≤ γ) : 0 ≤ 𝔭.largeFieldIncrementBound γ :=
  mul_nonneg hC' (pow_nonneg hγ _)

theorem largeFieldIncrementBound_pos (𝔭 : BalabanParameters) {γ : ℝ} (hC' : 0 < 𝔭.C')
    (hγ : 0 < γ) : 0 < 𝔭.largeFieldIncrementBound γ :=
  mul_pos hC' (pow_pos hγ _)

theorem bSharp_nonneg (𝔭 : BalabanParameters) {γ : ℝ} (hCβ : 0 ≤ 𝔭.Cβ) (hC' : 0 ≤ 𝔭.C')
    (hγ : 0 ≤ γ) : 0 ≤ 𝔭.bSharp γ :=
  add_nonneg hCβ (𝔭.largeFieldIncrementBound_nonneg hC' hγ)

theorem bSharp_pos (𝔭 : BalabanParameters) {γ : ℝ} (hCβ : 0 ≤ 𝔭.Cβ) (hC' : 0 < 𝔭.C')
    (hγ : 0 < γ) : 0 < 𝔭.bSharp γ :=
  add_pos_of_nonneg_of_pos hCβ (𝔭.largeFieldIncrementBound_pos hC' hγ)

theorem bBar_pos (𝔭 : BalabanParameters) (hCβ : 0 ≤ 𝔭.Cβ) : 0 < 𝔭.bBar :=
  add_pos_of_nonneg_of_pos hCβ one_pos

/-- `B♯ ≤ B̄` as soon as `ς̄(γ) ≤ 1` ([CA] I:L1653–1659). -/
theorem bSharp_le_bBar (𝔭 : BalabanParameters) {γ : ℝ} (h : 𝔭.largeFieldIncrementBound γ ≤ 1) :
    𝔭.bSharp γ ≤ 𝔭.bBar := by
  unfold bSharp bBar
  linarith

/-- `c₀/2 − 1 ≤ λ♯ ≤ c₀/2` as soon as `0 ≤ ς̄(γ) ≤ 1`. -/
theorem lambdaSharp_mem_Icc (𝔭 : BalabanParameters) (N L : ℕ) {γ : ℝ}
    (h₀ : 0 ≤ 𝔭.largeFieldIncrementBound γ) (h₁ : 𝔭.largeFieldIncrementBound γ ≤ 1) :
    𝔭.lambdaSharp N L γ ∈ Set.Icc (oneLoopConstant (2 * N ^ 2) L / 2 - 1)
      (oneLoopConstant (2 * N ^ 2) L / 2) := by
  unfold lambdaSharp
  constructor <;> linarith

/-- **The volume function** `m_𝕋 = 11 + m' + log_L R` ([CA] (1.2:eq-flow-constants-3)) at the
inverse coupling `y = g'⁻²`: `R(g')` is the least power of `L` at least `(log g'⁻²)^r`. -/
def volumeFloor (𝔭 : BalabanParameters) (L : ℕ) (y : ℝ) : ℕ :=
  11 + 𝔭.m' + Nat.clog L ⌈Real.log y ^ 𝔭.r⌉₊

/-- The volume function is monotone in the inverse coupling above `1`. -/
theorem volumeFloor_mono (𝔭 : BalabanParameters) (L : ℕ) {y y' : ℝ} (hy : 1 ≤ y)
    (hyy' : y ≤ y') : 𝔭.volumeFloor L y ≤ 𝔭.volumeFloor L y' := by
  unfold volumeFloor
  gcongr
  exact Real.log_nonneg hy

/-- **The volume function grows by at most one per level along a coupling flow of slope `B`**:
for `y ≥ max(B, e)`, `t` levels and `L ≥ 2^r`, `m_𝕋(y + Bt) ≤ m_𝕋(y) + t`. The coarse torus of
level `j` of a run of `K` steps on `𝕋_m` has exponent `m + K - j`; this is how (H5) at the last
level gives it at every level ([CA] L56514–56522). -/
theorem volumeFloor_add_le (𝔭 : BalabanParameters) {L : ℕ} (hL : 1 < L) (hrL : 2 ^ 𝔭.r ≤ L)
    {B y : ℝ} (hB : 0 ≤ B) (hBy : B ≤ y) (hy : Real.exp 1 ≤ y) (t : ℕ) :
    𝔭.volumeFloor L (y + B * t) ≤ 𝔭.volumeFloor L y + t := by
  have hy0 : 0 < y := (Real.exp_pos 1).trans_le hy
  have ha : 1 ≤ Real.log y := by rwa [Real.le_log_iff_exp_le hy0]
  -- `log (y + Bt) ≤ log y + t ≤ (1 + t) log y`
  have h1 : Real.log (y + B * t) ≤ (1 + t) * Real.log y := by
    have hle : y + B * t ≤ y * Real.exp t := by
      have := Real.add_one_le_exp (t : ℝ)
      nlinarith [mul_le_mul_of_nonneg_right hBy (Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
    have h2 := Real.log_le_log (by positivity) hle
    rw [Real.log_mul hy0.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    nlinarith
  have hBt : 0 ≤ B * t := mul_nonneg hB (Nat.cast_nonneg t)
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hpos : 0 ≤ Real.log (y + B * t) := Real.log_nonneg (by linarith)
  -- `(1 + t)^r ≤ 2^{rt} ≤ L^t`
  have h3 : ((1 : ℝ) + t) ^ 𝔭.r ≤ (L : ℝ) ^ t := by
    have h4 : (1 : ℝ) + t ≤ 2 ^ t := by
      have := one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) t
      norm_num at this ⊢
      linarith
    calc ((1 : ℝ) + t) ^ 𝔭.r ≤ ((2 : ℝ) ^ t) ^ 𝔭.r :=
          pow_le_pow_left₀ (by positivity) h4 _
      _ = ((2 : ℝ) ^ 𝔭.r) ^ t := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (L : ℝ) ^ t := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hrL) _
  have h5 : Real.log (y + B * t) ^ 𝔭.r ≤ (⌈Real.log y ^ 𝔭.r⌉₊ * L ^ t : ℕ) := by
    push_cast
    calc Real.log (y + B * t) ^ 𝔭.r ≤ ((1 + t) * Real.log y) ^ 𝔭.r :=
          pow_le_pow_left₀ hpos h1 _
      _ = Real.log y ^ 𝔭.r * (1 + t) ^ 𝔭.r := by rw [mul_pow, mul_comm]
      _ ≤ ⌈Real.log y ^ 𝔭.r⌉₊ * (L : ℝ) ^ t :=
          mul_le_mul (Nat.le_ceil _) h3 (by positivity) (by positivity)
  unfold volumeFloor
  have h6 : Nat.clog L ⌈Real.log (y + B * t) ^ 𝔭.r⌉₊ ≤ Nat.clog L ⌈Real.log y ^ 𝔭.r⌉₊ + t := by
    refine (Nat.clog_mono_right L (Nat.ceil_le.2 h5)).trans (Nat.clog_le_of_le_pow ?_)
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_pow_clog hL _)
  omega

/-- Every level's volume floor is met on all large tori. -/
theorem eventually_volumeFloor_le (𝔭 : BalabanParameters) (L : ℕ) (x : ℕ → ℝ) (k : ℕ) :
    ∀ᶠ p in atTop, ∀ j ≤ k, 𝔭.volumeFloor L (x j) + j ≤ p := by
  filter_upwards [eventually_ge_atTop (∑ j ∈ Finset.range (k + 1), (𝔭.volumeFloor L (x j) + j))]
    with p hp j hj
  exact (Finset.single_le_sum (f := fun j ↦ 𝔭.volumeFloor L (x j) + j)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).trans hp

/-- **Bałaban's analyticity domains at the constants of `𝔭`** (CMP 109 (1.10)–(1.16), Theorem 3)
on the torus `(ℤ/2L^p)⁴` with cubes of side `M = L^{m'}`, for `G = SU(N)`, `G^c = SL(N, ℂ)`,
`𝔤^c = 𝔰𝔩(N, ℂ)`: Bałaban's spaces `𝒰^c_j(X, α₀, α₁)` (`balabanDomains`), the conditions (i)–(iii)
with radii `α₀`, `α₁`, current radius `γ₀ = α₀`, cubes of side `O(1) L M` in the units of level `j`
(`cubeSide · L M L^j` fine steps) and bound `O(1) L M B α₀` (`cubeGauge · L M α₀`) in (1.12),
together with the tower condition (iv) on the maximal domains of cubes of side `M₁ = L^{m'₁}` and
separation `R₁ = L^{r'₁}` (CMP 99 (1985), 75, (1.3)–(1.4)), with the barycentre tolerances and
`ε₀` of `𝔭`. They lie in the regularity domains of (i)–(iii)
(`analyticityDomains_subset_regularDomains`). -/
def analyticityDomains (𝔭 : BalabanParameters) (N L p : ℕ) [NeZero L] :
    (j : ℕ) → Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)) →
      Set (ConfigPair (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) (Matrix (Fin N) (Fin N) ℂ)) :=
  LargeField.balabanDomains (Fin 4) (Fin N) L 𝔭.ε₀ ((L : ℝ) ^ 𝔭.r₁') (L ^ 𝔭.m₁')
    𝔭.cubeSide 𝔭.cubeGauge 2 p (L ^ 𝔭.m') 𝔭.α₀ 𝔭.α₁

/-- **Bałaban's domains lie in the regularity domains** of the conditions (i)–(iii). -/
theorem analyticityDomains_subset_regularDomains (𝔭 : BalabanParameters) (N L p : ℕ) [NeZero L]
    (j : ℕ) (Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j))) :
    𝔭.analyticityDomains N L p j Xc ⊆
      regularDomains (towerSize L 2 p) (L ^ 𝔭.m') L (specialUnitarySubgroup (Fin N))
        (isClosed_specialUnitarySubgroup (Fin N)) 𝔭.α₀ 𝔭.α₁
        (fun j ↦ 𝔭.cubeSide * L * L ^ 𝔭.m' * L ^ j) (𝔭.cubeGauge * L * L ^ 𝔭.m' * 𝔭.α₀) j Xc := by
  unfold analyticityDomains
  rw [LargeField.balabanDomains_apply, Nat.cast_pow]
  exact LargeField.balabanSet_subset_regularDomains _ _ _ _ _ _ _ _ _ _

/-- **CMP 109 p. 262: the regular pairs at smaller radii lie in Bałaban's domains** on the torus
`(ℤ/2L^p)⁴`: there are radii `α₀′, α₁′ > 0` such that the pairs of the conditions (i)–(iii) at
`α₀′, α₁′` (current radius `α₀′`, cubes of side `O(1) L M`, bound `O(1) L M B α₀′` in (1.12)) lie
in `𝒰^c_j(X, α₀, α₁)` at every level `j ≤ p` of the torus and localisation domain `X` (CMP 109
p. 262: "Let us take the space of configurations `(𝐔, 𝐉)` satisfying the conditions (i)–(iii)
with constants `α₀′, α₁′` … for `α₀′` sufficiently small the above estimates [(1.17), from CMP
102b Proposition 9] imply the condition (iv), thus the configuration `(𝐔, 𝐉)` belongs to the
space `U^c_j(X, α₀, α₁)`"). The levels are those of the torus: (iv) reads the domains
`Ω₁, …, Ω_j` of the levels below `j` (CMP 109 p. 262), and the tower of `(ℤ/2L^p)⁴` has `p`
levels; beyond them the current bound of (1.16) at a level `m > p` is not Bałaban's (Divergences
row of `regularPairsInDomains`). Reduced to the continuation half of (iv), CMP 102b Proposition 9
(`regularPairsInDomains_of_forall_isAxialContinuation`); owed in lgt `Challenge`
(`regularPairsInDomains`, for parameters chosen along [CA]'s order); the theorems that read it
take it as a hypothesis. -/
def RegularPairsInDomains (𝔭 : BalabanParameters) (N L p : ℕ) [NeZero L] : Prop :=
  ∃ α₀' α₁' : ℝ, 0 < α₀' ∧ 0 < α₁' ∧ ∀ j ≤ p, ∀ Xc,
    regularDomains (towerSize L 2 p) (L ^ 𝔭.m') L (specialUnitarySubgroup (Fin N))
        (isClosed_specialUnitarySubgroup (Fin N)) α₀' α₁'
        (fun j ↦ 𝔭.cubeSide * L * L ^ 𝔭.m' * L ^ j) (𝔭.cubeGauge * L * L ^ 𝔭.m' * α₀') j Xc ⊆
      𝔭.analyticityDomains N L p j Xc

end BalabanParameters

/-- **`P` holds for every choice made far enough along the order of choice** of [CA] Notation
2.3: the Stage-0 exponents `r`, then `p₀`, then `q`, then `κ₀` large, then `L` large and odd, the
barycentre
tolerances small, `c₂` large, the exponents `m'₁` of `M₁` and `r'₁` of `R₁` large ([CA]
Stage 5), `m'` large, the constants `O(1)`, `O(1) B` of the cube gauge
condition (CMP 109 (1.12)) large, the radii `α₁`, then `α₀`, small ([CA] Stage 7), `C_β`, then
`C′`, large, `ε₀`, `ε₁` small, and the threshold `γ` small. -/
def EventuallyChosen (P : ℕ → BalabanParameters → ℝ → Prop) : Prop :=
  ∀ᶠ r in atTop, ∀ᶠ p₀ in atTop, ∀ᶠ q in atTop, ∀ᶠ κ₀ in atTop, ∀ᶠ L in atTop, Odd L →
    ∀ᶠ rB in 𝓝[>] (0 : ℝ), ∀ᶠ εB in 𝓝[>] (0 : ℝ), ∀ᶠ c₂ in atTop, ∀ᶠ m₁ in atTop,
      ∀ᶠ r₁ in atTop, ∀ᶠ m' in atTop, ∀ᶠ cS in atTop, ∀ᶠ cG in atTop,
        ∀ᶠ α₁ in 𝓝[>] (0 : ℝ), ∀ᶠ α₀ in 𝓝[>] (0 : ℝ), ∀ᶠ Cβ in atTop, ∀ᶠ C' in atTop,
          ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ), ∀ᶠ ε₁ in 𝓝[>] (0 : ℝ), ∀ᶠ γ in 𝓝[>] (0 : ℝ),
            P L ⟨r, p₀, q, κ₀, rB, εB, c₂, m₁, r₁, m', cS, cG, α₁, α₀, Cβ, C', ε₀, ε₁⟩ γ

namespace EventuallyChosen

variable {P Q : ℕ → BalabanParameters → ℝ → Prop}

theorem mono (hP : EventuallyChosen P) (h : ∀ L 𝔭 γ, P L 𝔭 γ → Q L 𝔭 γ) :
    EventuallyChosen Q := by
  filter_upwards [hP] with r hP
  filter_upwards [hP] with p₀ hP
  filter_upwards [hP] with q hP
  filter_upwards [hP] with κ₀ hP
  filter_upwards [hP] with L hP hL
  filter_upwards [hP hL] with rB hP
  filter_upwards [hP] with εB hP
  filter_upwards [hP] with c₂ hP
  filter_upwards [hP] with m₁ hP
  filter_upwards [hP] with r₁ hP
  filter_upwards [hP] with m' hP
  filter_upwards [hP] with cS hP
  filter_upwards [hP] with cG hP
  filter_upwards [hP] with α₁ hP
  filter_upwards [hP] with α₀ hP
  filter_upwards [hP] with Cβ hP
  filter_upwards [hP] with C' hP
  filter_upwards [hP] with ε₀ hP
  filter_upwards [hP] with ε₁ hP
  filter_upwards [hP] with γ hP
  exact h _ _ _ hP

/-- Two properties chosen far enough along the order hold together. -/
theorem and (hP : EventuallyChosen P) (hQ : EventuallyChosen Q) :
    EventuallyChosen fun L 𝔭 γ ↦ P L 𝔭 γ ∧ Q L 𝔭 γ := by
  filter_upwards [hP, hQ] with r hP hQ
  filter_upwards [hP, hQ] with p₀ hP hQ
  filter_upwards [hP, hQ] with q hP hQ
  filter_upwards [hP, hQ] with κ₀ hP hQ
  filter_upwards [hP, hQ] with L hP hQ hL
  filter_upwards [hP hL, hQ hL] with rB hP hQ
  filter_upwards [hP, hQ] with εB hP hQ
  filter_upwards [hP, hQ] with c₂ hP hQ
  filter_upwards [hP, hQ] with m₁ hP hQ
  filter_upwards [hP, hQ] with r₁ hP hQ
  filter_upwards [hP, hQ] with m' hP hQ
  filter_upwards [hP, hQ] with cS hP hQ
  filter_upwards [hP, hQ] with cG hP hQ
  filter_upwards [hP, hQ] with α₁ hP hQ
  filter_upwards [hP, hQ] with α₀ hP hQ
  filter_upwards [hP, hQ] with Cβ hP hQ
  filter_upwards [hP, hQ] with C' hP hQ
  filter_upwards [hP, hQ] with ε₀ hP hQ
  filter_upwards [hP, hQ] with ε₁ hP hQ
  filter_upwards [hP, hQ] with γ hP hQ
  exact ⟨hP, hQ⟩

/-- **The one-sided letters**: far enough along the order, `L ≥ 3`, the tolerances, thresholds
and `γ` are positive and `c₂`, `C_β` are nonnegative. -/
theorem basic : EventuallyChosen fun L 𝔭 γ ↦ 3 ≤ L ∧ 0 < 𝔭.rBary ∧ 0 < 𝔭.εBary ∧ 0 ≤ 𝔭.c₂ ∧
    0 ≤ 𝔭.Cβ ∧ 0 < 𝔭.ε₀ ∧ 0 < 𝔭.ε₁ ∧ 0 < γ := by
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [eventually_ge_atTop 3] with L hL _
  filter_upwards [self_mem_nhdsWithin] with rB hrB
  filter_upwards [self_mem_nhdsWithin] with εB hεB
  filter_upwards [eventually_ge_atTop 0] with c₂ hc₂
  iterate 7 refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [eventually_ge_atTop 0] with Cβ hCβ
  refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [self_mem_nhdsWithin] with ε₀ hε₀
  filter_upwards [self_mem_nhdsWithin] with ε₁ hε₁
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  exact ⟨hL, hrB, hεB, hc₂, hCβ, hε₀, hε₁, hγ⟩

/-- **The Stage-0 floors** ([CA] L1349–1365 and clause (iv)): far enough along the order,
`r ≥ 2`, `p₀ ≥ 5r` and `q ≥ 21 p₀ + 1`. -/
theorem stageZero : EventuallyChosen fun _ 𝔭 _ ↦
    2 ≤ 𝔭.r ∧ 5 * 𝔭.r ≤ 𝔭.p₀ ∧ 21 * 𝔭.p₀ + 1 ≤ 𝔭.q := by
  filter_upwards [eventually_ge_atTop 2] with r hr
  filter_upwards [eventually_ge_atTop (5 * r)] with p₀ hp₀
  filter_upwards [eventually_ge_atTop (21 * p₀ + 1)] with q hq
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ _ ↦ ?_
  iterate 15 refine Eventually.of_forall fun _ ↦ ?_
  exact ⟨hr, hp₀, hq⟩

/-- **The constants of the analyticity domains** (CMP 109 (1.12)–(1.14)): far enough along the
order, the cube gauge constant and the radii `α₁`, `α₀` are positive. -/
theorem domainConstants : EventuallyChosen fun _ 𝔭 _ ↦ 0 < 𝔭.cubeGauge ∧ 0 < 𝔭.α₁ ∧ 0 < 𝔭.α₀ := by
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  refine Eventually.of_forall fun _ ↦ ?_
  refine Eventually.of_forall fun _ _ ↦ ?_
  iterate 7 refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [eventually_gt_atTop 0] with cG hcG
  filter_upwards [self_mem_nhdsWithin] with α₁ hα₁
  filter_upwards [self_mem_nhdsWithin] with α₀ hα₀
  iterate 5 refine Eventually.of_forall fun _ ↦ ?_
  exact ⟨hcG, hα₁, hα₀⟩

/-- **The separation of the maximal domains is at least `L`** (W94's DATA-X reads `L ≤ R₁`):
far enough along the order, `L ≤ R₁ = L^{r'₁}`. -/
theorem le_pow_r₁' : EventuallyChosen fun L 𝔭 _ ↦ (L : ℝ) ≤ (L : ℝ) ^ 𝔭.r₁' := by
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [eventually_ge_atTop 1] with L hL _
  iterate 4 refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [eventually_ge_atTop 1] with r₁ hr₁
  iterate 10 refine Eventually.of_forall fun _ ↦ ?_
  calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ (L : ℝ) ^ r₁ := pow_le_pow_right₀ (by exact_mod_cast hL) hr₁

/-- **`M ≥ L³ M₁`** ([CA] Stage 6, "M will be chosen much larger than M₂ = L² M₁"): far enough
along the order, `m'₁ + 3 ≤ m'`. -/
theorem m₁'_add_three_le_m' : EventuallyChosen fun _ 𝔭 _ ↦ 𝔭.m₁' + 3 ≤ 𝔭.m' := by
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  refine Eventually.of_forall fun _ ↦ ?_
  refine Eventually.of_forall fun _ _ ↦ ?_
  iterate 3 refine Eventually.of_forall fun _ ↦ ?_
  refine Eventually.of_forall fun m₁ ↦ Eventually.of_forall fun _ ↦ ?_
  filter_upwards [eventually_ge_atTop (m₁ + 3)] with m' hm'
  iterate 9 refine Eventually.of_forall fun _ ↦ ?_
  exact hm'

/-- A property of `r` and `L` holding, for every `r`, for all large `L` holds far enough along the
order. -/
theorem of_forall_eventually_atTop {Q : ℕ → ℕ → Prop} (hQ : ∀ r, ∀ᶠ L in atTop, Q r L) :
    EventuallyChosen fun L 𝔭 _ ↦ Q 𝔭.r L := by
  refine Eventually.of_forall fun r ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [hQ r] with L hL _
  iterate 15 refine Eventually.of_forall fun _ ↦ ?_
  exact hL

/-- A property of `L` alone holding for all large `L` holds far enough along the order. -/
theorem of_eventually_atTop {Q : ℕ → Prop} (hQ : ∀ᶠ L in atTop, Q L) :
    EventuallyChosen fun L _ _ ↦ Q L := by
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [hQ] with L hL _
  iterate 15 refine Eventually.of_forall fun _ ↦ ?_
  exact hL

/-- **The Stage-0 floor of `κ₀`** ([CA] I:L1367: `κ₀ ≥ 17`, the exponent of CMP 119 (2.31)):
far enough along the order, `17 ≤ κ₀`. -/
theorem seventeen_le_κ₀ : EventuallyChosen fun _ 𝔭 _ ↦ 17 ≤ 𝔭.κ₀ := by
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  filter_upwards [eventually_ge_atTop 17] with κ₀ hκ₀
  refine Eventually.of_forall fun _ _ ↦ ?_
  iterate 15 refine Eventually.of_forall fun _ ↦ ?_
  exact hκ₀

/-- **The ceiling on the large-field increment bound** ([CA] I:L1653–1659, a condition on `γ`
chosen last): for `SU(N)`, far enough along the order, `0 ≤ ς̄(γ) ≤ min(c₀/4, 1)`, with
`ς̄(γ) = C′ γ^{κ₀ - 8}` (`largeFieldIncrementBound`) and `c₀ = (11 N² / 12 π²) log L`
(`oneLoopConstant (2 N²) L`). So `c₀/4 ≤ λ♯ = c₀/2 − ς̄(γ)` and `B♯ = C_β + ς̄(γ) ≤ C_β + 1`
(`oneLoopConstant_div_four_le_lambdaSharp`, `bSharp_le_bBar`). -/
theorem largeFieldIncrementBound_le (N : ℕ) [NeZero N] :
    EventuallyChosen fun L 𝔭 γ ↦ 0 ≤ 𝔭.largeFieldIncrementBound γ ∧
      𝔭.largeFieldIncrementBound γ ≤ min (oneLoopConstant (2 * N ^ 2) L / 4) 1 := by
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  filter_upwards [eventually_ge_atTop 17] with κ₀ hκ₀
  filter_upwards [eventually_ge_atTop 2] with L hL _
  iterate 11 refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [eventually_ge_atTop 0] with C' hC'
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  have hN : (0 : ℝ) < 2 * (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    positivity
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hc : 0 < min (oneLoopConstant (2 * N ^ 2) L / 4) 1 :=
    lt_min (div_pos (oneLoopConstant_pos hN hL1) (by norm_num)) one_pos
  have ht : Tendsto (fun γ : ℝ ↦ C' * γ ^ (κ₀ - 8)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun γ : ℝ ↦ C' * γ ^ (κ₀ - 8)) (𝓝 0) (𝓝 (C' * 0 ^ (κ₀ - 8))) :=
      (continuous_const.mul (continuous_pow _)).tendsto 0
    rw [zero_pow (by omega), mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hc)] with γ hγ hlt
  exact ⟨mul_nonneg hC' (pow_nonneg (le_of_lt hγ) _), hlt.le⟩

/-- **The Stage-7 constant `C′` is positive** far enough along the order (it is chosen large,
[CA] I:L1653–1659). -/
theorem zero_lt_C' : EventuallyChosen fun _ 𝔭 _ ↦ 0 < 𝔭.C' := by
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ _ ↦ ?_
  iterate 11 refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [eventually_gt_atTop 0] with C' hC'
  exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ hC'

/-- **`B♯ > 0`** ([CA] I:L641: "`λ♯` and `B♯ > 0` are the two slopes of clause (0)"): far enough
along the order, `0 < B♯ = C_β + ς̄(γ)`. -/
theorem bSharp_pos : EventuallyChosen fun _ 𝔭 γ ↦ 0 < 𝔭.bSharp γ :=
  (basic.and zero_lt_C').mono fun _ 𝔭 _ h ↦ 𝔭.bSharp_pos h.1.2.2.2.2.1 h.2 h.1.2.2.2.2.2.2.2

/-- **[CA] (1.2:eq-flow-constants-2), the slope `B♯`**: far enough along the order,
`B♯ = C_β + ς̄(γ) ≤ B̄ = C_β + 1` (I:L648–651, from the ceiling `ς̄(γ) ≤ 1`, I:L1653–1659). -/
theorem bSharp_le_bBar : EventuallyChosen fun _ 𝔭 γ ↦ 𝔭.bSharp γ ≤ 𝔭.bBar :=
  (largeFieldIncrementBound_le 1).mono fun _ 𝔭 _ h ↦
    𝔭.bSharp_le_bBar (h.2.trans (min_le_right _ _))

/-- **[CA] (1.2:eq-flow-constants-2), the slope `λ♯`** for `SU(N)`: far enough along the order,
`c₀/4 ≤ λ♯ = c₀/2 − ς̄(γ)` (I:L648–651, from the ceiling `ς̄(γ) ≤ c₀/4`, I:L1653–1659). -/
theorem oneLoopConstant_div_four_le_lambdaSharp (N : ℕ) [NeZero N] :
    EventuallyChosen fun L 𝔭 γ ↦ oneLoopConstant (2 * N ^ 2) L / 4 ≤ 𝔭.lambdaSharp N L γ :=
  (largeFieldIncrementBound_le N).mono fun _ _ _ h ↦ by
    unfold BalabanParameters.lambdaSharp
    linarith [h.2.trans (min_le_left _ _)]

/-- For `SU(N)`, far enough along the order, `c₀/2 − 1 ≤ λ♯ ≤ c₀/2` (from the ceiling
`0 ≤ ς̄(γ) ≤ 1`, [CA] I:L1653–1659). -/
theorem lambdaSharp_mem_Icc (N : ℕ) [NeZero N] :
    EventuallyChosen fun L 𝔭 γ ↦ 𝔭.lambdaSharp N L γ ∈
      Set.Icc (oneLoopConstant (2 * N ^ 2) L / 2 - 1) (oneLoopConstant (2 * N ^ 2) L / 2) :=
  (largeFieldIncrementBound_le N).mono fun L 𝔭 _ h ↦
    𝔭.lambdaSharp_mem_Icc N L h.1 (h.2.trans (min_le_right _ _))

/-- **A choice exists, with the Stage-0 datum fixed before `L`** ([CA] Stage 0: "the tuple so
chosen is called the Stage-0 datum"): the exponents `r`, `p₀`, `q`, `κ₀`, then `L₀`, then for every
odd `L ≥ L₀` the remaining parameters and `γ`. -/
theorem exists_stageZero_choice (hP : EventuallyChosen P) :
    ∃ r p₀ q κ₀ L₀ : ℕ, ∀ L ≥ L₀, Odd L → ∃ 𝔭 : BalabanParameters, ∃ γ,
      𝔭.r = r ∧ 𝔭.p₀ = p₀ ∧ 𝔭.q = q ∧ 𝔭.κ₀ = κ₀ ∧ P L 𝔭 γ := by
  obtain ⟨r, hr⟩ := hP.exists
  obtain ⟨p₀, hp₀⟩ := hr.exists
  obtain ⟨q, hq⟩ := hp₀.exists
  obtain ⟨κ₀, hκ₀⟩ := hq.exists
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 hκ₀
  refine ⟨r, p₀, q, κ₀, L₀, fun L hL hodd ↦ ?_⟩
  obtain ⟨rB, h₁⟩ := (hL₀ L hL hodd).exists
  obtain ⟨εB, h₂⟩ := h₁.exists
  obtain ⟨c₂, h₃⟩ := h₂.exists
  obtain ⟨m₁, h₄⟩ := h₃.exists
  obtain ⟨r₁, h₅⟩ := h₄.exists
  obtain ⟨m', h₆⟩ := h₅.exists
  obtain ⟨cS, h₇⟩ := h₆.exists
  obtain ⟨cG, h₈⟩ := h₇.exists
  obtain ⟨α₁, h₉⟩ := h₈.exists
  obtain ⟨α₀, h₁₀⟩ := h₉.exists
  obtain ⟨Cβ, h₁₁⟩ := h₁₀.exists
  obtain ⟨C', h₁₂⟩ := h₁₁.exists
  obtain ⟨ε₀, h₁₃⟩ := h₁₂.exists
  obtain ⟨ε₁, h₁₄⟩ := h₁₃.exists
  obtain ⟨γ, h₁₅⟩ := h₁₄.exists
  exact ⟨⟨r, p₀, q, κ₀, rB, εB, c₂, m₁, r₁, m', cS, cG, α₁, α₀, Cβ, C', ε₀, ε₁⟩, γ, rfl, rfl, rfl,
    rfl, h₁₅⟩

/-- **A choice exists**: the Stage-0 exponents `r`, `p₀`, `q`, then `L₀`, then for every odd
`L ≥ L₀` the remaining parameters and `γ` (`exists_stageZero_choice` without the value of `κ₀`). -/
theorem exists_choice (hP : EventuallyChosen P) :
    ∃ r p₀ q L₀ : ℕ, ∀ L ≥ L₀, Odd L → ∃ 𝔭 : BalabanParameters, ∃ γ,
      𝔭.r = r ∧ 𝔭.p₀ = p₀ ∧ 𝔭.q = q ∧ P L 𝔭 γ := by
  obtain ⟨r, p₀, q, _κ₀, L₀, h⟩ := hP.exists_stageZero_choice
  exact ⟨r, p₀, q, L₀, fun L hL hodd ↦ (h L hL hodd).imp fun 𝔭 h𝔭 ↦ h𝔭.imp fun _ h ↦
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩⟩

end EventuallyChosen

/-- **Eventually small couplings are the couplings below a threshold**: `∀ᶠ g in 𝓝[>] 0, P g`
gives `γ_H > 0` with `P g` for every `g ∈ (0, γ_H]`. -/
theorem exists_forall_Ioc_of_eventually_nhdsGT {P : ℝ → Prop}
    (h : ∀ᶠ g in 𝓝[>] (0 : ℝ), P g) : ∃ γH > 0, ∀ g, 0 < g → g ≤ γH → P g := by
  obtain ⟨γH, hγH, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
  exact ⟨γH, hγH, fun g hg hgH ↦ hsub ⟨hg, hgH⟩⟩

/-! ### The law of the block fields -/

section BlockField

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

variable (ι n L N) in
/-- **The Wilson measure of a level** at bare coupling `g₀`: the probability
`Z⁻¹ e^{-g₀⁻² A(U)}` against the product of Haar measure on `SU(n)`, `A` the Wilson action with
the normalised trace (CMP 109 (0.2); [CA] Definition 1.1). -/
def levelWilsonMeasure (g₀ : ℝ) (m : ℕ) : Measure (LevelField ι n L N m) :=
  wilsonMeasure (specialUnitaryHaar n) (Pi.single · 1)
    (fun W ↦ (g₀ ^ 2)⁻¹ * normalizedWilsonEnergy n (Matrix.specialUnitaryGroup.toUnitary W))
    Finset.univ

variable (ι n L N) in
/-- **The law of the block field** `V_k = 𝓜^k U` of level `m`, `k` levels above the bare level
`m + k`, under the Wilson measure at bare coupling `g₀`: the image of the Wilson measure under the
`k`-fold block average by [CA]'s map `𝓜` at the tolerances `r`, `ε` and the threshold `ω`
(`torusSpecialUnitaryExtendedBlockAverageMap`, [CA] I:L808–842), the exact push-forward `𝐓^k ρ₀`
of [CA] (1.5:eq-block-average-3). The iterate is Borel for all small `r`, `ε` and every `ω`
(`LargeField.measurable_levelAverage_of_measurable`,
`eventually_measurable_torusSpecialUnitaryExtendedBlockAverageMap_uniform`).
Bałaban's effective density `ρ_k = (𝐑𝐓)^k ρ₀` ([CA] (1.5:eq-densities-2)) agrees with it until
the large-field operation `𝐑` first acts; `𝐑` has no Lean object yet. -/
def blockFieldLaw (r ε ω g₀ : ℝ) (m k : ℕ) : Measure (LevelField ι n L N m) :=
  (levelWilsonMeasure ι n L N g₀ (m + k)).map fun U c ↦ levelAverage L N m k U c
    fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j)

end BlockField

/-! ### The small-field actions of a run -/

section Run

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- **The small-field action of a level reads the couplings of the steps above it only**: the
action of level `m` of the tower with finest level `K` depends on `g i` for `i + m < K` and on the
bare coupling `g 0`, for all one-step maps `T` on domains `Dom`. -/
theorem smallFieldSequence_congr (ν : Measure (Matrix.specialUnitaryGroup n ℂ)) (ε₀ ε₁ : ℝ)
    {g g' : ℕ → ℝ} (K : ℕ) (h0 : g 0 = g' 0) {m : ℕ}
    {Dom : (j : ℕ) → Set (LevelField ι n L N (j + 1))}
    {T : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (h : ∀ i, i + m < K → g i = g' i) :
    smallFieldSequence (ι := ι) L N ν ε₀ ε₁ g K m Dom T =
      smallFieldSequence L N ν ε₀ ε₁ g' K m Dom T := by
  generalize hj : K - m = j
  induction j generalizing m with
  | zero =>
    conv_lhs => rw [smallFieldSequence, ite_eq_left (by omega : K ≤ m)]
    conv_rhs => rw [smallFieldSequence, ite_eq_left (by omega : K ≤ m)]
    rw [h0]
  | succ j ih =>
    conv_lhs => rw [smallFieldSequence, ite_eq_right (by omega : ¬K ≤ m)]
    conv_rhs => rw [smallFieldSequence, ite_eq_right (by omega : ¬K ≤ m)]
    rw [h (K - (m + 1)) (by omega), ih (m := m + 1) (fun i hi ↦ h i (by omega)) (by omega)]

end Run

section RunActions

variable (N L : ℕ) [NeZero L]

/-- **The small-field effective actions of a run** (CMP 109 (0.17)–(0.19)): the actions of the
levels of the tower over `(ℤ/2)⁴` with finest level `p`, from the Wilson action at the bare
coupling `x₀^{-1/2}`, the step from level `p - j` at the coupling `x_j^{-1/2}`, its window around
the critical configuration of the torus (`smallFieldWindow`: `LargeField.domainStepCritical` at
`Ω_j = univ`, threshold `𝔭.ε₀`; its averaged contour variables are the means (0.10) in
`sl(n, ℂ)`, no tolerance); the steps are the
images under the one-step maps `T` on the domains `Dom`, by default the double-contour average
(0.4) on its domain (CMP 109 (0.13)); [CA]'s run (Definition 1.5:def-block-average) is at
`T = 𝓜`, `Dom = univ`. -/
def runEffectiveAction (𝔭 : BalabanParameters) (x : ℕ → ℝ) (p m : ℕ)
    (Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1)) :=
      fun j ↦ {U : LevelField (Fin 4) (Fin N) L 2 (j + 1) |
        U ∈ torusSpecialUnitaryBlockAverageDomain L (towerSize L 2 j)})
    (T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j :=
      fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L 2 j) U) :
    LevelField (Fin 4) (Fin N) L 2 m → EReal :=
  smallFieldSequence L 2 (specialUnitaryHaar (Fin N)) 𝔭.ε₀ 𝔭.ε₁
    (fun k ↦ (√(x k))⁻¹) p m Dom T

variable {N L}

/-- The Wilson action of a level is continuous. -/
theorem continuous_levelWilsonAction (m : ℕ) :
    Continuous (levelWilsonAction (ι := Fin 4) (n := Fin N) (L := L) (N := 2) (m := m)) := by
  have ht : Continuous (toUnitaryLevelField (ι := Fin 4) (n := Fin N) (L := L) (N := 2)
      (m := m)) := by
    unfold toUnitaryLevelField
    exact continuous_pi fun l ↦
      Matrix.specialUnitaryGroup.isEmbedding_toUnitary.continuous.comp (continuous_apply l)
  unfold levelWilsonAction EffectiveActionData.plaquetteAction normalizedWilsonEnergy
  refine continuous_finsetSum _ fun p _ ↦ continuous_const.sub (Complex.continuous_re.comp
    (continuous_const.mul (Continuous.matrix_trace ?_)))
  simp only [plaquetteHolonomy_eq_pathHolonomy]
  exact continuous_subtype_val.comp ((continuous_pathHolonomy _ _).comp' ht)

/-- The Wilson action of the flat field vanishes. -/
theorem levelWilsonAction_one [NeZero N] (m : ℕ) :
    levelWilsonAction (1 : LevelField (Fin 4) (Fin N) L 2 m) = 0 := by
  unfold levelWilsonAction EffectiveActionData.plaquetteAction normalizedWilsonEnergy
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have h1 : toUnitaryLevelField (1 : LevelField (Fin 4) (Fin N) L 2 m) = 1 := by
    funext l
    simp [toUnitaryLevelField]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  simp [h1, plaquetteHolonomy, squareHolonomy, hN]

end RunActions

/-! ### One step of the action (CMP 109 (1.6), (0.20)) -/

namespace EffectiveActionData

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [CStarAlgebra A] {n M L : ℕ}
  [NeZero n] (D : EffectiveActionData ι A n M L) (proj : A →L[ℂ] A) (f : unitary A → ℝ)

/-- **One step of the action**: under (0.20), `g_k⁻² = g_{k+1}⁻² + β_{k+1}(g_k)`, the action of
step `k + 1` is that of step `k` plus the new terms `E^{(k+1)}(g_k, U) - E^{(k+1)}(g_k, 1)`. -/
theorem action_succ (k : ℕ)
    (h : (D.coupling k ^ 2)⁻¹ = (D.coupling (k + 1) ^ 2)⁻¹ + D.beta (k + 1) (D.coupling k))
    (U : LatticeLink (ι → ZMod n) ι → unitary A) :
    D.action proj f (k + 1) U = D.action proj f k U +
      (D.termSum (k + 1) (D.coupling k) (realPair n L proj (k + 1) U) -
        D.termSum (k + 1) (D.coupling k) (realPair n L proj (k + 1) 1)) := by
  simp only [action, Finset.sum_range_succ]
  rw [h]
  push_cast
  ring

end EffectiveActionData

/-! ### The coupling increment on one torus (CMP 109 (1.20)–(1.22)) -/

section Increment

variable {N L : ℕ} [NeZero L]

/-- The colour direction `diag(1, 0, …, 0)`; its traceless part `a₀` is the direction of the
second variations of (1.20). By (1.21) the kernel does not depend on the direction once it is
normalised (`colourNormSq`). -/
def colourDirection (N : ℕ) : selfAdjoint (Matrix (Fin N) (Fin N) ℂ) :=
  ⟨Matrix.diagonal fun i ↦ if (i : ℕ) = 0 then 1 else 0, by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    by_cases h : (i : ℕ) = 0 <;> simp [h]⟩

/-- **The colour normalisation** `⟨a₀, a₀⟩ = tr (a₀ a₀)` of the traceless part `a₀` of
`colourDirection N`, for the inner product of [CA] L3881–3884: "Realise the Lie algebra `𝔤` of
`SU(N)` as the traceless Hermitian `N × N` matrices, with the inner product
`⟨Y₁, Y₂⟩ = tr (Y₁ Y₂)`, where `tr 𝟙 = 1`" (`tr = Tr / N`). It is `(N - 1)/N²`
(`colourNormSq_eq`). -/
def colourNormSq (N : ℕ) : ℝ :=
  (((Matrix.tracelessPart (Fin N) (colourDirection N) : Matrix (Fin N) (Fin N) ℂ) *
    (Matrix.tracelessPart (Fin N) (colourDirection N) : Matrix (Fin N) (Fin N) ℂ)).trace.re) / N

theorem colourNormSq_eq (N : ℕ) [NeZero N] : colourNormSq N = ((N : ℝ) - 1) / N ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  set X : Matrix (Fin N) (Fin N) ℂ := (colourDirection N : Matrix (Fin N) (Fin N) ℂ) with hXdef
  have hXX : X * X = X := by
    simp only [hXdef, colourDirection, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs <;> simp
  have hX : X.trace = 1 := by
    simp only [hXdef, colourDirection, Matrix.trace_diagonal]
    rw [Finset.sum_eq_single (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ : Fin N)]
    · simp
    · intro i _ hi
      have : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [this]
    · simp
  unfold colourNormSq
  rw [Matrix.coe_tracelessPart, ← hXdef, hX]
  simp only [Complex.one_re, Fintype.card_fin, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hXX, smul_smul, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_one, hX, Fintype.card_fin, Complex.sub_re, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.one_re, Complex.natCast_re]
  field_simp
  ring

/-- The block field `exp (i (s δ_{l₁} + t δ_{l₂}) a₀)` of level `m` of the tower over `(ℤ/2)⁴`,
`a₀` the traceless part of `a`. -/
def twoLinkField (m : ℕ) (a : selfAdjoint (Matrix (Fin N) (Fin N) ℂ))
    (l₁ l₂ : LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4)) (s t : ℝ) :
    LevelField (Fin 4) (Fin N) L 2 m := fun l ↦
  Matrix.specialUnitaryGroup.expTracelessPart
    ((if l = l₁ then s else 0) • a + (if l = l₂ then t else 0) • a)

omit [NeZero L] in
theorem twoLinkField_zero (m : ℕ) (a : selfAdjoint (Matrix (Fin N) (Fin N) ℂ))
    (l₁ l₂ : LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4)) :
    twoLinkField (L := L) m a l₁ l₂ 0 0 = 1 := by
  have h0 : Matrix.specialUnitaryGroup.expTracelessPart
      (0 : selfAdjoint (Matrix (Fin N) (Fin N) ℂ)) = 1 := by
    apply Subtype.ext
    simp [Matrix.specialUnitaryGroup.coe_expTracelessPart]
  funext l
  simp [twoLinkField, h0]

omit [NeZero L] in
theorem continuous_twoLinkField (m : ℕ) (a : selfAdjoint (Matrix (Fin N) (Fin N) ℂ))
    (l₁ l₂ : LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4)) :
    Continuous fun q : ℝ × ℝ ↦ twoLinkField (L := L) m a l₁ l₂ q.1 q.2 := by
  have hc : ∀ (P : Prop) [Decidable P] (f : ℝ × ℝ → ℝ), Continuous f →
      Continuous fun q ↦ (if P then f q else 0) • a := by
    intro P _ f hf
    by_cases hP : P
    · simp only [hP, ↓reduceIte]
      exact hf.smul continuous_const
    · simp only [hP, ↓reduceIte, zero_smul]
      exact continuous_const
  exact continuous_pi fun l ↦ Matrix.specialUnitaryGroup.continuous_expTracelessPart.comp
    ((hc _ _ continuous_fst).add (hc _ _ continuous_snd))

open Classical in
/-- A functional `F` of the fields of the finest level `p` read at a minimal configuration
`U_{p-m}(V)` (CMP 109 (1.1)) of the block field `V` of level `m`, regular at spacing
`L^{-(p-m)}`; `0` if `V` has none. The block field is the average by the one-step maps `T` (by
default the double-contour average (0.4); [CA]'s `𝓜`, I:L808–842). -/
def atMinimalConfiguration (ε₀ : ℝ) {p m : ℕ} (hm : m ≤ p)
    (F : (LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) →
      unitary (Matrix (Fin N) (Fin N) ℂ)) → ℝ)
    (V : LevelField (Fin 4) (Fin N) L 2 m)
    (T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j :=
      fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L 2 j) U) : ℝ :=
  if h : ∃ U, IsMinimalConfiguration levelWilsonAction
      (fun U c ↦ levelAverage L 2 m (p - m) U c T)
      (((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) ε₀ (levelSpacing L (p -
          m))).preimage toUnitaryLevelField)) V U then F (toFinest hm h.choose) else 0

/-- **The polarisation kernel on one torus** ([CA] (4.2:eq-increment-1), (4.2:eq-increment-2)
read on the torus; CMP 109 (1.20)) of a functional `F` of the finest fields read through the
minimal configurations of level `m`:
`Π_{01}(u) = ∂_s ∂_t F(U_{p-m}(exp (i (s δ_{(u,0)} + t δ_{(0,1)}) a₀)))` at `0`, the colour
indices suppressed by a colour of norm one ([CA] L3806, L3881–3884: `a₀ / ‖a₀‖`, `colourNormSq`).
The minimal configurations are those of the averages by the one-step maps `T`: [CA]'s kernel is
at `T = 𝓜` (I:L808–842, `torusSpecialUnitaryExtendedBlockAverageMap`, at an admissible threshold
`ω`, `LargeField.IsBarycentricThreshold`); the default, the double-contour average (0.4), is
CMP 109's reading, NOT [CA]'s (Divergences DEF-AVERAGE-BRANCH).
-/
def polarizationKernel (ε₀ : ℝ) {p m : ℕ} (hm : m ≤ p)
    (F : (LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) →
      unitary (Matrix (Fin N) (Fin N) ℂ)) → ℝ) (u : Fin 4 → ZMod (towerSize L 2 m))
    (T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j :=
      fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L 2 j) U) : ℝ :=
  deriv (fun s ↦ deriv (fun t ↦ atMinimalConfiguration ε₀ hm F
      (twoLinkField m (colourDirection N) ⟨u, 0⟩ ⟨0, 1⟩ s t) T) 0) 0 / colourNormSq N

/-- **Bałaban's polarisation kernel on one torus** ([CA] (4.2:eq-increment-1),
(4.2:eq-increment-2); CMP 109 (1.20)): for effective-action data on the finest level `p`, the
kernel `Π_{01}(u)` (`polarizationKernel`) of the level-`j` terms `E^{(j)}(g_{j-1}, ·)` at the
minimal configurations of level `p - j`, read at `u ∈ ℤ⁴` on the torus of level `p - j`. Its
bondwise limit as the torus grows to `ℤ⁴` is `Π^{(j)}_∞`, whose second moment is the increment
`β_j = ∑_u Π^{(j)}_{∞,01}(u) u₀ u₁` ([CA] (4.2:eq-increment-3), CMP 109 (1.22);
`IsBalabanRepresentation`). `0` unless `1 ≤ j ≤ p`. The minimal configurations are those of the
one-step maps `T`: [CA]'s kernel is at `T = 𝓜` (I:L808–842); the default, the double-contour
average (0.4), is CMP 109's reading, NOT [CA]'s (Divergences DEF-AVERAGE-BRANCH). -/
def couplingKernelOnTorus (ε₀ : ℝ) {p M : ℕ}
    (D : EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (towerSize L 2 p) M L)
    (j : ℕ) (u : Fin 4 → ℤ)
    (T : (i : ℕ) → LevelField (Fin 4) (Fin N) L 2 (i + 1) → LevelField (Fin 4) (Fin N) L 2 i :=
      fun i (U : LevelField (Fin 4) (Fin N) L 2 (i + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L 2 i) U) : ℝ :=
  if 1 ≤ j ∧ j ≤ p then
    polarizationKernel (L := L) ε₀ (Nat.sub_le p j) (fun U ↦
        (D.termSum j (D.coupling (j - 1))
          (realPair (towerSize L 2 p) L (Matrix.tracelessPartCLM (Fin N)) j U)).re)
      (fun μ ↦ (u μ : ZMod (towerSize L 2 (p - j)))) T
  else 0

end Increment

/-! ### The representation -/

/-- The flat pair `(𝟙, 0)` of a configuration and a current. -/
def flatPair (X ι A : Type*) [Monoid A] [Zero A] : ConfigPair X ι A :=
  (fun _ ↦ 1, fun _ ↦ 0)

/-- **The flat pair lies in the regularity domains** with positive constants. -/
theorem flatPair_mem_regularDomains {ι A : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    [CStarAlgebra A] {n M L : ℕ} [NeZero L] {G : Subgroup (unitary A)}
    {hG : IsClosed (G : Set (unitary A))} {α₀ α₁ b : ℝ} {side : ℕ → ℕ} (hα₀ : 0 < α₀)
    (hα₁ : 0 < α₁) (hb : 0 < b) (j : ℕ) (Xc : Finset (ι → ZMod (cubeCount n M L j))) :
    flatPair (ι → ZMod n) ι A ∈ regularDomains n M L G hG α₀ α₁ side b j Xc := by
  have hξ : 0 < levelSpacing L j :=
    inv_pos.2 (pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))) j)
  have h : flatPair (ι → ZMod n) ι A =
      (Unitary.toUnits ∘ (1 : LatticeLink (ι → ZMod n) ι → unitary A), fun _ ↦ 0) :=
    Prod.ext (funext fun _ ↦ (map_one Unitary.toUnits).symm) rfl
  rw [h]
  exact mk_mem_regularSet (fun _ ↦ G.one_mem)
    (plaquettesNearOne_one _ (mul_pos hα₀ (pow_pos hξ 2))) (hasCubeGauge_one _ hb) hα₁
    fun _ _ ↦ ⟨zero_mem _, by simpa using hα₀⟩

/-- **The flat pair lies in Bałaban's domains** (`one_mem_balabanSet`) when `ε₀`, the constants
of (1.12)–(1.14) are positive, `L ≤ R₁` and `M₁ ≤ M` (`EventuallyChosen.domainConstants`,
`EventuallyChosen.le_pow_r₁'`, `EventuallyChosen.m₁'_add_three_le_m'`). -/
theorem BalabanParameters.flatPair_mem_analyticityDomains {N L : ℕ} [NeZero N] [NeZero L]
    (𝔭 : BalabanParameters) (p j : ℕ) (hε₀ : 0 < 𝔭.ε₀)
    (h𝔭 : 0 < 𝔭.cubeGauge ∧ 0 < 𝔭.α₁ ∧ 0 < 𝔭.α₀) (hr₁ : (L : ℝ) ≤ (L : ℝ) ^ 𝔭.r₁')
    (hm₁ : 𝔭.m₁' ≤ 𝔭.m') (Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j))) :
    flatPair _ _ _ ∈ 𝔭.analyticityDomains N L p j Xc := by
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩⟩
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  unfold BalabanParameters.analyticityDomains
  rw [LargeField.balabanDomains_apply, Nat.cast_pow]
  exact LargeField.one_mem_balabanSet hε₀ h𝔭.2.2 h𝔭.2.1
    (mul_pos (mul_pos (mul_pos h𝔭.1 hL) (pow_pos hL _)) h𝔭.2.2) hr₁
    ((pow_dvd_pow L hm₁).mul_right _)

/-- **The conclusion of CMP 109 p. 262 holds at the flat field**: the real pair of the flat
configuration lies in Bałaban's domains of every level. -/
theorem BalabanParameters.isAdmissibleAt_one {N L : ℕ} [NeZero N] [NeZero L]
    (𝔭 : BalabanParameters) (p j : ℕ) (hε₀ : 0 < 𝔭.ε₀)
    (h𝔭 : 0 < 𝔭.cubeGauge ∧ 0 < 𝔭.α₁ ∧ 0 < 𝔭.α₀) (hr₁ : (L : ℝ) ≤ (L : ℝ) ^ 𝔭.r₁')
    (hm₁ : 𝔭.m₁' ≤ 𝔭.m') :
    IsAdmissibleAt (n := towerSize L 2 p) (M := L ^ 𝔭.m') (L := L)
      (Matrix.tracelessPartCLM (Fin N)) (𝔭.analyticityDomains N L p) j 1 := by
  intro Xc _
  have h : realPair (towerSize L 2 p) L (Matrix.tracelessPartCLM (Fin N)) j 1 =
      flatPair (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) (Matrix (Fin N) (Fin N) ℂ) := by
    refine Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_)
    · simp [realPair, flatPair]
    · simp [realPair, flatPair]
  rw [h]
  exact 𝔭.flatPair_mem_analyticityDomains p j hε₀ h𝔭 hr₁ hm₁ Xc

/-- **Bałaban's representation of the Wilson torus** ([CA] Definitions 1.2, 1.5; CMP 109 (0.17)–
(0.22), (1.6), (1.20)–(1.22), Theorem 3), for `SU(N)`, blocking factor `L`, parameters `𝔭`,
threshold `γ` and bare coupling `g₀`: the run `x` of inverse couplings and the effective-action
data `D p` on the tori `(ℤ/2L^p)⁴` (in bare lattice units; cubes of side `M = L^{m'}`) are such
that
* `x 0 = g₀⁻²`;
* at every level `k` whose steps `0, …, k - 1` run in Bałaban's regime `x ≥ γ⁻²`, on every torus
  `(ℤ/2L^p)⁴` on which the coarse torus `(ℤ/2L^{p-j})⁴` of every level `j ≤ k` has exponent at
  least `m_𝕋(g_j)` ((H5) at each level, `volumeFloor`; [CA] L56514–56522: (H5) places the pair
  `(m, K)` among the pairs admissible for the step at every level `j ≤ K`): the
  critical configuration of the torus (`LargeField.domainStepCritical` at `Ω_j = univ`) is
  critical at the run's contour tolerances (CMP 109 (2.2)–(2.3)); the couplings of `D p`
  are `g_j = x_j^{-1/2} > 0`, `j ≤ k`, related by (0.20) `g_j⁻² = g_{j+1}⁻² + β_{j+1}(g_j)`,
  `j < k`; its terms of the levels `1, …, k` are, for couplings in `[0, γ]`, analytic on the
  domains `analyticityDomains` (CMP 109 (1.12)), invariant under the `SL(N, ℂ)`-valued gauge
  transformations of pairs there (1.19), and lattice symmetric at the real configurations whose
  pairs lie there (p. 263): the conclusions of CMP 109 Theorem 3 on these terms; and the small-field
  effective action of level `k` of the Wilson measure run with these couplings
  (`runEffectiveAction`, CMP 109 (0.17)–(0.19)) has a version `Ã`, continuous on the fields of
  Wilson action below some `δ > 0` and equal to it almost everywhere on the union of these fields
  and of the fields having a minimal configuration, with `Ã(V)` the real action (1.6) of `D p` at
  every minimal configuration
  of `V`, up to an additive constant (the conclusion of CMP 109 Theorem 3, at a version of
  the density: the carrier's action is the logarithm of a Radon–Nikodym derivative);
* the increments of the run are Bałaban's: whenever the steps `0, …, k` run in the regime, the
  kernels `couplingKernelOnTorus` of the level-`(k+1)` terms converge bondwise, as the torus grows
  to `ℤ⁴`, to a kernel `Π` on `ℤ⁴`, and `x_k - x_{k+1} = ∑_u Π(u) u₀ u₁`, the sum converging
  ([CA] Definition 4.2:def-increment, (4.2:eq-increment-3); CMP 109 (1.22)).
The first passage of `x` below `g⁻² + B♯` is the cutoff `K(g₀, g)` of [CA] (1.2:eq-flow-constants-
3), for the unmarked run (see the module documentation). The block fields, minimal and critical
configurations, windows, steps and kernels are those of the one-step maps `T` on the domains
`Dom` (the steps are the images under `T` of the densities restricted to `Dom`). [CA]'s
definition is at `Dom = univ` and `T = 𝓜` (I:L808–842, `torusSpecialUnitaryExtendedBlockAverageMap`
at the tolerances `𝔭.rBary`, `𝔭.εBary` and an admissible threshold `ω`,
`LargeField.IsBarycentricThreshold`; (1.5:eq-block-average-3): the image "without any restriction
on the integration variables"). The default, the double-contour average (0.4) on its domain, is
CMP 109's reading, NOT [CA]'s (Divergences DEF-AVERAGE-BRANCH). -/
def IsBalabanRepresentation (N L : ℕ) [NeZero L] (𝔭 : BalabanParameters) (γ g₀ : ℝ)
    (x : ℕ → ℝ)
    (D : (p : ℕ) → EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (towerSize L 2 p)
      (L ^ 𝔭.m') L)
    (Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1)) :=
      fun j ↦ {U : LevelField (Fin 4) (Fin N) L 2 (j + 1) |
        U ∈ torusSpecialUnitaryBlockAverageDomain L (towerSize L 2 j)})
    (T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j :=
      fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L 2 j) U) : Prop :=
  x 0 = (g₀ ^ 2)⁻¹ ∧
  (∀ k, (∀ i < k, (γ ^ 2)⁻¹ ≤ x i) → ∀ p, (∀ j ≤ k, 𝔭.volumeFloor L (x j) + j ≤ p) →
    (∀ m < p, LargeField.IsDomainStepCritical 𝔭.ε₀
      (fun _ ↦ (Finset.univ : Finset (Fin 4 → ZMod (towerSize L 2 p)))) m
      (fun Φ ↦ LargeField.domainStepCritical L 2 (n := Fin N) 𝔭.ε₀
        (fun _ ↦ Finset.univ) m Φ T) T) ∧
    (∀ j ≤ k, 0 < x j ∧ (D p).coupling j = (√(x j))⁻¹) ∧
    (∀ j < k, ((D p).coupling j ^ 2)⁻¹ =
      ((D p).coupling (j + 1) ^ 2)⁻¹ + (D p).beta (j + 1) ((D p).coupling j)) ∧
    (∀ j, 1 ≤ j → j ≤ k →
      (D p).IsAnalyticAt (specialUnitarySubgroup (Fin N)) (isClosed_specialUnitarySubgroup _)
        (𝔭.analyticityDomains N L p) γ j ∧
      (D p).IsGaugeInvariantAt (specialUnitarySubgroup (Fin N)) (isClosed_specialUnitarySubgroup _)
        (𝔭.analyticityDomains N L p) γ j ∧
      (D p).IsSymmetricAt (Matrix.tracelessPartCLM (Fin N)) (𝔭.analyticityDomains N L p) γ j) ∧
    ∃ (c δ : ℝ) (Ã : LevelField (Fin 4) (Fin N) L 2 (p - k) → ℝ), 0 < δ ∧
      ContinuousOn Ã {V | levelWilsonAction V < δ} ∧
      (∀ᵐ V ∂(Measure.pi fun _ : LatticeLink (Fin 4 → ZMod (towerSize L 2 (p - k))) (Fin 4) ↦
          specialUnitaryHaar (Fin N)),
        (levelWilsonAction V < δ ∨ ∃ U, IsMinimalConfiguration levelWilsonAction
          (fun U c ↦ levelAverage L 2 (p - k) (p - (p - k)) U c T) (((smallFieldSet (Pi.single · 1)
              (Matrix.tracelessPartCLM (Fin N)) 𝔭.ε₀ (levelSpacing L (p - (p - k)))).preimage
              toUnitaryLevelField))
          V U) →
        runEffectiveAction N L 𝔭 x p (p - k) Dom T V = (Ã V : EReal)) ∧
      ∀ V (U : LevelField (Fin 4) (Fin N) L 2 (p - k + (p - (p - k)))),
        IsMinimalConfiguration levelWilsonAction
          (fun U c ↦ levelAverage L 2 (p - k) (p - (p - k)) U c T)
          (((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) 𝔭.ε₀ (levelSpacing L (p
              - (p - k)))).preimage toUnitaryLevelField)) V U →
        Ã V = ((D p).action (Matrix.tracelessPartCLM (Fin N)) (normalizedWilsonEnergy (Fin N)) k
            (toFinest (Nat.sub_le p k) U)).re + c ∧
          ((D p).action (Matrix.tracelessPartCLM (Fin N)) (normalizedWilsonEnergy (Fin N)) k
            (toFinest (Nat.sub_le p k) U)).im = 0) ∧
  ∀ k, (∀ i ≤ k, (γ ^ 2)⁻¹ ≤ x i) → ∃ P : (Fin 4 → ℤ) → ℝ,
    (∀ u, Tendsto (fun p ↦ couplingKernelOnTorus 𝔭.ε₀ (D p) (k + 1) u T) atTop (𝓝 (P u))) ∧
    HasSum (fun u ↦ P u * (u 0 : ℝ) * (u 1 : ℝ)) (x k - x (k + 1))

open Classical in
/-- **The run of a bare coupling** ([CA] Definition 1.2:def-couplings): the value at level `k` of
the run `x` of a representation of the Wilson torus at bare coupling `g₀` for the one-step maps
`T` on the domains `Dom` (`IsBalabanRepresentation`), `0` if there is none, a choice. [CA]'s run
is at `Dom = univ`, `T = 𝓜` (see `IsBalabanRepresentation`); the default, the double-contour
average (0.4) on its domain, is CMP 109's reading, NOT [CA]'s (Divergences DEF-AVERAGE-BRANCH).
That every representation has this run up to and including its first exit from Bałaban's regime
is conditional on the minimal configurations of the levels of the tower (register HT-C, owed)
and is not proved here. -/
def representationRun (N L : ℕ) [NeZero L] (𝔭 : BalabanParameters) (γ g₀ : ℝ) (k : ℕ)
    (Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1)) :=
      fun j ↦ {U : LevelField (Fin 4) (Fin N) L 2 (j + 1) |
        U ∈ torusSpecialUnitaryBlockAverageDomain L (towerSize L 2 j)})
    (T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j :=
      fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L 2 j) U) : ℝ :=
  if h : ∃ x D, IsBalabanRepresentation N L 𝔭 γ g₀ x D Dom T then h.choose k else 0

/-- **The running shift** ([CA] (iii-c); [Y] (7.2)): the bare inverse coupling shifted,
`g₀⁻² ↦ g₀⁻² - ζ`, all auxiliary choices frozen, `ζ_k(ζ) = x_k(g₀⁻²) - x_k(g₀⁻² - ζ)`. Then
`ζ₀ = ζ` and `ζ_{k+1} = ζ_k + b_{k+1}(ζ) - b_{k+1}(0)` with `b_{k+1}` the increment of the shifted
run, which is [CA]'s recursion (and the reference coupling of the run from `a_n - ŵ` is
`X - ζ_n(ŵ)`, [Y] §7.1). The runs are those of the one-step maps `T` on the domains `Dom`
(`representationRun`; [CA]'s at `Dom = univ`, `T = 𝓜`; the default is CMP 109's reading, NOT
[CA]'s). -/
def runningShift (N L : ℕ) [NeZero L] (𝔭 : BalabanParameters) (γ g₀ : ℝ) (k : ℕ) (ζ : ℝ)
    (Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1)) :=
      fun j ↦ {U : LevelField (Fin 4) (Fin N) L 2 (j + 1) |
        U ∈ torusSpecialUnitaryBlockAverageDomain L (towerSize L 2 j)})
    (T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j :=
      fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L 2 j) U) : ℝ :=
  representationRun N L 𝔭 γ g₀ k Dom T -
    representationRun N L 𝔭 γ (√((g₀ ^ 2)⁻¹ - ζ))⁻¹ k Dom T

/-- **The first-passage sequences** of [CA] (ii-𝕋-b), (ii-ℝ⁴) for the reference coupling `g`: bare
couplings `g₀ j ∈ (0, g₋(g)]` (`g₋(g)⁻² = g⁻² + B♯`, [CA] (1.2:eq-flow-constants-3), at the
printed `B♯ = C_β + ς̄(γ)`, `bSharp`) with Bałaban's representations `(x j, D j)` for the one-step
maps `T` on the domains `Dom`, the first passages `K j` of `x j` below `g⁻² + B♯`, `K j → ∞`, and
torus exponents `m j ≥ m_𝕋(g₋(g))`, `m j → ∞`. [CA]'s sequences
are at `Dom = univ`, `T = 𝓜` (see `IsBalabanRepresentation`); the default is CMP 109's reading,
NOT [CA]'s. -/
def IsFirstPassageSequence (N L : ℕ) [NeZero L] (𝔭 : BalabanParameters) (γ g : ℝ)
    (g₀ : ℕ → ℝ) (x : ℕ → ℕ → ℝ)
    (D : ℕ → (p : ℕ) → EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (towerSize L 2 p)
      (L ^ 𝔭.m') L) (K m : ℕ → ℕ)
    (Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1)) :=
      fun j ↦ {U : LevelField (Fin 4) (Fin N) L 2 (j + 1) |
        U ∈ torusSpecialUnitaryBlockAverageDomain L (towerSize L 2 j)})
    (T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j :=
      fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L 2 j) U) : Prop :=
  (∀ j, 0 < g₀ j ∧ (g ^ 2)⁻¹ + 𝔭.bSharp γ ≤ (g₀ j ^ 2)⁻¹ ∧
    IsBalabanRepresentation N L 𝔭 γ (g₀ j) (x j) (D j) Dom T ∧
    IsLeast {k | x j k ≤ (g ^ 2)⁻¹ + 𝔭.bSharp γ} (K j) ∧
    𝔭.volumeFloor L ((g ^ 2)⁻¹ + 𝔭.bSharp γ) ≤ m j) ∧
  Tendsto K atTop atTop ∧ Tendsto m atTop atTop

/-! ### The length `R(g)`, the waiting depth and the threshold `N₀` -/

section Waiting

namespace BalabanParameters

/-- **The length `R(g′)`** ([CA] (1.2:eq-flow-constants-3); CMP 119): at the inverse coupling
`y = g′⁻²`, the least power of `L` at least `(log y)^r`. The volume function is
`m_𝕋 = 11 + m′ + log_L R` (`volumeFloor_eq_log_lengthR`). -/
def lengthR (𝔭 : BalabanParameters) (L : ℕ) (y : ℝ) : ℕ :=
  L ^ Nat.clog L ⌈Real.log y ^ 𝔭.r⌉₊

/-- **The volume function through the length** (`log_L R = clog_L ⌈(log y)^r⌉`). -/
theorem volumeFloor_eq_log_lengthR (𝔭 : BalabanParameters) {L : ℕ} (hL : 1 < L) (y : ℝ) :
    𝔭.volumeFloor L y = 11 + 𝔭.m' + Nat.log L (𝔭.lengthR L y) := by
  rw [volumeFloor, lengthR, Nat.log_pow hL]

/-- `R(g′) ≥ (log g′⁻²)^r`. -/
theorem le_lengthR (𝔭 : BalabanParameters) {L : ℕ} (hL : 1 < L) (y : ℝ) :
    Real.log y ^ 𝔭.r ≤ 𝔭.lengthR L y := by
  unfold lengthR
  calc Real.log y ^ 𝔭.r ≤ (⌈Real.log y ^ 𝔭.r⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ ((L ^ Nat.clog L ⌈Real.log y ^ 𝔭.r⌉₊ : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_pow_clog hL _

end BalabanParameters

/-- **A long waiting depth** (the repair of [CA] I:23128, research note RS18 §4.2, harvest R7): the
waiting depths `Nwait k` are long enough at the run `x` that `L^{-Nwait k} ≤ (log x_k)^{-ν}`. -/
def IsLongWaiting (L : ℕ) (ν : ℝ) (x : ℕ → ℝ) (Nwait : ℕ → ℕ) : Prop :=
  ∀ k, (L : ℝ) ^ (-(Nwait k : ℝ)) ≤ Real.log (x k) ^ (-ν)

/-- **Witness**: the depths `⌈ν log log x_k / log L⌉` are long waiting depths on a run with
`x_k ≥ e` (`log x_k ≥ 1`), for `L > 1` and `ν ≥ 0`. -/
theorem isLongWaiting_ceil {L : ℕ} (hL : 1 < L) {ν : ℝ} {x : ℕ → ℝ}
    (hx : ∀ k, 1 ≤ Real.log (x k)) :
    IsLongWaiting L ν x fun k ↦ ⌈ν * Real.log (Real.log (x k)) / Real.log L⌉₊ := by
  intro k
  exact pow_neg_le_rpow_neg_of_le (by exact_mod_cast hL) (hx k) (Nat.le_ceil _)

/-- **The threshold `N₀(s)`** (CMP 122 (1989) 175, p. 177, "the smallest positive integer `N₀`
such that `L^{-N₀+1} M R_{k-N₀+1} = M`", repaired: Divergences ER-194; RS15 §6.8, RS18 §10.1):
the least `n ∈ [1, s + 1]` with `R_{s+1-n} ≤ L^{n-1}`, and `0` if there is none (no crossing). -/
noncomputable def waitingThreshold (L : ℕ) (R : ℕ → ℕ) (s : ℕ) : ℕ :=
  open scoped Classical in
  if h : ∃ n, 1 ≤ n ∧ n ≤ s + 1 ∧ R (s + 1 - n) ≤ L ^ (n - 1) then Nat.find h else 0

/-- **The threshold crosses**: if it is not `0`, then `1 ≤ N₀ ≤ s + 1`,
`R_{s+1-N₀} ≤ L^{N₀-1}`, and every `1 ≤ n < N₀` has `L^{n-1} < R_{s+1-n}`. -/
theorem waitingThreshold_spec {L : ℕ} {R : ℕ → ℕ} {s : ℕ} (h0 : waitingThreshold L R s ≠ 0) :
    1 ≤ waitingThreshold L R s ∧ waitingThreshold L R s ≤ s + 1 ∧
      R (s + 1 - waitingThreshold L R s) ≤ L ^ (waitingThreshold L R s - 1) ∧
      ∀ n, 1 ≤ n → n < waitingThreshold L R s → L ^ (n - 1) < R (s + 1 - n) := by
  classical
  unfold waitingThreshold at h0 ⊢
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := Nat.find_spec h
    refine ⟨h1, h2, h3, fun n hn hlt ↦ ?_⟩
    by_contra hc
    exact Nat.find_min h hlt ⟨hn, (hlt.le.trans h2), not_lt.1 hc⟩
  · simp [h] at h0

/-- **The threshold window** (RS18 (10.1)–(10.4)): with inverse couplings `1 ≤ x_k ≤ x_m ≤
x_k + b (k - m)` (`m ≤ k`), `t = log x_k ≥ 1`, `R_k ≥ t^r` and `R_m ≤ C_R (log x_m)^r`, a crossing
threshold of `s ≤ k` obeys `N₀(s) ≤ C₁ (k - s) + C₂ R_k` with `c = r / log L`, `C₁ = 2 c b`,
`C₂ = 4 + 2 log C_R / log L + c² b + 2 / (e log L)`. -/
theorem waitingThreshold_le {L : ℕ} (hL : 1 < L) {R : ℕ → ℕ} {x : ℕ → ℝ} {k s : ℕ}
    (hs : s ≤ k) {r b CR : ℝ} (hr : 0 < r) (hb : 0 ≤ b) (hCR : 1 ≤ CR) (hxk1 : 1 ≤ x k)
    (hx : ∀ m ≤ k, x k ≤ x m ∧ x m ≤ x k + b * ((k : ℝ) - m)) (ht : 1 ≤ Real.log (x k))
    (hRk : Real.log (x k) ^ r ≤ R k) (hRm : ∀ m ≤ k, (R m : ℝ) ≤ CR * Real.log (x m) ^ r)
    (h0 : waitingThreshold L R s ≠ 0) :
    (waitingThreshold L R s : ℝ) ≤ 2 * (r / Real.log L) * b * ((k : ℝ) - s) +
      (4 + 2 * Real.log CR / Real.log L + (r / Real.log L) ^ 2 * b +
        2 / (Real.exp 1 * Real.log L)) * R k := by
  obtain ⟨h1, h2, -, hmin⟩ := waitingThreshold_spec h0
  set n := waitingThreshold L R s with hn
  have hlogL : 0 < Real.log L := Real.log_pos (by exact_mod_cast hL)
  set t := Real.log (x k) with htdef
  have ht0 : 0 < t := by linarith
  have hRk1 : (1 : ℝ) ≤ R k := (Real.one_le_rpow (by linarith) hr.le).trans hRk
  have hlogCR : 0 ≤ Real.log CR := Real.log_nonneg hCR
  have hu : (0 : ℝ) ≤ (k : ℝ) - s := by
    have : (s : ℝ) ≤ k := by exact_mod_cast hs
    linarith
  have hC₂ : (4 : ℝ) ≤ 4 + 2 * Real.log CR / Real.log L + (r / Real.log L) ^ 2 * b +
      2 / (Real.exp 1 * Real.log L) := by
    have : 0 ≤ 2 * Real.log CR / Real.log L := by positivity
    have : 0 ≤ (r / Real.log L) ^ 2 * b := by positivity
    have : 0 ≤ 2 / (Real.exp 1 * Real.log L) := by positivity
    linarith
  have hC₁ : 0 ≤ 2 * (r / Real.log L) * b * ((k : ℝ) - s) := by positivity
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · have : (n : ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
    nlinarith
  -- the failure of the threshold at `n - 1`
  set m := s + 2 - n with hm
  have hmk : m ≤ k := by omega
  have hfail : (L : ℝ) ^ (n - 2) < R m := by
    have := hmin (n - 1) (by omega) (by omega)
    rw [show n - 1 - 1 = n - 2 by omega, show s + 1 - (n - 1) = m by omega] at this
    exact_mod_cast this
  obtain ⟨hxm1, hxm2⟩ := hx m hmk
  have hxm0 : 0 < x m := by linarith
  have hkm : ((k : ℝ) - m) = ((k : ℝ) - s) + ((n : ℝ) - 2) := by
    have : (m : ℝ) = s + 2 - n := by
      rw [hm, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [this]
    ring
  set u := (k : ℝ) - s with hudef
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  -- `log x_m ≤ t (1 + b u) (1 + b n)`
  have hlogxm : Real.log (x m) ≤ t * ((1 + b * u) * (1 + b * n)) := by
    have hB : 0 ≤ b * ((k : ℝ) - m) := by rw [hkm]; nlinarith
    have h1' : x m ≤ x k * (1 + b * ((k : ℝ) - m)) := by nlinarith
    have h2' : Real.log (x m) ≤ t + Real.log (1 + b * ((k : ℝ) - m)) := by
      calc Real.log (x m) ≤ Real.log (x k * (1 + b * ((k : ℝ) - m))) :=
            Real.log_le_log hxm0 h1'
        _ = t + Real.log (1 + b * ((k : ℝ) - m)) :=
            Real.log_mul (by linarith) (by linarith)
    have h3' : Real.log (1 + b * ((k : ℝ) - m)) ≤ b * u + b * n := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + b * ((k : ℝ) - m) by linarith)
      rw [hkm] at this ⊢
      nlinarith [hb]
    have hprod : t + (b * u + b * n) ≤ t * ((1 + b * u) * (1 + b * n)) := by
      have hbu : 0 ≤ b * u := by positivity
      have hbn : 0 ≤ b * n := by positivity
      nlinarith [mul_nonneg hbu hbn, mul_nonneg (sub_nonneg.2 ht) (add_nonneg hbu hbn)]
    linarith
  have hlogxm0 : 0 < Real.log (x m) := by
    have : 1 ≤ Real.log (x m) := ht.trans (Real.log_le_log (by linarith) hxm1)
    linarith
  -- logarithms of the failure
  have hfail' : ((n : ℝ) - 2) * Real.log L < Real.log CR + r * Real.log (Real.log (x m)) := by
    have hRm' := hRm m hmk
    have hpos : (0 : ℝ) < (L : ℝ) ^ (n - 2) := by positivity
    have hlt : (L : ℝ) ^ (n - 2) < CR * Real.log (x m) ^ r := hfail.trans_le hRm'
    have := Real.log_lt_log hpos hlt
    rw [Real.log_pow, Real.log_mul (by linarith) (Real.rpow_pos_of_pos hlogxm0 r).ne',
      Real.log_rpow hlogxm0, Nat.cast_sub (by omega)] at this
    push_cast at this
    linarith
  have hll : Real.log (Real.log (x m)) ≤
      Real.log t + Real.log (1 + b * u) + Real.log (1 + b * n) := by
    have hbu : 0 < 1 + b * u := by positivity
    have hbn : 0 < 1 + b * n := by positivity
    calc Real.log (Real.log (x m)) ≤ Real.log (t * ((1 + b * u) * (1 + b * n))) :=
          Real.log_le_log hlogxm0 hlogxm
      _ = _ := by
          rw [Real.log_mul ht0.ne' (by positivity), Real.log_mul hbu.ne' hbn.ne', add_assoc]
  have hlu : Real.log (1 + b * u) ≤ b * u := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + b * u by positivity)
    linarith
  have hlt : r * Real.log t ≤ R k / Real.exp 1 := by
    have := Real.log_le_rpow_div_exp_mul ht0 hr
    rw [le_div_iff₀ (by positivity)] at this
    rw [le_div_iff₀ (Real.exp_pos 1)]
    have e2 : r * Real.log t * Real.exp 1 = Real.log t * (Real.exp 1 * r) := by ring
    linarith
  have hfail'' : ((n : ℝ) - 2) * Real.log L <
      Real.log CR + r * Real.log t + r * (b * u) + r * Real.log (1 + b * n) := by
    have := mul_le_mul_of_nonneg_left (hll.trans (by linarith [hlu] :
      Real.log t + Real.log (1 + b * u) + Real.log (1 + b * n) ≤
        Real.log t + b * u + Real.log (1 + b * n))) hr.le
    linarith
  exact le_of_waiting_fail hlogL hr hb hn2r hCR hRk1 hlt hfail''

end Waiting

end LatticeGauge
