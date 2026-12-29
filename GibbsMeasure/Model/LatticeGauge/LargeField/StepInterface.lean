/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BalabanRepresentation
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepNormalisation
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningConstants
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The shared interface of the YM3 renormalisation step

This file fixes the host types read by the definitions of the YM3 renormalisation step
(YM3_main.tex, upstream `5d883a6`): transparent abbreviations of existing carrier types, and the
construction data. It defines no step operation and asserts no estimate.

* `ConstructionData ι n`: the fixed choices of the YM3 construction made before a coupling prefix
  (YM3_main.tex L686–702, L62803–62815). It extends the existing data-only record
  `BalabanParameters` (whose exponents `r`, `p₀`, `m'` and radii `α₀`, `α₁` are reused, not
  duplicated) by the YM3 letters it lacks. It stores no background, form, covariance,
  coefficient, run or estimate. Its admission predicate is separate. The history constants
  `Θ₁`, `ϖ_T`, `θ_c` (L33537–33539) and `C_xt` (L46273–46279), and the constants of the
  estimates read by the closed-formula constants `B`, `B_fr`, `C_maj`, `c_⋆`, `c_low` of II-203-9
  (`ConstructionConstants`), are fields; `M₂ = L² M₁` (L33543) is a definition. The radius
  `r_st` of lem:one-step-straightening (L18871–18875) is not a field: the source constructs it
  from `L` alone, and the data read the constructed `straighteningRadius (#ι) L`
  (`StraighteningConstants`) in `criticalResponseCollar`. Likewise the constants `c_av`, `C_av`,
  `C₂` of prop:flat-complex-averaging (L18800–18802) are not fields: the source constructs them
  in its proof, and `responseKernelBound`, `responseConstraintRadius` read the constructed
  `flatAveragingRadius`, `flatAveragingKernelConstant`, `flatDerivativeConstant` at `d = #ι`.
* `Prefix j`: a prescribed coupling prefix `(x₀, …, x_j)` (L43788–43798).
* `Site`, `Link`, `Mat`, `RealConfig`, `Pair`, `Form`, `Triple`: the lattice sites, positive links,
  colour matrices, real configurations, the existing `ConfigPair`, traceless complex forms, and
  the decomposition coordinates `(U, A′, J)` of the simple domains (L37150–37166). A `Triple` is
  a product of coordinates, not a second configuration.
* `BareSite`, `Cubes`, `Region`, `Pointed`, `Unpointed`, `EarlierArray`: the bare torus of the tower
  `towerSize L N K`, the labels of the cubes of side `M L^j` (`cubeCount`), their finite sets,
  the existing `PointedTerms` at `A = Matrix n n ℂ`, unpointed families and the array of earlier
  families read by the fourth potential (II-52-9, L41089–41166).
* `RowFamily`, `RowIndex`, `RowField`, `RealDatum`: a family of finite retained link sets on the
  levels of the tower, its dependent row index, and the complex and real row data on it.

Carrier level `i` is manuscript level `K - i`.

## Implementation notes

The record `BalabanParameters` cannot be generalised in place without breaking its consumers:
`EventuallyChosen` (BalabanRepresentation:390–396) and `exists_stageZero_choice` build it by an
eighteen-field anonymous constructor. `ConstructionData` therefore extends it; the extra fields
are the YM3 letters. A field is added here only with its consumer, citing its TeX lines: the
normalizer clearance `r_N` is read by `S_N(b)` (`Normalizer`), the normalizer radius `a_N`, the
box ratio `𝔬` and the cube-gauge constant `B^{(cg)}` by the simple domains `𝒬_j` (`AnalyticCore`)
and the normalizer's domain `𝒬^N` (II-44-10); the tower cube exponent `𝔐'` by the maximal towers
of the regional forms (L37666–37670); the grain and mesh exponents `w'`, `h'` and the clearance
`r` of eq:gaussian-localization-scales by the connected coefficients `a_S`, the resolvent strings
`r_ω` and the local Gaussian data (`GaussianCoefficients`, L37477–37487).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-- **A cutoff profile** (YM3 L20759–20760): "a nonincreasing `χ ∈ C^∞(ℝ)` equal to `1` on
`(-∞, 0]` and to `0` on `[1, ∞)`". -/
def IsCutoffProfile (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) χ ∧ Antitone χ ∧ (∀ t ≤ 0, χ t = 1) ∧ ∀ t, 1 ≤ t → χ t = 0

/-- **Witness of `IsCutoffProfile`**: `t ↦ smoothTransition (1 - t)`. -/
theorem isCutoffProfile_smoothTransition_one_sub :
    IsCutoffProfile fun t ↦ Real.smoothTransition (1 - t) := by
  refine ⟨Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id),
    fun s t hst ↦ Real.smoothTransition.monotone (by linarith), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact Real.smoothTransition.one_of_one_le (by linarith)
  · exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-! ### The construction data -/

/-- **The fixed YM3 construction data** (YM3_main.tex L686–702: "with its auxiliary data fixed";
L62803–62815, the constants of Theorem II-203-9). The exponents `r` and `𝔭₀` (the parent's `p₀`),
the cube exponent `m'` of `M = L^{m'}` and the radii `α₀`, `α₁` are the fields of the parent
record `BalabanParameters`; the source inequalities on them (`r ≥ 2`, `𝔭₀ ≥ 6r + 1`, …) belong
to a separate admission predicate. The type parameters `ι` (directions) and `n` (colours)
record the model the data are chosen for; no field depends on them. -/
structure ConstructionData (ι n : Type*) extends BalabanParameters where
  /-- The blocking factor `L`, an odd integer `L ≥ 13` (L62804, L34975). -/
  L : ℕ
  /-- The physical width `𝗐` of the auxiliary standard partition `𝖯 = π[𝗐]` of the localised
  response (L32453–32459); its bare integer width at depth `K` is `𝗐 L^K`. -/
  responseWidth : ℕ
  /-- The constant `A₀` of the degree function `p₀(g) = A₀ (log g⁻²)^{𝔭₀}` (L62809, L62822). -/
  A₀ : ℝ
  /-- The constant `A₁` of the field threshold `𝔟(t) = A₁ (log t)^{𝔭₀}` (L43761, L62883). -/
  A₁ : ℝ
  /-- The decay rate `κ` of the pointed regular terms, `e^{-(κ+1) d_j(X)}` (L62809, L43809). -/
  κ : ℝ
  /-- The bound `E₀` of the pointed regular terms (L62809, L43809–43810). -/
  E₀ : ℝ
  /-- The bound `B♯` of the coupling increments, `|b_j| ≤ B♯` (L62809, L62818–62819). -/
  incrementBound : ℝ
  /-- The coupling ceiling `γ`, `0 < γ < 1`: prefixes stay above `γ⁻²` (L62811, L62817). -/
  γ : ℝ
  /-- The clearance `r_N` of the Gaussian normalizer, in level-`k` units: `S_N(b)` is the union of
  the coarse cubes at sup distance less than `r_N` from the segment of `b` (II-44, L38416–38420,
  L38436–38437). Its source conditions `ρ_t < r_N`, `4h ≤ r_N`, `4 r_N ≤ LM`, `2 r_N + 1 < LM`
  belong to the admission predicate. Lattice sup distances are integers, so `r_N ∈ ℕ`. -/
  normalizerClearance : ℕ
  /-- The radius `a_N > 0` of the normalizer's simple domain `𝒬^N(X) = 𝒬_t(X; α_N, a_N, a_N)`,
  `α_N = a_N / max{1, 𝔬 L M B^{(cg)}}` (II-44-10, L38427–38433; chosen at L38555–38557). -/
  normalizerRadius : ℝ
  /-- The box ratio `𝔬` of the simple domains: every cubic box of side at most `𝔬 L M` (level
  units) admits a real cube gauge (II-16-12, L37155–37157); fixed with `L, M, B^{(cg)}` before the
  couplings (L51133–51134, L52111). The parent's `cubeSide` is the integer factor `O(1)` of
  CMP 109 (1.12), a different normalisation. -/
  boxRatio : ℝ
  /-- The cube-gauge constant `B^{(cg)}`: the cube gauges of the simple domains obey
  `|A|, |∇^{η_j} A| < 𝔬 L M B^{(cg)} b₀` (II-16-12, L37157). The parent's `cubeGauge` is the
  product `O(1) B` of CMP 109 (1.12), a different normalisation. -/
  cubeGaugeBound : ℝ
  /-- The exponent of the tower cube side `𝔐 = L^{𝔐'}` of the separated towers ("Fix powers
  `𝔐, R₁, M₁` of `L`, with nonnegative integer exponents, `R₁ ≥ L` and `M₁ ≥ R₁ 𝔐`",
  L2222–2223): the rule `𝔯₁` (L2234–2236) of the maximal towers `Ω_•(Y)` of the regional forms
  (L37666–37670, YM3-D's `maximalTower`). `R₁ = L^{r₁'}` and `M₁ = L^{m₁'}` are the parent's. -/
  𝔐' : ℕ
  /-- The exponent of the grain `w = L^{w'}` of the local Gaussian fields ("Choose a grain `w` and
  a mesh `h`, both powers of `L`", L37477; level-`k` units): the side of the grain cubes of
  the regional forms `g_Y` and the connected coefficients `a_S` (L37660–37708). Its source
  conditions `M₁ ≤ w`, `L w ≤ h`, `4(r + 1) ≤ w`, `δ_cv w ≥ 128 L log(4 n_w)` (L37479–37487)
  belong to the admission predicate. -/
  w' : ℕ
  /-- The exponent of the mesh `h = L^{h'}` (L37477): the side of the mesh cubes of the
  cutoffs `h_□` and the local resolvents (L37964–38060). `L h ≤ M` and `h ≥ h_♯(L)`
  (L37479–37492) belong to the admission predicate. -/
  h' : ℕ
  /-- The clearance `r` of the local Gaussian fields (L37477–37487, level-`k` units): `S₀(b)` is the
  set of grain cubes at sup distance less than `r` from `b` (L37670–37671). `ρ_t + ρ_c + L < r`
  and `4(r + 1) ≤ w` belong to the admission predicate; distances are integers, so `r ∈ ℕ`. -/
  gaussianClearance : ℕ
  /-- The common smooth cutoff of the pieces and shift (L20759–20760, L32353). -/
  cutoffProfile : ℝ → ℝ
  /-- The cutoff has exactly the properties fixed at L20759–20760. -/
  isCutoffProfile : IsCutoffProfile cutoffProfile
  /-- The exponent of the trivial-system floor `𝔐_† = L^{𝔐_†'}` (L18277–18284). -/
  𝔐dagger' : ℕ
  /-- The parameter-radius exponent fixed before the shift (L38759, L39364–39365). -/
  κbar : ℝ
  /-- The source fixes `κ̄ ≥ 1` (L38759). -/
  one_le_κbar : 1 ≤ κbar
  /-- The constant absorbing propagator masses and local overlaps (L32812). -/
  propagatorBound : ℝ
  /-- The regularity rate of Proposition I-65-83 (L20682–20683). -/
  δreg : ℝ
  /-- Proposition I-65-83 states positivity (L20682–20683). -/
  δreg_pos : 0 < δreg
  /-- The orbit-class constant of I-48-100 (L29604, L29898–29905). -/
  aorb : ℝ
  /-- I-48-100 states `a_orb > 0` (L29604). -/
  aorb_pos : 0 < aorb
  /-- The complex datum radius of the canonical potentials (L39639–39643). -/
  datumRadius : ℝ
  /-- The local uniqueness radius used by `backgroundCoordinates`; the source asserts
  uniqueness near zero without fixing its numerical value (L39688–39690). -/
  uniquenessRadius : ℝ
  /-- The finite-dimensional flat-gap constant, distinct from the halo room constant
  (L31585–31600). -/
  flatGapConstant : ℝ
  /-- The flat-gap proof states `0 < C_L < ∞` (L31585). -/
  flatGapConstant_pos : 0 < flatGapConstant
  /-- The finite connected-form bound of Proposition II-30-49 (L37838–37842). -/
  Ca : ℝ
  /-- The covariance decay rate of Proposition I-73-90 (L31410–31411). -/
  δcv : ℝ
  /-- Proposition I-73-90 states positivity (L31410–31411). -/
  δcv_pos : 0 < δcv
  /-- The coordinate-chart halo width (L38349–38352). -/
  haloWidth : ℕ
  /-- The source fixes an integer `n_e ≥ 1` (L38349). -/
  one_le_haloWidth : 1 ≤ haloWidth
  /-- The absolute action-remainder constant `C_a ≥ 1` of eq:complex-star-remainder
  (L26930–26934), distinct from the connected-form constant `Ca`. -/
  actionRemainderBound : ℝ
  /-- The lower bound stated at L26930. -/
  one_le_actionRemainderBound : 1 ≤ actionRemainderBound
  /-- The projected-propagator bound `B_pr` of prop:projected-propagator (L27122–27125),
  used in the actual response's operator bound (L27650). -/
  projectedPropagatorBound : ℝ
  /-- The positive background bound `C_bg` of I-84-25 (L25829–25831), used at L27650. -/
  backgroundBound : ℝ
  /-- Positivity in I-84-25 (L25829–25831). -/
  backgroundBound_pos : 0 < backgroundBound
  /-- **The collar factor** `Θ₁ ≥ 1` (L33537–33539: "Fix the odd integer `L ≥ 13`. Let
  `r, 𝔭₀ ∈ ℕ`, `r ≥ 2`, `A₀, A₁ > 0`, `Θ₁ ≥ 1`, `ϖ_T ∈ ℕ` and `0 < θ_c < 1`"; chosen at
  L61710–61715): the collar threshold `δ_j^♭ = δ_j/(4Θ₁)` of II-1-11 (L33553, `collarThreshold`)
  and the tier fraction `ϰ_w` (L60053). `Θ₁ > 3C_𝖳/ε_ch` (L61714) belongs to the admission
  predicate. -/
  Θ₁ : ℝ
  /-- The source fixes `Θ₁ ≥ 1` (L33537). -/
  one_le_Θ₁ : 1 ≤ Θ₁
  /-- **The rim width** `ϖ_T ∈ ℕ` (L33538): the reach of the collar `Col(𝒴)` of the exploration
  (L33743–33748), in level-`k` units. `M ≥ ϖ_T` (L33544) and `C_𝖳 e^{-μ_ch ϖ_T} ≤ ε_ch/12`
  (L61715) belong to the admission predicate. -/
  ϖT : ℕ
  /-- **The rim fraction** `θ_c` (L33538–33539; chosen at L61810–61818): the threshold `θ_c δ_k`
  of the rim test `lo(c)` (L33731) and the tier fraction `ϰ_w` (L60053).
  `max{u_a, u_b} ≤ θ_c` (L61811–61815) belongs to the admission predicate. -/
  θc : ℝ
  /-- The source fixes `0 < θ_c` (L33538). -/
  θc_pos : 0 < θc
  /-- The source fixes `θ_c < 1` (L33538). -/
  θc_lt_one : θc < 1
  /-- **The exterior tier** `C_xt` (L46268–46279): the tier `C_xt 𝔟_k` of `Stay^T_h` off the
  collar and rim bonds; read by `B_fr` (L59236–59238). Its choice `C_xt ≥ c_fl + c_H A₀/A₁`
  (L46274–46277) belongs to the admission predicate. -/
  Cxt : ℝ
  /-- **The normalizer constant** `E_nf` of Proposition II-69-18 (L49823–49831: "constants `E_nf`
  and `δ_nf > 0` depending only on `L`"; enlarged at L49873–49878); read by
  `B_T = 24(LM)³E_nf + 1` (II-154-45, L58799). -/
  Enf : ℝ
  /-- **The pivot constant** `C_piv` (L38549–38551: `|1 - L³ m_c(e^{iã})| ≤ C_piv ‖ã‖_∞`,
  `C_piv` depending only on `L`); read by `C_z` (L59094). -/
  Cpiv : ℝ
  /-- **The normalizer radius** `a_nf` (L49621–49626: "Choose `a_nf ≤ min{a_N, a_w, a^cv/2, 1/2}`
  small enough that …"); read by `B_fr` (L59236–59238). Its conditions belong to the admission
  predicate. -/
  anf : ℝ
  /-- **The twist constant** `K^♯_tw ≥ 1` of Proposition I-93-83 (L39879–39881); read by
  `C_♮^sc` (L59563–59564). -/
  twistBound : ℝ
  /-- Proposition I-93-83 states `K^♯_tw ≥ 1` (L39880). -/
  one_le_twistBound : 1 ≤ twistBound
  /-- **The regional-gauge bound** `B_* ≥ 1` of Proposition I-28-75 (L20177–20178); read by
  `C_♮^sc` (L59563–59564). -/
  regionalGaugeBound : ℝ
  /-- Proposition I-28-75 states `B_* ≥ 1` (L20177). -/
  one_le_regionalGaugeBound : 1 ≤ regionalGaugeBound
  /-- **The regional-gauge rate** `c_* > 0` of Proposition I-28-75 (L20177–20178); read by
  `C_♮^sc` (L59563–59564). -/
  regionalGaugeRate : ℝ
  /-- Proposition I-28-75 states `c_* > 0` (L20177). -/
  regionalGaugeRate_pos : 0 < regionalGaugeRate
  /-- **The test-background constant** `B₃` (eq:test-background-constants, L34152–34165: chosen
  first, before `ε_v`); read by `c_P`, `c̃_2^Q` (L59929–59930, L34416), `c_low` (L62960) and
  `c_H` (L46277). `B₃ ≥ B_rad` and `B₃(ε̄ + C_∂ r_B) ≤ ε_v` belong to the admission predicate. -/
  testBackgroundBound : ℝ
  /-- **The orbit radius** `ε_v` of the regular critical orbit (def:regular-critical, L3213: "Fix
  a radius `ε_v > 0`"; chosen after `B₃`, eq:test-background-constants L34156–34165): the minimal
  orbits of the history tests are the critical configurations in `𝔘_k(𝐁, ε_v)`
  (`HistoryTests`). `ε_v + ε_v² ≤ a_orb` and `B₃(ε̄ + C_∂ r_B) ≤ ε_v` belong to the admission
  predicate. -/
  εv : ℝ
  /-- The source fixes `ε_v > 0` (L3213). -/
  εv_pos : 0 < εv

namespace ConstructionData

variable {ι n : Type*}

/-- The trivial-system floor (L18277); its threshold inequalities are separate admission
conditions, rather than conclusions stored in the construction data. -/
def 𝔐dagger (D : ConstructionData ι n) : ℕ :=
  D.L ^ D.𝔐dagger'

/-- The derivative-kernel bound `C_Q` chosen in the proof of I-87-84 (L26847–26849), at the
constants `c_av`, `C_av`, `C_var = C₂` of prop:flat-complex-averaging (L18800–18802, L26790–26791)
constructed in its proof (`flatAveragingRadius`, `flatAveragingKernelConstant`,
`flatDerivativeConstant` at `d = #ι` and the blocking factor). -/
noncomputable def responseKernelBound [Fintype ι] (D : ConstructionData ι n) : ℝ :=
  max (max 1 (flatDerivativeConstant (Fintype.card ι) D.L))
    (1 + flatAveragingKernelConstant (Fintype.card ι) D.L *
        flatAveragingRadius (Fintype.card ι) D.L / 2 +
      flatDerivativeConstant (Fintype.card ι) D.L * flatAveragingRadius (Fintype.card ι) D.L)

/-- The nonlinear-constraint radius `c₄` chosen at L26796, at the constructed `c_av`
(`flatAveragingRadius`). -/
noncomputable def responseConstraintRadius [Fintype ι] (D : ConstructionData ι n) : ℝ :=
  min 1 (flatAveragingRadius (Fintype.card ι) D.L / (2 * D.L))

/-- The linear-average bound `c_♭ = 36 C_Q L³` (L26872). -/
noncomputable def responseAverageBound [Fintype ι] (D : ConstructionData ι n) : ℝ :=
  36 * D.responseKernelBound * (D.L : ℝ) ^ 3

/-- The quadratic-constraint bound `C₂ = 3 C_Q L²` (L26885). -/
noncomputable def responseQuadraticBound [Fintype ι] (D : ConstructionData ι n) : ℝ :=
  3 * D.responseKernelBound * (D.L : ℝ) ^ 2

/-- The transpose-variation bound `C₃ = 72 C_Q L⁴` (L26907–26908). -/
noncomputable def responseTransposeBound [Fintype ι] (D : ConstructionData ι n) : ℝ :=
  72 * D.responseKernelBound * (D.L : ℝ) ^ 4

/-- The action radius `ρ₁ = ρ_a L⁻²`, `ρ_a = 1/256` (L26934, L27070). -/
noncomputable def responseActionRadius (D : ConstructionData ι n) : ℝ :=
  (1 / 256) * (D.L : ℝ)⁻¹ ^ 2

/-- The nonlinear-action bound `C_𝒱 = C_a L⁴` (L27071). -/
noncomputable def responseActionBound (D : ConstructionData ι n) : ℝ :=
  D.actionRemainderBound * (D.L : ℝ) ^ 4

/-- The neighborhood weight `𝖾 = exp(2 ρ₀ θ₀)`, `ρ₀ = 3L + 2` (L26214–26218),
at the actual response's `θ₀ = δ_reg/2` (L27649). -/
noncomputable def responseWeight (D : ConstructionData ι n) : ℝ :=
  Real.exp (2 * (3 * (D.L : ℝ) + 2) * (D.δreg / 2))

/-- The local-response radius `c_W` of eq:I-86-46 (L26303–26306), at the constants
constructed in the proof of I-87-84 and used by I-88-53 (L27648–27653). -/
noncomputable def cW [Fintype ι] (D : ConstructionData ι n) : ℝ :=
  min (min (min (D.responseConstraintRadius / 8)
    (1 / (32 * D.responseQuadraticBound * D.responseWeight)))
    (1 / (32 * D.responseTransposeBound * D.responseWeight))) (D.responseActionRadius / 8)

/-- The local-response bound `C_W` of eq:I-86-46 (L26307–26309). -/
noncomputable def CW [Fintype ι] (D : ConstructionData ι n) : ℝ :=
  72 * D.responseTransposeBound * D.responseWeight / D.cW +
    32 * D.responseAverageBound * D.responseQuadraticBound * D.responseWeight ^ 2 +
    30 * D.responseAverageBound * D.responseTransposeBound * D.responseWeight ^ 2 +
    40 * D.responseActionBound * D.responseWeight

/-- The actual response's operator bound `𝖻̂ = max{1, B_pr, C_bg}` (L27650).
This is distinct from the decoupled bound `b_D exp(8ϰ)`. -/
noncomputable def responseOperatorBound (D : ConstructionData ι n) : ℝ :=
  max (max 1 D.projectedPropagatorBound) D.backgroundBound

/-- The actual response's `ε_B` in eq:I-86-46 (L26312–26315, L27650–27653). -/
noncomputable def responseDatumRadius [Fintype ι] (D : ConstructionData ι n) : ℝ :=
  min (D.cW / (4 * D.responseOperatorBound ^ 2))
    (1 / (8 * D.CW * D.responseOperatorBound ^ 4))

/-- The critical-response collar `r_b = min {r_st/2, [16(1 + κ_st)]⁻¹}`
(eq:critical-response-radius, L27781–27785), "with the constants of lem:one-step-straightening":
the constructed radius `r_st = straighteningRadius (#ι) L` and `κ_st = r_st⁻¹`
(`straighteningKappa`) of `StraighteningConstants` (L18871–18881), `#ι` the number of
directions. -/
noncomputable def criticalResponseCollar [Fintype ι] (D : ConstructionData ι n) : ℝ :=
  min (straighteningRadius (Fintype.card ι) D.L / 2)
    (16 * (1 + straighteningKappa (Fintype.card ι) D.L))⁻¹

/-- The critical-response radius `ε_crit = min{ε_B, r_b/2}` (L27785–27787). -/
noncomputable def εcrit [Fintype ι] (D : ConstructionData ι n) : ℝ :=
  min D.responseDatumRadius (D.criticalResponseCollar / 2)

/-- The record constraints have a concrete witness, uniformly in the direction and colour
types. This asserts inhabitation of the fixed-choice record, not the later analytic admission
or any estimate of the construction. -/
theorem nonempty : Nonempty (ConstructionData ι n) := by
  refine ⟨{
    toBalabanParameters := ⟨2, 13, 274, 17, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩
    L := 13, responseWidth := 1, A₀ := 1, A₁ := 1, κ := 1, E₀ := 1,
    incrementBound := 1, γ := 1 / 2, normalizerClearance := 1, normalizerRadius := 1,
    boxRatio := 1, cubeGaugeBound := 1, 𝔐' := 1, w' := 1, h' := 1,
    gaussianClearance := 1, cutoffProfile := fun t ↦ Real.smoothTransition (1 - t),
    isCutoffProfile := isCutoffProfile_smoothTransition_one_sub, 𝔐dagger' := 1, κbar := 1,
    one_le_κbar := le_rfl, propagatorBound := 1, δreg := 1, δreg_pos := zero_lt_one,
    aorb := 1, aorb_pos := zero_lt_one, datumRadius := 1, uniquenessRadius := 1,
    flatGapConstant := 1, flatGapConstant_pos := zero_lt_one, Ca := 1, δcv := 1,
    δcv_pos := zero_lt_one, haloWidth := 1, one_le_haloWidth := le_rfl,
    actionRemainderBound := 1, one_le_actionRemainderBound := le_rfl,
    projectedPropagatorBound := 1, backgroundBound := 1,
    backgroundBound_pos := zero_lt_one, Θ₁ := 1, one_le_Θ₁ := le_rfl, ϖT := 1,
    θc := 1 / 2, θc_pos := by norm_num, θc_lt_one := by norm_num, Cxt := 1, Enf := 1,
    Cpiv := 1, anf := 1 / 2,
    twistBound := 1, one_le_twistBound := le_rfl, regionalGaugeBound := 1,
    one_le_regionalGaugeBound := le_rfl, regionalGaugeRate := 1,
    regionalGaugeRate_pos := zero_lt_one, testBackgroundBound := 1, εv := 1,
    εv_pos := zero_lt_one }⟩

/-- **The test-cube factor** `M₂ = L² M₁`, `M₁ = L^{m₁'}` (L33541–33543): the test cubes of
step `t` have side `L² M₂ Ř_t` and the density cubes of level `j` side `L M₂ Ř_j`
(L33575–33579). `R₁ ≥ L`, `R₁ 𝔐 ≥ L²`, `M₁ ≥ R₁ 𝔐`, `M ≥ L⁴ M₁` and `M ≥ ϖ_T` (L33541–33544)
belong to the admission predicate. -/
def M₂ (D : ConstructionData ι n) : ℕ :=
  D.L ^ 2 * D.L ^ D.m₁'

theorem M₂_eq (D : ConstructionData ι n) : D.M₂ = D.L ^ 2 * D.L ^ D.m₁' :=
  rfl

/-- The localisation cube side `M = L^{m'}` (L62805, L34977). -/
def M (D : ConstructionData ι n) : ℕ :=
  D.L ^ D.m'

theorem M_eq (D : ConstructionData ι n) : D.M = D.L ^ D.m' :=
  rfl

/-- The tower cube side `𝔐 = L^{𝔐'}` of the separated towers (L2222–2223). -/
def 𝔐 (D : ConstructionData ι n) : ℕ :=
  D.L ^ D.𝔐'

theorem 𝔐_eq (D : ConstructionData ι n) : D.𝔐 = D.L ^ D.𝔐' :=
  rfl

/-- The grain `w = L^{w'}` of the local Gaussian fields (L37477). -/
def w (D : ConstructionData ι n) : ℕ :=
  D.L ^ D.w'

theorem w_eq (D : ConstructionData ι n) : D.w = D.L ^ D.w' :=
  rfl

/-- The mesh `h = L^{h'}` of the local Gaussian fields (L37477). -/
def h (D : ConstructionData ι n) : ℕ :=
  D.L ^ D.h'

theorem h_eq (D : ConstructionData ι n) : D.h = D.L ^ D.h' :=
  rfl

/-- The curvature radius `α_N = a_N / max{1, 𝔬 L M B^{(cg)}}` of the normalizer's simple domain
`𝒬^N(X) = 𝒬_t(X; α_N, a_N, a_N)` (II-44-10, L38428–38429). -/
noncomputable def normalizerCurvatureRadius (D : ConstructionData ι n) : ℝ :=
  D.normalizerRadius / max 1 (D.boxRatio * D.L * D.M * D.cubeGaugeBound)

end ConstructionData

/-! ### Transparent abbreviations -/

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-- A prescribed coupling prefix `(x₀, …, x_j)` of length `j + 1` (II-147-20, L43788–43798). -/
abbrev Prefix (j : ℕ) : Type :=
  Fin (j + 1) → ℝ

variable (ι) in
/-- The sites of the torus `(ℤ/N)^ι`. -/
abbrev Site (N : ℕ) : Type _ :=
  ι → ZMod N

variable (ι) in
/-- The positive links of a lattice `X`. -/
abbrev Link (X : Type*) : Type _ :=
  LatticeLink X ι

variable (n) in
/-- The colour matrices `Matrix n n ℂ`. -/
abbrev Mat : Type _ :=
  Matrix n n ℂ

variable (ι n) in
/-- The real configurations on the links of `X`, with values in `SU(n)`. -/
abbrev RealConfig (X : Type*) : Type _ :=
  LatticeLink X ι → Matrix.specialUnitaryGroup n ℂ

variable (ι n) in
/-- The existing pairs `(𝐔, 𝐉)` of a complex configuration and a current on the links of `X`. -/
abbrev Pair (X : Type*) : Type _ :=
  ConfigPair X ι (Matrix n n ℂ)

variable (ι n) in
/-- The traceless complex forms on the links of `X`. -/
abbrev Form (X : Type*) : Type _ :=
  LatticeLink X ι → tracelessSubmodule n

variable (ι n) in
/-- The decomposition coordinates `(U, A′, J)` of the simple domains (II-16-12, L37150–37166):
a real configuration, a complex perturbation and a current. Their pair is
`(exp (i η A′) U, J)`; a triple is a product of coordinates, not a second configuration. -/
abbrev Triple (X : Type*) : Type _ :=
  RealConfig ι n X × Form ι n X × Form ι n X

variable (ι n) in
/-- The function type of the pointed families of the infinite lattice `ℤ^ι`: a value for a level,
a finite set of cubes, a base point and a pair (rs113 §7.1; L38388–38400). -/
abbrev InfinitePointed : Type _ :=
  (j : ℕ) → Finset (ι → ℤ) → (ι → ℤ) → Pair ι n (ι → ℤ) → ℂ

variable (ι) in
/-- The bare torus `(ℤ/L^K N)^ι` of the tower of depth `K` above `(ℤ/N)^ι`. -/
abbrev BareSite (L N K : ℕ) : Type _ :=
  ι → ZMod (towerSize L N K)

variable (ι) in
/-- The labels of the cubes of side `M L^j` (bare units `M L^j`, `cubeCount`) of the bare torus,
the localisation partition `π_j` (L34975–34979). -/
abbrev Cubes (L N K M j : ℕ) : Type _ :=
  ι → ZMod (cubeCount (towerSize L N K) M L j)

variable (ι) in
/-- The finite sets of cubes of level `j`, the supports of the local terms. -/
abbrev Region (L N K M j : ℕ) : Type _ :=
  Finset (Cubes ι L N K M j)

variable (ι n) in
/-- The existing pointed families `PointedTerms` of the bare torus at `A = Matrix n n ℂ`
(II-20-6, II-44-21). -/
abbrev Pointed [Fintype ι] [DecidableEq ι] (L N K M : ℕ) : Type _ :=
  PointedTerms ι (Matrix n n ℂ) L N K M

variable (ι n) in
/-- The unpointed families: a value for a level, a region of that level and a pair of the bare
torus. -/
abbrev Unpointed (L N K M : ℕ) : Type _ :=
  (j : ℕ) → Region ι L N K M j → Pair ι n (BareSite ι L N K) → ℂ

variable (ι n) in
/-- **The array of earlier families** read by the fourth potential at step `h + 1` (II-52-9,
L41089–41166): the pointed families (levels `1, …, h` are read), the scalar counterterms
(slot `i` is `b_{i+1}`) and the unpointed families (zero in the real progression). -/
abbrev EarlierArray [Fintype ι] [DecidableEq ι] (L N K M h : ℕ) : Type _ :=
  Pointed ι n L N K M × (Fin h → ℝ) × Unpointed ι n L N K M

variable (ι) in
/-- A family of finite retained link sets on the levels `0, …, K` of the tower; carrier level
`i` is manuscript level `K - i`. -/
abbrev RowFamily (L N K : ℕ) : Type _ :=
  (i : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N i)) ι)

/-- The dependent row index of a row family. -/
abbrev RowIndex {L N K : ℕ} (R : RowFamily ι L N K) : Type _ :=
  Σ i : Fin (K + 1), ↥(R i)

variable (n) in
/-- The complex traceless row fields on a row family. -/
abbrev RowField {L N K : ℕ} (R : RowFamily ι L N K) : Type _ :=
  RowIndex R → tracelessSubmodule n

variable (n) in
/-- The real reduced data on a row family, with values in `SU(n)`. -/
abbrev RealDatum {L N K : ℕ} (R : RowFamily ι L N K) : Type _ :=
  RowIndex R → Matrix.specialUnitaryGroup n ℂ

end LatticeGauge.LargeField
