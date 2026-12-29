/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.Normalizer
public import GibbsMeasure.Model.LatticeGauge.LargeField.RegularCoefficient
public import GibbsMeasure.Model.LatticeGauge.LargeField.PlainAverageConstants

/-!
# The closed-formula constants of the finite renormalisation theorem

`YM3/YM3_main.tex` (upstream `5d883a6`), Theorem II-203-9 (L62803–62815) fixes, among its
"positive construction constants", `B`, `B_fr`, `C_maj`, `c_⋆`, `c_low` and `C_low(x)`. Its proof
chooses them "as in sec:common-iteration-constants" (L62932, L61576ff), where each keeps the value
of the estimate that furnishes it (L61582). Each is a closed formula in the fields of
`ConstructionData`; this file writes them, with the closed intermediate constants they read.

* the gaps `γ_pos = min{1, γ_tr/2}` (L48969) and `γ_kp = γ_pos/4` (L60495), at the carrier's flat
  gap `γ_tr = flatGap C_L = (6C_L)⁻¹` (eq:cv-flat-gap, L31597–31599);
* the chain of the history forms: `B_w = 2√2 C_a`, `δ = δ_cv/(8L)` (L48972–48973),
  `cn_w = B_w c_lat(δ/8)/γ_pos` (L49024; `c_lat` is the carrier's `latticeSumConstant`, L37908),
  `δ_loc = δ/(16 cn_w)` (L49155), `δ_pl = δ_loc/8` (L49176),
  `B_f = max(B_w, C_res/(c_res γ_pos))`, `C_res = 64`, `c_res = 1/128` (L49146, L49210–49211),
  `B_ch = 2 c_lat(δ_pl/4)² B_f³` (II-64-65, L49283), the absolute `C₃ = 9e⁸` of II-64-65
  (L68718–68720);
* `C_z = 24 C_piv C_Q/L` (L59090–59094);
* `B_T = 24(LM)³E_nf + 1` (II-154-45, L58799), `B = max{1, B_T, 8M³E₀}` (II-153-25, L58976);
* `B_fr = C₃(LM)⁶ e^{C₃(κ+1)} B_ch C_xt² + 12M³ C_z a_nf` (L59236–59238);
* `C_{E,p} = 2048 ∑_{q≥0} (q+2)^p e^{-q}` (L59397), `C_♮^sc = 8 max{16K^♯_tw B_*, c_*⁻¹}²`
  (L59563–59564), `C′_f`, `C_sh^sc`, `C_a^sc`, `C_m^sc`, `C₅` (II-101-8, L59749–59758),
  `C′_⋆` (II-77-16, L60223–60224), `C_maj = max{C₅, L³C₅ + C′_⋆}` (II-195-19, L60753);
* `κ_1^SO`, `κ_2^SO`, `κ₃` (L5750–5754), `κ_𝖼 = 4κ_1^SO + κ_2^SO + κ₃` (I-25-42, L34325),
  `c̃_2^Q = 2/(5κ_𝖼B₃ + 2)`, `c_2^Q = (c̃_2^Q)²/4` (L34416–34417), `c_P = B₃⁻²/4` (L59929),
  `c_Q = c_2^Q` (L59930), `ϰ_w = min{(4Θ₁)⁻¹, θ_c}` (II-76-33, L60053),
  `c_⋆ = 5⁻³ min{½, ½c_P, ½c_Q(A₁/A₀)², ¼γ_kp ϰ_w²(A₁/A₀)²}` (II-77-16, L60219–60222);
* `c_low = C₅ + 3 log 7 + 24B₃²` (L62960), `C_low(x) = c_low + (9/2) log x` (L62902).

Readings (recorded in `lanes/ym3-hist/r1/div.txt`): `C₃` is the value asserted for the real
construction at L68718–68720 (II-64-65 calls it "absolute" without a value); `C_z` is the value the
source says "suffices" (L59094), the bound its derivation gives (L59082–59094); `B₃` is the
history test-background constant (eq:test-background-constants, L34156), the one read at L59929,
L62960 and L46277 (the displays L22749, L23505 are local to Part I proofs); `c_Q` is the
large-field `c_2^Q` (L59930; the display L45948 is a different, local constraint constant).
-/

@[expose] public section

namespace LatticeGauge.LargeField

/-- **The absolute constant** `C₃ = 9e⁸` of Proposition II-64-65 (L49287), at the value of the
real construction (L68718–68720). -/
noncomputable def chainExponentConstant : ℝ :=
  9 * Real.exp 8

/-- **The series constants** `C_{E,p} = 2048 ∑_{q≥0} (q+2)^p e^{-q}` (L59397). -/
noncomputable def energySeriesConstant (p : ℕ) : ℝ :=
  2048 * ∑' q : ℕ, ((q : ℝ) + 2) ^ p * Real.exp (-(q : ℝ))

namespace ConstructionData

variable {ι n : Type*} (D : ConstructionData ι n)

/-! ### Gaps and the chain of the history forms -/

/-- **The positive gap** `γ_pos = min{1, γ_tr/2}` (L48969), `γ_tr = (6C_L)⁻¹` the flat gap
(eq:cv-flat-gap, `flatGap`) at the field `flatGapConstant`. -/
noncomputable def positiveGap : ℝ :=
  min 1 (flatGap D.flatGapConstant / 2)

/-- **The Gaussian gap of the large-field bounds** `γ_kp = γ_pos/4` (L60495). -/
noncomputable def kpGap : ℝ :=
  D.positiveGap / 4

/-- **The counting weight** `B_w = 2√2 C_a` (L48972). -/
noncomputable def countingWeight : ℝ :=
  2 * Real.sqrt 2 * D.Ca

/-- **The form rate** `δ = δ_cv/(8L)` (L48973). -/
noncomputable def formRate : ℝ :=
  D.δcv / (8 * D.L)

/-- **The counting number** `cn_w = B_w c_lat(δ/8)/γ_pos` (L49024). -/
noncomputable def countingNumber [Fintype ι] : ℝ :=
  D.countingWeight * latticeSumConstant ι (D.formRate / 8) / D.positiveGap

/-- **The local rate** `δ_loc = δ/(16 cn_w)` (L49155). -/
noncomputable def localRate [Fintype ι] : ℝ :=
  D.formRate / (16 * D.countingNumber)

/-- **The plaquette rate** `δ_pl = δ_loc/8` (L49176). -/
noncomputable def plaquetteRate [Fintype ι] : ℝ :=
  D.localRate / 8

/-- **The string bound** `B_f = max(B_w, C_res/(c_res γ_pos))`, `C_res = 64`, `c_res = 1/128`
(L49146, L49210–49211). -/
noncomputable def stringBound : ℝ :=
  max D.countingWeight (64 / ((1 / 128) * D.positiveGap))

/-- **The chain bound** `B_ch = 2 c_lat(δ_pl/4)² B_f³` (II-64-65, L49283). -/
noncomputable def chainBound [Fintype ι] : ℝ :=
  2 * latticeSumConstant ι (D.plaquetteRate / 4) ^ 2 * D.stringBound ^ 3

/-- **The elimination constant** `C_z = 24 C_piv C_Q/L` (L59090–59094; `|z_c(p) - 6 log L| ≤ C_z a`,
II-68-66, at the value the source says suffices), at the constructed plain-average constant
`C_Q = 8 (1 + C_v)` of Proposition I-27-78 (`plainAverageConstant` at `d = #ι`; L38786–38787,
L38815). -/
noncomputable def eliminationConstant [Fintype ι] : ℝ :=
  24 * D.Cpiv * plainAverageConstant (Fintype.card ι) D.L / D.L

/-! ### `B`, `B_fr` -/

/-- **The marked boundary bound** `B_T = 24(LM)³E_nf + 1` (II-154-45, L58797–58799). -/
noncomputable def markedBoundaryBound : ℝ :=
  24 * ((D.L : ℝ) * D.M) ^ 3 * D.Enf + 1

/-- **The boundary-term bound** `B = max{1, B_T, 8M³E₀}` of Theorem II-203-9 (L62809, L62878;
Proposition II-153-25, L58975–58976). -/
noncomputable def boundaryBound : ℝ :=
  max (max 1 D.markedBoundaryBound) (8 * (D.M : ℝ) ^ 3 * D.E₀)

/-- **The frozen-oscillation bound**
`B_fr = C₃(LM)⁶ e^{C₃(κ+1)} B_ch C_xt² + 12M³ C_z a_nf` of Theorem II-203-9 (L62809, L62880;
L59236–59238). -/
noncomputable def frozenBound [Fintype ι] : ℝ :=
  chainExponentConstant * ((D.L : ℝ) * D.M) ^ 6 *
      Real.exp (chainExponentConstant * (D.κ + 1)) * D.chainBound * D.Cxt ^ 2 +
    12 * (D.M : ℝ) ^ 3 * D.eliminationConstant * D.anf

/-! ### `C_maj` -/

/-- **The regional-gauge constant** `C_♮^sc = 8 max{16K^♯_tw B_*, c_*⁻¹}²` (L59563–59564). -/
noncomputable def regionalShiftConstant : ℝ :=
  8 * (max (16 * D.twistBound * D.regionalGaugeBound) (D.regionalGaugeRate)⁻¹) ^ 2

/-- **The shift constant** `C_sh^sc = 18 C_♮^sc C_{E,2} M² L⁴` (II-101-8, L59752–59753). -/
noncomputable def shiftConstant : ℝ :=
  18 * D.regionalShiftConstant * energySeriesConstant 2 * (D.M : ℝ) ^ 2 * (D.L : ℝ) ^ 4

/-- **The action constant** `C_a^sc = C_sh^sc + 2C_{E,0}` (II-101-8, L59754). -/
noncomputable def actionConstant : ℝ :=
  D.shiftConstant + 2 * energySeriesConstant 0

/-- **The majorant constant** `C_m^sc = (13/12)C_a^sc + 432C′_f + 13/4`, `C′_f = 110592`
(II-101-8, L59751, L59755–59757). -/
noncomputable def majorantConstant : ℝ :=
  13 / 12 * D.actionConstant + 432 * 110592 + 13 / 4

/-- **The constant** `C₅ = C_m^sc (E₀ + B♯ + M⁻³ B)` (II-101-8, L59758; `𝖡 = B`, L56135). -/
noncomputable def C₅ : ℝ :=
  D.majorantConstant * (D.E₀ + D.incrementBound + ((D.M : ℝ) ^ 3)⁻¹ * D.boundaryBound)

/-- **The entropy constant** `C′_⋆ = 6 log(2L⁹) + L³(log 500 + (9/2) log(4π/γ_kp))` (II-77-16,
L60223–60224). -/
noncomputable def entropyConstant : ℝ :=
  6 * Real.log (2 * (D.L : ℝ) ^ 9) +
    (D.L : ℝ) ^ 3 * (Real.log 500 + 9 / 2 * Real.log (4 * Real.pi / D.kpGap))

/-- **The majorant** `C_maj = max{C₅, L³C₅ + C′_⋆}` of Theorem II-203-9 (L62810; Proposition
II-195-19, L60750–60754). -/
noncomputable def Cmaj : ℝ :=
  max D.C₅ ((D.L : ℝ) ^ 3 * D.C₅ + D.entropyConstant)

/-! ### `c_⋆`, `c_low` -/

/-- **The reconstruction constant** `κ_𝖼 = 4κ_1^SO + κ_2^SO + κ₃`, `κ₃ = (π/2)κ_2^SO` (Lemma
I-25-42, L34325; L5750–5754), at the transport constants `κ_1^SO = transportKappaOne L` and
`κ_2^SO = transportKappaTwo L` of I-10-61. -/
noncomputable def reconstructionConstant : ℝ :=
  4 * transportKappaOne D.L + transportKappaTwo D.L + Real.pi / 2 * transportKappaTwo D.L

/-- **The failed-fluctuation rate** `c_2^Q = (c̃_2^Q)²/4`, `c̃_2^Q = 2/(5κ_𝖼B₃ + 2)`
(L34416–34417); the `c_Q` of II-77-16 (L59930). -/
noncomputable def fluctuationRate : ℝ :=
  (2 / (5 * D.reconstructionConstant * D.testBackgroundBound + 2)) ^ 2 / 4

/-- **The failed-plaquette rate** `c_P = c_1^P = B₃⁻²/4` (L59929; II-9-27, L34393). -/
noncomputable def plaquetteFailureRate : ℝ :=
  D.testBackgroundBound⁻¹ ^ 2 / 4

/-- **The tier fraction** `ϰ_w = min{(4Θ₁)⁻¹, θ_c}` (II-76-33, L60053). -/
noncomputable def tierFraction : ℝ :=
  min ((4 * D.Θ₁)⁻¹) D.θc

/-- **The creation rate** `c_⋆ = 5⁻³ min{½, ½c_P, ½c_Q(A₁/A₀)², ¼γ_kp ϰ_w²(A₁/A₀)²}` of Theorem
II-203-9 (L62810; II-77-16, L60219–60222). -/
noncomputable def cstar : ℝ :=
  (5 : ℝ)⁻¹ ^ 3 * min (min (1 / 2) (D.plaquetteFailureRate / 2))
    (min (D.fluctuationRate * (D.A₁ / D.A₀) ^ 2 / 2)
      (D.kpGap * D.tierFraction ^ 2 * (D.A₁ / D.A₀) ^ 2 / 4))

/-- **The lower constant** `c_low = C₅ + 3 log 7 + 24B₃²` of Theorem II-203-9 (L62811, L62960). -/
noncomputable def clow : ℝ :=
  D.C₅ + 3 * Real.log 7 + 24 * D.testBackgroundBound ^ 2

/-- **The lower exponent** `C_low(x) = c_low + (9/2) log x` (L62902). -/
noncomputable def Clow (x : ℝ) : ℝ :=
  D.clow + 9 / 2 * Real.log x

/-! ### The admission of the history constants and the positivity of the constants -/

/-- **The admission of the history constants** (YM3_main.tex L33537–33544, Theorem II-203-9
L62803–62811): `L` odd, `L ≥ 13`, `r ≥ 2`, `𝔭₀ ≥ 6r + 1`, `M = L^{m'}` with `m' ≥ 1`,
`A₀, A₁ > 0`; `R₁ ≥ L`, `R₁𝔐 ≥ L²`, `M₁ ≥ R₁𝔐`, `M ≥ L⁴M₁`, `M ≥ ϖ_T` (`R₁ = L^{r₁'}`,
`M₁ = L^{m₁'}`, `𝔐 = L^{𝔐'}`); the positive construction constants `B♯, κ, E₀` and
`0 < γ < 1` of II-203-9; and the sign conditions the source's choices give the constants read by
`B_fr` and `c_⋆` (recorded in `lanes/ym3-hist/r2/div.txt`): `C_a > 0` (the finite bound of
eq:connected-form-bound, L37838–37842, taken positive), `C_xt > 0` (`C_xt ≥ c_fl + 1/24`,
L46274–46277), `C_piv ≥ 0` (L38549–38551), `a_nf > 0` (L49621–49626, `R = c_d a^cv/(2a_nf)`),
`B₃ > 0` (`B₃ ≥ B_rad`, L34156). Not a field of the data: a separate predicate (witness
`exists_historyAdmission`). -/
structure HistoryAdmission (D : ConstructionData ι n) : Prop where
  odd_L : Odd D.L
  thirteen_le_L : 13 ≤ D.L
  two_le_r : 2 ≤ D.r
  p₀_ge : 6 * D.r + 1 ≤ D.p₀
  one_le_m' : 1 ≤ D.m'
  A₀_pos : 0 < D.A₀
  A₁_pos : 0 < D.A₁
  L_le_R₁ : D.L ≤ D.L ^ D.r₁'
  sq_le_R₁𝔐 : D.L ^ 2 ≤ D.L ^ D.r₁' * D.𝔐
  R₁𝔐_le_M₁ : D.L ^ D.r₁' * D.𝔐 ≤ D.L ^ D.m₁'
  M₁_le_M : D.L ^ 4 * D.L ^ D.m₁' ≤ D.M
  ϖT_le_M : D.ϖT ≤ D.M
  incrementBound_pos : 0 < D.incrementBound
  κ_pos : 0 < D.κ
  E₀_pos : 0 < D.E₀
  γ_pos : 0 < D.γ
  γ_lt_one : D.γ < 1
  Ca_pos : 0 < D.Ca
  Cxt_pos : 0 < D.Cxt
  Cpiv_nonneg : 0 ≤ D.Cpiv
  anf_pos : 0 < D.anf
  testBackgroundBound_pos : 0 < D.testBackgroundBound

/-- **Witness of the admission**: `L = 13`, `r = 2`, `𝔭₀ = 13`, `R₁ = 𝔐 = 13`, `M₁ = 13²`,
`M = 13⁶`, `ϖ_T = 1` and unit constants. -/
theorem exists_historyAdmission : ∃ D : ConstructionData ι n, D.HistoryAdmission := by
  let D₀ : ConstructionData ι n := Classical.choice ConstructionData.nonempty
  refine ⟨{ D₀ with
    L := 13, r := 2, p₀ := 13, m' := 6, m₁' := 2, r₁' := 1, 𝔐' := 1, ϖT := 1,
    A₀ := 1, A₁ := 1, incrementBound := 1, κ := 1, E₀ := 1, γ := 1 / 2, Ca := 1, Cxt := 1,
    Cpiv := 0, anf := 1, testBackgroundBound := 1 }, ?_⟩
  refine ⟨⟨6, rfl⟩, le_rfl, le_rfl, le_rfl, by norm_num, one_pos, one_pos, by norm_num,
    by norm_num [𝔐_eq], by norm_num [𝔐_eq], by norm_num [M_eq], by norm_num [M_eq], one_pos,
    one_pos, one_pos, by norm_num, by norm_num, one_pos, one_pos, le_rfl, one_pos, one_pos⟩

/-- **The lattice constant is positive** for `v > 0` (`c_lat(v) ≥ |ι| e^0`). -/
theorem _root_.LatticeGauge.LargeField.latticeSumConstant_pos [Fintype ι] [Nonempty ι] {v : ℝ}
    (hv : 0 < v) : 0 < latticeSumConstant ι v :=
  mul_pos (by exact_mod_cast Fintype.card_pos)
    ((summable_latticeSumConstant hv).tsum_pos (fun _ ↦ (Real.exp_pos _).le) 0
      (Real.exp_pos _))

theorem positiveGap_pos : 0 < D.positiveGap :=
  lt_min one_pos (half_pos (inv_pos.2 (mul_pos (by norm_num) D.flatGapConstant_pos)))

theorem kpGap_pos : 0 < D.kpGap :=
  div_pos D.positiveGap_pos (by norm_num)

theorem tierFraction_pos : 0 < D.tierFraction :=
  lt_min (inv_pos.2 (by linarith [D.one_le_Θ₁])) D.θc_pos

theorem reconstructionConstant_nonneg : 0 ≤ D.reconstructionConstant := by
  have hπ := Real.pi_pos
  have h1 : 0 ≤ transportKappaOne D.L := by
    unfold transportKappaOne
    positivity
  have h2 := transportKappaTwo_nonneg D.L
  unfold reconstructionConstant
  positivity

/-- **`B ≥ 1`** (II-153-25, L58976): `B = max{1, B_T, 8M³E₀}`. -/
theorem one_le_boundaryBound : 1 ≤ D.boundaryBound :=
  (le_max_left _ _).trans (le_max_left _ _)

/-- **`B > 0`** (II-203-9, L62809). -/
theorem boundaryBound_pos : 0 < D.boundaryBound :=
  one_pos.trans_le D.one_le_boundaryBound

theorem majorantConstant_pos : 0 < D.majorantConstant := by
  have hE (p : ℕ) : 0 ≤ energySeriesConstant p :=
    mul_nonneg (by norm_num) (tsum_nonneg fun q ↦ mul_nonneg (by positivity) (Real.exp_pos _).le)
  have hsh : 0 ≤ D.shiftConstant := by
    simp only [shiftConstant, regionalShiftConstant]
    have := hE 2
    positivity
  have ha : 0 ≤ D.actionConstant := add_nonneg hsh (mul_nonneg (by norm_num) (hE 0))
  simp only [majorantConstant]
  positivity

theorem C₅_pos (hA : D.HistoryAdmission) : 0 < D.C₅ := by
  have hM : (0 : ℝ) < D.M := by
    rw [M_eq]; exact_mod_cast pow_pos (by linarith [hA.thirteen_le_L]) _
  exact mul_pos D.majorantConstant_pos (by
    have := D.boundaryBound_pos
    have := hA.E₀_pos
    have := hA.incrementBound_pos
    positivity)

/-- **`C_maj > 0`** (II-203-9, L62810; `C_maj ≥ C₅`). -/
theorem Cmaj_pos (hA : D.HistoryAdmission) : 0 < D.Cmaj :=
  (D.C₅_pos hA).trans_le (le_max_left _ _)

/-- **`c_low > 0`** (II-203-9, L62811; `c_low = C₅ + 3 log 7 + 24B₃²`). -/
theorem clow_pos (hA : D.HistoryAdmission) : 0 < D.clow := by
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have := D.C₅_pos hA
  simp only [clow]
  positivity

/-- **`c_⋆ > 0`** (II-203-9, L62810; II-77-16). -/
theorem cstar_pos (hA : D.HistoryAdmission) : 0 < D.cstar := by
  have hB₃ := hA.testBackgroundBound_pos
  have hc := D.reconstructionConstant_nonneg
  have hP : 0 < D.plaquetteFailureRate := by
    simp only [plaquetteFailureRate]; positivity
  have hQ : 0 < D.fluctuationRate := by
    simp only [fluctuationRate]
    have : 0 < 5 * D.reconstructionConstant * D.testBackgroundBound + 2 := by positivity
    positivity
  have hA₁₀ : 0 < (D.A₁ / D.A₀) ^ 2 := pow_pos (div_pos hA.A₁_pos hA.A₀_pos) 2
  have hkp := D.kpGap_pos
  have hw := D.tierFraction_pos
  simp only [cstar]
  refine mul_pos (by norm_num) (lt_min (lt_min (by norm_num) (by positivity))
    (lt_min (by positivity) (by positivity)))

/-- **`B_fr > 0`** (II-203-9, L62809; L59236–59238), for a nonempty set of directions. -/
theorem frozenBound_pos [Fintype ι] [Nonempty ι] (hA : D.HistoryAdmission) :
    0 < D.frozenBound := by
  have hL : (0 : ℝ) < D.L := by exact_mod_cast (by linarith [hA.thirteen_le_L] : 0 < D.L)
  have hM : (0 : ℝ) < D.M := by
    rw [M_eq]; exact_mod_cast pow_pos (by linarith [hA.thirteen_le_L]) _
  have hγ := D.positiveGap_pos
  have hδ : 0 < D.formRate := div_pos D.δcv_pos (by positivity)
  have hw : 0 < D.countingWeight := by
    simp only [countingWeight]; have := hA.Ca_pos; positivity
  have hcn : 0 < D.countingNumber :=
    div_pos (mul_pos hw (latticeSumConstant_pos (by positivity))) hγ
  have hpl : 0 < D.plaquetteRate := by
    simp only [plaquetteRate, localRate]; positivity
  have hf : 0 < D.stringBound := lt_max_of_lt_right (by positivity)
  have hch : 0 < D.chainBound := by
    simp only [chainBound]
    have := latticeSumConstant_pos (ι := ι) (v := D.plaquetteRate / 4) (by positivity)
    positivity
  have hC₃ : 0 < chainExponentConstant := by
    simp only [chainExponentConstant]; positivity
  have hz : 0 ≤ D.eliminationConstant := by
    simp only [eliminationConstant]
    have := hA.Cpiv_nonneg
    have : (0 : ℝ) ≤ plainAverageConstant (Fintype.card ι) D.L :=
      (plainAverageConstant_pos _ _).le
    positivity
  have hxt := hA.Cxt_pos
  have hanf := hA.anf_pos
  simp only [frozenBound]
  have h1 : 0 < chainExponentConstant * ((D.L : ℝ) * D.M) ^ 6 *
      Real.exp (chainExponentConstant * (D.κ + 1)) * D.chainBound * D.Cxt ^ 2 := by positivity
  have h2 : 0 ≤ 12 * (D.M : ℝ) ^ 3 * D.eliminationConstant * D.anf := by positivity
  linarith

end ConstructionData

end LatticeGauge.LargeField
