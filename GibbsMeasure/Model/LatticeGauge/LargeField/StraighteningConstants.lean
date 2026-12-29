/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The scalar constants of the one-step maps and of the straightening

YM3/YM3_main.tex @5d883a6. Pure arithmetic, below the construction data (`StepInterface`), so that
the radius `r_st` of lem:one-step-straightening is the constructed object at every reader:

* `meanThreshold L`: the Lie-mean threshold `ω_M = 1/(200 L²)` of the one-step real map `𝓜`
  (I-3-34, L975–977);
* `transportKappaOne L`, `transportKappaTwo L`: `κ₁^SO = π/(2√3) (L - 1)²` and
  `κ₂^SO = 2L(L - 1) + 2κ₁^SO` of the one-step transport estimate (I-10-61, L5750–5752);
* `averageLogRadius d L`: the radius `r_* ∈ (0, 1/16]` of I-10-93 (L5871–5955), here the explicit
  `1/(40000 (2(dL + L) + 1))` (its centred-scheme part is proved in `StraighteningRadius`);
* `straighteningRadius d L`: `r_st = min {r_*, ω_M/16, 1/(16 (κ₂^SO + 1))}`
  (lem:one-step-straightening, L18871–18875), `0 < r_st` (`straighteningRadius_pos`) and the printed
  upper bounds (`straighteningRadius_le_min`);
* `straighteningKappa`, `straighteningKernelConstant`, `straighteningRemainderConstant`: the printed
  `κ_st = r_st⁻¹`, `K_st = 8 d L^d r_st⁻²` (`24 L³ r_st⁻²` at `d = 3`) and `H_st = 11 r_st⁻²`
  (L18878–18881);
* `flatAveragingRadius d L`, `flatAveragingKernelConstant d L`, `flatDerivativeConstant d L`: the
  constants `c_av`, `C_av`, `C₂` of prop:flat-complex-averaging (L18800–18802), constructed in its
  proof (eq:flat-averaging-radius L19141–19146, L19149–19160, L19221–19228) from `r_st`, `κ_st`,
  `K_st`, `H_st` and `D = 4(8κ_st + 2)` (`flatBaseConstant`), with `c₀`, `c_♯`
  (`flatBackgroundRadius`, `flatSharpRadius`); positive, resp. `≥ 1`, for `d ≥ 1`.

The construction data read `r_st` at `d = #ι` and their blocking factor
(`ConstructionData.criticalResponseCollar`, eq:critical-response-radius), and `c_av`, `C_av`, `C₂`
there (`ConstructionData.responseKernelBound`, `responseConstraintRadius`, I-87-84); the lemma
itself is in `StraighteningRadius`, the proposition in `FlatAveraging*`.
-/

@[expose] public section

noncomputable section

namespace LatticeGauge.LargeField

/-- **The Lie-mean threshold** `ω_M = 1/(200 L²)` of the one-step real map `𝓜` (I-3-34,
L975–977). -/
def meanThreshold (L : ℕ) : ℝ :=
  1 / (200 * (L : ℝ) ^ 2)

/-- **The transport constant** `κ₁^SO = π/(2√3) (L - 1)²` of the one-step transport estimate
(YM3 I-10-61, L5750–5751). -/
noncomputable def transportKappaOne (L : ℕ) : ℝ :=
  Real.pi / (2 * √3) * ((L : ℝ) - 1) ^ 2

/-- **The transport constant** `κ₂^SO = 2L(L - 1) + 2κ₁^SO` of the one-step transport estimate
(YM3 I-10-61, L5752). -/
noncomputable def transportKappaTwo (L : ℕ) : ℝ :=
  2 * L * ((L : ℝ) - 1) + 2 * transportKappaOne L

theorem transportKappaTwo_nonneg (L : ℕ) : 0 ≤ transportKappaTwo L := by
  unfold transportKappaTwo transportKappaOne
  have h1 : 0 ≤ (L : ℝ) * ((L : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos L with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ L := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ Real.pi / (2 * √3) * ((L : ℝ) - 1) ^ 2 := by positivity
  nlinarith

/-- **The radius `r_*` of the logarithm of a small average** (YM3 I-10-93, L5871–5955: "There is
`r_* ∈ (0, 1/16]`, depending only on `L`"), here explicit: `r_* = 1/(40000 (2(dL + L) + 1))`,
`d` the number of directions. At this radius the centred-scheme part of I-10-93 is proved below
(`averageLog_bounds`, `analyticOnNhd_averageLog`, `averageLog_zero`); the corner scheme, the
relative maps and (I-10-100) are owed. -/
noncomputable def averageLogRadius (d L : ℕ) : ℝ :=
  1 / (40000 * (((2 * (d * L + L) : ℕ) : ℝ) + 1))

theorem averageLogRadius_pos (d L : ℕ) : 0 < averageLogRadius d L := by
  unfold averageLogRadius
  positivity

/-- `r_* ≤ 1/16` (YM3 I-10-93). -/
theorem averageLogRadius_le (d L : ℕ) : averageLogRadius d L ≤ 1 / 16 := by
  unfold averageLogRadius
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (0 : ℝ) ≤ ((2 * (d * L + L) : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **The one-step domain condition at `r_*`**: for `ρ, ρ' ≤ r_*`,
`(e^ρ (1 + (e^{ρ'} - 1)))^{2(dL + L)} ≤ 1 + 10⁻⁴`. -/
theorem exp_pow_le_of_le_averageLogRadius {d L : ℕ} {ρ ρ' : ℝ}
    (hρ : ρ ≤ averageLogRadius d L) (hρ' : ρ' ≤ averageLogRadius d L) :
    (Real.exp ρ * (1 + (Real.exp ρ' - 1))) ^ (2 * (d * L + L)) ≤ 1 + 1 / 10000 := by
  have hr : averageLogRadius d L = 1 / (40000 * (((2 * (d * L + L) : ℕ) : ℝ) + 1)) := rfl
  generalize hM : 2 * (d * L + L) = M at hr ⊢
  rw [add_sub_cancel, ← Real.exp_add, ← Real.exp_nat_mul]
  have h3 : (M : ℝ) * (ρ + ρ') ≤ 1 / 20000 := by
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have h1 : (M : ℝ) * (ρ + ρ') ≤ M * (2 * averageLogRadius d L) :=
      mul_le_mul_of_nonneg_left (by linarith) hM0
    refine h1.trans ?_
    rw [hr, show (M : ℝ) * (2 * (1 / (40000 * ((M : ℝ) + 1)))) = M / (20000 * ((M : ℝ) + 1)) by
      field_simp
      ring]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  exact (Real.exp_le_exp.2 h3).trans
    ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))

/-- **The radius of the one-step straightening** (YM3 lem:one-step-straightening, L18871–18875):
`r_st = min {r_*, ω_M/16, 1/(16 (κ₂^SO + 1))}`; the source's "There is `r_st > 0`, depending
only on `L`, such that `r_st ≤ min {r_*, ω_M/16, 1/(16 κ₂^SO)}`" (`straighteningRadius_pos`,
`straighteningRadius_le_min`). -/
noncomputable def straighteningRadius (d L : ℕ) : ℝ :=
  min (min (averageLogRadius d L) (meanThreshold L / 16)) (1 / (16 * (transportKappaTwo L + 1)))

/-- **`κ_st = r_st⁻¹`** (YM3 lem:one-step-straightening, L18879). -/
noncomputable def straighteningKappa (d L : ℕ) : ℝ :=
  (straighteningRadius d L)⁻¹

/-- **`K_st`** (YM3 lem:one-step-straightening, L18880: `K_st = 24 L³ r_st⁻²` at `d = 3`,
`straighteningKernelConstant_three`): `8 d L^d r_st⁻²`, i.e. `4 r_st⁻²` times the bound `2d L^d`
of `#P_c^+` (L19005–19006). -/
noncomputable def straighteningKernelConstant (d L : ℕ) : ℝ :=
  8 * d * (L : ℝ) ^ d * (straighteningRadius d L)⁻¹ ^ 2

/-- **`H_st = 11 r_st⁻²`** (YM3 lem:one-step-straightening, L18881). -/
noncomputable def straighteningRemainderConstant (d L : ℕ) : ℝ :=
  11 * (straighteningRadius d L)⁻¹ ^ 2

/-- **The printed `K_st = 24 L³ r_st⁻²` at `d = 3`** (YM3 L18880). -/
theorem straighteningKernelConstant_three (L : ℕ) :
    straighteningKernelConstant 3 L = 24 * (L : ℝ) ^ 3 * (straighteningRadius 3 L)⁻¹ ^ 2 := by
  unfold straighteningKernelConstant
  push_cast
  ring

theorem straighteningRadius_pos (d L : ℕ) [NeZero L] : 0 < straighteningRadius d L := by
  have h1 := averageLogRadius_pos d L
  have h2 : 0 < meanThreshold L / 16 := by
    unfold meanThreshold
    have : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
    positivity
  have h3 : 0 < 1 / (16 * (transportKappaTwo L + 1)) := by
    have := transportKappaTwo_nonneg L
    positivity
  exact lt_min (lt_min h1 h2) h3

/-- **The printed upper bounds of `r_st`** (YM3 L18872–18875): `r_st ≤ r_*`, `r_st ≤ ω_M/16`,
and `16 κ₂^SO r_st ≤ 1` (the source's `r_st ≤ 1/(16 κ₂^SO)`). -/
theorem straighteningRadius_le_min (d L : ℕ) [NeZero L] :
    straighteningRadius d L ≤ averageLogRadius d L ∧
      16 * straighteningRadius d L ≤ meanThreshold L ∧
      16 * transportKappaTwo L * straighteningRadius d L ≤ 1 := by
  have h1 : straighteningRadius d L ≤ averageLogRadius d L :=
    (min_le_left _ _).trans (min_le_left _ _)
  have h2 : straighteningRadius d L ≤ meanThreshold L / 16 :=
    (min_le_left _ _).trans (min_le_right _ _)
  have h3 : straighteningRadius d L ≤ 1 / (16 * (transportKappaTwo L + 1)) := min_le_right _ _
  have hk := transportKappaTwo_nonneg L
  have hr := (straighteningRadius_pos d L).le
  refine ⟨h1, by linarith, ?_⟩
  have h4 : 16 * (transportKappaTwo L + 1) * straighteningRadius d L ≤ 1 := by
    rwa [le_div_iff₀ (by positivity), mul_comm] at h3
  nlinarith

/-! ### The constants of flat complex averaging

Moved verbatim from `FlatAveragingBases`, `FlatAveragingKernels` and `FlatAveragingDifferentiated`
(W118 r128/r129) so that the construction data read the constructed `c_av`, `C_av`, `C₂`
(prop:flat-complex-averaging, L18800–18802) instead of storing them. -/

/-- **`D = 4 (8 κ_st + 2)`** (YM3 L19057, proof of prop:flat-complex-averaging). -/
noncomputable def flatBaseConstant (d L : ℕ) : ℝ :=
  4 * (8 * straighteningKappa d L + 2)

/-- **`c₀ = min {r_st/4, L² log 2/(8 H_st)}`** (YM3 L19055–19056; the source's
`c₀ ≤ min {r/4, L² log 2/(8H)}`, at equality). -/
noncomputable def flatBackgroundRadius (d L : ℕ) : ℝ :=
  min (straighteningRadius d L / 4)
    ((L : ℝ) ^ 2 * Real.log 2 / (8 * straighteningRemainderConstant d L))

/-- **`c_♯ = min {c₀, r_st/(16 D)}`** (YM3 L19058). -/
noncomputable def flatSharpRadius (d L : ℕ) : ℝ :=
  min (flatBackgroundRadius d L) (straighteningRadius d L / (16 * flatBaseConstant d L))

/-- **`c_av = min {c_♯/4, log 2/(8 K_st D L), log 2/(96 H_st L)}`** (eq:flat-averaging-radius,
YM3 L19141–19146; the source's `c_av ≤ min {…}`, at equality). -/
noncomputable def flatAveragingRadius (d L : ℕ) : ℝ :=
  min (min (flatSharpRadius d L / 4)
    (Real.log 2 / (8 * straighteningKernelConstant d L * flatBaseConstant d L * L)))
    (Real.log 2 / (96 * straighteningRemainderConstant d L * L))

theorem flatBaseConstant_pos (d L : ℕ) [NeZero L] : 0 < flatBaseConstant d L := by
  have : 0 ≤ straighteningKappa d L := by
    unfold straighteningKappa; exact inv_nonneg.2 (straighteningRadius_pos d L).le
  unfold flatBaseConstant; positivity

/-- **Witness: `c_av > 0`** (YM3 prop:flat-complex-averaging, "There are constants `c_av > 0`"),
for at least one direction (`K_st = 8 d L^d r_st⁻²` vanishes at `d = 0`). -/
theorem flatAveragingRadius_pos {d : ℕ} (hd : 0 < d) (L : ℕ) [NeZero L] :
    0 < flatAveragingRadius d L := by
  have hr := straighteningRadius_pos d L
  have hH : 0 < straighteningRemainderConstant d L := by
    unfold straighteningRemainderConstant; positivity
  have hK : 0 < straighteningKernelConstant d L := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    unfold straighteningKernelConstant
    have hL' : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
    exact mul_pos (mul_pos (mul_pos (by norm_num) hd') (pow_pos hL' d)) (pow_pos (inv_pos.2 hr) 2)
  have hD := flatBaseConstant_pos d L
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hlog := Real.log_pos one_lt_two
  have hsharp : 0 < flatSharpRadius d L := by
    unfold flatSharpRadius flatBackgroundRadius
    exact lt_min (lt_min (by positivity) (div_pos (by positivity) (by linarith)))
      (div_pos hr (by linarith))
  unfold flatAveragingRadius
  exact lt_min (lt_min (by positivity) (div_pos hlog (by positivity)))
    (div_pos hlog (by positivity))

/-- **`C_av`** (YM3 prop:flat-complex-averaging, proof L19149–19160): the least value satisfying
the three printed requirements `C_av ≥ 4 K_st D L` (L19149), `C_av ≥ 4/c_av` (L19152) and
`C_av ≥ 8 κ_st D L⁻¹` (L19156–19160, "after increasing `C_av` if necessary"). -/
noncomputable def flatAveragingKernelConstant (d L : ℕ) : ℝ :=
  max (max (4 * straighteningKernelConstant d L * flatBaseConstant d L * L)
    (4 / flatAveragingRadius d L)) (8 * straighteningKappa d L * flatBaseConstant d L / L)

/-- **Witness: `C_av ≥ 1`** (YM3 prop:flat-complex-averaging, "`C_av, C_2, D ≥ 1`"), for at least
one direction. -/
theorem one_le_flatAveragingKernelConstant {d : ℕ} (hd : 0 < d) (L : ℕ) [NeZero L] :
    1 ≤ flatAveragingKernelConstant d L := by
  have hc := flatAveragingRadius_pos hd L
  have hr16 : straighteningRadius d L ≤ 1 / 16 :=
    (straighteningRadius_le_min _ L).1.trans (averageLogRadius_le _ L)
  have hD := flatBaseConstant_pos d L
  have hsharp : flatSharpRadius d L ≤ straighteningRadius d L / (16 * flatBaseConstant d L) :=
    min_le_right _ _
  have hc4 : flatAveragingRadius d L ≤ flatSharpRadius d L / 4 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hr0 := straighteningRadius_pos d L
  have h1 : straighteningRadius d L / (16 * flatBaseConstant d L) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ flatBaseConstant d L := by
      have : 0 ≤ straighteningKappa d L := by unfold straighteningKappa; positivity
      unfold flatBaseConstant; linarith
    linarith
  have h4 : 1 ≤ 4 / flatAveragingRadius d L := by
    rw [le_div_iff₀ hc]; linarith
  exact h4.trans ((le_max_right _ _).trans (le_max_left _ _))

/-- **`C₂`** (YM3 prop:flat-complex-averaging, proof L19221–19228): the least value with the two
printed requirements `C₂ ≥ 48 H_st L` (L19223) and `C₂ ≥ 4/c_av` (L19227). -/
noncomputable def flatDerivativeConstant (d L : ℕ) : ℝ :=
  max (48 * straighteningRemainderConstant d L * L) (4 / flatAveragingRadius d L)

/-- **Witness: `C₂ ≥ 1`** (YM3 prop:flat-complex-averaging, "`C_av, C_2, D ≥ 1`"), for at least
one direction. -/
theorem one_le_flatDerivativeConstant {d : ℕ} (hd : 0 < d) (L : ℕ) [NeZero L] :
    1 ≤ flatDerivativeConstant d L := by
  have h := one_le_flatAveragingKernelConstant hd L
  have hc := flatAveragingRadius_pos hd L
  have hr16 : straighteningRadius d L ≤ 1 / 16 :=
    (straighteningRadius_le_min _ L).1.trans (averageLogRadius_le _ L)
  have hc4 : flatAveragingRadius d L ≤ flatSharpRadius d L / 4 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hsharp : flatSharpRadius d L ≤ straighteningRadius d L / (16 * flatBaseConstant d L) :=
    min_le_right _ _
  have hD := flatBaseConstant_pos d L
  have hr0 := straighteningRadius_pos d L
  have h1 : straighteningRadius d L / (16 * flatBaseConstant d L) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ flatBaseConstant d L := by
      have : 0 ≤ straighteningKappa d L := by unfold straighteningKappa; positivity
      unfold flatBaseConstant; linarith
    linarith
  have h4 : 1 ≤ 4 / flatAveragingRadius d L := by
    rw [le_div_iff₀ hc]; linarith
  exact h4.trans (le_max_right _ _)

end LatticeGauge.LargeField
