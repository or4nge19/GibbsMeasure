/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartComposite
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassIsStepChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassLieMeanAnalytic
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpSubOne

/-!
# The normalised composite of a step at complex fields (route step 8 at the flat background)

At the flat background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 98 (1985) 17, §D (131): the composite of the normalised steps at a COMPLEX field
`exp (i Y)` (`Y` with values in the complexified algebra) stays near `1`, uniformly in the depth.

* `exists_norm_towerStepUnits_expField_sub_one_le`: for `L ≥ 2`, `r > 0`, `B ≥ 0` there is
  `ρ > 0` (from `r` and `B` only) such that for every step `S` with `IsStepChart L M₀ S r B`, every
  tower `M₀ ≤ N`, every level `j ≤ K` and every `A`-valued field `Y` of the finest torus with
  `L^{K-j} ‖Y‖ ≤ ρ`, the levels `m ∈ [j, K]` of the composite at `exp (i Y)` are `exp (i a_m)`,
  `a_m = towerStepChart S Y m`, with `‖a_m‖ ≤ 2 L^{K-m} ‖Y‖` ((131) in the sup norm) and every link
  within `4 L^{K-m} ‖Y‖` of `1`. From `IsStepChart.norm_towerStepChart_le`,
  `IsStepChart.towerStepUnits_expField_eq` and `‖exp x - 1‖ ≤ 2 ‖x‖` for `‖x‖ ≤ 1`.
* `IsBlockAverage.exists_norm_towerStepUnits_expField_sub_one_le`: the same for the
  class step of every member (TRANSFERRED to every member), with the witnesses at (0.4) (`M₀ = 1`)
  and at the Lie mean (`M₀ = 3`).

**What this is not** (coordinator ruling 21 item 5, review RV107 E5): it is not CMP 98 (164).
(164) bounds the ROOT averages relative to those of `U₀`; it needs the identity (88)/(92) between
the normalised and the root average and the gauge-factor bounds (162)–(163), and for a member the
root tower is not defined at complex fields (a member acts on `SU(n)` fields). The sup norm is over
all links: a twist `B` of the tube of CMP 109 (1.13), free off the links meeting `X`, needs the cut
form (the cone locality `IsStepChart.towerStepUnits_apply_congr`), which is owed.
-/

@[expose] public section

open Complex Metric NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

section Generic

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **The normalised composite of a step at complex fields, at the flat background: (131)**
(CMP 98 (131) at `U₀ = 1`, the sup-norm scaling of the levels; at the flat background (`U₀ = 1`),
the §F use of CMP 102b; the regular-background form is owed): for `L ≥ 2`, `r > 0`, `B ≥ 0` there
is `ρ > 0`, depending on `r` and `B` only, such that for every step `S` with
`IsStepChart L M₀ S r B`, every tower `M₀ ≤ N`, every `j ≤ K` and every `A`-valued (complex) field
`Y` of the finest torus with `L^{K-j} ‖Y‖ ≤ ρ`, every level `m ∈ [j, K]` has
`towerStepUnits S (exp (i Y)) m = exp (i a_m)`, `a_m = towerStepChart S Y m`,
`‖a_m‖ ≤ 2 L^{K-m} ‖Y‖`, and `‖towerStepUnits S (exp (i Y)) m c - 1‖ ≤ 4 L^{K-m} ‖Y‖` on every
link `c`. Not CMP 98 (164) (root averages relative to `U₀`; owed). -/
theorem exists_norm_towerStepUnits_expField_sub_one_le (hL : 2 ≤ L) {r B : ℝ} (hr : 0 < r)
    (hB : 0 ≤ B) :
    ∃ ρ > 0, ∀ (M₀ : ℕ)
      (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ),
      IsStepChart L M₀ S r B → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N → ∀ j, j ≤ K →
      ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A, (L : ℝ) ^ (K - j) * ‖Y‖ ≤ ρ →
      ∀ m, j ≤ m → m ≤ K →
        towerStepUnits S (expField Y) m = expField (towerStepChart S Y m) ∧
        ‖towerStepChart S Y m‖ ≤ 2 * (L : ℝ) ^ (K - m) * ‖Y‖ ∧
        ∀ c, ‖((towerStepUnits S (expField Y) m c : Aˣ) : A) - 1‖ ≤
          4 * (L : ℝ) ^ (K - m) * ‖Y‖ := by
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = 8 * B / r ^ 2 := ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by
    rw [hK₂]
    exact div_nonneg (by linarith) (by positivity)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min (r / 8) (min (1 / (2 * K₂ + 1)) (1 / 2)) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρ]
    exact lt_min (by linarith) (lt_min (one_div_pos.2 (by linarith)) (by norm_num))
  have hρ1 : ρ ≤ r / 8 := by
    rw [hρ]
    exact min_le_left _ _
  have hρ2 : ρ ≤ 1 / (2 * K₂ + 1) := by
    rw [hρ]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : ρ ≤ 1 / 2 := by
    rw [hρ]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hK₂ρ : 8 * K₂ * ρ ≤ 4 := by
    have h := mul_le_mul_of_nonneg_left hρ2 (by linarith : (0 : ℝ) ≤ 2 * K₂ + 1)
    rw [mul_one_div_cancel (by linarith)] at h
    nlinarith
  refine ⟨ρ, hρ0, fun M₀ S hS N K _ hN j hj Y hY m hjm hmK ↦ ?_⟩
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL4 : (4 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have he0 : 0 ≤ ‖Y‖ := norm_nonneg _
  have hpow : ∀ m', j ≤ m' → (L : ℝ) ^ (K - m') * ‖Y‖ ≤ ρ := fun m' hm' ↦
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) he0).trans hY
  have h1 : 8 * (8 * B / r ^ 2) * (L : ℝ) ^ (K - j) * ‖Y‖ ≤ (L : ℝ) ^ 2 := by
    rw [← hK₂]
    have h : 8 * K₂ * (L : ℝ) ^ (K - j) * ‖Y‖ ≤ 8 * K₂ * ρ := by
      rw [mul_assoc (8 * K₂)]
      exact mul_le_mul_of_nonneg_left hY (by linarith)
    linarith
  have h2 : 2 * (L : ℝ) ^ (K - j - 1) * ‖Y‖ ≤ r / 4 := by
    have h := (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hL1 (Nat.sub_le (K - j) 1)) he0).trans hY
    linarith
  have hb : ∀ m', j ≤ m' → m' ≤ K →
      ‖towerStepChart S Y m'‖ ≤ 2 * (L : ℝ) ^ (K - m') * ‖Y‖ := fun m' h₁ h₂ ↦
    (hS.norm_towerStepChart_le hL hN (j := j) (Y := Y) (e := ‖Y‖) le_rfl h1 h2 h₁ h₂).2
  have hexp := hS.towerStepUnits_expField_eq hN Y hmK fun m' hm' hm'K ↦ by
    refine mem_ball_zero_iff.2 ?_
    have h₁ := hb m' (by omega) hm'K
    have h₂ := hpow m' (by omega)
    linarith
  refine ⟨hexp, hb m hjm hmK, fun c ↦ ?_⟩
  have h₁ := hb m hjm hmK
  have h₂ := hpow m hjm
  have hac : ‖towerStepChart S Y m c‖ ≤ ‖towerStepChart S Y m‖ := norm_le_pi_norm _ _
  have hI : ‖I • towerStepChart S Y m c‖ = ‖towerStepChart S Y m c‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
  rw [hexp, coe_expField]
  calc ‖exp (I • towerStepChart S Y m c) - 1‖ ≤ 2 * ‖I • towerStepChart S Y m c‖ :=
        norm_exp_sub_one_le_two_mul (by rw [hI]; linarith)
    _ ≤ 4 * (L : ℝ) ^ (K - m) * ‖Y‖ := by rw [hI]; linarith

end Generic

section Member

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M₀ : ℕ}
  [NeZero L]

/-- **The normalised composite of the class step at complex fields, at the flat background: (131),
TRANSFERRED to every member of `IsBlockAverage`** (at the flat background (`U₀ = 1`), the §F use
of CMP 102b; the regular-background form is owed): for every member there is one step `S` with the
bundle `IsStepChart L M₀ S r B` and the agreement clause with the normalised member (CMP 98 (63),
(89) with `𝓐` in place of the printed average; a READING, not a printed object; the step of
`IsBlockAverage.exists_isStepChart`), and a radius `ρ₂ > 0` fixed before the torus, the depth and
the level, such that on every tower `M₀ ≤ N`, for every complex (`Matrix n n ℂ`-valued) field `Y`
of the finest torus with `L^{K-j} ‖Y‖ ≤ ρ₂` (sup norm over all links), every level `m ∈ [j, K]` of
the composite of `S` at `exp (i Y)` is `exp (i a_m)` with `‖a_m‖ ≤ 2 L^{K-m} ‖Y‖`, and is within
`4 L^{K-m} ‖Y‖` of `1` on every link. With `Y = ξ B` this is the bound `4 L^{K-m} ξ ‖B‖` for the
twists of CMP 109 (1.10)–(1.13) at `U = 1`. This is NOT CMP 98 (164): (164) is for the ROOT
averages relative to those of `U₀`, needs the identity (88)/(92) and the gauge-factor bounds
(162)–(163), and for a member the root tower is not defined at complex fields; the agreement with
the member holds on `SU(n)` fields near the flat field only. -/
theorem IsBlockAverage.exists_norm_towerStepUnits_expField_sub_one_le
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) (hL : 2 ≤ L) :
    ∃ (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ) (r B : ℝ),
      IsStepChart L M₀ S r B ∧
      (∃ ρ > 0, ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
        ∀ (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
          (htr : Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)), ‖Z‖ < ρ →
          ∀ c : LatticeLink (ι → ZMod M) ι,
            ((S M (expField Z) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
              NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M c.site)) *
                ((𝓐 M (specialUnitaryField Z hZ htr) c :
                  Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) *
                NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M (c.target (Pi.single · 1))))) ∧
      ∃ ρ₂ > 0, ∀ (N K : ℕ) [NeZero N], M₀ ≤ N → ∀ j, j ≤ K →
        ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ,
          (L : ℝ) ^ (K - j) * ‖Y‖ ≤ ρ₂ → ∀ m, j ≤ m → m ≤ K →
            towerStepUnits S (expField Y) m = expField (towerStepChart S Y m) ∧
            ‖towerStepChart S Y m‖ ≤ 2 * (L : ℝ) ^ (K - m) * ‖Y‖ ∧
            ∀ c, ‖((towerStepUnits S (expField Y) m c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) -
              1‖ ≤ 4 * (L : ℝ) ^ (K - m) * ‖Y‖ := by
  obtain ⟨S, r, B, hS, hag⟩ := h𝓐.exists_isStepChart
  have : NeZero (M₀ + 1) := ⟨by omega⟩
  have hB : 0 ≤ B := nonneg_of_forall_mem_ball_zero hS.pos (hS.norm_le (M₀ + 1) (by omega))
  obtain ⟨ρ₂, hρ₂, H⟩ := LatticeGauge.exists_norm_towerStepUnits_expField_sub_one_le (ι := ι)
    (A := Matrix n n ℂ) hL hS.pos hB
  exact ⟨S, r, B, hS, hag, ρ₂, hρ₂, H M₀ S hS⟩

/-- **Witness at the double-contour average (0.4) of CMP 109** (the member at `M₀ = 1`,
`isBlockAverage_torusSpecialUnitaryBlockAverageMap`; at the flat background (`U₀ = 1`), the §F use
of CMP 102b; the regular-background form is owed): the bound at complex fields for the class step
of the member (0.4). -/
theorem exists_norm_towerStepUnits_sub_one_le_torusSpecialUnitaryBlockAverageMap
    (hL : 2 ≤ L) :
    ∃ (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ) (r B : ℝ),
      IsStepChart L 1 S r B ∧
      (∃ ρ > 0, ∀ (M : ℕ) [NeZero M], 1 ≤ M →
        ∀ (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
          (htr : Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)), ‖Z‖ < ρ →
          ∀ c : LatticeLink (ι → ZMod M) ι,
            ((S M (expField Z) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
              NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M c.site)) *
                ((torusSpecialUnitaryBlockAverageMap L M (specialUnitaryField Z hZ htr) c :
                  Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) *
                NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M (c.target (Pi.single · 1))))) ∧
      ∃ ρ₂ > 0, ∀ (N K : ℕ) [NeZero N], 1 ≤ N → ∀ j, j ≤ K →
        ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ,
          (L : ℝ) ^ (K - j) * ‖Y‖ ≤ ρ₂ → ∀ m, j ≤ m → m ≤ K →
            towerStepUnits S (expField Y) m = expField (towerStepChart S Y m) ∧
            ‖towerStepChart S Y m‖ ≤ 2 * (L : ℝ) ^ (K - m) * ‖Y‖ ∧
            ∀ c, ‖((towerStepUnits S (expField Y) m c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) -
              1‖ ≤ 4 * (L : ℝ) ^ (K - m) * ‖Y‖ :=
  (isBlockAverage_torusSpecialUnitaryBlockAverageMap (ι := ι) (n := n)
    (L := L)).exists_norm_towerStepUnits_expField_sub_one_le hL

/-- **Witness at the Lie mean `𝓜` of CMP 109 (0.10)** (at a threshold `ω` of `IsLieMeanThreshold`,
which exists at every rank `n ≥ 1`; `M₀ = 3`; at the flat background (`U₀ = 1`), the §F use of
CMP 102b; the regular-background form is owed): the bound at complex fields for the class step of
the member `lieMeanExtendedBlockAverageMap ω L`. -/
theorem exists_norm_towerStepUnits_sub_one_le_lieMeanExtendedBlockAverageMap
    {ω : ℝ} (hT : IsLieMeanThreshold ι n L ω) (hL : 2 ≤ L) :
    ∃ (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ) (r B : ℝ),
      IsStepChart L 3 S r B ∧
      (∃ ρ > 0, ∀ (M : ℕ) [NeZero M], 3 ≤ M →
        ∀ (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
          (htr : Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)), ‖Z‖ < ρ →
          ∀ c : LatticeLink (ι → ZMod M) ι,
            ((S M (expField Z) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
              NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M c.site)) *
                ((lieMeanExtendedBlockAverageMap ω L M (specialUnitaryField Z hZ htr) c :
                  Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) *
                NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M (c.target (Pi.single · 1))))) ∧
      ∃ ρ₂ > 0, ∀ (N K : ℕ) [NeZero N], 3 ≤ N → ∀ j, j ≤ K →
        ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ,
          (L : ℝ) ^ (K - j) * ‖Y‖ ≤ ρ₂ → ∀ m, j ≤ m → m ≤ K →
            towerStepUnits S (expField Y) m = expField (towerStepChart S Y m) ∧
            ‖towerStepChart S Y m‖ ≤ 2 * (L : ℝ) ^ (K - m) * ‖Y‖ ∧
            ∀ c, ‖((towerStepUnits S (expField Y) m c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) -
              1‖ ≤ 4 * (L : ℝ) ^ (K - m) * ‖Y‖ :=
  (isBlockAverage_lieMeanExtendedBlockAverageMap hT).exists_norm_towerStepUnits_expField_sub_one_le
    hL

end Member

end LatticeGauge
