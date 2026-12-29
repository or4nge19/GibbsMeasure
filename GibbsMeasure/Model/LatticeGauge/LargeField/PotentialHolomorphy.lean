/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ContourWindow
public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotChartAnalytic
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningRadius

/-!
# Holomorphy of the step potentials at the pivot radius

`YM3/YM3_main.tex` @5d883a6, Proposition II-41-79 (L39103–39136) and its proof
("All displayed functions are jointly holomorphic on the larger ball", L39213–39214), with the
pivot correction of Definition II-41-43 (L38862–38868) and its estimates (II-41-53, II-41-54,
L38880–38901), at the step block field `V` of a triple `P`:

* `analyticOnNhd_jacobianPotential_of_pivotRadius`: under the hypotheses of the contraction
  II-41-43 at `V` (odd `L`, coarse side `≥ 3`, `f_V` holomorphic and bounded by `1` on
  `sup |B| < r₁`, `L m_c(V)` invertible and `|H_V| ≤ 2L²`), the Jacobian potential `𝕍^J` is
  holomorphic on every set of coordinates on which every read `𝖢_V 𝒜_c` lies in the half ball
  `sup |B₀| ≤ r₃/2` (`r₃ = s₃/2`, `s₃ = r₁²/(32L²)`) and the two `σ₁`-logarithms of II-41-37 are
  in their series discs: the premise "𝖣_V analytic at the reads" is YM3-C's
  `analyticOnNhd_pivotCorrection` (II-41-53 holomorphy), the premise `‖𝖩𝖻_c‖ < 1` is
  `norm_pivotJacobianCorrection_le` (II-41-54, `|𝖭_V| ≤ 1/4`);
* `analyticOnNhd_interactionPotentialAt_succ_of_pivotRadius`: **the holomorphy clause of
  II-41-79 at positive height**, `𝕍^int = 𝕍^J + 𝕍^G + τ 𝕍^A` holomorphic on such a set, with the
  gauge premise discharged by the contour-mean window (`ContourWindow`) and the shift premise (A)
  (the constructed shift holomorphic at its Boolean reads, I-88-110).

* `norm_pivotElimination_le_averageLogRadius`: **the third bound of II-41-50 at its printed
  constant** at the source's `r₁ = r_*/40`, `sup |𝖢_V B| ≤ 2L² r₁⁻¹ sup |B|` (L38843;
  `norm_pivotElimination_le`, PivotChartAnalytic, at every `r₁` satisfying the hypotheses of
  II-41-50, which force `r₁ ≤ 2L²`: `le_two_mul_sq_of_pivotInverse_bound`);
* `norm_sigmaOne_sub_one_le`: the source's sine-series bound `|σ₁(w) - 1| ≤ (2/5)|w|` for
  `|w| ≤ 1` (L39142–39143), through `|∑_n (-w)^n/(2n+1)! - 1| ≤ (10/57)|w|`;
  `norm_colourPairing_self_le`: `|⟨X, X⟩| ≤ (n/2)‖X‖²`; `norm_sigmaOne_colourPairing_sub_one_lt`:
  the `σ₁` disc at `w = ⟨X, X⟩` when `n ‖X‖² ≤ 2`;
* `analyticOnNhd_interactionPotentialAt_succ_of_norm_le_radius`: the same holomorphy on the ball
  `sup |B| ≤ a` of fields, with the pivot-radius and the `ρ`-set inputs of the window discharged
  by the single smallness condition `2L² r₁⁻¹ |g| a ≤ min {r₃/2, ρ}` and the `σ₁` discs by
  `n (|g| a)² ≤ 2` (nonpivot values) and `n |β_c|² ≤ 2` (pivot values; `|β_c| ≤ 1` at `n = 2`).

Still owed at the source domain (YM3-STEP-PROGRAMME): the hypotheses of II-41-43 at the step block
field of an admitted triple (`V ∈ 𝒪'_c`, II-41-50 from the fluctuation form; YM3-C), the block
field within `δ` of `1` (the source reads it in the comb gauge of each double block, L38929–38934,
so it needs the gauge covariance of the contour mean), and premise (A). The bound `|β_c| ≤ 1` on
the cutoff polydisc (eq:potential-pivot-bounds, L38950–38953) is YM3-C's
`pivotValue_pivotJacobian_bounds` (PivotBounds, which imports this file); the holomorphy at those
radii is `analyticOnNhd_interactionPotentialAt_succ_of_lt_pivotRadius`
(PotentialHolomorphyPivot).
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Fintype κ]

/-- **The Jacobian potential is holomorphic at the pivot radius** (II-41-79 for `𝕍^J`,
L39213–39214, with II-41-53 and II-41-54 at the step block field `V` of `P`): under the
hypotheses of the contraction II-41-43 at `V`, `𝕍^J(Y; P, ·)` is holomorphic on every set `U` of
coordinates on which every read `𝖢_V 𝒜_c` (`𝒜 = g B`, `c` a coarse bond of `Y`) has
`sup |𝖢_V 𝒜_c| ≤ r₃/2` and the `σ₁`-logarithms of II-41-37 are in their series discs. -/
theorem analyticOnNhd_jacobianPotential_of_pivotRadius (D : ConstructionData ι n) [NeZero D.L]
    (N K k : ℕ) [NeZero N] (t : ℝ) (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (Y : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K))
    (hL : Odd D.L) (hN : 3 ≤ towerSize D.L N (K - (k + 1))) {r₁ s₃ : ℝ} (hr₁ : 0 < r₁)
    (hs₃ : s₃ = r₁ ^ 2 / (32 * (D.L : ℝ) ^ 2))
    (hf : AnalyticOnNhd ℂ (oneStepConstraint D.L _ (stepBlockField n D.L N K k P))
      (Metric.ball 0 r₁))
    (hM : ∀ B ∈ Metric.ball 0 r₁,
      ‖oneStepConstraint D.L _ (stepBlockField n D.L N K k P) B‖ ≤ 1)
    (hm : ∀ c, IsUnit ((D.L : ℂ) • pivotCoefficient D.L _ (stepBlockField n D.L N K k P) c))
    (hH : ∀ c, ‖pivotInverse D.L _ (stepBlockField n D.L N K k P) c‖ ≤ 2 * (D.L : ℝ) ^ 2)
    {U : Set (NonpivotCoord κ D N K k Y → ℂ)}
    (hU : ∀ B ∈ U, ∀ c ∈ univ.filter fun c ↦ coarseLinkCubes D.L N K D.M k c = Y,
      ‖pivotElimination D.L _ (stepBlockField n D.L N K k P) (restrictDoubleBlock D.L _ c
        (potentialCoupling t • coordinateField D N K k b Y B))‖ ≤ s₃ / 2 / 2)
    (hβ : ∀ B ∈ U, ∀ c ∈ univ.filter fun c ↦ coarseLinkCubes D.L N K D.M k c = Y,
      ‖sigmaOne (colourPairing n
        (pivotValue D.L _ (stepBlockField n D.L N K k P)
          (potentialCoupling t • coordinateField D N K k b Y B) c : Matrix n n ℂ)
        (pivotValue D.L _ (stepBlockField n D.L N K k P)
          (potentialCoupling t • coordinateField D N K k b Y B) c : Matrix n n ℂ)) - 1‖ < 1)
    (hb : ∀ B ∈ U, ∀ l ∈ univ.filter fun l ↦ linkCubes D.L N K D.M k (castLink _ _ l.1) = Y,
      ‖sigmaOne (colourPairing n
        (potentialCoupling t • (coordinateField D N K k b Y B l : Matrix n n ℂ))
        (potentialCoupling t • (coordinateField D N K k b Y B l : Matrix n n ℂ))) - 1‖ < 1) :
    AnalyticOnNhd ℂ (jacobianPotential D N K k t b Y P) U := by
  have hs₃0 : 0 < s₃ := by
    have hL0 : (0 : ℝ) < D.L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne D.L))
    rw [hs₃]
    positivity
  refine analyticOnNhd_jacobianPotential D N K k t b Y P (fun B hB c hc ↦ ?_)
    (fun B hB c hc ↦ ?_) hβ hb
  · refine analyticOnNhd_pivotCorrection hL hN _ hr₁ hs₃ rfl hf hM hm hH _ ?_
    rw [Metric.mem_ball, dist_zero_right]
    linarith [hU B hB c hc]
  · exact (norm_pivotJacobianCorrection_le hL hN _ hr₁ hs₃ rfl hf hM hm hH (hU B hB c hc)
      c).trans_lt (by norm_num)

/-- **The holomorphy clause of II-41-79 at positive height** (L39103–39136; "All displayed
functions are jointly holomorphic on the larger ball", L39213–39214), at the constructed shift:
`𝕍^int = 𝕍^J + 𝕍^G + τ 𝕍^A` of the step `k + 1 → k + 2` is holomorphic on every set `U ∋ 0` of
coordinates on which (J) the hypotheses of the contraction II-41-43 hold at the step block field
`V` of `P` and every read lies in the pivot half ball `sup |𝖢_V 𝒜_c| ≤ r₃/2` with the
`σ₁`-logarithms in their discs (`analyticOnNhd_jacobianPotential_of_pivotRadius`), (G) the block
field is within `δ` of `1` and the eliminated fluctuation within `ρ`,
`(e^ρ (1 + δ))^{2dL} < 41/40` (the contour-mean window), and (A) the constructed shift is
holomorphic at its Boolean reads. -/
theorem analyticOnNhd_interactionPotentialAt_succ_of_pivotRadius [Nonempty n]
    (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N] (t : ℝ) (τ : ℂ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (Y : Region ι D.L N K D.M (k + 1))
    (P : Triple ι n (BareSite ι D.L N K)) {U : Set (NonpivotCoord κ D N K (k + 1) Y → ℂ)}
    (h0 : 0 ∈ U) (hL : Odd D.L) (hN : 3 ≤ towerSize D.L N (K - (k + 1 + 1))) {r₁ s₃ : ℝ}
    (hr₁ : 0 < r₁) (hs₃ : s₃ = r₁ ^ 2 / (32 * (D.L : ℝ) ^ 2))
    (hf : AnalyticOnNhd ℂ (oneStepConstraint D.L _ (stepBlockField n D.L N K (k + 1) P))
      (Metric.ball 0 r₁))
    (hM : ∀ B ∈ Metric.ball 0 r₁,
      ‖oneStepConstraint D.L _ (stepBlockField n D.L N K (k + 1) P) B‖ ≤ 1)
    (hm : ∀ c,
      IsUnit ((D.L : ℂ) • pivotCoefficient D.L _ (stepBlockField n D.L N K (k + 1) P) c))
    (hH : ∀ c,
      ‖pivotInverse D.L _ (stepBlockField n D.L N K (k + 1) P) c‖ ≤ 2 * (D.L : ℝ) ^ 2)
    (hU : ∀ B ∈ U, ∀ c ∈ univ.filter fun c ↦ coarseLinkCubes D.L N K D.M (k + 1) c = Y,
      ‖pivotElimination D.L _ (stepBlockField n D.L N K (k + 1) P) (restrictDoubleBlock D.L _ c
        (potentialCoupling t • coordinateField D N K (k + 1) b Y B))‖ ≤ s₃ / 2 / 2)
    (hβ : ∀ B ∈ U, ∀ c ∈ univ.filter fun c ↦ coarseLinkCubes D.L N K D.M (k + 1) c = Y,
      ‖sigmaOne (colourPairing n
        (pivotValue D.L _ (stepBlockField n D.L N K (k + 1) P)
          (potentialCoupling t • coordinateField D N K (k + 1) b Y B) c : Matrix n n ℂ)
        (pivotValue D.L _ (stepBlockField n D.L N K (k + 1) P)
          (potentialCoupling t • coordinateField D N K (k + 1) b Y B) c : Matrix n n ℂ)) -
            1‖ < 1)
    (hb : ∀ B ∈ U,
      ∀ l ∈ univ.filter fun l ↦ linkCubes D.L N K D.M (k + 1) (castLink _ _ l.1) = Y,
        ‖sigmaOne (colourPairing n
          (potentialCoupling t • (coordinateField D N K (k + 1) b Y B l : Matrix n n ℂ))
          (potentialCoupling t • (coordinateField D N K (k + 1) b Y B l : Matrix n n ℂ))) -
            1‖ < 1)
    {δ ρ : ℝ} (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hV : ∀ l, ‖(stepBlockField n D.L N K (k + 1) P l : Matrix n n ℂ) - 1‖ ≤ δ ∧
      ‖(↑(stepBlockField n D.L N K (k + 1) P l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ δ)
    (hδρ : (Real.exp ρ * (1 + δ)) ^ (2 * (Fintype.card ι * D.L)) < 41 / 40)
    (hUρ : ∀ B ∈ U, ∀ l, ‖((potentialCoupling t • pivotElimination D.L _
      (stepBlockField n D.L N K (k + 1) P) (coordinateField D N K (k + 1) b Y B)) l :
        Matrix n n ℂ)‖ ≤ ρ)
    (hshift : ∀ W ⊆ Y, AnalyticOnNhd ℂ (fun B ↦
      (actualShift D N K (k + 1) Y P
        (potentialCoupling t • coordinateField D N K (k + 1) b Y B)
        (Set.indicator (↑W) 1)).1) U) :
    AnalyticOnNhd ℂ (interactionPotentialAt D N K (k + 1) t τ b
      (actualShift D N K (k + 1)) Y P) U :=
  analyticOnNhd_interactionPotentialAt_succ_of_norm_le D N K k t τ b Y P h0
    (analyticOnNhd_jacobianPotential_of_pivotRadius D N K (k + 1) t b Y P hL hN hr₁ hs₃ hf hM
      hm hH hU hβ hb) hδ hρ hV hδρ hUρ hshift

/-! ### The pivot elimination is bounded -/

section Elimination

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The third bound of II-41-50 at the source's chart radius** `r₁ = r_*/40` (L38824, `r_*`
W118's `averageLogRadius` of I-10-93), at its printed constant: under the remaining hypotheses of
II-41-50, `sup |𝖢_V B| ≤ 2L² r₁⁻¹ sup |B|`. -/
theorem norm_pivotElimination_le_averageLogRadius (hL : Odd L) (hN : 3 ≤ N)
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) {r₁ : ℝ}
    (hr₁ : r₁ = averageLogRadius (Fintype.card ι) L / 40)
    (hf : DifferentiableOn ℂ (oneStepConstraint L N V) (Metric.ball 0 r₁))
    (hM : ∀ B ∈ Metric.ball 0 r₁, ‖oneStepConstraint L N V B‖ ≤ 1)
    (hm : ∀ c, IsUnit ((L : ℂ) • pivotCoefficient L N V c))
    (hH : ∀ c, ‖pivotInverse L N V c‖ ≤ 2 * (L : ℝ) ^ 2) (B : NonpivotField ι n L N) :
    ‖pivotElimination L N V B‖ ≤ 2 * (L : ℝ) ^ 2 / r₁ * ‖B‖ :=
  norm_pivotElimination_le hL hN V
    (by rw [hr₁]; exact div_pos (averageLogRadius_pos _ _) (by norm_num)) hf hM hm hH B

end Elimination

/-! ### The disc of the `σ₁`-logarithm -/

section Sigma

/-- `(2q + 3)! ≥ 6 · 20^q`. -/
theorem six_mul_twenty_pow_le_factorial (q : ℕ) : 6 * 20 ^ q ≤ (2 * q + 3).factorial := by
  induction q with
  | zero => decide
  | succ q ih =>
    have h : 2 * (q + 1) + 3 = (2 * q + 3) + 1 + 1 := by ring
    rw [h, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    have h20 : 20 ≤ (2 * q + 3 + 1 + 1) * (2 * q + 3 + 1) := by nlinarith
    calc 6 * (20 ^ q * 20) = 20 * (6 * 20 ^ q) := by ring
      _ ≤ (2 * q + 3 + 1 + 1) * (2 * q + 3 + 1) * (2 * q + 3).factorial :=
          Nat.mul_le_mul h20 ih
      _ = _ := by ring

/-- The sine series: `|∑_n (-w)^n/(2n+1)! - 1| ≤ (10/57) |w|` for `|w| ≤ 1`. -/
theorem norm_tsum_sigmaOneSeries_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(∑' q, sigmaOneSeries w q) - 1‖ ≤ 10 / 57 * ‖w‖ := by
  have hs := summable_sigmaOneSeries w
  rw [hs.tsum_eq_zero_add]
  have h0 : sigmaOneSeries w 0 = 1 := by simp [sigmaOneSeries]
  rw [h0, add_sub_cancel_left]
  have hb (q : ℕ) : ‖sigmaOneSeries w (q + 1)‖ ≤ ‖w‖ * (1 / 6 * (1 / 20 : ℝ) ^ q) := by
    have hf := six_mul_twenty_pow_le_factorial q
    have hf' : (6 * 20 ^ q : ℝ) ≤ ((2 * (q + 1) + 1).factorial : ℝ) := by
      have e : 2 * (q + 1) + 1 = 2 * q + 3 := by ring
      rw [e]
      exact_mod_cast hf
    have hpos : (0 : ℝ) < 6 * 20 ^ q := by positivity
    simp only [sigmaOneSeries, norm_div, norm_pow, norm_neg, Complex.norm_natCast]
    rw [div_le_iff₀ (by positivity), pow_succ]
    calc ‖w‖ ^ q * ‖w‖ ≤ 1 * ‖w‖ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hw) (norm_nonneg _)
      _ = ‖w‖ * (1 / 6 * (1 / 20) ^ q) * (6 * 20 ^ q) := by
          rw [one_div_pow, one_mul]
          field_simp
      _ ≤ ‖w‖ * (1 / 6 * (1 / 20) ^ q) * ((2 * (q + 1) + 1).factorial : ℝ) :=
          mul_le_mul_of_nonneg_left hf' (by positivity)
  have hg : Summable fun q : ℕ ↦ ‖w‖ * (1 / 6 * (1 / 20 : ℝ) ^ q) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 6)).mul_left _
  have hn : Summable fun q ↦ ‖sigmaOneSeries w (q + 1)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb hg
  calc ‖∑' q, sigmaOneSeries w (q + 1)‖ ≤ ∑' q, ‖sigmaOneSeries w (q + 1)‖ :=
        norm_tsum_le_tsum_norm hn
    _ ≤ ∑' q : ℕ, ‖w‖ * (1 / 6 * (1 / 20 : ℝ) ^ q) := hn.tsum_le_tsum hb hg
    _ = 10 / 57 * ‖w‖ := by
        rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring

/-- **The disc of the `σ₁`-logarithm** (YM3 L39142–39143: "For `|w| ≤ 1`, the sine series gives
`|σ₁(w) - 1| ≤ (2/5)|w|`"). -/
theorem norm_sigmaOne_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖sigmaOne w - 1‖ ≤ 2 / 5 * ‖w‖ := by
  have h := norm_tsum_sigmaOneSeries_sub_one_le hw
  set s := ∑' q, sigmaOneSeries w q
  have hs : sigmaOne w - 1 = (s - 1) * (s - 1 + 2) := by
    simp only [sigmaOne, s]
    ring
  have h2 : ‖s - 1 + 2‖ ≤ 10 / 57 + 2 := by
    refine (norm_add_le _ _).trans ?_
    have : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [this]
    linarith [h.trans (mul_le_of_le_one_right (by norm_num) hw)]
  rw [hs, norm_mul]
  calc ‖s - 1‖ * ‖s - 1 + 2‖ ≤ 10 / 57 * ‖w‖ * (10 / 57 + 2) :=
        mul_le_mul h h2 (norm_nonneg _) (by positivity)
    _ ≤ 2 / 5 * ‖w‖ := by nlinarith [norm_nonneg w]

/-- **The colour pairing on the diagonal**: `|⟨X, X⟩| ≤ (n/2) ‖X‖²` (`⟨X, X⟩ = tr(X²)/2`, the
trace at most `n` times the `L²` operator norm). -/
theorem norm_colourPairing_self_le (X : Matrix n n ℂ) :
    ‖colourPairing n X X‖ ≤ (Fintype.card n : ℝ) / 2 * ‖X‖ ^ 2 := by
  have htr : ‖(X * X).trace‖ ≤ (Fintype.card n : ℝ) * ‖X‖ ^ 2 :=
    calc ‖(X * X).trace‖ ≤ ∑ i, ‖(X * X) i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : n, ‖X‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
          (Matrix.norm_apply_le_l2_opNorm (X * X) i i).trans (by rw [sq]; exact norm_mul_le X X)
      _ = (Fintype.card n : ℝ) * ‖X‖ ^ 2 := by simp
  rw [colourPairing_apply, norm_mul]
  calc ‖(1 / 2 : ℂ)‖ * ‖(X * X).trace‖ ≤ 1 / 2 * ((Fintype.card n : ℝ) * ‖X‖ ^ 2) := by
        rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        exact mul_le_mul_of_nonneg_left htr (by norm_num)
    _ = (Fintype.card n : ℝ) / 2 * ‖X‖ ^ 2 := by ring

/-- **The `σ₁`-logarithm of a small colour is in its disc** (YM3 L39142–39143 at
`w = ⟨X, X⟩`): if `n ‖X‖² ≤ 2` (at `n = 2`: `‖X‖ ≤ 1`, the bound `|β_c| ≤ 1` of
eq:potential-pivot-bounds), then `|σ₁(⟨X, X⟩) - 1| ≤ 2/5 < 1`. -/
theorem norm_sigmaOne_colourPairing_sub_one_lt {X : Matrix n n ℂ}
    (hX : (Fintype.card n : ℝ) * ‖X‖ ^ 2 ≤ 2) : ‖sigmaOne (colourPairing n X X) - 1‖ < 1 := by
  have hw : ‖colourPairing n X X‖ ≤ 1 := (norm_colourPairing_self_le X).trans (by linarith)
  calc ‖sigmaOne (colourPairing n X X) - 1‖ ≤ 2 / 5 * ‖colourPairing n X X‖ :=
        norm_sigmaOne_sub_one_le hw
    _ ≤ 2 / 5 * 1 := by gcongr
    _ < 1 := by norm_num

end Sigma

/-! ### Holomorphy on a ball of fields -/

section Ball

/-- **The holomorphy clause of II-41-79 at positive height on a ball of fields** (L39103–39136,
at the constructed shift): under the hypotheses of the contraction II-41-43 at the step block
field `V` of `P`, `𝕍^int = 𝕍^J + 𝕍^G + τ 𝕍^A` is holomorphic on the fields `B` with
`sup |B| ≤ a` (in the scalar coordinates of `Y`) whenever `2L² r₁⁻¹ |g| a ≤ min {r₃/2, ρ}`
(`g = t^{-1/2}`): the reads then lie in the pivot half ball and the eliminated fluctuation in
the `ρ`-set of the contour-mean window (`norm_pivotElimination_le`); the block field is within
`δ` of `1` with `(e^ρ (1 + δ))^{2dL} < 41/40`, and the constructed shift is holomorphic at its
Boolean reads (A) on that ball. The `σ₁`-logarithms are in their discs
(`norm_sigmaOne_colourPairing_sub_one_lt`, L39142–39143) at the nonpivot values `g B` when
`n (|g| a)² ≤ 2`, and at the pivot values `β_c` when `n |β_c|² ≤ 2` (at `n = 2` the bound
`|β_c| ≤ 1` of eq:potential-pivot-bounds, L38950–38953, YM3-C). -/
theorem analyticOnNhd_interactionPotentialAt_succ_of_norm_le_radius [Nonempty n]
    (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N] (t : ℝ) (τ : ℂ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (Y : Region ι D.L N K D.M (k + 1))
    (P : Triple ι n (BareSite ι D.L N K)) (hL : Odd D.L)
    (hN : 3 ≤ towerSize D.L N (K - (k + 1 + 1))) {r₁ s₃ : ℝ} (hr₁ : 0 < r₁)
    (hs₃ : s₃ = r₁ ^ 2 / (32 * (D.L : ℝ) ^ 2))
    (hf : AnalyticOnNhd ℂ (oneStepConstraint D.L _ (stepBlockField n D.L N K (k + 1) P))
      (Metric.ball 0 r₁))
    (hM : ∀ B ∈ Metric.ball 0 r₁,
      ‖oneStepConstraint D.L _ (stepBlockField n D.L N K (k + 1) P) B‖ ≤ 1)
    (hm : ∀ c,
      IsUnit ((D.L : ℂ) • pivotCoefficient D.L _ (stepBlockField n D.L N K (k + 1) P) c))
    (hH : ∀ c,
      ‖pivotInverse D.L _ (stepBlockField n D.L N K (k + 1) P) c‖ ≤ 2 * (D.L : ℝ) ^ 2)
    {a δ ρ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hV : ∀ l, ‖(stepBlockField n D.L N K (k + 1) P l : Matrix n n ℂ) - 1‖ ≤ δ ∧
      ‖(↑(stepBlockField n D.L N K (k + 1) P l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ δ)
    (hδρ : (Real.exp ρ * (1 + δ)) ^ (2 * (Fintype.card ι * D.L)) < 41 / 40)
    (hsmall : (2 * (D.L : ℝ) ^ 2 / r₁) * (‖potentialCoupling t‖ * a) ≤ min (s₃ / 2 / 2) ρ)
    (hβ : ∀ B ∈ {B | ‖coordinateField D N K (k + 1) b Y B‖ ≤ a},
      ∀ c ∈ univ.filter fun c ↦ coarseLinkCubes D.L N K D.M (k + 1) c = Y,
      (Fintype.card n : ℝ) * ‖(pivotValue D.L _ (stepBlockField n D.L N K (k + 1) P)
        (potentialCoupling t • coordinateField D N K (k + 1) b Y B) c : Matrix n n ℂ)‖ ^ 2 ≤ 2)
    (hgb : (Fintype.card n : ℝ) * (‖potentialCoupling t‖ * a) ^ 2 ≤ 2)
    (hshift : ∀ W ⊆ Y, AnalyticOnNhd ℂ (fun B ↦
      (actualShift D N K (k + 1) Y P
        (potentialCoupling t • coordinateField D N K (k + 1) b Y B)
        (Set.indicator (↑W) 1)).1) {B | ‖coordinateField D N K (k + 1) b Y B‖ ≤ a}) :
    AnalyticOnNhd ℂ (interactionPotentialAt D N K (k + 1) t τ b
      (actualShift D N K (k + 1)) Y P) {B | ‖coordinateField D N K (k + 1) b Y B‖ ≤ a} := by
  have hC : 0 ≤ 2 * (D.L : ℝ) ^ 2 / r₁ := by positivity
  have hE (B) (hB : B ∈ {B | ‖coordinateField D N K (k + 1) b Y B‖ ≤ a})
      (F : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1 + 1))))
      (hF : ‖F‖ ≤ ‖potentialCoupling t • coordinateField D N K (k + 1) b Y B‖) :
      ‖pivotElimination D.L _ (stepBlockField n D.L N K (k + 1) P) F‖ ≤
        (2 * (D.L : ℝ) ^ 2 / r₁) * (‖potentialCoupling t‖ * a) := by
    refine (norm_pivotElimination_le hL hN _ hr₁ hf.differentiableOn hM hm hH F).trans
      (mul_le_mul_of_nonneg_left (hF.trans ?_) hC)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left hB (norm_nonneg _)
  have hβ' (B) (hB : B ∈ {B | ‖coordinateField D N K (k + 1) b Y B‖ ≤ a})
      (c) (hc : c ∈ univ.filter fun c ↦ coarseLinkCubes D.L N K D.M (k + 1) c = Y) :
      ‖sigmaOne (colourPairing n
        (pivotValue D.L _ (stepBlockField n D.L N K (k + 1) P)
          (potentialCoupling t • coordinateField D N K (k + 1) b Y B) c : Matrix n n ℂ)
        (pivotValue D.L _ (stepBlockField n D.L N K (k + 1) P)
          (potentialCoupling t • coordinateField D N K (k + 1) b Y B) c : Matrix n n ℂ)) -
            1‖ < 1 :=
    norm_sigmaOne_colourPairing_sub_one_lt (hβ B hB c hc)
  have hb (B) (hB : B ∈ {B | ‖coordinateField D N K (k + 1) b Y B‖ ≤ a})
      (l : {l : LatticeLink (ι → ZMod (D.L * towerSize D.L N (K - (k + 1 + 1)))) ι //
        l ∉ pivotLinks D.L (towerSize D.L N (K - (k + 1 + 1)))}) :
      ‖sigmaOne (colourPairing n
        (potentialCoupling t • (coordinateField D N K (k + 1) b Y B l : Matrix n n ℂ))
        (potentialCoupling t • (coordinateField D N K (k + 1) b Y B l : Matrix n n ℂ))) -
          1‖ < 1 := by
    have h1 : ‖(coordinateField D N K (k + 1) b Y B l : Matrix n n ℂ)‖ ≤ a :=
      (norm_le_pi_norm (coordinateField D N K (k + 1) b Y B) l).trans hB
    have h2 : ‖potentialCoupling t • (coordinateField D N K (k + 1) b Y B l : Matrix n n ℂ)‖ ≤
        ‖potentialCoupling t‖ * a := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    refine norm_sigmaOne_colourPairing_sub_one_lt (le_trans ?_ hgb)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) (Nat.cast_nonneg _)
  refine analyticOnNhd_interactionPotentialAt_succ_of_pivotRadius D N K k t τ b Y P
    (show ‖coordinateField D N K (k + 1) b Y 0‖ ≤ a by rw [map_zero, norm_zero]; exact ha)
    hL hN hr₁ hs₃ hf hM hm hH
    (fun B hB c _ ↦ (hE B hB _ (norm_restrictDoubleBlock_le _ _)).trans
      (hsmall.trans (min_le_left _ _))) (fun B hB c hc ↦ hβ' B hB c hc) (fun B hB l _ ↦ hb B hB l)
    hδ hρ hV hδρ (fun B hB l ↦ ?_) hshift
  refine (norm_le_pi_norm (potentialCoupling t • pivotElimination D.L _
    (stepBlockField n D.L N K (k + 1) P) (coordinateField D N K (k + 1) b Y B)) l).trans ?_
  rw [norm_smul]
  calc ‖potentialCoupling t‖ * ‖pivotElimination D.L _ (stepBlockField n D.L N K (k + 1) P)
        (coordinateField D N K (k + 1) b Y B)‖ ≤
        ‖potentialCoupling t‖ * ((2 * (D.L : ℝ) ^ 2 / r₁) *
          ‖coordinateField D N K (k + 1) b Y B‖) :=
        mul_le_mul_of_nonneg_left
          (norm_pivotElimination_le hL hN _ hr₁ hf.differentiableOn hM hm hH _) (norm_nonneg _)
    _ ≤ ‖potentialCoupling t‖ * ((2 * (D.L : ℝ) ^ 2 / r₁) * a) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hC) (norm_nonneg _)
    _ = (2 * (D.L : ℝ) ^ 2 / r₁) * (‖potentialCoupling t‖ * a) := by ring
    _ ≤ ρ := hsmall.trans (min_le_right _ _)

end Ball

end LatticeGauge.LargeField
