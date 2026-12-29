/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeEquations
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionProductTowerLinear
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionLevelAnalytic

/-!
# The constraint of `u′` at the composite `u₁ u′`: the change and its linear part at `0`

T. Bałaban, *Spaces of regular gauge field configurations on a lattice and gauge fixing
conditions*, CMP 99 (1985), 75, Sect. D–E ((1.79), (1.90), (1.113)–(1.121), PDF pp. 90–96), with
T. Bałaban, CMP 98 (1985), 17, §F, (208), (212)–(214). The constraint (1.79) on the levels `j` of
the tower is `Q′(u₁, λ)_j = −i log ((R₀ u′ u₁)‾ʲ ((R₀ u₁)‾ʲ)⁻¹)`, `u′ = e^{iλ}`. The composite
gauge transformation that (1.81) reads is `u₁ u′`; the print writes `u′ u₁`.

* `levelGaugeAverage_mul_expGaugeC`: **the change at `u₁ u′`**: `u₁ e^{iλ} = e^{iλ″} u₁`,
  `λ″ = u₁ λ u₁⁻¹`, so the constraint at the composite `u₁ u′` is the print's constraint at
  `λ″`: `F_read(λ) = F_text(u₁ λ u₁⁻¹)`.
* `exists_norm_fderiv_localLog_levelGaugeAverage_expGaugeC_mul_sub_le`: **the print's order**:
  `F_text` is analytic at `0`, `F_text(0) = 0`, and its derivative at `0` is the linear average
  `Q′` of (212) up to `C α` in the covariant gauge-scaled norm (the linear part `Q′λ` of (213);
  the remainder bound (214) gives the deviation, Sect. E's `Q′(u₁, λ) = Q′λ + C′(λ)`).
* `exists_norm_fderiv_localLog_levelGaugeAverage_mul_expGaugeC_sub_le`: **the order of (1.81)**:
  the same for `F_read`, with the deviation `(C (1 + 2 g) + 2) α`, `g` the gauge gradient of `u₁`:
  the conjugation by `u₁` preserves the values of `λ` and moves its covariant difference by
  `2 g ‖λ‖`, and `‖Q′(u₁ λ u₁⁻¹ − λ)‖ ≤ 2 α ‖λ‖` (`Q′` does not increase the supremum).

These are the inputs `F(0) = 0` and `‖F′(0) − Q′‖ ≤ δ` of the linearising change
`exists_linearizingChange_of_norm_fderiv_sub_le` (Sect. E).

**Weaker than the print, said first.** The uniform norm `max (sup ‖λ‖, η⁻¹ sup ‖D_U λ‖)` of the
whole torus in place of the level-weighted norms `|λ|, |Dλ|_{(−1)}` of (1.102); the background
small through its plaquettes; `u₁` unitary-valued; analyticity at `0` only; existential
constants; for the order of (1.81) the gauge gradient of `u₁` is a hypothesis (in the print it
follows from (1.69) and the regularity of `U′`).
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L : ℕ} [NeZero L]

/-- **The change at the composite `u₁ u′`** (CMP 99a (1.79), (1.81), PDF p. 90): the levels of the
averages of `u₁ e^{iλ}` are those of `e^{iλ″} u₁`, `λ″ = u₁ λ u₁⁻¹`; the constraint read at the
composite `u₁ u′` is the print's constraint `Q′(u₁, λ″)` at `u′ u₁`. -/
theorem levelGaugeAverage_mul_expGaugeC {F : (ι → ℤ) → Finset (List (ι × Bool))} {N : ℕ}
    [NeZero N] (k : ℕ) (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A)
    (u₁ : (ι → ZMod (towerSize L N k)) → Aˣ) (lam : (ι → ZMod (towerSize L N k)) → A) :
    levelGaugeAverage A F L N k U (fun y ↦ u₁ y * expGaugeC lam y) =
      levelGaugeAverage A F L N k U
        (fun y ↦ expGaugeC (fun x ↦ (u₁ x : A) * lam x * (((u₁ x)⁻¹ : Aˣ) : A)) y * u₁ y) :=
  congrArg (levelGaugeAverage A F L N k U) (mul_expGaugeC u₁ lam)

variable (A) in
/-- WEAKER THAN THE PRINT, said first: the uniform covariant gauge-scaled norm of the whole torus
in place of the level-weighted norms of CMP 99a (1.102); the background small through its
plaquettes (`η² b`); `u₁` unitary-valued; analyticity at `0` only; existential constants.

**The constraint in the print's order, at `0`** (CMP 99a (1.79), Sect. E (1.115), PDF pp. 90, 96;
CMP 98 (208), (212)–(214)): for `L ≥ 2` there are `α₀, b₀ > 0` and `C ≥ 0`, depending on `d`, `L`
and the algebra only, such that for every choice of contours, every volume with
`2 ((2 d + 3) L + 1) ≤ L N`, every depth `k` and every spacing `η > 0` with `L^k η ≤ 1`: if the
plaquettes of the unitary field `U` are within `η² b` of `1` (`b ≤ b₀`), `V j` are the averaged
fields of the levels and `u₁` is unitary-valued in the class `Λ_k(U, α)` (`α ≤ α₀`; CMP 98
(166)–(167), CMP 99a (1.73)–(1.74)), then on every level `j` and at every site `x` the function
`F_text(λ) = −i log ((R₀ e^{iλ} u₁)‾ʲ(x) ((R₀ u₁)‾ʲ(x))⁻¹)` is analytic at `0`, vanishes at `0`,
and for every `μ` in the covariant gauge-scaled norm at `U` and `η` (`gaugeScaling`),

  `‖F_text′(0) μ − (Q′_j μ)(x)‖ ≤ C α ‖μ‖`,

`Q′_j = finestGaugeAverageLinear` the linear average of (212). BINDERS: `α₀, b₀, C` before the
contours, the volume, the depth, the fields, `η`, `b`, `α`. -/
theorem exists_norm_fderiv_localLog_levelGaugeAverage_expGaugeC_mul_sub_le (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ b₀ > 0, ∃ C ≥ 0,
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
      ∀ (N : ℕ) [NeZero N] (k : ℕ) (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A)
        (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)
        (u₁ : (ι → ZMod (towerSize L N k)) → Aˣ) (η b α : ℝ) (hη : 0 < η),
        2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → (L : ℝ) ^ k * η ≤ 1 →
        0 ≤ b → b ≤ b₀ → 0 ≤ α → α ≤ α₀ →
        (∀ j : Fin (k + 1), V j = Unitary.toUnits ∘ levelField A L N k U j) →
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ η ^ 2 * b) →
        (∀ x, ((u₁ x : Aˣ) : A) ∈ unitary A) → IsGaugeAverageClass A F L N k U u₁ α η →
        ∀ (j : Fin (k + 1)) (x : ι → ZMod (towerSize L N j)),
          AnalyticAt ℂ (fun lam : (ι → ZMod (towerSize L N k)) → A ↦
            -(I • localLog ℂ A ((levelGaugeAverage A F L N k U
              (fun y ↦ expGaugeC lam y * u₁ y) j x *
              (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A))) 0 ∧
          -(I • localLog ℂ A ((levelGaugeAverage A F L N k U
              (fun y ↦ expGaugeC (0 : (ι → ZMod (towerSize L N k)) → A) y * u₁ y) j x *
              (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A)) = 0 ∧
          ∀ μ : ScaledSup (gaugeScaling (A := A) (Pi.single · 1) U η hη),
            ‖fderiv ℂ (fun lam : (ι → ZMod (towerSize L N k)) → A ↦
                -(I • localLog ℂ A ((levelGaugeAverage A F L N k U
                  (fun y ↦ expGaugeC lam y * u₁ y) j x *
                  (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A))) 0
                (ScaledSup.toFun μ) -
              finestGaugeAverageLinear F L N k V j (ScaledSup.toFun μ) x‖ ≤ C * α * ‖μ‖ := by
  obtain ⟨a₀, ha₀, b₀, hb₀, α₀, hα₀, C, hC, htow⟩ :=
    exists_norm_localLog_levelGaugeAverage_mul_inv_sub_finestGaugeAverageLinear_le (ι := ι) A hL
  obtain ⟨ρ, hρ, hlogan, -⟩ := exists_ball_localLog A
  obtain ⟨re, hre, hlogexp⟩ : ∃ re > 0, ∀ z : A, ‖z‖ < re → localLog ℂ A (exp z) = z := by
    obtain ⟨re, hre, h⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
    exact ⟨re, hre, fun z hz ↦ h z (by rwa [Metric.mem_ball, dist_zero_right])⟩
  have hC0 : (0 : ℝ) ≤ C := hC
  refine ⟨min α₀ (ρ / 2), lt_min hα₀ (by positivity), b₀, hb₀, C * Real.exp 1, by positivity, ?_⟩
  intro F hF N _ k U V u₁ η b α hη hN hσ hb0 hb hα0 hα hV hp hu₁ hcl j x
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hη1 : η ≤ 1 := le_trans (le_mul_of_one_le_left hη.le (one_le_pow₀ hL1)) hσ
  have hαρ : α < ρ := hα.trans_lt ((min_le_right _ _).trans_lt (by linarith))
  -- the value at `0`
  have e0 : (fun y ↦ expGaugeC (0 : (ι → ZMod (towerSize L N k)) → A) y * u₁ y) = u₁ := by
    funext y
    rw [expGauge_zero, Pi.one_apply, one_mul]
  have hq0 : ((levelGaugeAverage A F L N k U
      (fun y ↦ expGaugeC (0 : (ι → ZMod (towerSize L N k)) → A) y * u₁ y) j x *
      (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A) = 1 := by
    rw [e0, mul_inv_cancel, Units.val_one]
  have hΦ0 : -(I • localLog ℂ A ((levelGaugeAverage A F L N k U
      (fun y ↦ expGaugeC (0 : (ι → ZMod (towerSize L N k)) → A) y * u₁ y) j x *
      (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A)) = 0 := by
    rw [hq0, (localLog_spec ℂ A).2.1, smul_zero, neg_zero]
  -- analyticity at `0`
  have hwan (y : ι → ZMod (towerSize L N k)) : AnalyticAt ℂ
      (fun lam : (ι → ZMod (towerSize L N k)) → A ↦ ((expGaugeC lam y * u₁ y : Aˣ) : A)) 0 := by
    simp only [Units.val_mul]
    exact (analyticAt_expGauge (0 : (ι → ZMod (towerSize L N k)) → A) y).mul analyticAt_const
  have hcl0 : IsGaugeAverageClass A F L N k U
      (fun y ↦ expGaugeC (0 : (ι → ZMod (towerSize L N k)) → A) y * u₁ y) α η := by
    rw [e0]
    exact hcl
  have hlev := analyticAt_levelGaugeAverage_of_isGaugeAverageClass hlogan k U
    (fun (lam : (ι → ZMod (towerSize L N k)) → A) y ↦ expGaugeC lam y * u₁ y) 0 α η hα0 hαρ
    hη.le hσ hcl0 hwan j x
  have hq : AnalyticAt ℂ (fun lam : (ι → ZMod (towerSize L N k)) → A ↦
      ((levelGaugeAverage A F L N k U (fun y ↦ expGaugeC lam y * u₁ y) j x *
        (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A)) 0 := by
    simp only [Units.val_mul]
    exact hlev.mul analyticAt_const
  have hΦan : AnalyticAt ℂ (fun lam : (ι → ZMod (towerSize L N k)) → A ↦
      -(I • localLog ℂ A ((levelGaugeAverage A F L N k U (fun y ↦ expGaugeC lam y * u₁ y) j x *
        (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A))) 0 := by
    have h := (AnalyticAt.comp_of_eq (g := localLog ℂ A) (localLog_spec ℂ A).1 hq
      hq0).fun_const_smul (c := I)
    exact h.neg
  refine ⟨hΦan, hΦ0, fun μ ↦ ?_⟩
  -- the derivative at `0`, through the bound (213)–(214) of the tower on the scaled ball
  set Φ : ((ι → ZMod (towerSize L N k)) → A) → A := fun lam ↦
    -(I • localLog ℂ A ((levelGaugeAverage A F L N k U (fun y ↦ expGaugeC lam y * u₁ y) j x *
      (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A)) with hΦ
  set Q := finestGaugeAverageLinear F L N k V j with hQ
  have hΦ0' : Φ 0 = 0 := hΦ0
  set T : ScaledSup (gaugeScaling (A := A) (Pi.single · 1) U η hη) →L[ℂ]
      ((ι → ZMod (towerSize L N k)) → A) := ScaledSup.mkCLM
    { toFun := ScaledSup.toFun, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    (fun a ↦ by
      rw [one_mul]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg a)).2 fun y ↦
        ((GaugeScaledNorm.norm_le_iff (norm_nonneg a)).1 le_rfl).1 y) with hT
  set G' : ((ι → ZMod (towerSize L N k)) → A) →L[ℂ] A := fderiv ℂ Φ 0 -
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι → ZMod (towerSize L N j) ↦ A) x).comp Q
    with hG'
  have hG : HasFDerivAt (fun lam ↦ Φ lam - Q lam x) G' (T 0) := by
    rw [map_zero]
    exact hΦan.differentiableAt.hasFDerivAt.sub
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι → ZMod (towerSize L N j) ↦ A) x).comp
        Q).hasFDerivAt
  have hGT : HasFDerivAt ((fun lam ↦ Φ lam - Q lam x) ∘ T) (G'.comp T) 0 :=
    hG.comp 0 T.hasFDerivAt
  have key : ∀ ν : ScaledSup (gaugeScaling (A := A) (Pi.single · 1) U η hη),
      ‖ν‖ ≤ min (1 / 5) (min (a₀ / Real.exp 1) (re / 2)) →
      ‖Φ (ScaledSup.toFun ν) - Q (ScaledSup.toFun ν) x‖ ≤
        C * Real.exp 1 * (Real.exp 1 * ‖ν‖ + α) * ‖ν‖ := by
    intro ν hν
    have hs0 : 0 ≤ ‖ν‖ := norm_nonneg ν
    have hs5 : 5 * ‖ν‖ ≤ 1 := by
      have h := hν.trans (min_le_left _ _)
      linarith
    have hsa : Real.exp 1 * ‖ν‖ ≤ a₀ := by
      have h := hν.trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [le_div_iff₀ (Real.exp_pos 1)] at h
      linarith
    have hsre : ‖ν‖ < re := by
      have h := hν.trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith
    obtain ⟨hω, hD⟩ := (GaugeScaledNorm.norm_le_iff hs0).1 (le_refl ‖ν‖)
    have hgrad := gaugeGradientLE_expGauge (Pi.single · 1) U hη1 hω hD
    have hexp5 : Real.exp (5 * ‖ν‖) ≤ Real.exp 1 := Real.exp_le_exp.2 hs5
    have hvalb : Real.exp ‖ν‖ - 1 ≤ Real.exp (5 * ‖ν‖) * ‖ν‖ := by
      have h1 := Real.add_one_le_exp (-‖ν‖)
      have h2 : Real.exp (-‖ν‖) * Real.exp ‖ν‖ = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h3 : (-‖ν‖ + 1) * Real.exp ‖ν‖ ≤ 1 :=
        (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq h2
      have h4 : ‖ν‖ * Real.exp ‖ν‖ ≤ ‖ν‖ * Real.exp (5 * ‖ν‖) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hs0
      nlinarith
    have hval := (gaugeValueLE_expGauge hω).mono hvalb
    have ha0 : 0 ≤ Real.exp (5 * ‖ν‖) * ‖ν‖ := by positivity
    have haa : Real.exp (5 * ‖ν‖) * ‖ν‖ ≤ Real.exp 1 * ‖ν‖ :=
      mul_le_mul_of_nonneg_right hexp5 hs0
    have h := htow F hF N k U V (expGaugeC (ScaledSup.toFun ν)) u₁ η
      (Real.exp (5 * ‖ν‖) * ‖ν‖) b α hN hη hσ ha0 (haa.trans hsa) hb0 hb hα0
      (hα.trans (min_le_left _ _)) hV hp hgrad hval hu₁ hcl j x
    have hgen : (fun y ↦ -(I • localLog ℂ A (expGaugeC (ScaledSup.toFun ν) y : A))) =
        ScaledSup.toFun ν := by
      funext y
      have hy : ‖I • ScaledSup.toFun ν y‖ < re := by
        rw [norm_I_smul]
        exact (hω y).trans_lt hsre
      rw [expGaugeC, coe_expUnit, hlogexp _ hy, smul_smul, I_mul_I, neg_one_smul, neg_neg]
    rw [hgen] at h
    have hpow : (L : ℝ) ^ (k - (j : ℕ)) * η ≤ 1 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (Nat.sub_le k j)) hη.le).trans hσ
    calc ‖Φ (ScaledSup.toFun ν) - Q (ScaledSup.toFun ν) x‖ ≤
        C * (Real.exp (5 * ‖ν‖) * ‖ν‖) * (Real.exp (5 * ‖ν‖) * ‖ν‖ + α) *
          ((L : ℝ) ^ (k - (j : ℕ)) * η) := h
      _ ≤ C * (Real.exp (5 * ‖ν‖) * ‖ν‖) * (Real.exp (5 * ‖ν‖) * ‖ν‖ + α) * 1 :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ C * (Real.exp 1 * ‖ν‖) * (Real.exp 1 * ‖ν‖ + α) * 1 := by gcongr
      _ = C * Real.exp 1 * (Real.exp 1 * ‖ν‖ + α) * ‖ν‖ := by ring
  have hnorm : ‖G'.comp T‖ ≤ C * Real.exp 1 * α := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set r : ℝ := min (min (1 / 5) (min (a₀ / Real.exp 1) (re / 2)))
      (ε / (C * Real.exp 1 * Real.exp 1 + 1)) with hr
    have hr0 : 0 < r :=
      lt_min (lt_min (by norm_num) (lt_min (by positivity) (by positivity))) (by positivity)
    have hlip : ‖G'.comp T‖ ≤ C * Real.exp 1 * (Real.exp 1 * r + α) := by
      refine hGT.le_of_lip' (by positivity) ?_
      filter_upwards [Metric.closedBall_mem_nhds
        (0 : ScaledSup (gaugeScaling (A := A) (Pi.single · 1) U η hη)) hr0] with ν hν
      rw [mem_closedBall_zero_iff] at hν
      have hk := key ν (hν.trans (min_le_left _ _))
      have hf0 : ((fun lam ↦ Φ lam - Q lam x) ∘ T) 0 = 0 := by
        simp only [Function.comp_apply, map_zero, Pi.zero_apply, sub_zero]
        exact hΦ0'
      rw [hf0, sub_zero, sub_zero]
      calc ‖((fun lam ↦ Φ lam - Q lam x) ∘ T) ν‖ =
          ‖Φ (ScaledSup.toFun ν) - Q (ScaledSup.toFun ν) x‖ := rfl
        _ ≤ C * Real.exp 1 * (Real.exp 1 * ‖ν‖ + α) * ‖ν‖ := hk
        _ ≤ C * Real.exp 1 * (Real.exp 1 * r + α) * ‖ν‖ := by gcongr
    have hrε : r ≤ ε / (C * Real.exp 1 * Real.exp 1 + 1) := min_le_right _ _
    have hK : 0 ≤ C * Real.exp 1 * Real.exp 1 := by positivity
    rw [le_div_iff₀ (by positivity)] at hrε
    calc ‖G'.comp T‖ ≤ C * Real.exp 1 * (Real.exp 1 * r + α) := hlip
      _ = C * Real.exp 1 * α + C * Real.exp 1 * Real.exp 1 * r := by ring
      _ ≤ C * Real.exp 1 * α + ε := by nlinarith
  calc ‖fderiv ℂ Φ 0 (ScaledSup.toFun μ) - Q (ScaledSup.toFun μ) x‖ = ‖(G'.comp T) μ‖ := rfl
    _ ≤ ‖G'.comp T‖ * ‖μ‖ := (G'.comp T).le_opNorm μ
    _ ≤ C * Real.exp 1 * α * ‖μ‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg μ)

variable (A) in
/-- WEAKER THAN THE PRINT, said first: as in the print's order
(`exists_norm_fderiv_localLog_levelGaugeAverage_expGaugeC_mul_sub_le`); moreover the gauge
gradient of `u₁` at most `η g` at `U` is a hypothesis (in the print it follows from (1.69) and the
regularity of `U′`).

**The constraint in the order of (1.81), at `0`** (CMP 99a (1.79), (1.81), Sect. E, PDF pp. 90,
96): with the constants of the print's order, if moreover `u₁` has gauge gradient at most `η g`
at `U`, the constraint `F_read(λ) = −i log ((R₀ u₁ e^{iλ})‾ʲ(x) ((R₀ u₁)‾ʲ(x))⁻¹)` at the
composite `u₁ u′` that (1.81) reads is analytic at `0`, vanishes at `0`, and for every `μ`

  `‖F_read′(0) μ − (Q′_j μ)(x)‖ ≤ (C (1 + 2 g) + 2) α ‖μ‖`.

Here `F_read = F_text ∘ Ad_{u₁}` (`levelGaugeAverage_mul_expGaugeC`); `Ad_{u₁}` preserves the
values of `λ` and moves its covariant difference by at most `2 η g ‖λ‖`
(`norm_covariantDiffC_conj_le`), and `‖Q′(u₁ λ u₁⁻¹ − λ)‖ ≤ 2 α sup ‖λ‖`
(`norm_finestGaugeAverageLinear_apply_le`, `u₁` within `α` of `1`). BINDERS: `α₀, b₀, C` before
the contours, the volume, the depth, the fields, `η`, `b`, `α`, `g`. -/
theorem exists_norm_fderiv_localLog_levelGaugeAverage_mul_expGaugeC_sub_le (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ b₀ > 0, ∃ C ≥ 0,
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
      ∀ (N : ℕ) [NeZero N] (k : ℕ) (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A)
        (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)
        (u₁ : (ι → ZMod (towerSize L N k)) → Aˣ) (η b α g : ℝ) (hη : 0 < η),
        2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → (L : ℝ) ^ k * η ≤ 1 →
        0 ≤ b → b ≤ b₀ → 0 ≤ α → α ≤ α₀ → 0 ≤ g →
        (∀ j : Fin (k + 1), V j = Unitary.toUnits ∘ levelField A L N k U j) →
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ η ^ 2 * b) →
        (∀ x, ((u₁ x : Aˣ) : A) ∈ unitary A) → IsGaugeAverageClass A F L N k U u₁ α η →
        GaugeGradientLE (Pi.single · 1) (Unitary.toUnits ∘ U) u₁ (η * g) →
        ∀ (j : Fin (k + 1)) (x : ι → ZMod (towerSize L N j)),
          AnalyticAt ℂ (fun lam : (ι → ZMod (towerSize L N k)) → A ↦
            -(I • localLog ℂ A ((levelGaugeAverage A F L N k U
              (fun y ↦ u₁ y * expGaugeC lam y) j x *
              (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A))) 0 ∧
          -(I • localLog ℂ A ((levelGaugeAverage A F L N k U
              (fun y ↦ u₁ y * expGaugeC (0 : (ι → ZMod (towerSize L N k)) → A) y) j x *
              (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A)) = 0 ∧
          ∀ μ : ScaledSup (gaugeScaling (A := A) (Pi.single · 1) U η hη),
            ‖fderiv ℂ (fun lam : (ι → ZMod (towerSize L N k)) → A ↦
                -(I • localLog ℂ A ((levelGaugeAverage A F L N k U
                  (fun y ↦ u₁ y * expGaugeC lam y) j x *
                  (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A))) 0
                (ScaledSup.toFun μ) -
              finestGaugeAverageLinear F L N k V j (ScaledSup.toFun μ) x‖ ≤
            (C * (1 + 2 * g) + 2) * α * ‖μ‖ := by
  obtain ⟨α₀, hα₀, b₀, hb₀, C, hC, htext⟩ :=
    exists_norm_fderiv_localLog_levelGaugeAverage_expGaugeC_mul_sub_le (ι := ι) A hL
  refine ⟨α₀, hα₀, b₀, hb₀, C, hC, ?_⟩
  intro F hF N _ k U V u₁ η b α g hη hN hσ hb0 hb hα0 hα hg0 hV hp hu₁ hcl hgrad j x
  obtain ⟨hΦan, -, hder⟩ :=
    htext F hF N k U V u₁ η b α hη hN hσ hb0 hb hα0 hα hV hp hu₁ hcl j x
  have hC0 : (0 : ℝ) ≤ C := hC
  have hu (y : ι → ZMod (towerSize L N k)) :
      ‖((u₁ y : Aˣ) : A)‖ ≤ 1 ∧ ‖(((u₁ y)⁻¹ : Aˣ) : A)‖ ≤ 1 := by
    have hinv : (((u₁ y)⁻¹ : Aˣ) : A) = star ((u₁ y : Aˣ) : A) :=
      Units.inv_eq_of_mul_eq_one_right (Unitary.mul_star_self_of_mem (hu₁ y))
    refine ⟨norm_coe_unitary_le_one ⟨_, hu₁ y⟩, ?_⟩
    rw [hinv, norm_star]
    exact norm_coe_unitary_le_one ⟨_, hu₁ y⟩
  -- the conjugation by `u₁`
  set Ad : ((ι → ZMod (towerSize L N k)) → A) →L[ℂ] ((ι → ZMod (towerSize L N k)) → A) :=
    ContinuousLinearMap.pi fun y ↦
      (ContinuousLinearMap.mulLeftRight ℂ A ((u₁ y : Aˣ) : A) (((u₁ y)⁻¹ : Aˣ) : A)).comp
        (ContinuousLinearMap.proj y) with hAd
  have hAdapp (lam : (ι → ZMod (towerSize L N k)) → A) :
      Ad lam = fun y ↦ (u₁ y : A) * lam y * (((u₁ y)⁻¹ : Aˣ) : A) := by
    funext y
    simp only [hAd, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.mulLeftRight_apply]
  set Φt : ((ι → ZMod (towerSize L N k)) → A) → A := fun lam ↦
    -(I • localLog ℂ A ((levelGaugeAverage A F L N k U (fun y ↦ expGaugeC lam y * u₁ y) j x *
      (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A)) with hΦt
  have hcomp : (fun lam : (ι → ZMod (towerSize L N k)) → A ↦
      -(I • localLog ℂ A ((levelGaugeAverage A F L N k U (fun y ↦ u₁ y * expGaugeC lam y) j x *
        (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A))) = Φt ∘ Ad := by
    funext lam
    rw [Function.comp_apply, levelGaugeAverage_mul_expGaugeC, ← hAdapp lam]
  have e0 : (fun y ↦ u₁ y * expGaugeC (0 : (ι → ZMod (towerSize L N k)) → A) y) = u₁ := by
    funext y
    rw [expGauge_zero, Pi.one_apply, mul_one]
  have hAd0 : Ad 0 = 0 := map_zero Ad
  have hΦtAd : HasFDerivAt Φt (fderiv ℂ Φt 0) (Ad 0) := by
    rw [hAd0]
    exact hΦan.differentiableAt.hasFDerivAt
  have hderiv : HasFDerivAt (Φt ∘ Ad) ((fderiv ℂ Φt 0).comp Ad) 0 :=
    hΦtAd.comp 0 Ad.hasFDerivAt
  have han : AnalyticAt ℂ (Φt ∘ Ad) 0 := by
    have h : AnalyticAt ℂ Φt (Ad 0) := by
      rw [hAd0]
      exact hΦan
    exact h.comp (Ad.analyticAt 0)
  rw [hcomp]
  refine ⟨han, ?_, fun μ ↦ ?_⟩
  · rw [e0, mul_inv_cancel, Units.val_one, (localLog_spec ℂ A).2.1, smul_zero, neg_zero]
  rw [hderiv.fderiv]
  set Q := finestGaugeAverageLinear F L N k V j with hQ
  set μ'' : ScaledSup (gaugeScaling (A := A) (Pi.single · 1) U η hη) :=
    ScaledSup.ofFun (gaugeScaling (A := A) (Pi.single · 1) U η hη) (Ad (ScaledSup.toFun μ))
    with hμ''
  have hμn : ‖μ''‖ ≤ (1 + 2 * g) * ‖μ‖ := by
    have hs0 : 0 ≤ ‖μ‖ := norm_nonneg μ
    obtain ⟨hω, hD⟩ := (GaugeScaledNorm.norm_le_iff hs0).1 (le_refl ‖μ‖)
    refine (GaugeScaledNorm.norm_le_iff (by positivity)).2 ⟨fun y ↦ ?_, fun l ↦ ?_⟩
    · simp only [hμ'', ScaledSup.toFun_ofFun, hAdapp]
      rw [norm_units_conj_eq (hu y)]
      nlinarith [hω y]
    · simp only [hμ'', ScaledSup.toFun_ofFun, hAdapp]
      refine (norm_covariantDiffC_conj_le (Pi.single · 1) U (ScaledSup.toFun μ) hu hgrad
        l).trans ?_
      have h1 := hD l
      have h2 := hω (l.target (Pi.single · 1))
      have h3 : 0 ≤ η * g := mul_nonneg hη.le hg0
      nlinarith
  have hsub : ∀ y, ‖(Ad (ScaledSup.toFun μ) - ScaledSup.toFun μ) y‖ ≤ 2 * α * ‖μ‖ := by
    intro y
    have hv := hcl.values (Fin.last k) y
    rw [levelGaugeAverage_last] at hv
    have hω := ((GaugeScaledNorm.norm_le_iff (norm_nonneg μ)).1 (le_refl ‖μ‖)).1 y
    simp only [Pi.sub_apply, hAdapp]
    generalize ScaledSup.toFun μ y = a at hω ⊢
    have e : (u₁ y : A) * a * (((u₁ y)⁻¹ : Aˣ) : A) - a =
        ((u₁ y : A) - 1) * a * (((u₁ y)⁻¹ : Aˣ) : A) + a * ((((u₁ y)⁻¹ : Aˣ) : A) - 1) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one]
      abel
    rw [e]
    calc _ ≤ ‖((u₁ y : A) - 1) * a * (((u₁ y)⁻¹ : Aˣ) : A)‖ +
          ‖a * ((((u₁ y)⁻¹ : Aˣ) : A) - 1)‖ := norm_add_le _ _
      _ ≤ ‖(u₁ y : A) - 1‖ * ‖a‖ * ‖(((u₁ y)⁻¹ : Aˣ) : A)‖ +
          ‖a‖ * ‖(((u₁ y)⁻¹ : Aˣ) : A) - 1‖ :=
          add_le_add ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (norm_mul_le _ _)
      _ ≤ α * ‖μ‖ * 1 + ‖μ‖ * α :=
          add_le_add (mul_le_mul (mul_le_mul hv.1 hω (norm_nonneg _) hα0) (hu y).2
            (norm_nonneg _) (mul_nonneg hα0 (norm_nonneg μ)))
            (mul_le_mul hω hv.2 (norm_nonneg _) (norm_nonneg μ))
      _ = 2 * α * ‖μ‖ := by ring
  have hVu : ∀ i, i ≤ k → ∀ l, ((V i l : Aˣ) : A) ∈ unitary A := by
    intro i hi l
    have h : V i = Unitary.toUnits ∘ levelField A L N k U ⟨i, Nat.lt_succ_of_le hi⟩ :=
      hV ⟨i, Nat.lt_succ_of_le hi⟩
    rw [h, Function.comp_apply, Unitary.val_toUnits_apply]
    exact (levelField A L N k U ⟨i, Nat.lt_succ_of_le hi⟩ l).prop
  have hQsub :=
    norm_finestGaugeAverageLinear_apply_le hF hVu (Nat.lt_succ_iff.1 j.is_lt) hsub x
  have e : ((fderiv ℂ Φt 0).comp Ad) (ScaledSup.toFun μ) - Q (ScaledSup.toFun μ) x =
      (fderiv ℂ Φt 0 (ScaledSup.toFun μ'') - Q (ScaledSup.toFun μ'') x) +
        Q (Ad (ScaledSup.toFun μ) - ScaledSup.toFun μ) x := by
    rw [map_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply, hμ'', ScaledSup.toFun_ofFun]
    abel
  rw [e]
  calc _ ≤ C * α * ‖μ''‖ + 2 * α * ‖μ‖ :=
        (norm_add_le _ _).trans (add_le_add (hder μ'') hQsub)
    _ ≤ C * α * ((1 + 2 * g) * ‖μ‖) + 2 * α * ‖μ‖ := by gcongr
    _ = (C * (1 + 2 * g) + 2) * α * ‖μ‖ := by ring

end LatticeGauge
