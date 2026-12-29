/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Covariant

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionTower
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpLipschitz
public import GibbsMeasure.Mathlib.Analysis.Analytic.LineRemainder

/-!
# The logarithm of the averages of gauge transformations: linear part and remainder

T. Bałaban, CMP 98 (1985), Section F, (208)–(214) for `u₁ = 1`: on the tower of tori
`(ℤ/L^k N)^ι → ⋯ → (ℤ/N)^ι` at a unitary background `U` with small plaquettes, the logarithm of
the `k`-step average of the gauge transformation `exp (i ω)`,

  `Q′_k(ω) = -i log ũ^k(exp (i ω))` (`gaugeTowerLog`, CMP 98 (208)),

is analytic in `ω` on a ball of the **covariant gauge-scaled norm**
`‖ω‖ = max (sup ‖ω‖, η⁻¹ sup ‖D_U ω‖)` (`gaugeScaling`, `covariantDiffC`:
`(D_U ω)(l) = U(l) ω(l₊) U(l)⋆ - ω(l₋)`, CMP 98 (207)), its linear part at `0` is the iterated
linear average `Q′_k(U) = q(Ū^{(1)}) ∘ ⋯ ∘ q(U)` (`iterGaugeAverageLinear`,
`hasFDerivAt_gaugeTowerLog_zero`, CMP 98 (212)–(213)), and the remainder carries the coarse
spacing:

  `‖Q′_k(ω₀ + μ) - Q′_k(ω₀) - DQ′_k(ω₀) μ‖ ≤ C L^k η ‖μ‖²`

(`exists_gaugeTowerLog_remainder`, CMP 98 (214) at every centre `ω₀` of the ball, with
`‖DQ′_k(ω₀) μ‖ ≤ C ‖μ‖`), `C`, the radius and the plaquette bound depending on `d`, `L` and the
algebra only, uniformly in `k`, the volume, the spacing `η` with `L^k η ≤ 1` and the background.

**Proof.** The gauge transformation `exp (i ω)` of the ball has gauge gradient `≤ e^{5 r} r η`
and values `≤ e^r - 1` (`gaugeGradientLE_expGauge`, `gaugeValueLE_expGauge`, from the Lipschitz
bound of the exponential `NormedSpace.norm_exp_sub_exp_le`), so the tower of averages applies
(`exists_iterGaugeTransformAverage_le`): `Q′_k` is analytic on the ball and the drift bound
`‖v(c_k z)⁻¹ ũ^k(z) - 1‖ ≤ e^{κ_d a₀ S} - 1` gives, through the Lipschitz bound of the logarithm,
`‖Q′_k(ω)(z) - ω(c_k z)‖ ≤ M L^k η` (`S ≤ L^k η / (L - 1)`). Cauchy's estimates along the
complex line through `ω₀` in the direction `μ` (`norm_sub_sub_fderiv_line_le`) applied to
`ω ↦ Q′_k(ω) - ω ∘ c_k`, whose second-order part is that of `Q′_k`, give the remainder with the
factor `L^k η`.
-/

@[expose] public section

open Complex Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-! ### The covariant gauge-scaled norm -/

section Norm

variable {X : Type*} [AddCommGroup X] (e : ι → X) (U : LatticeLink X ι → unitary A)

/-- **The covariant difference** of a gauge transformation generator `ω` at the background `U`
(CMP 98 (165), (207)): `(D_U ω)(l) = U(l) ω(l₊) U(l)⋆ - ω(l₋)`, as a `ℂ`-linear map. -/
noncomputable def covariantDiffC : (X → A) →ₗ[ℂ] (LatticeLink X ι → A) where
  toFun ω l := CubicalCochain.covariantFwdDiff (e l.dir)
    (fun x ↦ (Unitary.conjStarAlgAut ℂ A (U ⟨x, l.dir⟩)).toAlgEquiv.toLinearEquiv) ω l.site
  map_add' ω ω' := by
    funext l
    exact congrFun (map_add (CubicalCochain.covariantFwdDiff (e l.dir)
      (fun x ↦ (Unitary.conjStarAlgAut ℂ A (U ⟨x, l.dir⟩)).toAlgEquiv.toLinearEquiv)) ω ω')
      l.site
  map_smul' c ω := by
    funext l
    change (U l : A) * (c • ω (l.target e)) * star (U l : A) - c • ω l.site =
      c • ((U l : A) * ω (l.target e) * star (U l : A) - ω l.site)
    simp only [mul_smul_comm, smul_mul_assoc, smul_sub]

theorem covariantDiffC_apply (ω : X → A) (l : LatticeLink X ι) :
    covariantDiffC e U ω l = (U l : A) * ω (l.target e) * star (U l : A) - ω l.site :=
  rfl

/-- **The covariant gauge-scaled norm** at the background `U` and spacing `η` (CMP 98 (207)):
`‖ω‖ = max (sup_x ‖ω(x)‖, η⁻¹ sup_l ‖(D_U ω)(l)‖)`. -/
noncomputable def gaugeScaling (η : ℝ) (hη : 0 < η) : ScaledSupData ℂ X (LatticeLink X ι) A where
  weight _ := 1
  weight_pos _ := one_pos
  derWeight _ := η⁻¹
  derWeight_nonneg _ := (inv_pos.2 hη).le
  der := covariantDiffC e U

namespace GaugeScaledNorm

variable [Fintype X] [Fintype ι] {e} {U} {η : ℝ} {hη : 0 < η}

/-- **The covariant gauge-scaled norm is at most `r`** iff `‖ω(x)‖ ≤ r` and
`‖(D_U ω)(l)‖ ≤ r η`. -/
theorem norm_le_iff {ω : ScaledSup (gaugeScaling (A := A) e U η hη)} {r : ℝ} (hr : 0 ≤ r) :
    ‖ω‖ ≤ r ↔ (∀ x, ‖ScaledSup.toFun ω x‖ ≤ r) ∧
      ∀ l, ‖covariantDiffC e U (ScaledSup.toFun ω) l‖ ≤ r * η := by
  rw [ScaledSup.norm_le_iff hr]
  refine and_congr (forall_congr' fun x ↦ ?_) (forall_congr' fun l ↦ ?_)
  · change 1 * _ ≤ r ↔ _
    rw [one_mul]
  · change η⁻¹ * ‖covariantDiffC e U _ l‖ ≤ r ↔ _
    rw [inv_mul_le_iff₀ hη, mul_comm]

end GaugeScaledNorm

end Norm

/-! ### The exponential gauge transformation -/

section Exp

variable {X : Type*}

/-- **The gauge transformation `exp (i ω)`** of a generator `ω` with values in `A`. -/
noncomputable def expGaugeC (ω : X → A) : X → Aˣ :=
  fun x ↦ expUnit (I • ω x)

theorem norm_I_smul (a : A) : ‖I • a‖ = ‖a‖ := by
  rw [norm_smul, norm_I, one_mul]

@[simp]
theorem expGauge_zero : expGaugeC (0 : X → A) = 1 := by
  funext x
  simp [expGaugeC]

/-- **The values of `exp (i ω)`**: within `e^r - 1` of `1`, with the inverses, for `‖ω‖ ≤ r`. -/
theorem gaugeValueLE_expGauge {ω : X → A} {r : ℝ} (hω : ∀ x, ‖ω x‖ ≤ r) :
    GaugeValueLE (expGaugeC ω) (Real.exp r - 1) := fun x ↦ by
  have h := norm_exp_sub_one_le (I • ω x)
  have h' := norm_exp_sub_one_le (-(I • ω x))
  rw [norm_neg, norm_I_smul] at h'
  rw [norm_I_smul] at h
  refine ⟨?_, ?_⟩
  · rw [expGaugeC, coe_expUnit]
    exact h.trans (by gcongr; exact hω x)
  · rw [expGaugeC, coe_expUnit_inv]
    exact h'.trans (by gcongr; exact hω x)

/-- `‖exp (-a) exp (a + b) - 1‖ ≤ e^{2 ‖a‖ + ‖b‖} ‖b‖`. -/
theorem norm_exp_neg_mul_exp_add_sub_one_le (a b : A) :
    ‖exp (-a) * exp (a + b) - 1‖ ≤ Real.exp (2 * ‖a‖ + ‖b‖) * ‖b‖ := by
  have e : exp (-a) * exp (a + b) - 1 = exp (-a) * (exp (a + b) - exp a) := by
    rw [mul_sub, exp_neg_mul_exp_cstar]
  rw [e]
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have h₁ := norm_exp_le_exp_norm norm_one_le_one (-a)
  have h₂ := norm_exp_sub_exp_le a (a + b)
  rw [norm_neg] at h₁
  rw [add_sub_cancel_left] at h₂
  have hmax : max ‖a‖ ‖a + b‖ ≤ ‖a‖ + ‖b‖ :=
    max_le (by linarith [norm_nonneg b]) (norm_add_le _ _)
  calc ‖exp (-a) * (exp (a + b) - exp a)‖ ≤ ‖exp (-a)‖ * ‖exp (a + b) - exp a‖ := norm_mul_le _ _
    _ ≤ Real.exp ‖a‖ * (Real.exp (‖a‖ + ‖b‖) * ‖b‖) :=
        mul_le_mul h₁ (h₂.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hmax)
          (norm_nonneg _))) (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (2 * ‖a‖ + ‖b‖) * ‖b‖ := by
        rw [← mul_assoc, ← Real.exp_add]; ring_nf

variable [AddCommGroup X]

/-- `U exp (i ω(x')) U⋆ = exp (i (ω(x) + D_U ω(l)))` on the link `l = (x, μ)`. -/
theorem coe_toUnits_mul_expGauge_mul_inv (e : ι → X) (U : LatticeLink X ι → unitary A)
    (ω : X → A) (l : LatticeLink X ι) :
    ((Unitary.toUnits (U l) * expGaugeC ω (l.target e) * (Unitary.toUnits (U l))⁻¹ : Aˣ) : A) =
      exp (I • (ω l.site + covariantDiffC e U ω l)) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [covariantDiffC_apply, add_sub_cancel, Units.val_mul, Units.val_mul, expGaugeC, coe_expUnit,
    ← exp_units_conj, Unitary.val_toUnits_apply, Unitary.val_inv_toUnits_apply, mul_smul_comm,
    smul_mul_assoc, ← Unitary.star_eq_inv, Unitary.coe_star]

/-- **The gauge gradient of `exp (i ω)`**: at most `e^{5 r} r η` in both forms, for `‖ω‖ ≤ r`,
`‖D_U ω‖ ≤ r η` and `η ≤ 1`. -/
theorem gaugeGradientLE_expGauge (e : ι → X) (U : LatticeLink X ι → unitary A) {ω : X → A}
    {r η : ℝ} (hη1 : η ≤ 1) (hω : ∀ x, ‖ω x‖ ≤ r)
    (hD : ∀ l, ‖covariantDiffC e U ω l‖ ≤ r * η) :
    GaugeGradientLE e (Unitary.toUnits ∘ U) (expGaugeC ω) (η * (Real.exp (5 * r) * r)) := by
  intro l
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hω l.site)
  set a : A := I • ω l.site
  set b : A := I • covariantDiffC e U ω l
  have ha : ‖a‖ ≤ r := by rw [norm_I_smul]; exact hω _
  have hb : ‖b‖ ≤ r * η := by rw [norm_I_smul]; exact hD l
  have hb1 : ‖b‖ ≤ r := hb.trans (by nlinarith)
  have hu : Unitary.toUnits (U l) * expGaugeC ω (l.target e) * (Unitary.toUnits (U l))⁻¹ =
      expUnit (a + b) := by
    refine Units.ext ?_
    rw [coe_toUnits_mul_expGauge_mul_inv, coe_expUnit, smul_add]
  have hv : expGaugeC ω l.site = expUnit a := rfl
  have hbound (c d : A) (hc : ‖c‖ ≤ 2 * r) (hd : ‖d‖ ≤ r * η) :
      Real.exp (2 * ‖c‖ + ‖d‖) * ‖d‖ ≤ η * (Real.exp (5 * r) * r) := by
    have hd1 : ‖d‖ ≤ r := hd.trans (by nlinarith)
    have h₁ : Real.exp (2 * ‖c‖ + ‖d‖) ≤ Real.exp (5 * r) := Real.exp_le_exp.2 (by linarith)
    calc Real.exp (2 * ‖c‖ + ‖d‖) * ‖d‖ ≤ Real.exp (5 * r) * (r * η) :=
          mul_le_mul h₁ hd (norm_nonneg _) (Real.exp_pos _).le
      _ = η * (Real.exp (5 * r) * r) := by ring
  constructor
  · have e1 : ((expGaugeC ω l.site)⁻¹ * (Unitary.toUnits ∘ U) l * expGaugeC ω (l.target e) *
        ((Unitary.toUnits ∘ U) l)⁻¹ : Aˣ) = (expUnit a)⁻¹ * expUnit (a + b) := by
      rw [← hu, ← hv]
      simp only [Function.comp_apply, mul_assoc]
    rw [e1, Units.val_mul, coe_expUnit_inv, coe_expUnit]
    exact (norm_exp_neg_mul_exp_add_sub_one_le a b).trans (hbound a b (by linarith) hb)
  · have e2 : ((Unitary.toUnits ∘ U) l * (expGaugeC ω (l.target e))⁻¹ *
        ((Unitary.toUnits ∘ U) l)⁻¹ * expGaugeC ω l.site : Aˣ) =
        (expUnit (a + b))⁻¹ * expUnit ((a + b) + -b) := by
      rw [add_neg_cancel_right, ← hv, ← hu]
      simp only [Function.comp_apply, mul_inv_rev, inv_inv, mul_assoc]
    rw [e2, Units.val_mul, coe_expUnit_inv, coe_expUnit]
    have hab : ‖a + b‖ ≤ 2 * r := (norm_add_le _ _).trans (by linarith)
    refine (norm_exp_neg_mul_exp_add_sub_one_le (a + b) (-b)).trans ?_
    rw [norm_neg]
    exact hbound (a + b) b hab hb

end Exp

/-! ### The linear part of the tower -/

section Linear

variable [Fintype ι] [LinearOrder ι] {F : (ι → ℤ) → Finset (List (ι × Bool))} {L N : ℕ}
  [NeZero L] [NeZero N]

variable (A F L N) in
/-- **The linear average of gauge transformations along the tower** (CMP 98 (212)):
`Q′_k(U) = Q′_{k-1}(Ū) ∘ q(U)`, `q = gaugeAverageLinear` at the finest level, `Ū` the averaged
field. -/
noncomputable def iterGaugeAverageLinear :
    (k : ℕ) → (LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A) →
      (((ι → ZMod (towerSize L N k)) → A) →L[ℂ] ((ι → ZMod N) → A))
  | 0 => fun _ ↦ ContinuousLinearMap.id ℂ _
  | k + 1 => fun U ↦ (iterGaugeAverageLinear k (torusBlockAverageMap L (towerSize L N k) U)).comp
      (gaugeAverageLinear F L (towerSize L N k) (Unitary.toUnits ∘ U))

/-- **The derivative of the tower at the trivial gauge transformation** (CMP 98 (212)): if
`w_{e₀} = 1` and `e ↦ w_e` has derivative `D` at `e₀`, then the `k`-step average has derivative
`Q′_k(U) D`. -/
theorem hasFDerivAt_iterGaugeTransformAverage_of_eq_one (hF : IsContourChoice F)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (k : ℕ) :
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A)
      (w : E → (ι → ZMod (towerSize L N k)) → Aˣ) (e₀ : E), w e₀ = 1 →
      ∀ D : E →L[ℂ] ((ι → ZMod (towerSize L N k)) → A),
      HasFDerivAt (fun e x ↦ (w e x : A)) D e₀ →
      HasFDerivAt (fun e z ↦ (iterGaugeTransformAverage A F L N k U (w e) z : A))
        ((iterGaugeAverageLinear A F L N k U).comp D) e₀ := by
  induction k with
  | zero =>
    intro U w e₀ _ D hw
    exact hw
  | succ k ih =>
    intro U w e₀ hw1 D hw
    have h₁ := hasFDerivAt_gaugeTransformAverage_of_eq_one (F := F) hF (Unitary.toUnits ∘ U) hw1 hw
    have h₂ := ih (torusBlockAverageMap L (towerSize L N k) U)
      (fun e ↦ gaugeTransformAverage F L (towerSize L N k) (Unitary.toUnits ∘ U) (w e)) e₀
      (by rw [hw1]; exact gaugeTransformAverage_one _) _ h₁
    exact h₂

end Linear

/-! ### The logarithm of the tower -/

section Log

variable [Fintype ι] [LinearOrder ι] {F : (ι → ℤ) → Finset (List (ι × Bool))} {L N : ℕ}
  [NeZero L] [NeZero N]

variable (A F L N) in
/-- **The logarithm of the `k`-step average of `exp (i ω)`** (CMP 98 (208)):
`Q′_k(ω)(z) = -i log ũ^k(exp (i ω))(z)`, with the analytic local logarithm. -/
noncomputable def gaugeTowerLog (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A)
    (ω : (ι → ZMod (towerSize L N k)) → A) : (ι → ZMod N) → A :=
  fun z ↦ -(I • localLog ℂ A (iterGaugeTransformAverage A F L N k U (expGaugeC ω) z : A))

theorem hasFDerivAt_expGauge_zero {X : Type*} [Fintype X] :
    HasFDerivAt (fun (ω : X → A) x ↦ (expGaugeC ω x : A)) (I • ContinuousLinearMap.id ℂ (X → A))
      0 := by
  refine hasFDerivAt_pi'' fun x ↦ ?_
  have h₁ : HasFDerivAt (fun ω : X → A ↦ I • ω x) (I • ContinuousLinearMap.proj x) 0 :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : X ↦ A) x).hasFDerivAt.const_smul I
  have h₂ : HasFDerivAt NormedSpace.exp (1 : A →L[ℂ] A) ((fun ω : X → A ↦ I • ω x) 0) := by
    simpa using hasFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := A)
  refine (h₂.comp 0 h₁).congr_fderiv ?_
  ext ω
  simp

/-- **The average of the trivial gauge transformation along the tower is trivial.** -/
@[simp]
theorem iterGaugeTransformAverage_one (k : ℕ) :
    ∀ U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A,
      iterGaugeTransformAverage A F L N k U 1 = 1 := by
  induction k with
  | zero => intro U; rfl
  | succ k ih =>
    intro U
    rw [iterGaugeTransformAverage_succ]
    have h : gaugeTransformAverage F L (towerSize L N k) (Unitary.toUnits ∘ U)
        (1 : (ι → ZMod (towerSize L N (k + 1))) → Aˣ) = 1 := gaugeTransformAverage_one _
    rw [h, ih]

/-- **The linear part of the logarithm of the tower is `Q′_k(U)`** (CMP 98 (213)):
`DQ′_k(0) = Q′_k(U)`. -/
theorem hasFDerivAt_gaugeTowerLog_zero (hF : IsContourChoice F) (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A) :
    HasFDerivAt (gaugeTowerLog A F L N k U) (iterGaugeAverageLinear A F L N k U) 0 := by
  have hΦ := hasFDerivAt_iterGaugeTransformAverage_of_eq_one (F := F) (L := L) (N := N) hF k U
    expGaugeC 0 expGauge_zero _ hasFDerivAt_expGauge_zero
  refine hasFDerivAt_pi'' fun z ↦ ?_
  have hz := hasFDerivAt_pi'.1 hΦ z
  have hlog : HasFDerivAt (localLog ℂ A) (ContinuousLinearMap.id ℂ A)
      ((iterGaugeTransformAverage A F L N k U (expGaugeC 0) z : Aˣ) : A) := by
    rw [expGauge_zero, iterGaugeTransformAverage_one]
    exact (localLog_spec ℂ A).2.2.1
  have h := ((hlog.comp 0 hz).const_smul I).neg
  refine h.congr_fderiv ?_
  ext ω
  simp only [ContinuousLinearMap.comp_apply, neg_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.proj_apply, map_smul, smul_smul, I_mul_I,
    neg_one_smul, neg_neg]

end Log


/-! ### The remainder -/

section Remainder

/-- **The logarithm is Lipschitz near `1`**: `‖log a - log b‖ ≤ (4 / ρ) ‖a - b‖` for
`‖a - 1‖, ‖b - 1‖ ≤ ρ / 2`, if `log` is analytic on the ball of radius `ρ` with
`‖log a‖ ≤ (2 / ρ) ‖a - 1‖` there. -/
theorem norm_localLog_sub_localLog_le {ρ : ℝ} (hρ : 0 < ρ)
    (hlogan : AnalyticOnNhd ℂ (localLog ℂ A) (Metric.ball 1 ρ))
    (hlogb : ∀ a : A, ‖a - 1‖ < ρ → ‖localLog ℂ A a‖ ≤ 2 / ρ * ‖a - 1‖) {a b : A}
    (ha : ‖a - 1‖ ≤ ρ / 2) (hb : ‖b - 1‖ ≤ ρ / 2) :
    ‖localLog ℂ A a - localLog ℂ A b‖ ≤ 4 / ρ * ‖a - b‖ := by
  set f : A → A := fun z ↦ localLog ℂ A (1 + z)
  have hf : AnalyticOnNhd ℂ f (Metric.ball 0 ρ) := fun z hz ↦ by
    have hz' : 1 + z ∈ Metric.ball (1 : A) ρ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact mem_ball_zero_iff.1 hz
    exact AnalyticAt.comp (g := localLog ℂ A) (hlogan _ hz') (analyticAt_const.add analyticAt_id)
  have hM : ∀ z ∈ Metric.ball (0 : A) ρ, ‖f z‖ ≤ 2 := fun z hz ↦ by
    have hz' : ‖(1 + z) - 1‖ < ρ := by
      rw [add_sub_cancel_left]; exact mem_ball_zero_iff.1 hz
    refine (hlogb _ hz').trans ?_
    rw [add_sub_cancel_left]
    have : ‖z‖ ≤ ρ := (mem_ball_zero_iff.1 hz).le
    calc 2 / ρ * ‖z‖ ≤ 2 / ρ * ρ := by gcongr
      _ = 2 := by field_simp
  have h := norm_sub_le_of_ball_zero hρ hf hM (x := a - 1) (y := b - 1) ha hb
  simp only [f, add_sub_cancel, sub_sub_sub_cancel_right] at h
  calc _ ≤ 2 * 2 / ρ * ‖a - b‖ := h
    _ = 4 / ρ * ‖a - b‖ := by ring

theorem analyticAt_expGauge {X : Type*} [Fintype X] (ω : X → A) (x : X) :
    AnalyticAt ℂ (fun ω' : X → A ↦ (expGaugeC ω' x : A)) ω := by
  have h : AnalyticAt ℂ (fun ω' : X → A ↦ I • ω' x) ω :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : X ↦ A) x).analyticAt ω).fun_const_smul
  simp only [expGaugeC, coe_expUnit]
  exact AnalyticAt.comp (g := NormedSpace.exp) (exp_analytic (𝕂 := ℂ) _) h

variable [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

variable (A L) in
/-- **The logarithm of the tower on the gauge-scaled ball** (CMP 98 (208), (212)): there are
`R > 0`, `M` and `b₀ > 0`, depending on `d`, `L` and the algebra only, such that for every choice
of contours, every volume with `2 ((2 d + 3) L + 1) ≤ L N`, every depth `k`, every spacing
`η > 0` with `L^k η ≤ 1` and every unitary background with plaquettes within `η² b₀` of `1`, at
every `ω` with `‖ω‖ ≤ R`, `‖D_U ω‖ ≤ R η`: `Q′_k` is analytic at `ω` and
`‖Q′_k(ω)(z) - ω(c_k z)‖ ≤ M L^k η`, `c_k = levelEmbed L N k 0` the iterated block centres. -/
theorem exists_gaugeTowerLog_ball (hL : 2 ≤ L) :
    ∃ R > 0, ∃ M ≥ 0, ∃ b₀ > 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
      ∀ (N : ℕ) [NeZero N] (k : ℕ) (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A)
        (η : ℝ), 0 < η → 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
        (L : ℝ) ^ k * η ≤ 1 →
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ η ^ 2 * b₀) →
        ∀ ω : (ι → ZMod (towerSize L N k)) → A, (∀ x, ‖ω x‖ ≤ R) →
        (∀ l, ‖covariantDiffC (Pi.single · 1) U ω l‖ ≤ R * η) →
        AnalyticAt ℂ (gaugeTowerLog A F L N k U) ω ∧
        ∀ z, ‖gaugeTowerLog A F L N k U ω z - ω (levelEmbed L N k 0 z)‖ ≤
          M * ((L : ℝ) ^ k * η) := by
  obtain ⟨ρl, hρl, hlogan, hlogb, a₀, ha₀, s₀, hs₀, hs₀l, b₀, hb₀, κ, hκ, κs, hκs, hκss, κb,
    hκb, κd, hκd, htower⟩ := exists_iterGaugeTransformAverage_le (ι := ι) A hL
  obtain ⟨re, hre, hlogexp⟩ : ∃ re > 0, ∀ x : A, ‖x‖ < re → localLog ℂ A (exp x) = x := by
    obtain ⟨re, hre, h⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
    exact ⟨re, hre, fun x hx ↦ h x (by rwa [Metric.mem_ball, dist_zero_right])⟩
  set R : ℝ := min (min 1 (a₀ / (2 * Real.exp 5))) (min (s₀ / 4) (re / 2)) with hR
  have hR0 : 0 < R := lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity)
    (by positivity))
  have hR1 : R ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hRa : R ≤ a₀ / (2 * Real.exp 5) := (min_le_left _ _).trans (min_le_right _ _)
  have hRs : R ≤ s₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hRe : R ≤ re / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set M : ℝ := 4 * Real.exp 1 / ρl * (κd * a₀ * Real.exp (κd * a₀)) with hM
  refine ⟨R, hR0, M, by positivity, b₀ * Real.exp (-κb), by positivity, ?_⟩
  intro F hF N _ k U η hη hN hσ hp ω hω hD
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hη1 : η ≤ 1 := le_trans (le_mul_of_one_le_left hη.le (one_le_pow₀ hL1)) hσ
  set a : ℝ := Real.exp (5 * R) * R with ha
  set s : ℝ := Real.exp R - 1 with hs
  have hgrad := gaugeGradientLE_expGauge (Pi.single · 1) U hη1 hω hD
  have hval := gaugeValueLE_expGauge hω
  have ha0 : 0 ≤ a := by positivity
  have haa : a ≤ a₀ / 2 := by
    have h₁ : Real.exp (5 * R) ≤ Real.exp 5 := Real.exp_le_exp.2 (by linarith)
    calc a ≤ Real.exp 5 * (a₀ / (2 * Real.exp 5)) :=
          mul_le_mul h₁ hRa hR0.le (Real.exp_pos _).le
      _ = a₀ / 2 := by field_simp
  have hs0 : 0 ≤ s := by rw [hs, sub_nonneg]; exact Real.one_le_exp hR0.le
  have hs2 : s ≤ 2 * R := Real.exp_sub_one_le_two_mul hR0.le hR1
  have hss : s ≤ s₀ / 2 := by linarith
  obtain ⟨-, hvals, hdrift, han⟩ := htower F hF N k U (expGaugeC ω) η a s (b₀ * Real.exp (-κb)) hN
    hη.le hσ ha0 haa hs0 hss (by positivity) le_rfl hp hgrad hval
  set S := towerSpacingSum L k η with hSdef
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hS0 : 0 ≤ S := towerSpacingSum_nonneg L k hη.le
  have hSσ : S ≤ (L : ℝ) ^ k * η := by
    refine (towerSpacingSum_le hL k hη.le).trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ (L : ℝ) ^ k * η := by positivity
    nlinarith
  have hS1 : S ≤ 1 := hSσ.trans hσ
  -- the values of the average are within `ρ_l / 2` of `1`
  have hu (z : ι → ZMod N) :
      ‖((iterGaugeTransformAverage A F L N k U (expGaugeC ω) z : Aˣ) : A) - 1‖ ≤ ρl / 2 := by
    refine (hvals z).1.trans ?_
    have : κs * a₀ * S ≤ s₀ / 4 := by
      have := mul_le_mul_of_nonneg_left hS1 (mul_nonneg hκs ha₀.le)
      linarith
    linarith
  refine ⟨analyticAt_pi_iff.2 fun z ↦ ?_, fun z ↦ ?_⟩
  · have hΦ := han ((ι → ZMod (towerSize L N k)) → A) expGaugeC ω rfl
      (fun x ↦ analyticAt_expGauge ω x) z
    have hmem : ((iterGaugeTransformAverage A F L N k U (expGaugeC ω) z : Aˣ) : A) ∈
        Metric.ball 1 ρl := by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith [hu z]
    exact ((AnalyticAt.comp (g := localLog ℂ A)
      (f := fun ω' ↦ ((iterGaugeTransformAverage A F L N k U (expGaugeC ω') z : Aˣ) : A))
      (hlogan _ hmem) hΦ).fun_const_smul (c := I)).fun_neg
  · set c := levelEmbed L N k 0 z
    set u : A := ((iterGaugeTransformAverage A F L N k U (expGaugeC ω) z : Aˣ) : A)
    set vc : A := ((expGaugeC ω c : Aˣ) : A) with hvc
    have hIω : ‖I • ω c‖ ≤ R := by rw [norm_I_smul]; exact hω c
    have hlvc : localLog ℂ A vc = I • ω c := by
      rw [hvc, expGaugeC, coe_expUnit]
      exact hlogexp _ (by linarith)
    have e : gaugeTowerLog A F L N k U ω z - ω c = -(I • (localLog ℂ A u - localLog ℂ A vc)) := by
      rw [hlvc, smul_sub, smul_smul, I_mul_I, neg_one_smul]
      simp only [gaugeTowerLog, u]
      abel
    rw [e, norm_neg, norm_I_smul]
    have hvc1 : ‖vc - 1‖ ≤ ρl / 2 := by
      refine (hval c).1.trans ?_
      linarith
    refine (norm_localLog_sub_localLog_le hρl hlogan (fun a ha ↦ (hlogb a ha).2) (hu z)
      hvc1).trans ?_
    -- the drift
    have hd := hdrift z
    have hvn : ‖vc‖ ≤ Real.exp 1 := by
      rw [hvc, expGaugeC, coe_expUnit]
      let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
      exact (norm_exp_le_exp_norm norm_one_le_one _).trans (Real.exp_le_exp.2 (hIω.trans hR1))
    have ediff : u - vc = vc * ((((expGaugeC ω c)⁻¹ *
        iterGaugeTransformAverage A F L N k U (expGaugeC ω) z : Aˣ) : A) - 1) := by
      rw [Units.val_mul, mul_sub, mul_one, ← mul_assoc, hvc, Units.mul_inv, one_mul]
    have hD' : Real.exp (κd * a₀ * S) - 1 ≤ κd * a₀ * Real.exp (κd * a₀) * S := by
      have hxe (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
        have h := Real.add_one_le_exp (-x)
        have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h'
        linarith
      refine (hxe _).trans ?_
      have h₁ : Real.exp (κd * a₀ * S) ≤ Real.exp (κd * a₀) :=
        Real.exp_le_exp.2 (mul_le_of_le_one_right (mul_nonneg hκd ha₀.le) hS1)
      have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (mul_nonneg hκd ha₀.le) hS0)
      linarith
    rw [ediff]
    calc 4 / ρl * ‖vc * ((((expGaugeC ω c)⁻¹ *
          iterGaugeTransformAverage A F L N k U (expGaugeC ω) z : Aˣ) : A) - 1)‖
        ≤ 4 / ρl * (Real.exp 1 * (κd * a₀ * Real.exp (κd * a₀) * S)) := by
          gcongr
          exact (norm_mul_le _ _).trans (mul_le_mul hvn (hd.trans hD') (norm_nonneg _)
            (Real.exp_pos _).le)
      _ = M * S := by rw [hM]; ring
      _ ≤ M * ((L : ℝ) ^ k * η) := mul_le_mul_of_nonneg_left hSσ (by positivity)

variable (A L) in
/-- **CMP 98 (213)–(214) for `u₁ = 1`, uniformly**: there are `r > 0`, `C` and `b₀ > 0`, depending
on `d`, `L ≥ 2` and the algebra only, such that for every choice of contours, every volume with
`2 ((2 d + 3) L + 1) ≤ L N`, every depth `k`, every spacing `η > 0` with `L^k η ≤ 1` and every
unitary background `U` with plaquettes within `η² b₀` of `1`, at all `ω₀`, `μ` in the ball of
radius `r` of the covariant gauge-scaled norm at `U` and `η` (`gaugeScaling`): `Q′_k` is analytic
at `ω₀`, `‖DQ′_k(ω₀) μ‖ ≤ C ‖μ‖` and

  `‖Q′_k(ω₀ + μ) - Q′_k(ω₀) - DQ′_k(ω₀) μ‖ ≤ C L^k η ‖μ‖²`

at every coarse site. At `ω₀ = 0` the linear part is `Q′_k(U)` (`hasFDerivAt_gaugeTowerLog_zero`)
and `Q′_k(0) = 0`, which is (213)–(214). -/
theorem exists_gaugeTowerLog_remainder (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∃ b₀ > 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
      ∀ (N : ℕ) [NeZero N] (k : ℕ) (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A)
        (η : ℝ) (hη : 0 < η), 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
        (L : ℝ) ^ k * η ≤ 1 →
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ η ^ 2 * b₀) →
        ∀ ω₀ μ : ScaledSup (gaugeScaling (A := A) (Pi.single · 1) U η hη), ‖ω₀‖ ≤ r → ‖μ‖ ≤ r →
        AnalyticAt ℂ (gaugeTowerLog A F L N k U) (ScaledSup.toFun ω₀) ∧
        (∀ z, ‖fderiv ℂ (gaugeTowerLog A F L N k U) (ScaledSup.toFun ω₀) (ScaledSup.toFun μ) z‖ ≤
          C * ‖μ‖) ∧
        ∀ z, ‖(gaugeTowerLog A F L N k U (ScaledSup.toFun ω₀ + ScaledSup.toFun μ) -
            gaugeTowerLog A F L N k U (ScaledSup.toFun ω₀) -
            fderiv ℂ (gaugeTowerLog A F L N k U) (ScaledSup.toFun ω₀) (ScaledSup.toFun μ)) z‖ ≤
          C * ((L : ℝ) ^ k * η) * ‖μ‖ ^ 2 := by
  obtain ⟨R, hR, M, hM, b₀, hb₀, hball⟩ := exists_gaugeTowerLog_ball (ι := ι) A L hL
  set R' : ℝ := 4 * (R / 5) with hR'
  have hR'0 : 0 < R' := by positivity
  refine ⟨R / 5, by positivity, max (2 * M / R' + 1) (8 * M / R' ^ 2), le_max_of_le_left
    (by positivity), b₀, hb₀, fun F hF N _ k U η hη hN hσ hp ω₀ μ hω₀ hμ ↦ ?_⟩
  set σ := (L : ℝ) ^ k * η with hσdef
  have hσ0 : 0 < σ := mul_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k) hη
  set Q := gaugeTowerLog A F L N k U with hQ
  -- the ball
  have hB (ω : ScaledSup (gaugeScaling (A := A) (Pi.single · 1) U η hη)) (hω : ‖ω‖ ≤ R) :=
    hball F hF N k U η hη hN hσ hp (ScaledSup.toFun ω)
      (((GaugeScaledNorm.norm_le_iff hR.le).1 hω).1)
      (((GaugeScaledNorm.norm_le_iff hR.le).1 hω).2)
  have han₀ : AnalyticAt ℂ Q (ScaledSup.toFun ω₀) := (hB ω₀ (hω₀.trans (by linarith))).1
  -- the coarse-site evaluation of the iterated centres
  set P : ((ι → ZMod (towerSize L N k)) → A) →L[ℂ] ((ι → ZMod N) → A) :=
    ContinuousLinearMap.pi fun z ↦ ContinuousLinearMap.proj (levelEmbed L N k 0 z) with hP
  set h : ((ι → ZMod (towerSize L N k)) → A) → (ι → ZMod N) → A := fun ω ↦ Q ω - P ω with hh
  have hdQ : DifferentiableAt ℂ Q (ScaledSup.toFun ω₀) := han₀.differentiableAt
  have hfd : fderiv ℂ h (ScaledSup.toFun ω₀) = fderiv ℂ Q (ScaledSup.toFun ω₀) - P :=
    (hdQ.hasFDerivAt.sub P.hasFDerivAt).fderiv
  rcases eq_or_ne μ 0 with rfl | hμ0
  · refine ⟨han₀, fun z ↦ ?_, fun z ↦ ?_⟩ <;> simp
  set s : ℝ := ‖μ‖ with hs
  have hs0 : 0 < s := norm_pos_iff.2 hμ0
  set u := ((s : ℂ)⁻¹) • μ with hu
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0,
      inv_mul_cancel₀ hs0.ne']
  have hline (t : ℂ) (ht : ‖t‖ < R') : ‖ω₀ + t • u‖ ≤ R := by
    calc ‖ω₀ + t • u‖ ≤ ‖ω₀‖ + ‖t‖ * ‖u‖ := (norm_add_le _ _).trans (by rw [norm_smul])
      _ ≤ R / 5 + R' * 1 := by rw [hun]; gcongr
      _ = R := by rw [hR']; ring
  have hlin (t : ℂ) : ScaledSup.toFun ω₀ + t • ScaledSup.toFun u =
      ScaledSup.toFun (ω₀ + t • u) := by simp
  have hsu : ((s : ℂ)) • ScaledSup.toFun u = ScaledSup.toFun μ := by
    rw [hu, ScaledSup.toFun_smul, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hs0.ne'),
      one_smul]
  have hs' : ‖((s : ℂ))‖ = s := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
  have key (z : ι → ZMod N) :
      ‖fderiv ℂ Q (ScaledSup.toFun ω₀) (ScaledSup.toFun μ) z -
          ScaledSup.toFun μ (levelEmbed L N k 0 z)‖ ≤ 2 * (σ * M) / R' * s ∧
      ‖h (ScaledSup.toFun ω₀ + ScaledSup.toFun μ) z - h (ScaledSup.toFun ω₀) z -
          (fderiv ℂ Q (ScaledSup.toFun ω₀) (ScaledSup.toFun μ) z -
            ScaledSup.toFun μ (levelEmbed L N k 0 z))‖ ≤ 8 * (σ * M) / R' ^ 2 * s ^ 2 := by
    have hgan (t : ℂ) (ht : ‖t‖ < R') : AnalyticAt ℂ (fun ω ↦ h ω z)
        (ScaledSup.toFun ω₀ + t • ScaledSup.toFun u) := by
      rw [hlin]
      exact analyticAt_pi_iff.1 ((hB _ (hline t ht)).1.sub (P.analyticAt _)) z
    have hgM (t : ℂ) (ht : ‖t‖ < R') :
        ‖h (ScaledSup.toFun ω₀ + t • ScaledSup.toFun u) z‖ ≤ σ * M := by
      rw [hlin]
      have := (hB _ (hline t ht)).2 z
      simp only [hh, Pi.sub_apply, hP, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.proj_apply]
      linarith
    have hd (v) : fderiv ℂ (fun ω ↦ h ω z) (ScaledSup.toFun ω₀) v =
        fderiv ℂ Q (ScaledSup.toFun ω₀) v z - v (levelEmbed L N k 0 z) := by
      have hdh : DifferentiableAt ℂ h (ScaledSup.toFun ω₀) := hdQ.sub P.differentiableAt
      rw [fderiv_apply hdh z]
      change fderiv ℂ h (ScaledSup.toFun ω₀) v z = _
      rw [hfd]
      rfl
    have h1 := norm_fderiv_line_le hR'0 hgan hgM
    have h2 := norm_sub_sub_fderiv_line_le hR'0 hgan hgM (t := (s : ℂ))
      (by rw [hs', hR']; linarith)
    rw [hsu, hd, hs'] at h2
    rw [hd] at h1
    refine ⟨?_, h2⟩
    have hsmul : fderiv ℂ Q (ScaledSup.toFun ω₀) (ScaledSup.toFun μ) z -
        ScaledSup.toFun μ (levelEmbed L N k 0 z) = (s : ℂ) • (fderiv ℂ Q (ScaledSup.toFun ω₀)
          (ScaledSup.toFun u) z - ScaledSup.toFun u (levelEmbed L N k 0 z)) := by
      rw [← hsu, map_smul, Pi.smul_apply, Pi.smul_apply, smul_sub]
    rw [hsmul, norm_smul, hs', mul_comm]
    exact mul_le_mul_of_nonneg_right h1 hs0.le
  have hC1 : 2 * M / R' + 1 ≤ max (2 * M / R' + 1) (8 * M / R' ^ 2) := le_max_left _ _
  have hC2 : 8 * M / R' ^ 2 ≤ max (2 * M / R' + 1) (8 * M / R' ^ 2) := le_max_right _ _
  have hσ1 : σ ≤ 1 := hσ
  refine ⟨han₀, fun z ↦ ?_, fun z ↦ ?_⟩
  · have hμz : ‖ScaledSup.toFun μ (levelEmbed L N k 0 z)‖ ≤ s :=
      ((GaugeScaledNorm.norm_le_iff (norm_nonneg μ)).1 le_rfl).1 _
    have hlinz : fderiv ℂ Q (ScaledSup.toFun ω₀) (ScaledSup.toFun μ) z =
        (fderiv ℂ Q (ScaledSup.toFun ω₀) (ScaledSup.toFun μ) z -
          ScaledSup.toFun μ (levelEmbed L N k 0 z)) +
        ScaledSup.toFun μ (levelEmbed L N k 0 z) := by abel
    rw [hlinz]
    refine (norm_add_le _ _).trans ?_
    have h3 := (key z).1
    have h4 : 2 * (σ * M) / R' * s ≤ 2 * M / R' * s := by
      gcongr
      nlinarith
    have h5 := mul_le_mul_of_nonneg_right hC1 hs0.le
    nlinarith
  · have hrem : (Q (ScaledSup.toFun ω₀ + ScaledSup.toFun μ) - Q (ScaledSup.toFun ω₀) -
        fderiv ℂ Q (ScaledSup.toFun ω₀) (ScaledSup.toFun μ)) z =
        h (ScaledSup.toFun ω₀ + ScaledSup.toFun μ) z - h (ScaledSup.toFun ω₀) z -
          (fderiv ℂ Q (ScaledSup.toFun ω₀) (ScaledSup.toFun μ) z -
            ScaledSup.toFun μ (levelEmbed L N k 0 z)) := by
      simp only [hh, hP, Pi.sub_apply, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.proj_apply, Pi.add_apply]
      abel
    rw [hrem]
    refine (key z).2.trans ?_
    calc 8 * (σ * M) / R' ^ 2 * s ^ 2 = 8 * M / R' ^ 2 * σ * s ^ 2 := by ring
      _ ≤ max (2 * M / R' + 1) (8 * M / R' ^ 2) * σ * s ^ 2 := by gcongr

end Remainder

end LatticeGauge
