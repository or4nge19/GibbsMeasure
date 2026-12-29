/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.BarycentricTwistAnalytic
public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotChartAnalytic

/-!
# Bounds for the relative barycentric average

Loop bounds give a volume independent domain for the logarithm of the relative complex
average in the twist chart. The matrix instance uses the existing `oneStepConstraint`.
-/

@[expose] public section

open Complex Filter Topology NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Nontrivial A]
  {L N : ℕ}

/-- Bounds on the loops of the background and of its twist bound the relative coarse field.
The middle transport costs only the twist radius times the block side. -/
theorem norm_complexBlockAverage_twistedField_mul_inv_sub_one_le_of_loops
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (Z : LatticeLink (ι → ZMod (L * N)) ι → A)
    {ρ t : ℝ} (hZ : ∀ l, ‖Z l‖ ≤ ρ) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (c : LatticeLink (ι → ZMod N) ι)
    (h₀ : ∀ m ∈ blockOffsets L,
      ‖complexBlockLoop (Pi.single · 1) L (Unitary.toUnits ∘ U)
        (torusBlockCenter L N c.site) c.dir m - 1‖ ≤ t)
    (h₁ : ∀ m ∈ blockOffsets L,
      ‖complexBlockLoop (Pi.single · 1) L (twistedField 1 Z U)
        (torusBlockCenter L N c.site) c.dir m - 1‖ ≤ t) :
    ‖((complexBlockAverage L N (twistedField 1 Z U) c *
        (complexBlockAverage L N (Unitary.toUnits ∘ U) c)⁻¹ : Aˣ) : A) - 1‖ ≤
      Real.exp (2 * (t / (1 - t)) + L * ρ) - 1 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let e : ι → (ι → ZMod (L * N)) := (Pi.single · 1)
  let y := torusBlockCenter L N c.site
  let w := List.replicate L (c.dir, true)
  let F : (LatticeLink (ι → ZMod (L * N)) ι → Aˣ) → A := fun V ↦
    ((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ m ∈ blockOffsets L,
      seriesLog ℂ (complexBlockLoop e L V y c.dir m)
  have hF (V : LatticeLink (ι → ZMod (L * N)) ι → Aˣ)
      (hV : ∀ m ∈ blockOffsets L, ‖complexBlockLoop e L V y c.dir m - 1‖ ≤ t) :
      ‖F V‖ ≤ t / (1 - t) := by
    apply norm_inv_pow_smul_sum_blockOffsets_le (div_nonneg ht0 (by linarith))
    intro m hm
    refine (norm_seriesLog_le (𝕂 := ℂ) ((hV m hm).trans_lt ht1)).trans ?_
    rw [div_le_div_iff₀ (by linarith [hV m hm]) (by linarith)]
    nlinarith [hV m hm]
  have hF₀ := hF (Unitary.toUnits ∘ U) h₀
  have hF₁ := hF (twistedField 1 Z U) h₁
  let S := pathHolonomy e (twistedField 1 Z U) y w
  let S₀ := pathHolonomy e (Unitary.toUnits ∘ U) y w
  have hP₀ : S₀ = Unitary.toUnits (pathHolonomy e U y w) :=
    (map_pathHolonomy U (Unitary.toUnits : unitary A →* Aˣ) y w).symm
  have hS : ‖((S * S₀⁻¹ : Aˣ) : A) - 1‖ ≤ Real.exp (L * ρ) - 1 := by
    rw [Units.val_mul, hP₀, Unitary.val_inv_toUnits_apply]
    have heq : (S : A) * ((pathHolonomy e U y w)⁻¹ : unitary A) - 1 =
        ((S : A) - (pathHolonomy e U y w : unitary A)) *
          ((pathHolonomy e U y w)⁻¹ : unitary A) := by
      simp only [sub_mul, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
    rw [heq, CStarRing.norm_mul_coe_unitary]
    simpa only [w, List.length_replicate] using
      norm_pathHolonomy_twistedField_sub_le e U Z hZ y w
  have hE₁ : ‖exp (F (twistedField 1 Z U)) - 1‖ ≤ Real.exp (t / (1 - t)) - 1 :=
    (NormedSpace.norm_exp_sub_one_le (F (twistedField 1 Z U))).trans
      (sub_le_sub_right (Real.exp_le_exp.2 hF₁) 1)
  have hE₀ : ‖exp (-F (Unitary.toUnits ∘ U)) - 1‖ ≤ Real.exp (t / (1 - t)) - 1 :=
    (NormedSpace.norm_exp_sub_one_le (-F (Unitary.toUnits ∘ U))).trans (by
      rw [norm_neg]; exact sub_le_sub_right (Real.exp_le_exp.2 hF₀) 1)
  have hR : ((complexBlockAverage L N (twistedField 1 Z U) c *
        (complexBlockAverage L N (Unitary.toUnits ∘ U) c)⁻¹ : Aˣ) : A) =
      exp (F (twistedField 1 Z U)) * ((S * S₀⁻¹ : Aˣ) : A) *
        exp (-F (Unitary.toUnits ∘ U)) := by
    simp only [complexBlockAverage, mul_inv_rev, Units.val_mul, coe_expUnit,
      coe_expUnit_inv, F, S, S₀, e, y, w, mul_assoc]
  rw [hR]
  refine (norm_mul_sub_one_le_mul_one_add
    (norm_mul_sub_one_le_mul_one_add hE₁ hS) hE₀).trans_eq ?_
  simp only [add_sub_cancel, ← Real.exp_add]
  congr 1
  ring_nf

/-- The logarithm of the relative complex average is holomorphic and bounded by one on a
positive twist ball, at every background in a positive curvature window. Both windows are
chosen before the volume and the background. -/
theorem exists_analyticOnNhd_seriesLog_complexBlockAverage_twistedField (L : ℕ) [NeZero L] :
    ∃ δ > 0, ∃ ρ > 0, ∀ (N : ℕ) [NeZero N],
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → unitary A,
        (∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ) →
        let f := fun (Z : LatticeLink (ι → ZMod (L * N)) ι → A)
          (c : LatticeLink (ι → ZMod N) ι) ↦ (-I) • seriesLog ℂ
            ((complexBlockAverage L N (twistedField 1 Z U) c *
              (complexBlockAverage L N (Unitary.toUnits ∘ U) c)⁻¹ : Aˣ) : A)
        AnalyticOnNhd ℂ f (Metric.ball 0 ρ) ∧
          ∀ Z ∈ Metric.ball 0 ρ, ‖f Z‖ ≤ 1 ∧
            ∀ c, ‖((complexBlockAverage L N (twistedField 1 Z U) c *
              (complexBlockAverage L N (Unitary.toUnits ∘ U) c)⁻¹ : Aˣ) : A) - 1‖ < 1 / 4 := by
  let d : ℝ → ℝ := fun t ↦ Real.exp (2 * (Fintype.card ι * L : ℕ) * t) - 1 +
    (Fintype.card ι * L : ℕ) ^ 2 * t
  let b : ℝ → ℝ := fun t ↦
    Real.exp (4 * d t + 2 * (Fintype.card ι * L + L : ℕ) * t) - 1 +
      ((Fintype.card ι + 1) * L : ℕ) ^ 2 * t
  have hd : Continuous d := by dsimp only [d]; fun_prop
  have hb : Continuous b := by dsimp only [b]; fun_prop
  have hd0 : d 0 = 0 := by simp only [d, mul_zero, Real.exp_zero, sub_self, zero_add]
  have hb0 : b 0 = 0 := by simp only [b, hd0, mul_zero, add_zero, Real.exp_zero, sub_self]
  have hfrac : ContinuousAt (fun t : ℝ ↦ b t / (1 - b t)) 0 :=
    hb.continuousAt.div (continuousAt_const.sub hb.continuousAt) (by rw [hb0]; norm_num)
  have hc : ContinuousAt (fun t : ℝ ↦ Real.exp (2 * (b t / (1 - b t)) + L * t) - 1) 0 :=
    (Real.continuous_exp.continuousAt.comp
      ((hfrac.const_mul 2).add (continuousAt_id.const_mul (L : ℝ)))).sub continuousAt_const
  have h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), d t < 1 / 40 :=
    ((hd.tendsto 0).eventually
      (gt_mem_nhds (a := (1 / 40 : ℝ)) (by rw [hd0]; norm_num))).filter_mono
        nhdsWithin_le_nhds
  have h₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ), b t < 1 / 2 :=
    ((hb.tendsto 0).eventually
      (gt_mem_nhds (a := (1 / 2 : ℝ)) (by rw [hb0]; norm_num))).filter_mono
        nhdsWithin_le_nhds
  have h₃ : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Real.exp (2 * (b t / (1 - b t)) + L * t) - 1 < 1 / 4 :=
    (hc.eventually (gt_mem_nhds (a := (1 / 4 : ℝ))
      (by dsimp only; rw [hb0]; norm_num))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨⟨h₁t, h₂t⟩, h₃t⟩, ht0⟩ :=
    (((h₁.and h₂).and h₃).and self_mem_nhdsWithin).exists
  have hdt0 : 0 ≤ d t := by
    dsimp only [d]
    have h := Real.one_le_exp (by positivity : 0 ≤ 2 * (Fintype.card ι * L : ℕ) * t)
    positivity
  have hbt0 : 0 ≤ b t := by
    dsimp only [b]
    have h := Real.one_le_exp
      (by positivity : 0 ≤ 4 * d t + 2 * (Fintype.card ι * L + L : ℕ) * t)
    positivity
  refine ⟨t, ht0, t, ht0, fun N _ U hU ↦ ?_⟩
  dsimp only
  let f := fun (Z : LatticeLink (ι → ZMod (L * N)) ι → A)
    (c : LatticeLink (ι → ZMod N) ι) ↦ (-I) • seriesLog ℂ
      ((complexBlockAverage L N (twistedField 1 Z U) c *
        (complexBlockAverage L N (Unitary.toUnits ∘ U) c)⁻¹ : Aˣ) : A)
  have hlo (Z : LatticeLink (ι → ZMod (L * N)) ι → A) (hZ : ∀ l, ‖Z l‖ ≤ t)
      (c : LatticeLink (ι → ZMod N) ι) (m : ι → ℤ) (hm : m ∈ blockOffsets L) :
      ‖complexBlockLoop (Pi.single · 1) L (twistedField 1 Z U)
        (torusBlockCenter L N c.site) c.dir m - 1‖ ≤ b t :=
    norm_complexBlockLoop_twistedField_sub_one_le (Pi.single · 1) U Z ht0.le ht0.le hU hZ
      h₁t.le le_rfl hm (torusBlockCenter L N c.site) c.dir
  have hlo0 (c : LatticeLink (ι → ZMod N) ι) (m : ι → ℤ) (hm : m ∈ blockOffsets L) :
      ‖complexBlockLoop (Pi.single · 1) L (Unitary.toUnits ∘ U)
        (torusBlockCenter L N c.site) c.dir m - 1‖ ≤ b t := by
    simpa only [twistedField_zero] using hlo 0 (fun _ ↦ by simpa using ht0.le) c m hm
  have hR (Z : LatticeLink (ι → ZMod (L * N)) ι → A) (hZ : ∀ l, ‖Z l‖ ≤ t)
      (c : LatticeLink (ι → ZMod N) ι) :
      ‖((complexBlockAverage L N (twistedField 1 Z U) c *
          (complexBlockAverage L N (Unitary.toUnits ∘ U) c)⁻¹ : Aˣ) : A) - 1‖ < 1 / 4 :=
    (norm_complexBlockAverage_twistedField_mul_inv_sub_one_le_of_loops U Z hZ hbt0
      (h₂t.trans (by norm_num)) c (hlo0 c) (hlo Z hZ c)).trans_lt h₃t
  have hpoint (Z : LatticeLink (ι → ZMod (L * N)) ι → A) (hZ : Z ∈ Metric.ball 0 t) :
      ∀ l, ‖Z l‖ ≤ t := fun l ↦ (norm_le_pi_norm Z l).trans (mem_ball_zero_iff.1 hZ).le
  refine ⟨?_, ?_⟩
  · intro Z hZ
    refine analyticAt_pi_iff.2 fun c ↦ ?_
    have hdom := twistedField_mem_complexBlockAverageDomain_of_smallPlaquettes U Z ht0.le
      ht0.le hU (hpoint Z hZ) h₁t le_rfl (h₂t.trans (by norm_num)) c
    have hM := analyticAt_coe_complexBlockAverage (fun q ↦ twistedField 1 q U)
      (fun l ↦ analyticAt_coe_twistedField 1 U l Z) hdom
    have hr : AnalyticAt ℂ (fun q ↦
        ((complexBlockAverage L N (twistedField 1 q U) c *
          (complexBlockAverage L N (Unitary.toUnits ∘ U) c)⁻¹ : Aˣ) : A)) Z := by
      change AnalyticAt ℂ (fun q ↦ (complexBlockAverage L N (twistedField 1 q U) c : A) *
        (((complexBlockAverage L N (Unitary.toUnits ∘ U) c)⁻¹ : Aˣ) : A)) Z
      exact hM.mul analyticAt_const
    exact ((analyticOnNhd_seriesLog ℂ _ (by
      rw [Metric.mem_ball, dist_eq_norm]
      exact (hR Z (hpoint Z hZ) c).trans (by norm_num))).comp hr).fun_const_smul
  · intro Z hZ
    refine ⟨?_, fun c ↦ hR Z (hpoint Z hZ) c⟩
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro c
    have hn := hR Z (hpoint Z hZ) c
    change ‖(-I) • seriesLog ℂ _‖ ≤ 1
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    refine (norm_seriesLog_le (𝕂 := ℂ) (hn.trans (by norm_num))).trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith

end LatticeGauge
