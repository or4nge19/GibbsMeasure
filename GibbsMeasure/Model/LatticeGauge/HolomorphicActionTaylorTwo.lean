/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import GibbsMeasure.Model.LatticeGauge.HolomorphicRemainderGradient
public import GibbsMeasure.Model.LatticeGauge.BackgroundCubicCurl
public import GibbsMeasure.Model.LatticeGauge.BackgroundHessianClose
public import GibbsMeasure.Mathlib.Analysis.Normed.Group.List
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Exponential.ListProdTaylorTrace
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.HomogeneousTaylor

/-!
# The Taylor polynomial of order two of the holomorphic Wilson action at a background

At a unitary background `W` of any flux, the degree-one and degree-two parts of the exact split
`weightedWilsonActionC_eq_sub_linear_sub_quadratic_sub_cubic_sub_quartic` are the first two
Taylor terms of the action at `0`.

* `fderiv_quarticRemainder_halfSum_zero`: the part of degree `≥ 4` has `R₄′(0) = 0`, `R₄″(0) = 0`;
* `weightedWilsonActionC_split_and_fderiv_zero_apply_eq`: `𝒜′(0) Z = -L₁(Z)`, `𝒜″(0) Z Z = -2 Q₂(Z)`
  for the degree-one and degree-two half-sums `L₁`, `Q₂` of the split;
* `norm_weightedWilsonActionC_sub_taylor_two_le`: for a trace,
  `|𝒜(Z) - 𝒜(0) - 𝒜′(0) Z - ½ 𝒜″(0) Z Z| ≤ ‖τ‖ ∑_p (‖∑ g_p‖ m_p² + ‖W_p - 1‖ m_p³ + m_p⁴ e^{m_p})`.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X] [LinearOrder ι] (e : ι → X)
  (W : LatticeLink X ι → unitary A)

/-- **The four links of a plaquette carry at most four times the sup norm**:
`∑_{l ∈ ∂p} ‖Z l‖ ≤ 4 ‖Z‖` (`pathLinks_squareWord`). -/
theorem sum_map_norm_pathLinks_squareWord_le [Fintype X] [Fintype ι] {E : Type*}
    [SeminormedAddCommGroup E] (Z : LatticeLink X ι → E) (p : LatticePlaquette X ι) :
    ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Z l‖).sum ≤ 4 * ‖Z‖ := by
  rw [pathLinks_squareWord]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have h1 := norm_le_pi_norm Z ⟨p.site, p.dir1⟩
  have h2 := norm_le_pi_norm Z ⟨p.site + e p.dir1, p.dir2⟩
  have h3 := norm_le_pi_norm Z ⟨p.site + e p.dir2, p.dir1⟩
  have h4 := norm_le_pi_norm Z ⟨p.site, p.dir2⟩
  linarith

/-- **The derivative of the quartic remainder is cubic in the field**: for the half-sums `R₄` of
the remainders `∏ exp - T₄` of the covariant generators over a plaquette set `P`,
`‖R₄′(Z)‖ ≤ ‖τ‖ |P| · 4 (4 ‖Z‖)³ e^{4 ‖Z‖} / 6` (`norm_deriv_quarticRemainder_halfSum_le`). -/
theorem norm_fderiv_quarticRemainder_halfSum_le [Fintype X] [Fintype ι] (τ : A →L[ℂ] ℂ)
    (P : Finset (LatticePlaquette X ι)) {R₄ : (LatticeLink X ι → A) → ℂ}
    (hR₄ : ∀ Z, R₄ Z = ∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ (((((covPathGens e W Z p.site (squareWord p)).map (Complex.I • ·)).map exp).prod -
          List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
            (Complex.I • ·))) * ((plaquetteHolonomy e W p : unitary A) : A)) +
        τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) *
          ((((covPathGens e W Z p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·)).map exp).prod - List.expProdTaylor 4
              ((covPathGens e W Z p.site (squareWord p)).reverse.map ((-Complex.I) • ·))))))
    (Z : LatticeLink X ι → A) :
    ‖fderiv ℂ R₄ Z‖ ≤ ‖τ‖ * P.card * (4 * (4 * ‖Z‖) ^ 3 * Real.exp (4 * ‖Z‖) / 6) := by
  have hc : ContDiff ℂ 1 R₄ := by
    rw [funext hR₄]
    exact contDiff_sum_halfSum_prod_exp_sub_expProdTaylor_mul e W τ P
      (fun p ↦ ((plaquetteHolonomy e W p : unitary A) : A))
      (fun p ↦ (((plaquetteHolonomy e W p)⁻¹ : unitary A) : A)) 4
  have hd : DifferentiableAt ℂ R₄ Z := hc.differentiable (by norm_num) Z
  have hZ0 := norm_nonneg Z
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  have hline : HasDerivAt (fun t : ℝ ↦ Z + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add Z
  have hl : HasDerivAt (fun t : ℝ ↦ R₄ (Z + t • h)) (fderiv ℂ R₄ Z h) 0 :=
    (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have e1 := hl.deriv
  simp only [hR₄] at e1
  rw [← e1]
  refine (norm_deriv_quarticRemainder_halfSum_le e W τ P Z h).trans ?_
  have hp : ∀ p ∈ P, ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖h l‖).sum *
      ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Z l‖).sum ^ 3 *
        Real.exp ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Z l‖).sum / 6 ≤
      4 * (4 * ‖Z‖) ^ 3 * Real.exp (4 * ‖Z‖) / 6 * ‖h‖ := by
    intro p _
    have ha := sum_map_norm_pathLinks_squareWord_le e h p
    have hb := sum_map_norm_pathLinks_squareWord_le e Z p
    have ha0 : 0 ≤ ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖h l‖).sum :=
      List.sum_nonneg fun _ hy ↦ by
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy; exact norm_nonneg _
    have hb0 : 0 ≤ ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Z l‖).sum :=
      List.sum_nonneg fun _ hy ↦ by
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy; exact norm_nonneg _
    have hb3 := pow_le_pow_left₀ hb0 hb 3
    have hbe := Real.exp_le_exp.2 hb
    have k1 := mul_le_mul ha hb3 (pow_nonneg hb0 3) (by positivity)
    have k2 := mul_le_mul k1 hbe (Real.exp_pos _).le (by positivity)
    calc _ ≤ 4 * ‖h‖ * (4 * ‖Z‖) ^ 3 * Real.exp (4 * ‖Z‖) / 6 :=
          div_le_div_of_nonneg_right k2 (by norm_num)
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ hp)
    (norm_nonneg τ)).trans (le_of_eq ?_)
  rw [nsmul_eq_mul]
  ring

/-- **The quartic remainder has vanishing first and second derivatives at `0`**: its derivative
is `O(‖Z‖³)` (`norm_fderiv_quarticRemainder_halfSum_le`, `Asymptotics.IsBigO.hasFDerivAt`). -/
theorem fderiv_quarticRemainder_halfSum_zero [Finite X] [Finite ι] (τ : A →L[ℂ] ℂ)
    (P : Finset (LatticePlaquette X ι)) {R₄ : (LatticeLink X ι → A) → ℂ}
    (hR₄ : ∀ Z, R₄ Z = ∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ (((((covPathGens e W Z p.site (squareWord p)).map (Complex.I • ·)).map exp).prod -
          List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
            (Complex.I • ·))) * ((plaquetteHolonomy e W p : unitary A) : A)) +
        τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) *
          ((((covPathGens e W Z p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·)).map exp).prod - List.expProdTaylor 4
              ((covPathGens e W Z p.site (squareWord p)).reverse.map ((-Complex.I) • ·)))))) :
    fderiv ℂ R₄ 0 = 0 ∧ fderiv ℂ (fderiv ℂ R₄) 0 = 0 := by
  have : Fintype X := Fintype.ofFinite X
  have : Fintype ι := Fintype.ofFinite ι
  have hb := norm_fderiv_quarticRemainder_halfSum_le e W τ P hR₄
  have hC : 0 ≤ ‖τ‖ * P.card * (4 * 4 ^ 3 * Real.exp 4 / 6) := by positivity
  refine ⟨?_, ?_⟩
  · have h0 : ‖τ‖ * P.card * (4 * (4 * ‖(0 : LatticeLink X ι → A)‖) ^ 3 *
        Real.exp (4 * ‖(0 : LatticeLink X ι → A)‖) / 6) = 0 := by
      rw [norm_zero]; ring
    exact norm_le_zero_iff.1 ((hb 0).trans h0.le)
  · have hO : Asymptotics.IsBigO (nhds 0) (fderiv ℂ R₄)
        (fun Z : LatticeLink X ι → A ↦ ‖Z - 0‖ ^ 3) := by
      refine Asymptotics.IsBigO.of_bound (‖τ‖ * P.card * (4 * 4 ^ 3 * Real.exp 4 / 6)) ?_
      filter_upwards [Metric.ball_mem_nhds (0 : LatticeLink X ι → A) one_pos] with Z hZ
      rw [mem_ball_zero_iff] at hZ
      rw [sub_zero, norm_pow, norm_norm]
      have hZ0 := norm_nonneg Z
      have he : Real.exp (4 * ‖Z‖) ≤ Real.exp 4 := Real.exp_le_exp.2 (by linarith)
      have k : 4 * (4 * ‖Z‖) ^ 3 * Real.exp (4 * ‖Z‖) / 6 ≤
          4 * 4 ^ 3 * Real.exp 4 / 6 * ‖Z‖ ^ 3 := by
        have k1 : 4 * (4 * ‖Z‖) ^ 3 * Real.exp (4 * ‖Z‖) / 6 =
            4 * 4 ^ 3 * Real.exp (4 * ‖Z‖) / 6 * ‖Z‖ ^ 3 := by ring
        rw [k1]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left he (by norm_num)) (by norm_num)) (pow_nonneg hZ0 3)
      refine (hb Z).trans ?_
      calc ‖τ‖ * P.card * (4 * (4 * ‖Z‖) ^ 3 * Real.exp (4 * ‖Z‖) / 6) ≤
          ‖τ‖ * P.card * (4 * 4 ^ 3 * Real.exp 4 / 6 * ‖Z‖ ^ 3) :=
            mul_le_mul_of_nonneg_left k (by positivity)
        _ = _ := by ring
    exact (hO.hasFDerivAt (by norm_num)).fderiv

/-- **The degree-one and degree-two parts of the split are the first two Taylor terms**: for the
action `𝒜` of the plaquettes of `P` at a unitary background, with the half-sums `L₁`, `Q₂`, `F₃`,
`C₃`, `R₄` of the parts of degree one, two, the flat cubic, the cubic part carrying `W_p - 1` and
the part of degree `≥ 4` of
`weightedWilsonActionC_eq_sub_linear_sub_quadratic_sub_cubic_sub_quartic`:
`𝒜 = 𝒜(0) - L₁ - Q₂ - (F₃ + C₃) - R₄`, `𝒜′(0) Z = -L₁(Z)` and `𝒜″(0) Z Z = -2 Q₂(Z)`. -/
theorem weightedWilsonActionC_split_and_fderiv_zero_apply_eq [Fintype X] [DecidableEq X]
    [Fintype ι]
    (τ : A →L[ℂ] ℂ) (P : Finset (LatticePlaquette X ι))
    {L₁ Q₂ F₃ C₃ R₄ : (LatticeLink X ι → A) → ℂ}
    (hL₁ : ∀ Z, L₁ Z = ∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ ((List.expProdTaylor 2 ((covPathGens e W Z p.site (squareWord p)).map
          (Complex.I • ·)) - List.expProdTaylor 1 ((covPathGens e W Z p.site
            (squareWord p)).map (Complex.I • ·))) *
              ((plaquetteHolonomy e W p : unitary A) : A)) +
        τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) *
          (List.expProdTaylor 2 ((covPathGens e W Z p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·)) - List.expProdTaylor 1 ((covPathGens e W Z p.site
              (squareWord p)).reverse.map ((-Complex.I) • ·))))))
    (hQ₂ : ∀ Z, Q₂ Z = ∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ ((List.expProdTaylor 3 ((covPathGens e W Z p.site (squareWord p)).map
          (Complex.I • ·)) - List.expProdTaylor 2 ((covPathGens e W Z p.site
            (squareWord p)).map (Complex.I • ·))) *
              ((plaquetteHolonomy e W p : unitary A) : A)) +
        τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) *
          (List.expProdTaylor 3 ((covPathGens e W Z p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·)) - List.expProdTaylor 2 ((covPathGens e W Z p.site
              (squareWord p)).reverse.map ((-Complex.I) • ·))))))
    (hF₃ : ∀ Z, F₃ Z = ∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ (List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
          (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
            (squareWord p)).map (Complex.I • ·))) +
        τ (List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).reverse.map
          ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
            (squareWord p)).reverse.map ((-Complex.I) • ·)))))
    (hC₃ : ∀ Z, C₃ Z = ∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ ((List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
          (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
            (squareWord p)).map (Complex.I • ·))) *
              (((plaquetteHolonomy e W p : unitary A) : A) - 1)) +
        τ (((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) - 1) *
          (List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
              (squareWord p)).reverse.map ((-Complex.I) • ·))))))
    (hR₄ : ∀ Z, R₄ Z = ∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ (((((covPathGens e W Z p.site (squareWord p)).map (Complex.I • ·)).map exp).prod -
          List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
            (Complex.I • ·))) * ((plaquetteHolonomy e W p : unitary A) : A)) +
        τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) *
          ((((covPathGens e W Z p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·)).map exp).prod - List.expProdTaylor 4
              ((covPathGens e W Z p.site (squareWord p)).reverse.map ((-Complex.I) • ·)))))) :
    (∀ V, weightedWilsonActionC e τ (fun p ↦ if p ∈ P then 1 else 0) W V =
      weightedWilsonActionC e τ (fun p ↦ if p ∈ P then 1 else 0) W 0 + -L₁ V + -Q₂ V +
        (-F₃ V - C₃ V) + -R₄ V) ∧
    ∀ Z, fderiv ℂ (weightedWilsonActionC e τ (fun p ↦ if p ∈ P then 1 else 0) W) 0 Z = -L₁ Z ∧
      fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ (fun p ↦ if p ∈ P then 1 else 0) W)) 0 Z Z =
        (2 : ℂ) • -Q₂ Z := by
  have hsplit (V : LatticeLink X ι → A) :
      weightedWilsonActionC e τ (fun p ↦ if p ∈ P then 1 else 0) W V =
        weightedWilsonActionC e τ (fun p ↦ if p ∈ P then 1 else 0) W 0 + -L₁ V + -Q₂ V +
          (-F₃ V - C₃ V) + -R₄ V := by
    have hs := weightedWilsonActionC_eq_sub_linear_sub_quadratic_sub_cubic_sub_quartic e τ
      (fun p ↦ if p ∈ P then 1 else 0) W V
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter] at hs
    rw [hs, hL₁, hQ₂, hF₃, hC₃, hR₄]
    ring
  have hL₁c : ContDiff ℂ 2 L₁ := by
    rw [funext hL₁]
    exact contDiff_sum_halfSum_expProdTaylor_sub_mul e W τ P
      (fun p ↦ ((plaquetteHolonomy e W p : unitary A) : A))
      (fun p ↦ (((plaquetteHolonomy e W p)⁻¹ : unitary A) : A)) 2 1
  have hQ₂c : ContDiff ℂ 2 Q₂ := by
    rw [funext hQ₂]
    exact contDiff_sum_halfSum_expProdTaylor_sub_mul e W τ P
      (fun p ↦ ((plaquetteHolonomy e W p : unitary A) : A))
      (fun p ↦ (((plaquetteHolonomy e W p)⁻¹ : unitary A) : A)) 3 2
  have hF₃c : ContDiff ℂ 2 F₃ := by
    rw [funext hF₃]
    exact contDiff_sum_halfSum_flatCubicTerm e W τ P
  have hC₃c : ContDiff ℂ 2 C₃ := by
    rw [funext hC₃]
    exact contDiff_sum_halfSum_expProdTaylor_sub_mul e W τ P
      (fun p ↦ ((plaquetteHolonomy e W p : unitary A) : A) - 1)
      (fun p ↦ (((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) - 1) 4 3
  have hR₄c : ContDiff ℂ 2 R₄ := by
    rw [funext hR₄]
    exact contDiff_sum_halfSum_prod_exp_sub_expProdTaylor_mul e W τ P
      (fun p ↦ ((plaquetteHolonomy e W p : unitary A) : A))
      (fun p ↦ (((plaquetteHolonomy e W p)⁻¹ : unitary A) : A)) 4
  have hL₁h (s : ℂ) (V : LatticeLink X ι → A) : L₁ (s • V) = s • L₁ V := by
    rw [hL₁, hL₁]
    simpa only [pow_one] using sum_halfSum_expProdTaylor_succ_sub_mul_smul e W τ P
      (fun p ↦ ((plaquetteHolonomy e W p : unitary A) : A))
      (fun p ↦ (((plaquetteHolonomy e W p)⁻¹ : unitary A) : A)) 1 s V
  have hQ₂h (s : ℂ) (V : LatticeLink X ι → A) : Q₂ (s • V) = s ^ 2 • Q₂ V := by
    rw [hQ₂, hQ₂]
    simpa only using sum_halfSum_expProdTaylor_succ_sub_mul_smul e W τ P
      (fun p ↦ ((plaquetteHolonomy e W p : unitary A) : A))
      (fun p ↦ (((plaquetteHolonomy e W p)⁻¹ : unitary A) : A)) 2 s V
  have hF₃h (s : ℂ) (V : LatticeLink X ι → A) : F₃ (s • V) = s ^ 3 • F₃ V := by
    rw [hF₃, hF₃]
    exact sum_halfSum_flatCubicTerm_smul e W τ P s V
  have hC₃h (s : ℂ) (V : LatticeLink X ι → A) : C₃ (s • V) = s ^ 3 • C₃ V := by
    rw [hC₃, hC₃]
    simpa only using sum_halfSum_expProdTaylor_succ_sub_mul_smul e W τ P
      (fun p ↦ ((plaquetteHolonomy e W p : unitary A) : A) - 1)
      (fun p ↦ (((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) - 1) 3 s V
  have hR0 := fderiv_quarticRemainder_halfSum_zero e W τ P hR₄
  have hR1 : fderiv ℂ (fun V ↦ -R₄ V) 0 = 0 := by rw [fderiv_fun_neg, hR0.1, neg_zero]
  have hn : fderiv ℂ (fun V ↦ -R₄ V) = fun V ↦ -fderiv ℂ R₄ V :=
    funext fun V ↦ fderiv_fun_neg
  have hR2 : fderiv ℂ (fderiv ℂ (fun V ↦ -R₄ V)) 0 = 0 := by
    rw [hn, fderiv_fun_neg, hR0.2, neg_zero]
  refine ⟨hsplit, fun Z ↦ ?_⟩
  exact fderiv_zero_apply_eq_and_fderiv_fderiv_zero_apply_apply_eq_of_homogeneous (𝕜 := ℂ)
    (g₁ := fun V ↦ -L₁ V) (g₂ := fun V ↦ -Q₂ V) (g₃ := fun V ↦ -F₃ V - C₃ V)
    (R := fun V ↦ -R₄ V) (weightedWilsonActionC e τ (fun p ↦ if p ∈ P then 1 else 0) W 0)
    hsplit hL₁c.neg hQ₂c.neg (hF₃c.neg.sub hC₃c) hR₄c.neg
    (fun s V ↦ by simp only [hL₁h, smul_neg]) (fun s V ↦ by simp only [hQ₂h, smul_neg])
    (fun s V ↦ by simp only [hF₃h, hC₃h, smul_sub, smul_neg]) hR1 hR2 Z

/-- **The cubic part of a product of exponentials under a trace is bounded by its sum**: for an
`ℝ`-linear `τ : 𝔸 → ℂ` with `τ (a b) = τ (b a)` and `‖τ a‖ ≤ M ‖a‖`,
`‖τ ((T₄ - T₃) X)‖ ≤ 2/3 · M ‖S‖ σ²`, `S = ∑ xᵢ`, `σ = ∑ ‖xᵢ‖`
(`List.trace_expProdTaylor_four_sub_three_of_complex`,
`List.norm_expProdDeriv₂_sub_sum_mul_sum_le`). -/
theorem _root_.List.norm_trace_expProdTaylor_four_sub_three_le {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] (τ : 𝔸 →ₗ[ℝ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a)) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ a, ‖τ a‖ ≤ M * ‖a‖) (X : List 𝔸) :
    ‖τ (List.expProdTaylor 4 X - List.expProdTaylor 3 X)‖ ≤
      2 / 3 * M * ‖X.sum‖ * (X.map (‖·‖)).sum ^ 2 := by
  rw [List.trace_expProdTaylor_four_sub_three_of_complex τ hτ X]
  have hS := List.norm_sum_le_sum_map_norm X
  have hq : 0 ≤ (X.map fun x ↦ ‖x‖ ^ 2).sum := List.sum_nonneg fun _ hy ↦ by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy; exact sq_nonneg _
  have hC := (List.norm_expProdDeriv₂_sub_sum_mul_sum_le X).trans (sub_le_self _ hq)
  have hS0 := norm_nonneg X.sum
  have h3 : ‖X.sum ^ 3‖ ≤ ‖X.sum‖ * (X.map (‖·‖)).sum ^ 2 := by
    refine (norm_pow_le' _ (by norm_num)).trans ?_
    calc ‖X.sum‖ ^ 3 = ‖X.sum‖ * ‖X.sum‖ ^ 2 := by ring
      _ ≤ ‖X.sum‖ * (X.map (‖·‖)).sum ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS0 hS 2) hS0
  have h1 : ‖τ (X.sum ^ 3)‖ ≤ M * (‖X.sum‖ * (X.map (‖·‖)).sum ^ 2) :=
    (hM _).trans (mul_le_mul_of_nonneg_left h3 hM0)
  have h2 : ‖τ (X.sum * (List.expProdDeriv₂ X - X.sum * X.sum))‖ ≤
      M * (‖X.sum‖ * (X.map (‖·‖)).sum ^ 2) :=
    (hM _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left hC hS0)) hM0)
  have e6 : ‖τ (X.sum ^ 3) / 6‖ = ‖τ (X.sum ^ 3)‖ / 6 := by rw [norm_div]; norm_num
  have e2 : ‖τ (X.sum * (List.expProdDeriv₂ X - X.sum * X.sum)) / 2‖ =
      ‖τ (X.sum * (List.expProdDeriv₂ X - X.sum * X.sum))‖ / 2 := by rw [norm_div]; norm_num
  refine (norm_add_le _ _).trans ?_
  rw [e6, e2]
  linarith

/-- **The flat cubic of one plaquette**: for a trace `τ` and generators `g`,
`‖½ (τ ((T₄ - T₃)(i g)) + τ ((T₄ - T₃)(-i g^{rev})))‖ ≤ ‖τ‖ ‖∑ g‖ (∑ ‖g‖)²`
(`List.norm_trace_expProdTaylor_four_sub_three_le`). -/
theorem norm_halfSum_trace_flatCubic_le (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (g : List A) :
    ‖(2 : ℂ)⁻¹ * (τ (List.expProdTaylor 4 (g.map (Complex.I • ·)) -
        List.expProdTaylor 3 (g.map (Complex.I • ·))) +
      τ (List.expProdTaylor 4 (g.reverse.map ((-Complex.I) • ·)) -
        List.expProdTaylor 3 (g.reverse.map ((-Complex.I) • ·))))‖ ≤
      ‖τ‖ * (‖g.sum‖ * (g.map (‖·‖)).sum ^ 2) := by
  have hM : ∀ a, ‖((τ : A →ₗ[ℂ] ℂ).restrictScalars ℝ) a‖ ≤ ‖τ‖ * ‖a‖ := fun a ↦ τ.le_opNorm a
  have hτ' : ∀ a b, ((τ : A →ₗ[ℂ] ℂ).restrictScalars ℝ) (a * b) =
      ((τ : A →ₗ[ℂ] ℂ).restrictScalars ℝ) (b * a) := fun a b ↦ hτ a b
  have h1 := List.norm_trace_expProdTaylor_four_sub_three_le _ hτ' (norm_nonneg τ) hM
    (g.map (Complex.I • ·))
  have h2 := List.norm_trace_expProdTaylor_four_sub_three_le _ hτ' (norm_nonneg τ) hM
    (g.reverse.map ((-Complex.I) • ·))
  obtain ⟨s1, n1⟩ := List.norm_sum_map_smul_of_norm_eq_one Complex.norm_I g
  obtain ⟨s2, n2⟩ := List.norm_sum_map_smul_of_norm_eq_one (c := -Complex.I)
    (by rw [norm_neg, Complex.norm_I]) g.reverse
  have hr1 : ‖g.reverse.sum‖ = ‖g.sum‖ := by rw [List.sum_reverse]
  have hr2 : (g.reverse.map (‖·‖)).sum = (g.map (‖·‖)).sum := by
    rw [List.map_reverse, List.sum_reverse]
  rw [s1, n1] at h1
  rw [s2, n2, hr1, hr2] at h2
  simp only [LinearMap.coe_restrictScalars, ContinuousLinearMap.coe_coe] at h1 h2
  have hS : 0 ≤ ‖τ‖ * (‖g.sum‖ * (g.map (‖·‖)).sum ^ 2) := by positivity
  have h2n : ‖(2 : ℂ)⁻¹‖ = 1 / 2 := by rw [norm_inv]; norm_num
  refine (norm_mul_le _ _).trans ?_
  rw [h2n]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans ?_
  linarith

/-- **The cubic part carrying the background defect, one plaquette**: for a unitary `u` and
generators `g`, `‖½ (τ ((T₄ - T₃)(i g) (u - 1)) + τ ((u⁻¹ - 1) (T₄ - T₃)(-i g^{rev})))‖ ≤
‖τ‖ ‖u - 1‖ (∑ ‖g‖)³` (`List.norm_expProdTaylor_succ_sub_le`). -/
theorem norm_halfSum_trace_cubic_mul_sub_one_le [Nontrivial A] (τ : A →L[ℂ] ℂ) (u : unitary A)
    (g : List A) :
    ‖(2 : ℂ)⁻¹ * (τ ((List.expProdTaylor 4 (g.map (Complex.I • ·)) -
        List.expProdTaylor 3 (g.map (Complex.I • ·))) * ((u : A) - 1)) +
      τ ((((u⁻¹ : unitary A) : A) - 1) *
        (List.expProdTaylor 4 (g.reverse.map ((-Complex.I) • ·)) -
          List.expProdTaylor 3 (g.reverse.map ((-Complex.I) • ·)))))‖ ≤
      ‖τ‖ * (‖(u : A) - 1‖ * (g.map (‖·‖)).sum ^ 3) := by
  obtain ⟨-, n1⟩ := List.norm_sum_map_smul_of_norm_eq_one Complex.norm_I g
  obtain ⟨-, n2⟩ := List.norm_sum_map_smul_of_norm_eq_one (c := -Complex.I)
    (by rw [norm_neg, Complex.norm_I]) g.reverse
  have hr2 : (g.reverse.map (‖·‖)).sum = (g.map (‖·‖)).sum := by
    rw [List.map_reverse, List.sum_reverse]
  have hf : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  have h1 : ‖List.expProdTaylor 4 (g.map (Complex.I • ·)) -
      List.expProdTaylor 3 (g.map (Complex.I • ·))‖ ≤ (g.map (‖·‖)).sum ^ 3 / 6 := by
    have h := List.norm_expProdTaylor_succ_sub_le 3 (g.map (Complex.I • ·))
    rw [n1, hf] at h
    exact h
  have h2 : ‖List.expProdTaylor 4 (g.reverse.map ((-Complex.I) • ·)) -
      List.expProdTaylor 3 (g.reverse.map ((-Complex.I) • ·))‖ ≤ (g.map (‖·‖)).sum ^ 3 / 6 := by
    have h := List.norm_expProdTaylor_succ_sub_le 3 (g.reverse.map ((-Complex.I) • ·))
    rw [n2, hr2, hf] at h
    exact h
  have hu := CStarRing.norm_coe_unitary_inv_sub_one u
  generalize List.expProdTaylor 4 (g.map (Complex.I • ·)) -
    List.expProdTaylor 3 (g.map (Complex.I • ·)) = D at h1 ⊢
  generalize List.expProdTaylor 4 (g.reverse.map ((-Complex.I) • ·)) -
    List.expProdTaylor 3 (g.reverse.map ((-Complex.I) • ·)) = D' at h2 ⊢
  have hσ : 0 ≤ (g.map (‖·‖)).sum := List.sum_nonneg fun _ hy ↦ by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy; exact norm_nonneg _
  have t1 : ‖τ (D * ((u : A) - 1))‖ ≤ ‖τ‖ * ((g.map (‖·‖)).sum ^ 3 / 6 * ‖(u : A) - 1‖) :=
    (τ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))) (norm_nonneg _))
  have t2 : ‖τ ((((u⁻¹ : unitary A) : A) - 1) * D')‖ ≤
      ‖τ‖ * (‖(u : A) - 1‖ * ((g.map (‖·‖)).sum ^ 3 / 6)) := by
    refine (τ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_)
      (norm_nonneg _))
    rw [hu]
    exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  have h2n : ‖(2 : ℂ)⁻¹‖ = 1 / 2 := by rw [norm_inv]; norm_num
  have hS : 0 ≤ ‖τ‖ * (‖(u : A) - 1‖ * (g.map (‖·‖)).sum ^ 3) := by positivity
  refine (norm_mul_le _ _).trans ?_
  rw [h2n]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans ?_
  linarith

/-- **The quartic remainder of one plaquette**: for a unitary `u` and generators `g`,
`‖½ (τ ((∏ exp - T₄)(i g) u) + τ (u⁻¹ (∏ exp - T₄)(-i g^{rev})))‖ ≤ ‖τ‖ (∑ ‖g‖)⁴ e^{∑ ‖g‖}`
(`List.norm_prod_exp_sub_expProdTaylor_le`, `Real.exp_sub_sum_range_le_pow_mul_exp`). -/
theorem norm_halfSum_trace_quarticRemainder_le [Nontrivial A] (τ : A →L[ℂ] ℂ) (u : unitary A)
    (g : List A) :
    ‖(2 : ℂ)⁻¹ * (τ ((((g.map (Complex.I • ·)).map exp).prod -
        List.expProdTaylor 4 (g.map (Complex.I • ·))) * (u : A)) +
      τ (((u⁻¹ : unitary A) : A) * (((g.reverse.map ((-Complex.I) • ·)).map exp).prod -
        List.expProdTaylor 4 (g.reverse.map ((-Complex.I) • ·)))))‖ ≤
      ‖τ‖ * ((g.map (‖·‖)).sum ^ 4 * Real.exp (g.map (‖·‖)).sum) := by
  have h1 := List.norm_prod_exp_sub_expProdTaylor_le 4 (g.map (Complex.I • ·))
  have h2 := List.norm_prod_exp_sub_expProdTaylor_le 4 (g.reverse.map ((-Complex.I) • ·))
  obtain ⟨-, n1⟩ := List.norm_sum_map_smul_of_norm_eq_one Complex.norm_I g
  obtain ⟨-, n2⟩ := List.norm_sum_map_smul_of_norm_eq_one (c := -Complex.I)
    (by rw [norm_neg, Complex.norm_I]) g.reverse
  have hr2 : (g.reverse.map (‖·‖)).sum = (g.map (‖·‖)).sum := by
    rw [List.map_reverse, List.sum_reverse]
  rw [n1] at h1
  rw [n2, hr2] at h2
  have hσ : 0 ≤ (g.map (‖·‖)).sum := List.sum_nonneg fun _ hy ↦ by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy; exact norm_nonneg _
  have he := Real.exp_sub_sum_range_le_pow_mul_exp 4 hσ
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf] at he
  generalize ((g.map (Complex.I • ·)).map exp).prod -
    List.expProdTaylor 4 (g.map (Complex.I • ·)) = R at h1 ⊢
  generalize ((g.reverse.map ((-Complex.I) • ·)).map exp).prod -
    List.expProdTaylor 4 (g.reverse.map ((-Complex.I) • ·)) = R' at h2 ⊢
  have hu1 : ‖(u : A)‖ = 1 := CStarRing.norm_coe_unitary u
  have hu2 : ‖((u⁻¹ : unitary A) : A)‖ = 1 := CStarRing.norm_coe_unitary u⁻¹
  have t1 : ‖τ (R * (u : A))‖ ≤ ‖τ‖ * ‖R‖ := by
    refine (τ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_)
      (norm_nonneg _))
    rw [hu1, mul_one]
  have t2 : ‖τ (((u⁻¹ : unitary A) : A) * R')‖ ≤ ‖τ‖ * ‖R'‖ := by
    refine (τ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_)
      (norm_nonneg _))
    rw [hu2, one_mul]
  have hτ0 := norm_nonneg τ
  have k1 : ‖τ‖ * ‖R‖ ≤ ‖τ‖ * ((g.map (‖·‖)).sum ^ 4 * Real.exp (g.map (‖·‖)).sum / 24) :=
    mul_le_mul_of_nonneg_left (h1.trans he) hτ0
  have k2 : ‖τ‖ * ‖R'‖ ≤ ‖τ‖ * ((g.map (‖·‖)).sum ^ 4 * Real.exp (g.map (‖·‖)).sum / 24) :=
    mul_le_mul_of_nonneg_left (h2.trans he) hτ0
  have hS : 0 ≤ ‖τ‖ * ((g.map (‖·‖)).sum ^ 4 * Real.exp (g.map (‖·‖)).sum) := by positivity
  have h2n : ‖(2 : ℂ)⁻¹‖ = 1 / 2 := by rw [norm_inv]; norm_num
  refine (norm_mul_le _ _).trans ?_
  rw [h2n]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans ?_
  have e : ‖τ‖ * ((g.map (‖·‖)).sum ^ 4 * Real.exp (g.map (‖·‖)).sum / 24) =
      (‖τ‖ * ((g.map (‖·‖)).sum ^ 4 * Real.exp (g.map (‖·‖)).sum)) / 24 := by ring
  rw [e] at k1 k2
  linarith

/-- **The flat cubic over a plaquette set** (`norm_halfSum_trace_flatCubic_le` summed). -/
theorem norm_sum_halfSum_trace_flatCubic_le (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (P : Finset (LatticePlaquette X ι)) (Z : LatticeLink X ι → A) :
    ‖∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ (List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
          (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
            (squareWord p)).map (Complex.I • ·))) +
        τ (List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).reverse.map
          ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
            (squareWord p)).reverse.map ((-Complex.I) • ·))))‖ ≤
      ‖τ‖ * ∑ p ∈ P, ‖(covPathGens e W Z p.site (squareWord p)).sum‖ *
        ((covPathGens e W Z p.site (squareWord p)).map (‖·‖)).sum ^ 2 := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ ↦
    norm_halfSum_trace_flatCubic_le τ hτ (covPathGens e W Z p.site (squareWord p))

/-- **The cubic carrying the background defect over a plaquette set**
(`norm_halfSum_trace_cubic_mul_sub_one_le` summed). -/
theorem norm_sum_halfSum_trace_cubic_mul_sub_one_le [Nontrivial A] (τ : A →L[ℂ] ℂ)
    (P : Finset (LatticePlaquette X ι)) (Z : LatticeLink X ι → A) :
    ‖∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ ((List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
          (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
            (squareWord p)).map (Complex.I • ·))) *
              (((plaquetteHolonomy e W p : unitary A) : A) - 1)) +
        τ (((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) - 1) *
          (List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
              (squareWord p)).reverse.map ((-Complex.I) • ·)))))‖ ≤
      ‖τ‖ * ∑ p ∈ P, ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ *
        ((covPathGens e W Z p.site (squareWord p)).map (‖·‖)).sum ^ 3 := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ ↦ norm_halfSum_trace_cubic_mul_sub_one_le τ
    (plaquetteHolonomy e W p) (covPathGens e W Z p.site (squareWord p))

/-- **The quartic remainder over a plaquette set** (`norm_halfSum_trace_quarticRemainder_le`
summed). -/
theorem norm_sum_halfSum_trace_quarticRemainder_le [Nontrivial A] (τ : A →L[ℂ] ℂ)
    (P : Finset (LatticePlaquette X ι)) (Z : LatticeLink X ι → A) :
    ‖∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ (((((covPathGens e W Z p.site (squareWord p)).map (Complex.I • ·)).map exp).prod -
          List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
            (Complex.I • ·))) * ((plaquetteHolonomy e W p : unitary A) : A)) +
        τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) *
          ((((covPathGens e W Z p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·)).map exp).prod - List.expProdTaylor 4
              ((covPathGens e W Z p.site (squareWord p)).reverse.map ((-Complex.I) • ·)))))‖ ≤
      ‖τ‖ * ∑ p ∈ P, ((covPathGens e W Z p.site (squareWord p)).map (‖·‖)).sum ^ 4 *
        Real.exp ((covPathGens e W Z p.site (squareWord p)).map (‖·‖)).sum := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ ↦ norm_halfSum_trace_quarticRemainder_le τ
    (plaquetteHolonomy e W p) (covPathGens e W Z p.site (squareWord p))

/-- **The holomorphic Wilson action minus its Taylor polynomial of order two at a background**
(CMP 102b (31), (36)–(40), B.md:59–119, for a trace `τ`): with `g_p` the covariant generators of
`∂p` (`covPathGens`), `m_p = ∑ ‖g_p‖` and `W_p` the background holonomy,
`|𝒜(Z) - 𝒜(0) - 𝒜′(0) Z - ½ 𝒜″(0) Z Z| ≤ ‖τ‖ ∑_p (‖∑ g_p‖ m_p² + ‖W_p - 1‖ m_p³ + m_p⁴ e^{m_p})`:
the remainder is the flat cubic, the cubic carrying `W_p - 1` and the part of degree `≥ 4`
(`weightedWilsonActionC_split_and_fderiv_zero_apply_eq`), and under the trace the flat cubic only
sees the curl `∑ g_p` (`norm_halfSum_trace_flatCubic_le`). -/
theorem norm_weightedWilsonActionC_sub_taylor_two_le [Fintype X] [Fintype ι] [Nontrivial A]
    (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (Z : LatticeLink X ι → A) :
    ‖weightedWilsonActionC e τ (fun _ ↦ 1) W Z - weightedWilsonActionC e τ (fun _ ↦ 1) W 0 -
        fderiv ℂ (weightedWilsonActionC e τ (fun _ ↦ 1) W) 0 Z -
        (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ (fun _ ↦ 1) W)) 0 Z Z‖ ≤
      ‖τ‖ * ∑ p, (‖(covPathGens e W Z p.site (squareWord p)).sum‖ *
          ((covPathGens e W Z p.site (squareWord p)).map (‖·‖)).sum ^ 2 +
        ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ *
          ((covPathGens e W Z p.site (squareWord p)).map (‖·‖)).sum ^ 3 +
        ((covPathGens e W Z p.site (squareWord p)).map (‖·‖)).sum ^ 4 *
          Real.exp ((covPathGens e W Z p.site (squareWord p)).map (‖·‖)).sum) := by
  classical
  have hc : (fun _ : LatticePlaquette X ι ↦ (1 : ℂ)) =
      fun p ↦ if p ∈ (Finset.univ : Finset (LatticePlaquette X ι)) then 1 else 0 :=
    funext fun p ↦ by simp
  rw [hc]
  obtain ⟨hsplit, hd⟩ := weightedWilsonActionC_split_and_fderiv_zero_apply_eq e W τ Finset.univ
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hlin : ∀ a L Q F C R : ℂ,
      a + -L + -Q + (-F - C) + -R - a - -L - 1 / 2 * ((2 : ℂ) • -Q) = -(F + C + R) :=
    fun _ _ _ _ _ _ ↦ by simp only [smul_eq_mul]; ring
  rw [hsplit Z, (hd Z).1, (hd Z).2, hlin, norm_neg]
  have h1 := norm_sum_halfSum_trace_flatCubic_le e W τ hτ Finset.univ Z
  have h2 := norm_sum_halfSum_trace_cubic_mul_sub_one_le e W τ Finset.univ Z
  have h3 := norm_sum_halfSum_trace_quarticRemainder_le e W τ Finset.univ Z
  refine (norm_add₃_le).trans ((add_le_add (add_le_add h1 h2) h3).trans (le_of_eq ?_))
  rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

open scoped _root_.Matrix.Norms.L2Operator in
/-- **Witness of the trace hypothesis of `norm_weightedWilsonActionC_sub_taylor_two_le` in a
non-commutative C⋆-algebra**: on `M₂(ℂ)` (L² operator norm) the matrix trace is a continuous
trace, nonzero, and the algebra is non-commutative. Exercises: (iii) non-degeneracy of the algebra
(`E₀₁ E₁₀ ≠ E₁₀ E₀₁`, `τ 1 = 2`); nothing is claimed about the bound's two sides. -/
theorem exists_trace_matrix_fin_two_witness :
    ∃ τ : _root_.Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ, (∀ a b, τ (a * b) = τ (b * a)) ∧ τ 1 ≠ 0 ∧
      ∃ a b : _root_.Matrix (Fin 2) (Fin 2) ℂ, a * b ≠ b * a := by
  refine ⟨LinearMap.toContinuousLinearMap (_root_.Matrix.traceLinearMap (Fin 2) ℂ ℂ),
    fun a b ↦ ?_, ?_, _root_.Matrix.single 0 1 1, _root_.Matrix.single 1 0 1, ?_⟩
  · simp only [LinearMap.coe_toContinuousLinearMap', _root_.Matrix.traceLinearMap_apply]
    exact _root_.Matrix.trace_mul_comm a b
  · simp only [LinearMap.coe_toContinuousLinearMap', _root_.Matrix.traceLinearMap_apply,
      _root_.Matrix.trace_one, Fintype.card_fin]
    norm_num
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [_root_.Matrix.mul_apply, _root_.Matrix.single] at h00

/-! ### Axiom guards -/

/-- info: 'LatticeGauge.sum_map_norm_pathLinks_squareWord_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_map_norm_pathLinks_squareWord_le

/-- info: 'LatticeGauge.norm_fderiv_quarticRemainder_halfSum_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_fderiv_quarticRemainder_halfSum_le

/-- info: 'LatticeGauge.fderiv_quarticRemainder_halfSum_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_quarticRemainder_halfSum_zero

/-- info: 'LatticeGauge.weightedWilsonActionC_split_and_fderiv_zero_apply_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weightedWilsonActionC_split_and_fderiv_zero_apply_eq

/-- info: 'List.norm_trace_expProdTaylor_four_sub_three_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms List.norm_trace_expProdTaylor_four_sub_three_le

/-- info: 'LatticeGauge.norm_halfSum_trace_flatCubic_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_halfSum_trace_flatCubic_le

/-- info: 'LatticeGauge.norm_halfSum_trace_cubic_mul_sub_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_halfSum_trace_cubic_mul_sub_one_le

/-- info: 'LatticeGauge.norm_halfSum_trace_quarticRemainder_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_halfSum_trace_quarticRemainder_le

/-- info: 'LatticeGauge.norm_weightedWilsonActionC_sub_taylor_two_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_weightedWilsonActionC_sub_taylor_two_le

/-- info: 'LatticeGauge.exists_trace_matrix_fin_two_witness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_trace_matrix_fin_two_witness

/-- info: 'LatticeGauge.norm_sum_halfSum_trace_flatCubic_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_sum_halfSum_trace_flatCubic_le

/-- info: 'LatticeGauge.norm_sum_halfSum_trace_cubic_mul_sub_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_sum_halfSum_trace_cubic_mul_sub_one_le

/-- info: 'LatticeGauge.norm_sum_halfSum_trace_quarticRemainder_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_sum_halfSum_trace_quarticRemainder_le

end LatticeGauge
