/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChamberFisherInformation
public import GibbsMeasure.Model.AbelianGauge.BoxIsometryAverageBounds

/-!
# The weighted Schwarz inequality for the score of the field shift

On the chamber law of a finite torus, let `h_a ≥ 0` be weights with `∑_a h_a ≤ 1`, `G` a bounded
function, all differentiable along the real translations by one-cochains `u_a`, with
`|∂_{u_a} h_a| ≤ D_a`. The integration by parts `E[∂_u Φ] = -E[Φ s_u]`
(`integral_deriv_chamberLaw_eq_neg_integral_mul_chamberScore_of_poly`) with `Φ = h_a G`, the
Schwarz inequality and `(∑_a h_a s_a)² ≤ ∑_a h_a s_a²` give

  `|E ∑_a h_a ∂_{u_a} G| ≤ (E G²)^{1/2} (∑_a E[h_a s_{u_a}²])^{1/2} + sup |G| ∑_a D_a`

(`abs_integral_sum_mul_deriv_le_chamberLaw`). On the antiperiodic cubic torus `C(2N)`, with the
weights `h_{a,ℓ}` the box averages of local functions `Ψ_a` read through the periodic extension of
the field strength and `ℓ < N`, the derivative bound of the weights makes the remainder
`c' / |Λ_ℓ|`: this is [QCM1, Theorem 7.4, proof Step 3] (`QED3/QED3_supplement.tex` L6032–6046),
`abs_integral_sum_boxIsometryAverage_mul_deriv_le_cubic`, with
`c' = sup |G| ∑_a C₁(a) |S_a| ‖d u_a‖₁` explicit and independent of `ℓ` and `N`.
At one weight `Ψ = 1` it is the Fisher bound `|E ∂_u G| ≤ (E G²)^{1/2} I_n(u)^{1/2}`
(`abs_integral_deriv_le_sqrt_mul_sqrt_cubic`).
-/

@[expose] public section

open MeasureTheory CubicalCochain Finset Real AffineSignedPerm

/-- **Weighted Cauchy–Schwarz**: for `h ≥ 0` with `∑ h ≤ 1`, `(∑ h x)² ≤ ∑ h x²`. -/
theorem Finset.sq_sum_mul_le_sum_mul_sq_of_sum_le_one {α : Type*} (A : Finset α) {h x : α → ℝ}
    (h0 : ∀ a ∈ A, 0 ≤ h a) (h1 : ∑ a ∈ A, h a ≤ 1) :
    (∑ a ∈ A, h a * x a) ^ 2 ≤ ∑ a ∈ A, h a * x a ^ 2 := by
  have hcs := sum_mul_sq_le_sq_mul_sq A (fun a ↦ √(h a)) (fun a ↦ √(h a) * x a)
  have e1 : ∑ a ∈ A, √(h a) * (√(h a) * x a) = ∑ a ∈ A, h a * x a :=
    sum_congr rfl fun a ha ↦ by rw [← mul_assoc, mul_self_sqrt (h0 a ha)]
  have e2 : ∑ a ∈ A, √(h a) ^ 2 = ∑ a ∈ A, h a := sum_congr rfl fun a ha ↦ sq_sqrt (h0 a ha)
  have e3 : ∑ a ∈ A, (√(h a) * x a) ^ 2 = ∑ a ∈ A, h a * x a ^ 2 :=
    sum_congr rfl fun a ha ↦ by rw [mul_pow, sq_sqrt (h0 a ha)]
  rw [e1, e2, e3] at hcs
  have hnn : 0 ≤ ∑ a ∈ A, h a * x a ^ 2 := sum_nonneg fun a ha ↦ mul_nonneg (h0 a ha) (sq_nonneg _)
  exact hcs.trans ((mul_le_mul_of_nonneg_right h1 hnn).trans_eq (one_mul _))

/-- The box average of a continuous function of the fields is continuous. -/
theorem AffineSignedPerm.continuous_boxIsometryAverage {d : ℕ} (ℓ k : ℕ)
    {Ψ : (CubicalCell (Fin d → ℤ) (Fin d) k → ℝ) → ℝ} (hΨ : Continuous Ψ) :
    Continuous (boxIsometryAverage d ℓ k Ψ) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦
    hΨ.comp (continuous_fieldPull _ k))

namespace AbelianGauge

section Weight

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (σ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) {r : ℝ}

/-- **The weighted Schwarz inequality for the score** ([QCM1, Theorem 7.4, proof Step 3],
`QED3/QED3_supplement.tex` L6043–6046, for general weights): on the chamber law (a probability
measure) of any finite torus, for weights `h_a ≥ 0` with `∑_{a ∈ A} h_a ≤ 1` and a function `G`
with `|G| ≤ C_G`, all measurable and differentiable along the translations by `u_a`, with
`|∂_{u_a} G| ≤ C'` and `|∂_{u_a} h_a| ≤ D_a`,
`|E ∑_a h_a ∂_{u_a} G| ≤ (E G²)^{1/2} (∑_a E[h_a s_{u_a}²])^{1/2} + C_G ∑_a D_a`. -/
theorem abs_integral_sum_mul_deriv_le_chamberLaw (hr : 0 < r)
    [IsProbabilityMeasure (chamberLaw p σ w ρ M τ r)] {α : Type*} (A : Finset α)
    (u : α → CubicalCell X (Fin (n + 1)) 1 → ℝ)
    {h h' G' : α → Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℝ}
    {G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℝ}
    (hhm : ∀ a, AEStronglyMeasurable (h a)) (hGm : AEStronglyMeasurable G)
    (hh : ∀ a c, HasDerivAt (fun t : ℝ ↦ h a (c + realShift _ r 1 (t • u a))) (h' a c) 0)
    (hG : ∀ a c, HasDerivAt (fun t : ℝ ↦ G (c + realShift _ r 1 (t • u a))) (G' a c) 0)
    (h0 : ∀ a c, 0 ≤ h a c) (h1 : ∀ c, ∑ a ∈ A, h a c ≤ 1) {CG CG' : ℝ}
    (hGb : ∀ c, |G c| ≤ CG) (hG'b : ∀ a c, |G' a c| ≤ CG') {D : α → ℝ}
    (hh'b : ∀ a c, |h' a c| ≤ D a) :
    |∫ c, ∑ a ∈ A, h a c * G' a c ∂chamberLaw p σ w ρ M τ r| ≤
      √(∫ c, G c ^ 2 ∂chamberLaw p σ w ρ M τ r) *
        √(∑ a ∈ A, ∫ c, h a c * chamberScore p σ w ρ M τ (u a) c ^ 2
          ∂chamberLaw p σ w ρ M τ r) + CG * ∑ a ∈ A, D a := by
  have hac : chamberLaw p σ w ρ M τ r ≪ volume := withDensity_absolutelyContinuous _ _
  have hflow (a : α) : ∀ t : ℝ, MeasurePreserving
      (fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦ c + realShift _ r 1 (t • u a))
      volume volume := fun t ↦ measurePreserving_add_right hr _
  have hh'm (a : α) : AEStronglyMeasurable (h' a) (chamberLaw p σ w ρ M τ r) :=
    (aestronglyMeasurable_of_hasDerivAt_flow (hflow a) (hhm a) (hh a)).mono_ac hac
  have hG'm (a : α) : AEStronglyMeasurable (G' a) (chamberLaw p σ w ρ M τ r) :=
    (aestronglyMeasurable_of_hasDerivAt_flow (hflow a) hGm (hG a)).mono_ac hac
  have hhm' (a : α) : AEStronglyMeasurable (h a) (chamberLaw p σ w ρ M τ r) :=
    (hhm a).mono_ac hac
  have hGm' : AEStronglyMeasurable G (chamberLaw p σ w ρ M τ r) := hGm.mono_ac hac
  have hsm (a : α) : AEStronglyMeasurable (chamberScore p σ w ρ M τ (u a))
      (chamberLaw p σ w ρ M τ r) :=
    (aestronglyMeasurable_chamberScore p σ w ρ M τ hr (u a)).mono_ac hac
  have hs2 (a : α) := integrable_sq_chamberScore_chamberLaw p σ w ρ M τ hr (u a)
  have hs1 (a : α) : Integrable (chamberScore p σ w ρ M τ (u a)) (chamberLaw p σ w ρ M τ r) :=
    ((integrable_const (1 : ℝ)).add (hs2 a)).mono' (hsm a) (ae_of_all _ fun c ↦ by
      simp only [Pi.add_apply, Real.norm_eq_abs]
      nlinarith [abs_nonneg (chamberScore p σ w ρ M τ (u a) c),
        sq_abs (chamberScore p σ w ρ M τ (u a) c),
        sq_nonneg (|chamberScore p σ w ρ M τ (u a) c| - 1)])
  have hle1 (a : α) (ha : a ∈ A) (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
      h a c ≤ 1 :=
    (single_le_sum (f := fun b ↦ h b c) (fun b _ ↦ h0 b c) ha).trans (h1 c)
  have hCG : 0 ≤ CG := (abs_nonneg _).trans (hGb 0)
  have hCG' (a : α) : 0 ≤ CG' := (abs_nonneg _).trans (hG'b a 0)
  have hD (a : α) : 0 ≤ D a := (abs_nonneg _).trans (hh'b a 0)
  have i1 (a : α) : Integrable (fun c ↦ h' a c * G c) (chamberLaw p σ w ρ M τ r) :=
    Integrable.of_bound ((hh'm a).mul hGm') (D a * CG) (ae_of_all _ fun c ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hh'b a c) (hGb c) (abs_nonneg _) (hD a))
  have i2 (a : α) (ha : a ∈ A) : Integrable (fun c ↦ h a c * G' a c)
      (chamberLaw p σ w ρ M τ r) :=
    Integrable.of_bound ((hhm' a).mul (hG'm a)) (1 * CG') (ae_of_all _ fun c ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0 a c)]
      exact mul_le_mul (hle1 a ha c) (hG'b a c) (abs_nonneg _) zero_le_one)
  have i3 (a : α) (ha : a ∈ A) : Integrable
      (fun c ↦ G c * (h a c * chamberScore p σ w ρ M τ (u a) c)) (chamberLaw p σ w ρ M τ r) :=
    ((hs1 a).norm.const_mul CG).mono' (hGm'.mul ((hhm' a).mul (hsm a))) (ae_of_all _ fun c ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (h0 a c), Real.norm_eq_abs]
      calc |G c| * (h a c * |chamberScore p σ w ρ M τ (u a) c|)
          ≤ CG * (1 * |chamberScore p σ w ρ M τ (u a) c|) :=
            mul_le_mul (hGb c) (mul_le_mul_of_nonneg_right (hle1 a ha c) (abs_nonneg _))
              (mul_nonneg (h0 a c) (abs_nonneg _)) hCG
        _ = CG * |chamberScore p σ w ρ M τ (u a) c| := by ring)
  have key (a : α) (ha : a ∈ A) : ∫ c, h a c * G' a c ∂chamberLaw p σ w ρ M τ r =
      -∫ c, G c * (h a c * chamberScore p σ w ρ M τ (u a) c) ∂chamberLaw p σ w ρ M τ r -
        ∫ c, h' a c * G c ∂chamberLaw p σ w ρ M τ r := by
    have hΦ (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) : HasDerivAt
        (fun t : ℝ ↦ h a (c + realShift _ r 1 (t • u a)) * G (c + realShift _ r 1 (t • u a)))
        (h' a c * G c + h a c * G' a c) 0 := by
      have hm := (hh a c).mul (hG a c)
      simp only [zero_smul, map_zero, add_zero] at hm
      exact hm
    have ibp := integral_deriv_chamberLaw_eq_neg_integral_mul_chamberScore_of_poly p σ w ρ M τ hr
      (u a) (Φ := fun c ↦ h a c * G c) (Φ' := fun c ↦ h' a c * G c + h a c * G' a c)
      ((hhm a).mul hGm) hΦ (C := CG + D a * CG + CG') (k := 0)
      (fun c ↦ by
        rw [pow_zero, mul_one, abs_mul, abs_of_nonneg (h0 a c)]
        have e := mul_le_mul (hle1 a ha c) (hGb c) (abs_nonneg _) zero_le_one
        linarith [mul_nonneg (hD a) hCG, hCG' a])
      (fun c ↦ by
        rw [pow_zero, mul_one]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (h0 a c)]
        have e1 := mul_le_mul (hh'b a c) (hGb c) (abs_nonneg _) (hD a)
        have e2 := mul_le_mul (hle1 a ha c) (hG'b a c) (abs_nonneg _) zero_le_one
        linarith)
    beta_reduce at ibp
    rw [integral_add (i1 a) (i2 a ha)] at ibp
    have e : ∫ c, h a c * G c * chamberScore p σ w ρ M τ (u a) c ∂chamberLaw p σ w ρ M τ r =
        ∫ c, G c * (h a c * chamberScore p σ w ρ M τ (u a) c) ∂chamberLaw p σ w ρ M τ r := by
      congr 1
      funext c
      ring
    linarith
  have e2 : ∫ c, G c * ∑ a ∈ A, h a c * chamberScore p σ w ρ M τ (u a) c
      ∂chamberLaw p σ w ρ M τ r =
        ∑ a ∈ A, ∫ c, G c * (h a c * chamberScore p σ w ρ M τ (u a) c)
          ∂chamberLaw p σ w ρ M τ r := by
    rw [← integral_finsetSum A fun a ha ↦ i3 a ha]
    congr 1
    funext c
    rw [mul_sum]
  have hsum : ∫ c, ∑ a ∈ A, h a c * G' a c ∂chamberLaw p σ w ρ M τ r =
      -∫ c, G c * ∑ a ∈ A, h a c * chamberScore p σ w ρ M τ (u a) c
        ∂chamberLaw p σ w ρ M τ r - ∑ a ∈ A, ∫ c, h' a c * G c ∂chamberLaw p σ w ρ M τ r := by
    rw [e2, integral_finsetSum A fun a ha ↦ i2 a ha, sum_congr rfl key, sum_sub_distrib,
      sum_neg_distrib]
  have hX2 (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
      (∑ a ∈ A, h a c * chamberScore p σ w ρ M τ (u a) c) ^ 2 ≤
        ∑ a ∈ A, h a c * chamberScore p σ w ρ M τ (u a) c ^ 2 :=
    Finset.sq_sum_mul_le_sum_mul_sq_of_sum_le_one A (fun a _ ↦ h0 a c) (h1 c)
  have ihs2 (a : α) (ha : a ∈ A) : Integrable
      (fun c ↦ h a c * chamberScore p σ w ρ M τ (u a) c ^ 2) (chamberLaw p σ w ρ M τ r) :=
    (hs2 a).mono' ((hhm' a).mul ((hsm a).pow 2)) (ae_of_all _ fun c ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0 a c), abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_left (sq_nonneg _) (hle1 a ha c))
  have iY : Integrable (fun c ↦ ∑ a ∈ A, h a c * chamberScore p σ w ρ M τ (u a) c ^ 2)
      (chamberLaw p σ w ρ M τ r) := integrable_finsetSum A ihs2
  have iX2 : Integrable (fun c ↦ (∑ a ∈ A, h a c * chamberScore p σ w ρ M τ (u a) c) ^ 2)
      (chamberLaw p σ w ρ M τ r) :=
    iY.mono' ((Finset.aestronglyMeasurable_fun_sum A fun a _ ↦ (hhm' a).mul (hsm a)).pow 2)
      (ae_of_all _ fun c ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hX2 c)
  have iG2 : Integrable (fun c ↦ G c ^ 2) (chamberLaw p σ w ρ M τ r) :=
    Integrable.of_bound (hGm'.pow 2) (CG ^ 2) (ae_of_all _ fun c ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hGb c) 2)
  have iGX : Integrable (fun c ↦ G c * ∑ a ∈ A, h a c * chamberScore p σ w ρ M τ (u a) c)
      (chamberLaw p σ w ρ M τ r) :=
    (integrable_finsetSum A fun a ha ↦ i3 a ha).congr
      (ae_of_all _ fun c ↦ (mul_sum _ _ _).symm)
  have hG20 : 0 ≤ ∫ c, G c ^ 2 ∂chamberLaw p σ w ρ M τ r :=
    integral_nonneg fun c ↦ sq_nonneg _
  have hXY : ∫ c, (∑ a ∈ A, h a c * chamberScore p σ w ρ M τ (u a) c) ^ 2
      ∂chamberLaw p σ w ρ M τ r ≤
        ∑ a ∈ A, ∫ c, h a c * chamberScore p σ w ρ M τ (u a) c ^ 2 ∂chamberLaw p σ w ρ M τ r := by
    rw [← integral_finsetSum A ihs2]
    exact integral_mono iX2 iY hX2
  have hGX : |∫ c, G c * ∑ a ∈ A, h a c * chamberScore p σ w ρ M τ (u a) c
      ∂chamberLaw p σ w ρ M τ r| ≤
        √(∫ c, G c ^ 2 ∂chamberLaw p σ w ρ M τ r) *
          √(∑ a ∈ A, ∫ c, h a c * chamberScore p σ w ρ M τ (u a) c ^ 2
            ∂chamberLaw p σ w ρ M τ r) := by
    rw [← sqrt_mul hG20]
    exact abs_le_sqrt ((sq_integral_mul_le iG2 iX2 iGX).trans
      (mul_le_mul_of_nonneg_left hXY hG20))
  have hrest : |∑ a ∈ A, ∫ c, h' a c * G c ∂chamberLaw p σ w ρ M τ r| ≤ CG * ∑ a ∈ A, D a := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun a _ ↦ ?_
    have hb := norm_integral_le_of_norm_le_const (μ := chamberLaw p σ w ρ M τ r)
      (C := D a * CG) (ae_of_all _ fun c ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hh'b a c) (hGb c) (abs_nonneg _) (hD a))
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at hb
    exact hb.trans_eq (mul_comm _ _)
  rw [hsum]
  have habs := abs_add_le (-∫ c, G c * ∑ a ∈ A, h a c * chamberScore p σ w ρ M τ (u a) c
    ∂chamberLaw p σ w ρ M τ r) (-∑ a ∈ A, ∫ c, h' a c * G c ∂chamberLaw p σ w ρ M τ r)
  rw [abs_neg, abs_neg, ← sub_eq_add_neg] at habs
  exact habs.trans (add_le_add hGX hrest)

end Weight

/-! ### The weights of Step 3 on the antiperiodic cubic torus -/

section Cubic

variable {w : Fin 4 → ℝ} {ρ M r : ℝ} {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The field strength read on `ℤ³` moves along the translations by `t u` by `t` times the
periodic extension of `d u`. -/
theorem periodicExtension_fieldStrength_add_realShift_smul
    (c : Configuration (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) r 1) (t : ℝ)
    (u : CubicalCell (Fin 3 → ZMod (2 * N)) (Fin 3) 1 → ℝ) :
    RandomField.periodicExtension (cubicTorusProj N) 2
        (fieldStrength _ r 1 (c + realShift _ r 1 (t • u))) =
      RandomField.periodicExtension (cubicTorusProj N) 2 (fieldStrength _ r 1 c) +
        t • RandomField.periodicExtension (cubicTorusProj N) 2
          (coboundary (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) 1 u) := by
  funext σ
  simp only [RandomField.periodicExtension_apply, fieldStrength_add_realShift_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- **The derivative bounds of the weights on `C(2N)`** ([QCM1, Theorem 7.4, proof Step 3],
L6039–6042, read on `C(n)` as in L6004): for `ℓ < N`, a local `Ψ` (a `C²` profile `ψ` of the
plaquettes in `S`, `‖Dψ‖ ≤ C₁`, `‖D²ψ‖ ≤ C₂`) and a torus one-cochain `u`, the weight
`h_ℓ Ψ (F̃)` read through the periodic extension `F̃` of the field strength has first and second
derivatives along the translations by `u` bounded by `C₁ |S| ‖d u‖₁ / |Λ_ℓ|` and
`C₂ ‖d u‖₁ |S| ‖d u‖₁ / |Λ_ℓ|`, uniformly in the configuration and in `N`. -/
theorem exists_hasDerivAt_boxIsometryAverage_periodicExtension_le {ℓ : ℕ} (hℓ : ℓ < N)
    {Ψ : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    {S : Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) 2)} {ψ : (S → ℝ) → ℝ}
    (hΨ : ∀ G, Ψ G = ψ fun σ : S ↦ G σ) (hψ : ContDiff ℝ 2 ψ) {C₁ C₂ : ℝ}
    (hC₁ : ∀ y, ‖fderiv ℝ ψ y‖ ≤ C₁) (hC₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ ψ) y‖ ≤ C₂)
    (u : CubicalCell (Fin 3 → ZMod (2 * N)) (Fin 3) 1 → ℝ) :
    ∃ h' h'' : Configuration (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) r 1 → ℝ,
      (∀ c, HasDerivAt (fun t : ℝ ↦ boxIsometryAverage 3 ℓ 2 Ψ
        (RandomField.periodicExtension (cubicTorusProj N) 2
          (fieldStrength _ r 1 (c + realShift _ r 1 (t • u))))) (h' c) 0) ∧
      (∀ c, HasDerivAt (fun t : ℝ ↦ h' (c + realShift _ r 1 (t • u))) (h'' c) 0) ∧
      (∀ c, |h' c| ≤ C₁ * #S *
        (∑ q, |coboundary (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) 1 u q|) /
          #(LatticeSum.box 3 ℓ)) ∧
      ∀ c, |h'' c| ≤ C₂ *
        (∑ q, |coboundary (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) 1 u q|) * #S *
        (∑ q, |coboundary (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) 1 u q|) /
          #(LatticeSum.box 3 ℓ) := by
  obtain ⟨D₁, D₂, hD₁, hD₂, hb₁, hb₂⟩ := exists_hasDerivAt_boxIsometryAverage_le ℓ 2 hΨ hψ hC₁
    hC₂ (v := RandomField.periodicExtension (cubicTorusProj N) 2
      (coboundary (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) 1 u))
    fun c ↦ sum_abs_periodicExtension_cellEquiv_le hℓ _ c
  refine ⟨fun c ↦ D₁ (RandomField.periodicExtension (cubicTorusProj N) 2 (fieldStrength _ r 1 c)),
    fun c ↦ D₂ (RandomField.periodicExtension (cubicTorusProj N) 2 (fieldStrength _ r 1 c)),
    fun c ↦ ?_, fun c ↦ ?_, fun c ↦ hb₁ _, fun c ↦ hb₂ _⟩
  · simp only [periodicExtension_fieldStrength_add_realShift_smul]
    exact hD₁ _
  · simp only [periodicExtension_fieldStrength_add_realShift_smul]
    exact hD₂ _

/-- Even sides only: the torus is `C(2N)`. Two bridges are owed (review RV115, C3):
`‖d u_n‖₁ ≤ ‖d u‖₁` for the periodisations, and the `CylinderFunction` → profile bridge in lgt.

**[QCM1, Theorem 7.4, proof Step 3] (`QED3/QED3_supplement.tex` L6032–6046) on the
antiperiodic cubic torus `C(2N)`**: let `Ψ_a ≥ 0` (`a ∈ A`) be local functions of the plaquette
fields of `ℤ³` (a `C²` profile `ψ_a` of the plaquettes in `S_a`, `‖Dψ_a‖ ≤ C₁(a)`,
`‖D²ψ_a‖ ≤ C₂(a)`) with `∑_a Ψ_a ≤ 1`, `h_a = h_{a,ℓ}` their box averages (`boxIsometryAverage`)
read through the periodic extension of the field strength, `ℓ < N`, `u_a` torus one-cochains and
`G` a bounded measurable function differentiable along the translations by `u_a` with bounded
derivatives `∂_{u_a} G`. For the chamber law with the Pauli family, nonzero weights `w` and
`ρ² ≠ 1`,
`|E ∑_a h_a ∂_{u_a} G| ≤ (E G²)^{1/2} (∑_a E[h_a s_{u_a}²])^{1/2} + c' / |Λ_ℓ|`, with
`c' = sup |G| ∑_a C₁(a) |S_a| ‖d u_a‖₁`, independent of `ℓ` and `N`. -/
theorem abs_integral_sum_boxIsometryAverage_mul_deriv_le_cubic (hr : 0 < r)
    (hw : ∀ i, w i ≠ 0) (hρ : ρ ^ 2 ≠ 1) {ℓ : ℕ} (hℓ : ℓ < N) {α : Type*} (A : Finset α)
    {Ψ : α → (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    {S : α → Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) 2)} {ψ : ∀ a, (S a → ℝ) → ℝ}
    (hΨ : ∀ a G, Ψ a G = ψ a fun σ : S a ↦ G σ) (hψ : ∀ a, ContDiff ℝ 2 (ψ a))
    {C₁ C₂ : α → ℝ} (hC₁ : ∀ a y, ‖fderiv ℝ (ψ a) y‖ ≤ C₁ a)
    (hC₂ : ∀ a y, ‖fderiv ℝ (fderiv ℝ (ψ a)) y‖ ≤ C₂ a)
    (hΨ0 : ∀ a G, 0 ≤ Ψ a G) (hΨ1 : ∀ G, ∑ a ∈ A, Ψ a G ≤ 1)
    (u : α → CubicalCell (Fin 3 → ZMod (2 * N)) (Fin 3) 1 → ℝ)
    {G : Configuration (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) r 1 → ℝ}
    {G' : α → Configuration (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) r 1 → ℝ}
    (hGm : AEStronglyMeasurable G)
    (hG : ∀ a c, HasDerivAt (fun t : ℝ ↦ G (c + realShift _ r 1 (t • u a))) (G' a c) 0)
    {CG CG' : ℝ} (hGb : ∀ c, |G c| ≤ CG) (hG'b : ∀ a c, |G' a c| ≤ CG') :
    |∫ c, ∑ a ∈ A, boxIsometryAverage 3 ℓ 2 (Ψ a)
        (RandomField.periodicExtension (cubicTorusProj N) 2 (fieldStrength _ r 1 c)) * G' a c
      ∂chamberLaw (cubicTorusProjHom 3 N) Matrix.pauli w ρ M (cubicBackground (fun _ ↦ 2 * N) 1)
        r| ≤
      √(∫ c, G c ^ 2 ∂chamberLaw (cubicTorusProjHom 3 N) Matrix.pauli w ρ M
        (cubicBackground (fun _ ↦ 2 * N) 1) r) *
      √(∑ a ∈ A, ∫ c, boxIsometryAverage 3 ℓ 2 (Ψ a)
          (RandomField.periodicExtension (cubicTorusProj N) 2 (fieldStrength _ r 1 c)) *
          chamberScore (cubicTorusProjHom 3 N) Matrix.pauli w ρ M
            (cubicBackground (fun _ ↦ 2 * N) 1) (u a) c ^ 2
        ∂chamberLaw (cubicTorusProjHom 3 N) Matrix.pauli w ρ M
          (cubicBackground (fun _ ↦ 2 * N) 1) r) +
      CG * ∑ a ∈ A, C₁ a * #(S a) *
        (∑ q, |coboundary (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) 1 (u a) q|) /
          #(LatticeSum.box 3 ℓ) := by
  have := isProbabilityMeasure_chamberLaw (cubicTorusProjHom 3 N) Matrix.pauli w ρ M
    (cubicBackground (fun _ ↦ 2 * N) 1) hr Matrix.pauli_mul_add_pauli_mul hw hρ
  have hdat (a : α) := exists_hasDerivAt_boxIsometryAverage_periodicExtension_le (r := r) hℓ
    (hΨ a) (hψ a) (hC₁ a) (hC₂ a) (u a)
  choose h' h'' hh' hh'' hb' hb'' using hdat
  have hΨc (a : α) : Continuous (Ψ a) := by
    rw [show Ψ a = fun G ↦ ψ a fun σ : S a ↦ G σ from funext (hΨ a)]
    exact (hψ a).continuous.comp (continuous_pi fun σ ↦ continuous_apply _)
  exact abs_integral_sum_mul_deriv_le_chamberLaw (cubicTorusProjHom 3 N) Matrix.pauli w ρ M
    (cubicBackground (fun _ ↦ 2 * N) 1) hr A u
    (h := fun a c ↦ boxIsometryAverage 3 ℓ 2 (Ψ a)
      (RandomField.periodicExtension (cubicTorusProj N) 2 (fieldStrength _ r 1 c)))
    (fun a ↦ (((continuous_boxIsometryAverage ℓ 2 (hΨc a)).comp
      (RandomField.continuous_periodicExtension _ 2)).measurable.comp
        measurable_fieldStrength).aestronglyMeasurable)
    hGm hh' hG (fun a c ↦ boxIsometryAverage_nonneg ℓ 2 (hΨ0 a) _)
    (fun c ↦ sum_boxIsometryAverage_le_one A ℓ 2 hΨ1 _) hGb hG'b hb'

/-- **The Fisher bound**, the case of one weight `Ψ = 1` in Step 3 (a witness of
`abs_integral_sum_boxIsometryAverage_mul_deriv_le_cubic` with all its hypotheses met): on
`C(2N)`, `|E ∂_u G| ≤ (E G²)^{1/2} I_n(u)^{1/2}` for every bounded measurable `G` differentiable
along the translations by `u` with bounded derivative. -/
theorem abs_integral_deriv_le_sqrt_mul_sqrt_cubic (hr : 0 < r) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (u : CubicalCell (Fin 3 → ZMod (2 * N)) (Fin 3) 1 → ℝ)
    {G G' : Configuration (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) r 1 → ℝ}
    (hGm : AEStronglyMeasurable G)
    (hG : ∀ c, HasDerivAt (fun t : ℝ ↦ G (c + realShift _ r 1 (t • u))) (G' c) 0)
    {CG CG' : ℝ} (hGb : ∀ c, |G c| ≤ CG) (hG'b : ∀ c, |G' c| ≤ CG') :
    |∫ c, G' c ∂chamberLaw (cubicTorusProjHom 3 N) Matrix.pauli w ρ M
        (cubicBackground (fun _ ↦ 2 * N) 1) r| ≤
      √(∫ c, G c ^ 2 ∂chamberLaw (cubicTorusProjHom 3 N) Matrix.pauli w ρ M
        (cubicBackground (fun _ ↦ 2 * N) 1) r) *
      √(∫ c, chamberScore (cubicTorusProjHom 3 N) Matrix.pauli w ρ M
          (cubicBackground (fun _ ↦ 2 * N) 1) u c ^ 2
        ∂chamberLaw (cubicTorusProjHom 3 N) Matrix.pauli w ρ M
          (cubicBackground (fun _ ↦ 2 * N) 1) r) := by
  have h := abs_integral_sum_boxIsometryAverage_mul_deriv_le_cubic (M := M) hr hw hρ (ℓ := 0)
    (Nat.pos_of_ne_zero (NeZero.ne N)) ({()} : Finset Unit) (Ψ := fun _ _ ↦ 1)
    (S := fun _ ↦ ∅) (ψ := fun _ _ ↦ 1) (fun _ _ ↦ rfl) (fun _ ↦ contDiff_const)
    (C₁ := fun _ ↦ 0) (C₂ := fun _ ↦ 0)
    (fun _ _ ↦ by rw [fderiv_fun_const, Pi.zero_apply]; exact ContinuousLinearMap.opNorm_zero.le)
    (fun _ _ ↦ by
      rw [fderiv_fun_const, Pi.zero_def, fderiv_fun_const, Pi.zero_apply]
      exact ContinuousLinearMap.opNorm_zero.le)
    (fun _ _ ↦ zero_le_one) (fun _ ↦ by simp) (fun _ ↦ u) hGm (fun _ ↦ hG) hGb (fun _ ↦ hG'b)
  simpa [boxIsometryAverage_const] using h

end Cubic

end AbelianGauge
