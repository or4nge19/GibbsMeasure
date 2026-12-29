/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.FreeKernel
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.MatrixLowerBound

/-!
# The singular part of the free chamber inverse

The free chamber symbol `𝒟_m(q)` (`chamberSymbol`) has a single Dirac singularity at `q = 0`:
its inverse is the continuum light inverse `J (m + i κ γ · q)⁻¹ J*` up to a bounded remainder,
uniformly in `0 < m ≤ 1` and `q ∈ [-π, π]^(n+1)`. Here `m + i κ γ · q` is the **light Dirac symbol**
on the light space `Unit × s` (`lightDiracSymbol`), `κ = w_{n+1}/(2(n+1))` (`κ = 1` for the
standard weights), and `J` the constant-label lift (`lightLift`).

* `sum_norm_lightDiracSymbol_mulVec_sq`, `isUnit_and_l2_opNorm_ringInverse_lightDiracSymbol_le`:
  `|(m + i κ γ · q) v|² = (m² + κ²|q|²) |v|²`, so `‖(m + i κ γ · q)⁻¹‖ ≤ (m² + κ²|q|²)^{-1/2}`.
* `exists_l2_opNorm_ringInverse_chamberSchurSymbol_sub_le`: the inverse Schur symbol is the light
  Dirac inverse up to `O(1)`: from the schur expansion `B_m = m + i κ γ · sin q + O(t(q))`
  (`l2_opNorm_chamberSchurSymbol_sub_le`), `|sin q - q| ≤ |q|³/6`, `t(q) ≤ |q|²/2`, the
  ellipticity of `B_m` (`exists_pos_mul_le_sum_norm_chamberSchurSymbol_mulVec_sq`) and the resolvent
  identity `B⁻¹ - S⁻¹ = B⁻¹ (S - B) S⁻¹`: `O(|q|²) / (|q|² + m²) = O(1)`.
* `exists_l2_opNorm_ringInverse_chamberSymbol_sub_le` ([PR1] eq:response-bloch-remainder):
  `𝒟_m(q)⁻¹ = J (m + i κ γ · q)⁻¹ J* + ℰ_m(q)` with `‖ℰ_m(q)‖ ≤ C_ρ`, adding the bounded heavy
  remainder `𝒟⁻¹ - J B⁻¹ J*` (`exists_norm_iteratedFDeriv_complexHeavyRemainder_le`).

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), §3.1, eq:response-bloch-remainder; source
  https://github.com/ethanwsussman/Yang--Mills-LLM-experiment.
* FBM1: *Chamber fermion locality and local integration*, §2.2, Proposition 2.2.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The light Dirac symbol** `m + i κ γ · q` on the light space `Unit × s`. -/
def lightDiracSymbol (κ m : ℝ) (q : Fin (n + 1) → ℝ) : Matrix (Unit × s) (Unit × s) ℂ :=
  (m : ℂ) • 1 + (κ : ℂ) • (Complex.I • ∑ μ, ((q μ : ℝ) : ℂ) • spinLift (γ μ))

variable {γ}

theorem sum_norm_lightDiracSymbol_mulVec_sq (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (κ m : ℝ)
    (q : Fin (n + 1) → ℝ) (v : Unit × s → ℂ) :
    ∑ b, ‖(lightDiracSymbol γ κ m q *ᵥ v) b‖ ^ 2 =
      (m ^ 2 + κ ^ 2 * ∑ μ, q μ ^ 2) * ∑ b, ‖v b‖ ^ 2 :=
  sum_norm_diracPart_mulVec_sq hγ hγγ m κ q v

omit [Fintype s] in
theorem lightDiracSymbol_sub (κ m m' : ℝ) (q q' : Fin (n + 1) → ℝ) :
    lightDiracSymbol γ κ m q - lightDiracSymbol γ κ m' q' =
      lightDiracSymbol γ κ (m - m') (q - q') := by
  simp only [lightDiracSymbol, Pi.sub_apply, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib,
    smul_sub]
  abel

/-- `‖m + i κ γ · q‖ ≤ (m² + κ²|q|²)^{1/2}`. -/
theorem l2_opNorm_lightDiracSymbol_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (κ m : ℝ)
    (q : Fin (n + 1) → ℝ) :
    ‖lightDiracSymbol γ κ m q‖ ≤ √(m ^ 2 + κ ^ 2 * ∑ μ, q μ ^ 2) := by
  refine l2_opNorm_le_of_sum_norm_mulVec_sq_le (Real.sqrt_nonneg _) fun v ↦ ?_
  rw [sum_norm_lightDiracSymbol_mulVec_sq hγ hγγ, Real.sq_sqrt (by positivity)]

/-- `‖(m + i κ γ · q)⁻¹‖ ≤ (m² + κ²|q|²)^{-1/2}` for `m > 0`. -/
theorem isUnit_and_l2_opNorm_ringInverse_lightDiracSymbol_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (κ : ℝ) {m : ℝ}
    (hm : 0 < m) (q : Fin (n + 1) → ℝ) :
    IsUnit (lightDiracSymbol γ κ m q) ∧
      ‖Ring.inverse (lightDiracSymbol γ κ m q)‖ ≤ (√(m ^ 2 + κ ^ 2 * ∑ μ, q μ ^ 2))⁻¹ := by
  have hc : 0 < m ^ 2 + κ ^ 2 * ∑ μ, q μ ^ 2 := by positivity
  rw [← nonsing_inv_eq_ringInverse]
  refine isUnit_and_l2_opNorm_inv_le_of_sum_norm_sq_le (by positivity) fun v ↦ ?_
  rw [sum_norm_lightDiracSymbol_mulVec_sq hγ hγγ, inv_pow, Real.sq_sqrt hc.le, ← mul_assoc,
    inv_mul_cancel₀ hc.ne', one_mul]

variable (γ)

/-- The Wilson coefficient `κ = w_{n+1} / (2(n+1))` of the light Dirac symbol. -/
def lightCoeff : ℝ := w (Fin.last (n + 1)) / (2 * (n + 1))

variable {γ w ρ}

/-- `|sin q - q| ≤ (π/6) |q|²` on the cube `[-π, π]^(n+1)`. -/
theorem sum_sin_sub_sq_le {q : Fin (n + 1) → ℝ} (hq : ∀ μ, |q μ| ≤ Real.pi) :
    ∑ μ, (Real.sin (q μ) - q μ) ^ 2 ≤ (Real.pi / 6) ^ 2 * (∑ μ, q μ ^ 2) ^ 2 := by
  have h1 : ∀ μ, (Real.sin (q μ) - q μ) ^ 2 ≤ (Real.pi / 6) ^ 2 * (q μ ^ 2) ^ 2 := fun μ ↦ by
    have h := Real.abs_sub_sin_le (q μ)
    have hb : |q μ| ^ 3 / 6 ≤ Real.pi / 6 * q μ ^ 2 := by
      rw [show |q μ| ^ 3 = |q μ| * q μ ^ 2 by rw [pow_succ', sq_abs]]
      have := sq_nonneg (q μ)
      nlinarith [hq μ, abs_nonneg (q μ)]
    have h2 : |Real.sin (q μ) - q μ| ≤ Real.pi / 6 * q μ ^ 2 := by
      rw [abs_sub_comm]
      exact h.trans hb
    calc (Real.sin (q μ) - q μ) ^ 2 = |Real.sin (q μ) - q μ| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.pi / 6 * q μ ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ = _ := by ring
  calc ∑ μ, (Real.sin (q μ) - q μ) ^ 2 ≤ ∑ μ, (Real.pi / 6) ^ 2 * (q μ ^ 2) ^ 2 :=
        sum_le_sum fun μ _ ↦ h1 μ
    _ = (Real.pi / 6) ^ 2 * ∑ μ, (q μ ^ 2) ^ 2 := by rw [mul_sum]
    _ ≤ (Real.pi / 6) ^ 2 * (∑ μ, q μ ^ 2) ^ 2 := by
        gcongr
        exact sum_sq_le_sq_sum_of_nonneg fun μ _ ↦ sq_nonneg _

/-- `t(q) ≤ |q|²/2`. -/
theorem wilsonT_le_half_sum_sq (q : Fin (n + 1) → ℝ) : wilsonT q ≤ (∑ μ, q μ ^ 2) / 2 := by
  rw [wilsonT, sum_div]
  exact sum_le_sum fun μ _ ↦ by linarith [Real.one_sub_sq_div_two_le_cos (x := q μ)]

/-- `‖i κ γ · u‖ ≤ κ |u|`. -/
theorem l2_opNorm_lightDiracSymbol_zero_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {κ : ℝ} (hκ : 0 ≤ κ)
    (u : Fin (n + 1) → ℝ) :
    ‖lightDiracSymbol γ κ 0 u‖ ≤ κ * √(∑ μ, u μ ^ 2) := by
  refine (l2_opNorm_lightDiracSymbol_le hγ hγγ κ 0 u).trans_eq ?_
  rw [sq, zero_mul, zero_add, Real.sqrt_mul (by positivity), Real.sqrt_sq hκ]

/-- **The inverse Schur symbol is the light Dirac inverse up to `O(1)`**: there is `C` with
`‖B_m(q)⁻¹ - (m + i κ γ · q)⁻¹‖ ≤ C` for `m > 0` and `q ∈ [-π, π]^(n+1)`. -/
theorem exists_l2_opNorm_ringInverse_chamberSchurSymbol_sub_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ C, ∀ m : ℝ, 0 < m → ∀ q : Fin (n + 1) → ℝ, (∀ μ, |q μ| ≤ Real.pi) →
      IsUnit (chamberSchurSymbol γ w ρ m q) ∧
        ‖Ring.inverse (chamberSchurSymbol γ w ρ m q) -
          Ring.inverse (lightDiracSymbol γ (lightCoeff w) m q)‖ ≤ C := by
  obtain ⟨Ce, hCe, hell⟩ :=
    exists_pos_mul_le_sum_norm_chamberSchurSymbol_mulVec_sq hγ hγγ hw hρ hw0
  set κ := lightCoeff w
  have hκ : 0 < κ := by
    have := hw0 (Fin.last (n + 1))
    simp only [κ, lightCoeff]
    positivity
  have hlam : 0 < internalGap w := internalGap_pos fun i ↦ hw0 _
  set g := ρ * internalGap w / 2
  have hg : 0 < g := by positivity
  set c2 := (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) ^ 2 / (n + 1)
  have hc2 : 0 ≤ c2 := by positivity
  set K := κ * ρ + 2 * c2 / g
  have hK : 0 ≤ K := by positivity
  set C1 := K / 2 + κ * (Real.pi / 6)
  have hC1 : 0 ≤ C1 := by have := Real.pi_pos; positivity
  set k := min 1 κ
  have hk : 0 < k := lt_min one_pos hκ
  refine ⟨C1 / (√Ce * k), fun m hm q hq ↦ ?_⟩
  set B := chamberSchurSymbol γ w ρ m q
  set S := lightDiracSymbol γ κ m q
  set r2 := ∑ μ, q μ ^ 2
  have hr2 : 0 ≤ r2 := by positivity
  -- the Schur symbol is invertible, with `‖B⁻¹‖ ≤ (Ce (|q|² + m²))^{-1/2}`
  have hB := isUnit_and_l2_opNorm_inv_le_of_sum_norm_sq_le
    (K := (√(Ce * (r2 + m ^ 2)))⁻¹) (A := B) (by positivity) fun v ↦ by
      have h := hell m hm.le q hq v
      have hpos : 0 < Ce * (r2 + m ^ 2) := by positivity
      rw [inv_pow, Real.sq_sqrt hpos.le]
      rw [← mul_le_mul_iff_of_pos_left hpos, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      simpa only [mul_comm] using h
  obtain ⟨hBu, hBn⟩ := hB
  rw [nonsing_inv_eq_ringInverse] at hBn
  obtain ⟨hSu, hSn⟩ := isUnit_and_l2_opNorm_ringInverse_lightDiracSymbol_le hγ hγγ κ hm q
  refine ⟨hBu, ?_⟩
  -- `‖B - S‖ ≤ C1 |q|²`
  have hBS : ‖B - S‖ ≤ C1 * r2 := by
    have hE := l2_opNorm_chamberSchurSymbol_sub_le hγ hγγ hw hρ.le (fun i ↦ (hw0 i).le)
      (by positivity : 0 < m + ρ * internalGap w / 2) q
    have e : B - S = (B - lightDiracSymbol γ κ m fun μ ↦ Real.sin (q μ)) +
        lightDiracSymbol γ κ 0 fun μ ↦ Real.sin (q μ) - q μ := by
      have e1 := lightDiracSymbol_sub (γ := γ) κ m m (fun μ ↦ Real.sin (q μ)) q
      rw [sub_self] at e1
      have e2 : ((fun μ ↦ Real.sin (q μ)) - q) = fun μ ↦ Real.sin (q μ) - q μ := rfl
      rw [e2] at e1
      rw [← e1]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖B - lightDiracSymbol γ κ m fun μ ↦ Real.sin (q μ)‖ ≤ K * (r2 / 2) := by
      refine hE.trans ?_
      have ht := wilsonT_le_half_sum_sq q
      have htn := wilsonT_nonneg q
      have hdiv : 2 * c2 / (m + g) ≤ 2 * c2 / g :=
        div_le_div_of_nonneg_left (by positivity) hg (by linarith)
      calc (κ * ρ + 2 * c2 / (m + ρ * internalGap w / 2)) * wilsonT q ≤ K * wilsonT q :=
            mul_le_mul_of_nonneg_right (by simp only [K]; linarith) htn
        _ ≤ K * (r2 / 2) := mul_le_mul_of_nonneg_left ht hK
    have h2 : ‖lightDiracSymbol γ κ 0 fun μ ↦ Real.sin (q μ) - q μ‖ ≤ κ * (Real.pi / 6 * r2) := by
      refine (l2_opNorm_lightDiracSymbol_zero_le hγ hγγ hκ.le _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hκ.le
      rw [Real.sqrt_le_left (by have := Real.pi_pos; positivity)]
      calc ∑ μ, (Real.sin (q μ) - q μ) ^ 2 ≤ (Real.pi / 6) ^ 2 * r2 ^ 2 := sum_sin_sub_sq_le hq
        _ = (Real.pi / 6 * r2) ^ 2 := by ring
    calc _ ≤ K * (r2 / 2) + κ * (Real.pi / 6 * r2) := add_le_add h1 h2
      _ = C1 * r2 := by simp only [C1]; ring
  -- the resolvent identity
  have hres : ∀ {a b : Matrix (Unit × s) (Unit × s) ℂ}, IsUnit a → IsUnit b →
      Ring.inverse a - Ring.inverse b = Ring.inverse a * (b - a) * Ring.inverse b := by
    rintro a b ⟨u, rfl⟩ ⟨u', rfl⟩
    rw [Ring.inverse_unit, Ring.inverse_unit, mul_sub, sub_mul, Units.inv_mul, one_mul, mul_assoc,
      Units.mul_inv, mul_one]
  rw [hres hBu hSu]
  have hsq : √(Ce * (r2 + m ^ 2)) * √(m ^ 2 + κ ^ 2 * r2) ≥ √Ce * k * (r2 + m ^ 2) := by
    rw [Real.sqrt_mul hCe.le]
    have hk1 : k ≤ 1 := min_le_left _ _
    have hkκ : k ≤ κ := min_le_right _ _
    have hb : k * √(r2 + m ^ 2) ≤ √(m ^ 2 + κ ^ 2 * r2) := by
      rw [← Real.sqrt_sq hk.le, ← Real.sqrt_mul (sq_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      have hk2 : k ^ 2 ≤ 1 := by nlinarith
      have hk3 : k ^ 2 ≤ κ ^ 2 := by nlinarith
      nlinarith
    have hs := Real.mul_self_sqrt (show 0 ≤ r2 + m ^ 2 by positivity)
    have h0 : 0 ≤ √Ce * √(r2 + m ^ 2) := by positivity
    calc √Ce * k * (r2 + m ^ 2) = √Ce * k * (√(r2 + m ^ 2) * √(r2 + m ^ 2)) := by rw [hs]
      _ = √Ce * √(r2 + m ^ 2) * (k * √(r2 + m ^ 2)) := by ring
      _ ≤ √Ce * √(r2 + m ^ 2) * √(m ^ 2 + κ ^ 2 * r2) := mul_le_mul_of_nonneg_left hb h0
  have hpos : 0 < √Ce * k * (r2 + m ^ 2) := by positivity
  calc ‖Ring.inverse B * (S - B) * Ring.inverse S‖
      ≤ ‖Ring.inverse B‖ * ‖S - B‖ * ‖Ring.inverse S‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (√(Ce * (r2 + m ^ 2)))⁻¹ * (C1 * r2) * (√(m ^ 2 + κ ^ 2 * r2))⁻¹ := by
        rw [norm_sub_rev]
        gcongr
    _ = C1 * r2 / (√(Ce * (r2 + m ^ 2)) * √(m ^ 2 + κ ^ 2 * r2)) := by
        field_simp
    _ ≤ C1 * r2 / (√Ce * k * (r2 + m ^ 2)) :=
        div_le_div_of_nonneg_left (by positivity) hpos hsq
    _ ≤ C1 / (√Ce * k) := by
        rw [div_le_div_iff₀ hpos (by positivity)]
        have h0 : 0 ≤ √Ce * k := by positivity
        calc C1 * r2 * (√Ce * k) = C1 * (√Ce * k * r2) := by ring
          _ ≤ C1 * (√Ce * k * (r2 + m ^ 2)) := by
              gcongr
              linarith [sq_nonneg m]

/-- **The singular part of the free chamber inverse** ([PR1] eq:response-bloch-remainder): there is
`C_ρ` with `𝒟_m(q)⁻¹ = J (m + i κ γ · q)⁻¹ J* + ℰ_m(q)`, `‖ℰ_m(q)‖ ≤ C_ρ`, for `0 < m ≤ 1` and
`q ∈ [-π, π]^(n+1)`. -/
theorem exists_l2_opNorm_ringInverse_chamberSymbol_sub_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ C, ∀ m : ℝ, 0 < m → m ≤ 1 → ∀ q : Fin (n + 1) → ℝ, (∀ μ, |q μ| ≤ Real.pi) →
      ‖Ring.inverse (chamberSymbol γ w ρ m q) -
        lightLift (Ring.inverse (lightDiracSymbol γ (lightCoeff w) m q))‖ ≤ C := by
  obtain ⟨CA, hA⟩ := exists_l2_opNorm_ringInverse_chamberSchurSymbol_sub_le hγ hγγ hw hρ hw0
  obtain ⟨κs, hκs, -, hrem⟩ :=
    exists_norm_iteratedFDeriv_complexHeavyRemainder_le (n := n) γ w ρ hγ hγγ hw hρ hw0
  obtain ⟨CH, hCH⟩ := hrem 0
  refine ⟨CH + CA, fun m hm hm1 q hq ↦ ?_⟩
  set z : Fin (n + 1) → ℂ := fun μ ↦ (q μ : ℂ)
  have hz := hCH m hm.le hm1 z (fun μ ↦ by
      simp only [z, Complex.ofReal_re]
      linarith [hq μ, Real.pi_pos])
    (fun μ ↦ by simp only [z, Complex.ofReal_im, abs_zero]; positivity)
    (by simp only [z, Complex.ofReal_re]; positivity)
  have hH := hz.2 0 le_rfl
  simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one] at hH
  have hrem' : complexHeavyRemainder γ w ρ ((m : ℂ), z) =
      Ring.inverse (chamberSymbol γ w ρ m q) -
        lightLift (Ring.inverse (chamberSchurSymbol γ w ρ m q)) := by
    rw [complexHeavyRemainder, complexLightInverse]
    simp only [z, complexChamberSymbol_ofReal, complexSchurSymbol_ofReal]
  rw [hrem'] at hH
  have hsplit : Ring.inverse (chamberSymbol γ w ρ m q) -
      lightLift (Ring.inverse (lightDiracSymbol γ (lightCoeff w) m q)) =
      (Ring.inverse (chamberSymbol γ w ρ m q) -
        lightLift (Ring.inverse (chamberSchurSymbol γ w ρ m q))) +
      lightLift (Ring.inverse (chamberSchurSymbol γ w ρ m q) -
        Ring.inverse (lightDiracSymbol γ (lightCoeff w) m q)) := by
    rw [map_sub]
    abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hH
    ((l2_opNorm_lightLift_apply_le _).trans (hA m hm q hq).2))

end AffineSignedPerm
