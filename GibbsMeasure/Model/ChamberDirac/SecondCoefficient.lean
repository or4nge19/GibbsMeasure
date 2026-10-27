/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.SeamDecay
public import GibbsMeasure.Mathlib.Analysis.PSeries.LatticeScaled
public import GibbsMeasure.Model.AbelianGauge.ProbeTransform
public import GibbsMeasure.Model.ChamberDirac.FreePolarization

/-!
# The uniform second free-response coefficient

This file performs the last summation in [PR1] §5.3. The midpoint probe transform supplies four
powers of momentum decay, while a polarization growing at most quadratically supplies at most four
powers in the opposite direction. The scaled lattice `p`-series then bounds the normalized momentum
sum uniformly in the mesh and volume.

## Main results

* `bosonicMomentum`: the representative `2π P.valMinAbs / R` of a bosonic torus momentum.
* `polarizationSecondCoefficient`: the exact quadratic form in the midpoint transform.
* `exists_norm_polarizationSecondCoefficient_le`: its uniform bound from a polynomial
  polarization estimate.

## References

* [PR1] *Positive probes and free response*, §5.2--5.3, lines 1394--1428 and 1632--1692.
-/

@[expose] public section

noncomputable section

open Complex Finset Function

namespace AffineSignedPerm

/-- The centered bosonic momentum represented by `P` on a torus of physical side `R`. -/
def bosonicMomentum (R : ℝ) {N : ℕ} (P : Fin 3 → ZMod N) : Fin 3 → ℝ :=
  fun μ ↦ 2 * Real.pi * (P μ).valMinAbs / R

theorem abs_mul_bosonicMomentum_le_pi {η R : ℝ} {N : ℕ} [NeZero N]
    (hη : 0 < η) (hR : R = η * N) (P : Fin 3 → ZMod N) (μ : Fin 3) :
    |η * bosonicMomentum R P μ| ≤ Real.pi := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have h := ZMod.two_mul_abs_valMinAbs_le (P μ)
  have h' : 2 * |((P μ).valMinAbs : ℝ)| ≤ N := by exact_mod_cast h
  rw [bosonicMomentum, hR]
  field_simp
  rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
    abs_of_pos Real.pi_pos, abs_of_pos hN]
  rw [div_le_iff₀ hN]
  nlinarith [mul_le_mul_of_nonneg_left h' Real.pi_pos.le]

/-- The quadratic momentum representation of the second free-response coefficient:
`R⁻³ ∑_P ∑_{μν} conj(h_μ(P)) h_ν(P) Π_{μν}(P)`. -/
def polarizationSecondCoefficient (η R : ℝ) (N : ℕ) [NeZero N]
    (β : Fin 3 → Fin 3 → AbelianGauge.ProbeSpace → ℝ)
    (polarization : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℂ) : ℂ :=
  (R : ℂ)⁻¹ ^ 3 * ∑ P : Fin 3 → ZMod N, ∑ μ, ∑ ν,
    star (AbelianGauge.probeTransform η β μ (bosonicMomentum R P)) *
      AbelianGauge.probeTransform η β ν (bosonicMomentum R P) *
        polarization μ ν (bosonicMomentum R P)

theorem valMinAbs_fun_injective {N : ℕ} :
    Function.Injective (fun P : Fin 3 → ZMod N ↦ fun μ ↦ (P μ).valMinAbs) := by
  intro P Q h
  funext μ
  rw [← ZMod.coe_valMinAbs (P μ), ← ZMod.coe_valMinAbs (Q μ)]
  exact congrArg (fun z : ℤ ↦ (z : ZMod N)) (congrFun h μ)

/-- **Uniform `c₂` summation.** Four sampled integrations by parts and the scaled lattice
`p`-series turn `‖Π_{μν}(K)‖ ≤ A (1 + ‖K‖)⁴` into a uniform coefficient bound for
`0 < η ≤ 1`, `R ≥ 1`, and `N = R / η`. The fourth power deliberately dominates the sharper
quadratic polarization estimate, so the theorem can consume [PR1] Proposition 5.2 directly. -/
theorem exists_norm_polarizationSecondCoefficient_le
    {β : Fin 3 → Fin 3 → AbelianGauge.ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ 5 (β μ ν)) {a : AbelianGauge.ProbeSpace} {D : ℝ}
    (hD : 0 ≤ D) (hsupp : ∀ μ ν, support (β μ ν) ⊆ Set.Icc a (fun i ↦ a i + D))
    {B : ℝ} (hB₁ : ∀ μ ν x, ‖iteratedFDeriv ℝ 1 (β μ ν) x‖ ≤ B)
    (hB : ∀ μ ν x, ‖iteratedFDeriv ℝ 5 (β μ ν) x‖ ≤ B) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C, 0 ≤ C ∧ ∀ {η R : ℝ} {N : ℕ} [NeZero N], 0 < η → η ≤ 1 → 1 ≤ R →
      R = η * N → ∀ polarization : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℂ,
      (∀ μ ν K, ‖polarization μ ν K‖ ≤ A * (1 + ‖K‖) ^ 4) →
      ‖polarizationSecondCoefficient η R N β polarization‖ ≤ C := by
  set H := Real.pi ^ 4 * (D + 4 + 3) ^ 3 * (2 * B)
  set I := ∫ t : ℝ, (1 + |t|) ^ (-(4 / (3 : ℝ)))
  set C := 9 * H ^ 2 * A * (2 * Real.pi)⁻¹ ^ 3 * (4 * Real.pi + I) ^ 3
  refine ⟨C, by positivity, fun {η R N} _ hη hη1 hR1 hRN polarization hpolarization ↦ ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0 0)
  have hH : 0 ≤ H := by simp only [H]; positivity
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  set r := 2 * Real.pi / R
  have hr : 0 < r := div_pos (by positivity) hR
  have hrle : r ≤ 2 * Real.pi := by
    rw [div_le_iff₀ hR]
    nlinarith [Real.pi_pos]
  set lift : (Fin 3 → ZMod N) → (Fin 3 → ℤ) :=
    fun P μ ↦ (P μ).valMinAbs
  have hK : ∀ P, bosonicMomentum R P =
      r • (fun μ ↦ ((lift P μ : ℤ) : ℝ)) := fun P ↦ by
    funext μ
    simp only [bosonicMomentum, r, lift, Pi.smul_apply, smul_eq_mul]
    ring
  have hsample : ∀ P μ,
      ‖AbelianGauge.probeTransform η β μ (bosonicMomentum R P)‖ ≤
        H * ((1 + ‖bosonicMomentum R P‖) ^ 4)⁻¹ := fun P μ ↦ by
    have h := AbelianGauge.norm_probeTransform_le hβ hD hsupp hB₁ hB hη hη1 μ
      (fun i ↦ abs_mul_bosonicMomentum_le_pi hη hRN P i)
    simpa only [H, Nat.cast_ofNat] using h
  have hterm : ∀ (P : Fin 3 → ZMod N) μ ν,
      ‖star (AbelianGauge.probeTransform η β μ (bosonicMomentum R P)) *
          AbelianGauge.probeTransform η β ν (bosonicMomentum R P) *
            polarization μ ν (bosonicMomentum R P)‖ ≤
        H ^ 2 * A * (1 + ‖bosonicMomentum R P‖) ^ (-(4 : ℝ)) := by
    intro P μ ν
    set x := 1 + ‖bosonicMomentum R P‖
    have hx : 0 < x := by positivity
    have hy : 0 < x ^ 4 := pow_pos hx 4
    calc
      _ = ‖AbelianGauge.probeTransform η β μ (bosonicMomentum R P)‖ *
          ‖AbelianGauge.probeTransform η β ν (bosonicMomentum R P)‖ *
            ‖polarization μ ν (bosonicMomentum R P)‖ := by rw [norm_mul, norm_mul, norm_star]
      _ ≤ (H * (x ^ 4)⁻¹) * (H * (x ^ 4)⁻¹) * (A * x ^ 4) := by
        apply mul_le_mul
        · apply mul_le_mul
          · simpa only [x] using hsample P μ
          · simpa only [x] using hsample P ν
          · positivity
          · positivity
        · simpa only [x] using hpolarization μ ν (bosonicMomentum R P)
        · positivity
        · positivity
      _ = H ^ 2 * A * x ^ (-(4 : ℝ)) := by
        rw [Real.rpow_neg hx.le]
        field_simp
        ring_nf
        norm_num
  have hsumP : ∀ P, ‖∑ μ, ∑ ν,
      star (AbelianGauge.probeTransform η β μ (bosonicMomentum R P)) *
        AbelianGauge.probeTransform η β ν (bosonicMomentum R P) *
          polarization μ ν (bosonicMomentum R P)‖ ≤
      9 * (H ^ 2 * A * (1 + ‖bosonicMomentum R P‖) ^ (-(4 : ℝ))) := fun P ↦ by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun μ _ ↦ norm_sum_le _ _).trans ?_)
    calc
      ∑ μ, ∑ ν, ‖star (AbelianGauge.probeTransform η β μ (bosonicMomentum R P)) *
            AbelianGauge.probeTransform η β ν (bosonicMomentum R P) *
              polarization μ ν (bosonicMomentum R P)‖
          ≤ ∑ _μ : Fin 3, ∑ _ν : Fin 3,
              H ^ 2 * A * (1 + ‖bosonicMomentum R P‖) ^ (-(4 : ℝ)) :=
            sum_le_sum fun μ _ ↦ sum_le_sum fun ν _ ↦ hterm P μ ν
      _ = _ := by simp; ring
  have hs : Summable fun z : Fin 3 → ℤ ↦
      (1 + ‖fun μ ↦ r * (z μ : ℝ)‖) ^ (-(4 : ℝ)) := by
    simpa only [zero_add] using
      summable_one_add_norm_rpow (ι := Fin 3) (p := 4) (by norm_num) 0 hr
  have hlift : Function.Injective lift := valMinAbs_fun_injective
  have hfinite :
      ∑ P : Fin 3 → ZMod N, (1 + ‖bosonicMomentum R P‖) ^ (-(4 : ℝ)) ≤
        ∑' z : Fin 3 → ℤ,
          (1 + ‖fun μ ↦ r * (z μ : ℝ)‖) ^ (-(4 : ℝ)) := by
    rw [show (∑ P : Fin 3 → ZMod N,
        (1 + ‖bosonicMomentum R P‖) ^ (-(4 : ℝ))) =
        ∑ P : Fin 3 → ZMod N,
          (1 + ‖fun μ ↦ r * ((lift P μ : ℤ) : ℝ)‖) ^ (-(4 : ℝ)) by
          apply sum_congr rfl
          intro P _
          rw [hK]
          change (1 + ‖fun μ ↦ r * ((lift P μ : ℤ) : ℝ)‖) ^ (-(4 : ℝ)) = _
          rfl]
    let f : (Fin 3 → ℤ) → ℝ := fun z ↦
      (1 + ‖fun μ ↦ r * (z μ : ℝ)‖) ^ (-(4 : ℝ))
    change ∑ P, f (lift P) ≤ ∑' z, f z
    calc
      ∑ P, f (lift P) = ∑ z ∈ univ.image lift, f z :=
        (sum_image (fun _ _ _ _ hPQ ↦ hlift hPQ)).symm
      _ ≤ ∑' z, f z := (by
        apply (show Summable f by simpa only [f] using hs).sum_le_tsum
        intro z hz
        positivity)
  have hscaled := pow_mul_tsum_one_add_norm_rpow_le
    (ι := Fin 3) (p := 4) (by norm_num) 0 hr
  have hI : 0 ≤ I := by
    simp only [I]
    exact MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  have hscaled' : r ^ 3 * ∑' z : Fin 3 → ℤ,
      (1 + ‖fun μ ↦ r * (z μ : ℝ)‖) ^ (-(4 : ℝ)) ≤ (2 * r + I) ^ 3 := by
    simpa only [Fintype.card_fin, zero_add, I, Nat.cast_ofNat] using hscaled
  have htsum : R⁻¹ ^ 3 * ∑' z : Fin 3 → ℤ,
      (1 + ‖fun μ ↦ r * (z μ : ℝ)‖) ^ (-(4 : ℝ)) ≤
      (2 * Real.pi)⁻¹ ^ 3 * (4 * Real.pi + I) ^ 3 := by
    have hrR : r ^ 3 = (2 * Real.pi) ^ 3 * R⁻¹ ^ 3 := by
      simp only [r, div_eq_mul_inv, mul_pow]
    have hq : (2 * r + I) ^ 3 ≤ (4 * Real.pi + I) ^ 3 := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith
    calc
      R⁻¹ ^ 3 * ∑' z : Fin 3 → ℤ,
          (1 + ‖fun μ ↦ r * (z μ : ℝ)‖) ^ (-(4 : ℝ))
          = (2 * Real.pi)⁻¹ ^ 3 *
              (r ^ 3 * ∑' z : Fin 3 → ℤ,
                (1 + ‖fun μ ↦ r * (z μ : ℝ)‖) ^ (-(4 : ℝ))) := by
            rw [hrR]
            field_simp
      _ ≤ (2 * Real.pi)⁻¹ ^ 3 * (2 * r + I) ^ 3 := by
        exact mul_le_mul_of_nonneg_left hscaled' (by positivity)
      _ ≤ _ := by gcongr
  rw [polarizationSecondCoefficient, norm_mul, norm_pow, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  calc
    R⁻¹ ^ 3 * ∑ P : Fin 3 → ZMod N, ‖∑ μ, ∑ ν,
        star (AbelianGauge.probeTransform η β μ (bosonicMomentum R P)) *
          AbelianGauge.probeTransform η β ν (bosonicMomentum R P) *
            polarization μ ν (bosonicMomentum R P)‖
        ≤ R⁻¹ ^ 3 * ∑ P : Fin 3 → ZMod N,
            9 * (H ^ 2 * A *
              (1 + ‖bosonicMomentum R P‖) ^ (-(4 : ℝ))) := by gcongr with P; exact hsumP P
    _ ≤ 9 * H ^ 2 * A *
        (R⁻¹ ^ 3 * ∑' z : Fin 3 → ℤ,
          (1 + ‖fun μ ↦ r * (z μ : ℝ)‖) ^ (-(4 : ℝ))) := by
          calc
            R⁻¹ ^ 3 * ∑ P : Fin 3 → ZMod N,
                9 * (H ^ 2 * A *
                  (1 + ‖bosonicMomentum R P‖) ^ (-(4 : ℝ))) =
                9 * H ^ 2 * A * (R⁻¹ ^ 3 * ∑ P : Fin 3 → ZMod N,
                  (1 + ‖bosonicMomentum R P‖) ^ (-(4 : ℝ))) := by
                    rw [show (∑ P : Fin 3 → ZMod N,
                        9 * (H ^ 2 * A *
                          (1 + ‖bosonicMomentum R P‖) ^ (-(4 : ℝ)))) =
                        9 * (H ^ 2 * A) * ∑ P : Fin 3 → ZMod N,
                          (1 + ‖bosonicMomentum R P‖) ^ (-(4 : ℝ)) by
                            rw [mul_sum]
                            apply sum_congr rfl
                            intro P _
                            ring]
                    ring
            _ ≤ _ := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hfinite (by positivity)) (by positivity)
    _ ≤ 9 * H ^ 2 * A * ((2 * Real.pi)⁻¹ ^ 3 * (4 * Real.pi + I) ^ 3) := by
      gcongr
    _ = C := by simp only [C]; ring

end AffineSignedPerm
