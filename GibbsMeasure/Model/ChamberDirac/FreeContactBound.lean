/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.FreeContact
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.ShiftedLatticeRadial

/-!
# The contact bound of the free chamber response on the antiperiodic torus

[PR1] §3.2, eq:response-contact-bound, for a general real probe connection `B` on the torus
`(ℤ/N)³` with the antiperiodic twist `φ_μ = π/N` and lattice mass `0 < m ≤ 1`.

* `norm_shiftedLatticePoint_antiperiodic_le`: the representative antiperiodic momenta lie in the
  ball of radius `π√3`.
* `exists_sum_inverseSymbolNorm_pow_le` (the momentum sums of [PR1] §3.2): with
  `r(P) = ‖𝒟_m(φ_P)⁻¹‖` (`inverseSymbolNorm`), `∑_P r(P) ≤ C N³`, `∑_P r(P)² ≤ C N³` and
  `∑_P r(P)³ ≤ C N³ (1 + log(1 + 5/m))`, from `r(P) ≤ C₁ + k⁻¹ (m² + |q_P|²)^{-1/2}`
  (`l2_opNorm_inv_chamberSymbol_antiperiodic_le`, [PR1] eq:response-bloch-bounds) and the truncated
  radial sums (`EuclideanSpace.pow_mul_sum_inv_sqrt_le`, …).
* `exists_contact_le` (**the contact bound**, [PR1] eq:response-contact-bound before the probe
  norms are inserted): for the four contact traces of `chamberResponse_trace_expansion`,
  `|Tr Y₄| + 4|Tr Y₁Y₃| + 3|Tr Y₂²| + 12|Tr Y₁²Y₂|`
  `≤ C N³ (S₄ + F₁S₃ + Q₂ + F₁²S₂ (1 + log(1 + 5/m)))` whenever the Fourier majorants `fⱼ` of
  the bond charges (`chargeFourier`) satisfy
  `∑_k f₁(k) ≤ F₁`, `fⱼ ≤ Sⱼ` and `∑_k f₂(k) f₂(-k) ≤ Q₂`; `C` depends only on `γ`, `w`, `ρ` and the
  fibre.

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), §3.2, eq:response-cyclic-contact, eq:response-contact-bound.
-/

@[expose] public section

noncomputable section

open Finset Matrix Real

namespace AffineSignedPerm

variable {s : Type*} [Fintype s] [DecidableEq s]

/-- The representative antiperiodic momenta lie in the ball of radius `π√3`. -/
theorem norm_shiftedLatticePoint_antiperiodic_le {N : ℕ} [NeZero N] (P : Fin 3 → ZMod N) :
    ‖EuclideanSpace.shiftedLatticePoint (π / N) (fun μ ↦ antiperiodicRep N (P μ))‖ ≤ π * √3 := by
  rw [EuclideanSpace.norm_eq, show π * √3 = √(3 * π ^ 2) by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq pi_pos.le, mul_comm]]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ μ, ‖(EuclideanSpace.shiftedLatticePoint (π / N)
        (fun μ ↦ antiperiodicRep N (P μ))) μ‖ ^ 2 ≤ ∑ _μ : Fin 3, π ^ 2 := by
        refine sum_le_sum fun μ _ ↦ ?_
        have h := abs_antiperiodicMomentum_le (P μ)
        rw [Real.norm_eq_abs, sq_abs]
        simp only [EuclideanSpace.shiftedLatticePoint]
        nlinarith [abs_nonneg (2 * (π / N) * ((antiperiodicRep N (P μ) : ℝ) + 1 / 2)),
          sq_abs (2 * (π / N) * ((antiperiodicRep N (P μ) : ℝ) + 1 / 2))]
    _ = 3 * π ^ 2 := by simp

/-- `(a + b)² ≤ 2 (a² + b²)`. -/
theorem add_sq_le_two_mul (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

/-- `(a + b)³ ≤ 4 (a³ + b³)` for `a, b ≥ 0`. -/
theorem add_pow_three_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

/-- `log(1 + π√3/m) ≤ 2 log(1 + 5/m)`. -/
theorem log_one_add_pi_mul_sqrt_three_div_le {m : ℝ} (hm : 0 < m) :
    Real.log (1 + π * √3 / m) ≤ 2 * Real.log (1 + 5 / m) := by
  have h3 : √3 < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hπ : π * √3 ≤ 10 := by nlinarith [Real.pi_le_four, Real.sqrt_nonneg 3, Real.pi_pos]
  rw [← Real.log_rpow (by positivity), Real.rpow_two]
  refine Real.log_le_log (by positivity) ?_
  have h5 : 0 ≤ 5 / m := by positivity
  have e : π * √3 / m ≤ 10 / m := div_le_div_of_nonneg_right hπ hm.le
  nlinarith [sq_nonneg (5 / m), show 10 / m = 2 * (5 / m) by ring]

open scoped Matrix.Norms.L2Operator

/-- **The momentum sums of the free chamber propagator** ([PR1] §3.2): on the antiperiodic torus
of side `N`, for `0 < m ≤ 1`, `∑_P r(P) ≤ C N³`, `∑_P r(P)² ≤ C N³` and
`∑_P r(P)³ ≤ C N³ (1 + log(1 + 5/m))`, `r(P) = ‖𝒟_m(π/N + 2πP/N)⁻¹‖`. -/
theorem exists_sum_inverseSymbolNorm_pow_le {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ C, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (m : ℝ), 0 < m → m ≤ 1 →
      (∑ P : Fin 3 → ZMod N, inverseSymbolNorm γ w ρ (m + ρ / 2 * ∑ i, w i)
          (fun _ ↦ π / N) P ≤ C * N ^ 3) ∧
      (∑ P : Fin 3 → ZMod N, inverseSymbolNorm γ w ρ (m + ρ / 2 * ∑ i, w i)
          (fun _ ↦ π / N) P ^ 2 ≤ C * N ^ 3) ∧
      (∑ P : Fin 3 → ZMod N, inverseSymbolNorm γ w ρ (m + ρ / 2 * ∑ i, w i)
          (fun _ ↦ π / N) P ^ 3 ≤ C * N ^ 3 * (1 + Real.log (1 + 5 / m))) := by
  obtain ⟨C1, hC1⟩ := exists_l2_opNorm_ringInverse_chamberSymbol_sub_le hγ hγγ hw hρ hw0
  have hκ : 0 < lightCoeff w := by
    have := hw0 (Fin.last 3)
    simp only [lightCoeff]
    positivity
  set k := min 1 (lightCoeff w)
  have hk : 0 < k := lt_min one_pos hκ
  set C1' := max C1 0
  have hC1'0 : 0 ≤ C1' := le_max_right _ _
  have hC1' : ∀ m : ℝ, 0 < m → m ≤ 1 → ∀ q : Fin 3 → ℝ, (∀ μ, |q μ| ≤ π) →
      ‖Ring.inverse (chamberSymbol γ w ρ m q) -
        lightLift (Ring.inverse (lightDiracSymbol γ (lightCoeff w) m q))‖ ≤ C1' :=
    fun m hm hm1 q hq ↦ (hC1 m hm hm1 q hq).trans (le_max_left _ _)
  set A := C1' + k⁻¹
  have hA : 0 ≤ A := by positivity
  refine ⟨4 * (A + 1) ^ 3 * 16, by positivity, fun N _ m hm hm1 ↦ ?_⟩
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hπ := pi_pos
  set q : (Fin 3 → ZMod N) → EuclideanSpace ℝ (Fin 3) := fun P ↦
    EuclideanSpace.shiftedLatticePoint (π / N) (fun μ ↦ antiperiodicRep N (P μ))
  set σ : (Fin 3 → ZMod N) → ℝ := fun P ↦ (√(m ^ 2 + ‖q P‖ ^ 2))⁻¹
  have hσ0 : ∀ P, 0 ≤ σ P := fun P ↦ by positivity
  set r : (Fin 3 → ZMod N) → ℝ := fun P ↦
    inverseSymbolNorm γ w ρ (m + ρ / 2 * ∑ i, w i) (fun _ ↦ π / N) P
  have hr0 : ∀ P, 0 ≤ r P := fun P ↦ norm_nonneg _
  have hr : ∀ P, r P ≤ C1' + k⁻¹ * σ P := fun P ↦ by
    have e : r P = ‖Ring.inverse (chamberSymbol γ w ρ m
        (blochMomentum (fun _ ↦ π / N) P))‖ := by
      simp only [r, inverseSymbolNorm]
      rw [nonsing_inv_eq_ringInverse]
      rfl
    rw [e]
    exact l2_opNorm_inv_chamberSymbol_antiperiodic_le hγ hγγ hC1' hκ hm hm1 P
  have hinj : Function.Injective fun (P : Fin 3 → ZMod N) (μ : Fin 3) ↦ antiperiodicRep N (P μ) :=
    fun P Q h ↦ funext fun μ ↦ antiperiodicRep_injective (congrFun h μ)
  have hT : 0 ≤ π * √3 := by positivity
  have hqT : ∀ P, ‖q P‖ ≤ π * √3 := norm_shiftedLatticePoint_antiperiodic_le
  have h2a : (2 * (π / N)) ^ 3 = 8 * π ^ 3 / N ^ 3 := by field_simp; ring
  have h2a0 : 0 < 8 * π ^ 3 / (N : ℝ) ^ 3 := by positivity
  have hs1 : ∑ P, σ P ≤ 6 * N ^ 3 := by
    have h := EuclideanSpace.pow_mul_sum_inv_sqrt_le hinj (by positivity : 0 < π / N) hm hT hqT
    rw [h2a] at h
    have e : 16 * π * (π * √3) ^ 2 = 8 * π ^ 3 / N ^ 3 * (6 * N ^ 3) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; field_simp; ring
    rw [e] at h
    exact le_of_mul_le_mul_left h h2a0
  have hs2 : ∑ P, σ P ^ 2 ≤ 8 * N ^ 3 := by
    have h := EuclideanSpace.pow_mul_sum_inv_sqrt_sq_le hinj (by positivity : 0 < π / N) hm hT hqT
    rw [h2a] at h
    have h3 : √3 ≤ 2 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hπ1 : 1 ≤ π := by linarith [Real.two_le_pi]
    have e : 32 * π * (π * √3) ≤ 8 * π ^ 3 / N ^ 3 * (8 * N ^ 3) := by
      have : 8 * π ^ 3 / N ^ 3 * (8 * N ^ 3) = 64 * π ^ 3 := by field_simp; norm_num
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 32 * π * π),
        mul_le_mul_of_nonneg_left hπ1 (by positivity : (0 : ℝ) ≤ 64 * π * π)]
    exact le_of_mul_le_mul_left (h.trans e) h2a0
  have hs3 : ∑ P, σ P ^ 3 ≤ 16 * N ^ 3 * Real.log (1 + 5 / m) := by
    have h := EuclideanSpace.pow_mul_sum_inv_sqrt_pow_three_le hinj (by positivity : 0 < π / N)
      hm hT hqT
    rw [h2a] at h
    have hl := log_one_add_pi_mul_sqrt_three_div_le hm
    have hl0 : 0 ≤ Real.log (1 + 5 / m) :=
      Real.log_nonneg (by linarith [div_pos (by norm_num : (0:ℝ) < 5) hm])
    have hπ2 : 1 ≤ π ^ 2 := by nlinarith [Real.two_le_pi]
    have e : 64 * π * Real.log (1 + π * √3 / m) ≤
        8 * π ^ 3 / N ^ 3 * (16 * N ^ 3 * Real.log (1 + 5 / m)) := by
      have : 8 * π ^ 3 / N ^ 3 * (16 * N ^ 3 * Real.log (1 + 5 / m)) =
          128 * π ^ 3 * Real.log (1 + 5 / m) := by field_simp; ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 64 * π),
        mul_le_mul_of_nonneg_left hπ2 (by positivity : (0 : ℝ) ≤ 128 * π * Real.log (1 + 5 / m))]
    exact le_of_mul_le_mul_left (h.trans e) h2a0
  have hcard : ((univ : Finset (Fin 3 → ZMod N)).card : ℝ) = (N : ℝ) ^ 3 := by
    simp [card_univ, ZMod.card]
  have hkA : k⁻¹ ≤ A := le_add_of_nonneg_left hC1'0
  have hC1A : C1' ≤ A := le_add_of_nonneg_right (by positivity)
  have hN3 : (0 : ℝ) ≤ N ^ 3 := by positivity
  have hlog0 : 0 ≤ Real.log (1 + 5 / m) :=
    Real.log_nonneg (by linarith [div_pos (by norm_num : (0:ℝ) < 5) hm])
  have hA1 : 1 ≤ (A + 1) ^ 3 := one_le_pow₀ (by linarith)
  have hAA : A ≤ (A + 1) ^ 3 := by nlinarith [sq_nonneg A]
  have hA2 : A ^ 2 ≤ (A + 1) ^ 3 := by nlinarith [sq_nonneg A]
  have hA3 : A ^ 3 ≤ (A + 1) ^ 3 := pow_le_pow_left₀ hA (by linarith) 3
  refine ⟨?_, ?_, ?_⟩
  · calc ∑ P, r P ≤ ∑ P, (C1' + k⁻¹ * σ P) := sum_le_sum fun P _ ↦ hr P
      _ = C1' * N ^ 3 + k⁻¹ * ∑ P, σ P := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, hcard, ← mul_sum]
          ring
      _ ≤ A * N ^ 3 + A * (6 * N ^ 3) := by gcongr
      _ ≤ 4 * (A + 1) ^ 3 * 16 * N ^ 3 := by nlinarith
  · calc ∑ P, r P ^ 2 ≤ ∑ P, 2 * (C1' ^ 2 + (k⁻¹ * σ P) ^ 2) := sum_le_sum fun P _ ↦
          (pow_le_pow_left₀ (hr0 P) (hr P) 2).trans (add_sq_le_two_mul _ _)
      _ = 2 * (C1' ^ 2 * N ^ 3 + k⁻¹ ^ 2 * ∑ P, σ P ^ 2) := by
          rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, hcard]
          simp only [mul_pow, ← mul_sum]
          ring
      _ ≤ 2 * (A ^ 2 * N ^ 3 + A ^ 2 * (8 * N ^ 3)) := by gcongr
      _ ≤ 4 * (A + 1) ^ 3 * 16 * N ^ 3 := by nlinarith
  · calc ∑ P, r P ^ 3 ≤ ∑ P, 4 * (C1' ^ 3 + (k⁻¹ * σ P) ^ 3) := sum_le_sum fun P _ ↦
          (pow_le_pow_left₀ (hr0 P) (hr P) 3).trans
            (add_pow_three_le hC1'0 (by positivity))
      _ = 4 * (C1' ^ 3 * N ^ 3 + k⁻¹ ^ 3 * ∑ P, σ P ^ 3) := by
          rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, hcard]
          simp only [mul_pow, ← mul_sum]
          ring
      _ ≤ 4 * (A ^ 3 * N ^ 3 + A ^ 3 * (16 * N ^ 3 * Real.log (1 + 5 / m))) := by gcongr
      _ ≤ 4 * (A + 1) ^ 3 * 16 * N ^ 3 * (1 + Real.log (1 + 5 / m)) := by
          have h1 : A ^ 3 * N ^ 3 ≤ (A + 1) ^ 3 * 16 * N ^ 3 := by nlinarith
          have h2 : A ^ 3 * (16 * N ^ 3 * Real.log (1 + 5 / m)) ≤
              (A + 1) ^ 3 * 16 * N ^ 3 * Real.log (1 + 5 / m) := by
            have := mul_le_mul_of_nonneg_right hA3
              (by positivity : (0 : ℝ) ≤ 16 * N ^ 3 * Real.log (1 + 5 / m))
            linarith
          nlinarith

/-- **The contact bound** ([PR1] eq:response-contact-bound, with the probe norms as parameters):
on the antiperiodic torus of side `N`, for `0 < m ≤ 1` and every real probe connection `B` whose
charge Fourier majorants satisfy `∑_k f₁(k) ≤ F₁`, `fⱼ ≤ Sⱼ` (`j = 2, 3, 4`) and
`∑_k f₂(k) f₂(-k) ≤ Q₂`, the contact traces of `chamberResponse_trace_expansion` satisfy
`|Tr Y₄| + 4|Tr Y₁Y₃| + 3|Tr Y₂²| + 12|Tr Y₁²Y₂| ≤`
`C N³ (S₄ + F₁S₃ + Q₂ + F₁²S₂ (1 + log(1 + 5/m)))`, with `C` independent of `N`, `m` and `B`. -/
theorem exists_contact_le {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ C, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (m : ℝ), 0 < m → m ≤ 1 →
      ∀ (pM : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)), (∀ ν, pM (Pi.single ν 1) = Pi.single ν 1) →
      ∀ (B : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℝ) {F₁ S₂ S₃ S₄ Q₂ : ℝ},
      ∑ k, chargeFourier pM B 1 k ≤ F₁ → (∀ k, chargeFourier pM B 2 k ≤ S₂) →
      (∀ k, chargeFourier pM B 3 k ≤ S₃) → (∀ k, chargeFourier pM B 4 k ≤ S₄) →
      ∑ k, chargeFourier pM B 2 k * chargeFourier pM B 2 (-k) ≤ Q₂ →
      ‖((chamberDirac pM γ w ρ (m + ρ / 2 * ∑ i, w i) (constantLink fun _ ↦ π / N))⁻¹ *
          probeVertex pM γ w ρ (m + ρ / 2 * ∑ i, w i) (constantLink fun _ ↦ π / N) B 4).trace‖ +
        4 * ‖((chamberDirac pM γ w ρ (m + ρ / 2 * ∑ i, w i) (constantLink fun _ ↦ π / N))⁻¹ *
          probeVertex pM γ w ρ (m + ρ / 2 * ∑ i, w i) (constantLink fun _ ↦ π / N) B 1 *
          (chamberDirac pM γ w ρ (m + ρ / 2 * ∑ i, w i) (constantLink fun _ ↦ π / N))⁻¹ *
          probeVertex pM γ w ρ (m + ρ / 2 * ∑ i, w i) (constantLink fun _ ↦ π / N) B 3).trace‖ +
        3 * ‖((chamberDirac pM γ w ρ (m + ρ / 2 * ∑ i, w i) (constantLink fun _ ↦ π / N))⁻¹ *
          probeVertex pM γ w ρ (m + ρ / 2 * ∑ i, w i) (constantLink fun _ ↦ π / N) B 2 *
          (chamberDirac pM γ w ρ (m + ρ / 2 * ∑ i, w i) (constantLink fun _ ↦ π / N))⁻¹ *
          probeVertex pM γ w ρ (m + ρ / 2 * ∑ i, w i) (constantLink fun _ ↦ π / N) B 2).trace‖ +
        12 * ‖((chamberDirac pM γ w ρ (m + ρ / 2 * ∑ i, w i) (constantLink fun _ ↦ π / N))⁻¹ *
          probeVertex pM γ w ρ (m + ρ / 2 * ∑ i, w i) (constantLink fun _ ↦ π / N) B 1 *
          (chamberDirac pM γ w ρ (m + ρ / 2 * ∑ i, w i) (constantLink fun _ ↦ π / N))⁻¹ *
          probeVertex pM γ w ρ (m + ρ / 2 * ∑ i, w i) (constantLink fun _ ↦ π / N) B 1 *
          (chamberDirac pM γ w ρ (m + ρ / 2 * ∑ i, w i) (constantLink fun _ ↦ π / N))⁻¹ *
          probeVertex pM γ w ρ (m + ρ / 2 * ∑ i, w i) (constantLink fun _ ↦ π / N) B 2).trace‖ ≤
        C * N ^ 3 * (S₄ + F₁ * S₃ + Q₂ + F₁ ^ 2 * S₂ * (1 + Real.log (1 + 5 / m))) := by
  obtain ⟨Cs, hCs0, hCs⟩ := exists_sum_inverseSymbolNorm_pow_le hγ hγγ hw hρ hw0
  set D : ℝ := (Fintype.card (SignedPerm (Fin 3) × s) : ℝ)
  set κ := externalHopBound (n := 2) γ w ρ
  have hκ : 0 ≤ κ := externalHopBound_nonneg γ w ρ
  have hD : 0 ≤ D := Nat.cast_nonneg _
  refine ⟨12 * D * Cs * (1 + κ) ^ 3, by positivity, fun N _ m hm hm1 pM hp B F₁ S₂ S₃ S₄ Q₂
    hF₁ hS₂ hS₃ hS₄ hQ₂ ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hCs N m hm hm1
  set mass := m + ρ / 2 * ∑ i, w i
  set φ : Fin 3 → ℝ := fun _ ↦ π / N
  have hunit := isUnit_chamberDirac pM w ρ mass hγ hρ.le (fun i ↦ (hw0 i).le) (by
    simp only [mass]; linarith) (constantLink φ)
  have hdet := (isUnit_iff_isUnit_det _).1 hunit
  have hf : ∀ j k, 0 ≤ chargeFourier pM B j k := chargeFourier_nonneg pM B
  have hS₂0 : 0 ≤ S₂ := (hf 2 0).trans (hS₂ 0)
  have hS₃0 : 0 ≤ S₃ := (hf 3 0).trans (hS₃ 0)
  have hS₄0 : 0 ≤ S₄ := (hf 4 0).trans (hS₄ 0)
  have hF₁0 : 0 ≤ F₁ := (sum_nonneg fun k _ ↦ hf 1 k).trans hF₁
  have hQ₂0 : 0 ≤ Q₂ := (sum_nonneg fun k _ ↦ mul_nonneg (hf 2 k) (hf 2 (-k))).trans hQ₂
  have hlog : 0 ≤ Real.log (1 + 5 / m) := Real.log_nonneg (by
    have : 0 < 5 / m := by positivity
    linarith)
  have hN : (0 : ℝ) ≤ N ^ 3 := by positivity
  set r := inverseSymbolNorm γ w ρ mass φ
  -- the four traces
  have t4 := norm_trace_inv_chamberDirac_mul_probeVertex_le pM γ w ρ hp mass φ hdet B
    (j := 4) (by norm_num)
  have t13 := norm_trace_inv_chamberDirac_mul_probeVertex_two_le pM γ w ρ hp mass φ hdet B
    (a := 1) (b := 3) (by norm_num) (by norm_num)
  have t22 := norm_trace_inv_chamberDirac_mul_probeVertex_two_le pM γ w ρ hp mass φ hdet B
    (a := 2) (b := 2) (by norm_num) (by norm_num)
  have t112 := norm_trace_inv_chamberDirac_mul_probeVertex_three_le pM γ w ρ hp mass φ hdet B
    (a := 1) (b := 1) (c := 2) (by norm_num) (by norm_num) (by norm_num) hS₂
  have hk1 : ∑ k, κ * chargeFourier pM B 1 k ≤ κ * F₁ := by
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hF₁ hκ
  have e13 : ∑ k, κ * chargeFourier pM B 1 k * (κ * chargeFourier pM B 3 (-k)) ≤
      κ ^ 2 * (F₁ * S₃) := by
    calc ∑ k, κ * chargeFourier pM B 1 k * (κ * chargeFourier pM B 3 (-k))
        ≤ ∑ k, κ ^ 2 * (chargeFourier pM B 1 k * S₃) := sum_le_sum fun k _ ↦ by
          have := mul_le_mul_of_nonneg_left (hS₃ (-k)) (mul_nonneg (sq_nonneg κ) (hf 1 k))
          nlinarith
      _ = κ ^ 2 * ((∑ k, chargeFourier pM B 1 k) * S₃) := by rw [← mul_sum, ← sum_mul]
      _ ≤ κ ^ 2 * (F₁ * S₃) := by gcongr
  have e22 : ∑ k, κ * chargeFourier pM B 2 k * (κ * chargeFourier pM B 2 (-k)) ≤ κ ^ 2 * Q₂ := by
    calc ∑ k, κ * chargeFourier pM B 2 k * (κ * chargeFourier pM B 2 (-k))
        = κ ^ 2 * ∑ k, chargeFourier pM B 2 k * chargeFourier pM B 2 (-k) := by
          rw [mul_sum]; exact sum_congr rfl fun k _ ↦ by ring
      _ ≤ κ ^ 2 * Q₂ := by gcongr
  have hr1 : 0 ≤ ∑ P : Fin 3 → ZMod N, r P := sum_nonneg fun P _ ↦ norm_nonneg _
  have hr2 : 0 ≤ ∑ P : Fin 3 → ZMod N, r P ^ 2 := sum_nonneg fun P _ ↦ sq_nonneg _
  have hr3 : 0 ≤ ∑ P : Fin 3 → ZMod N, r P ^ 3 :=
    sum_nonneg fun P _ ↦ pow_nonneg (norm_nonneg _) 3
  have hk0 : 0 ≤ ∑ k, κ * chargeFourier pM B 1 k := sum_nonneg fun k _ ↦ mul_nonneg hκ (hf 1 k)
  set X := Cs * (N : ℝ) ^ 3
  have hX : 0 ≤ X := by positivity
  set L := 1 + Real.log (1 + 5 / m)
  have hL : 0 ≤ L := by positivity
  have hT4 := t4.trans (mul_le_mul_of_nonneg_left (mul_le_mul h1
    (mul_le_mul_of_nonneg_left (hS₄ 0) hκ) (mul_nonneg hκ (hf 4 0)) (by positivity)) hD)
  have hT13 := t13.trans (mul_le_mul_of_nonneg_left (mul_le_mul h2 e13
    (sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg hκ (hf 1 k)) (mul_nonneg hκ (hf 3 (-k))))
    (by positivity)) hD)
  have hT22 := t22.trans (mul_le_mul_of_nonneg_left (mul_le_mul h2 e22
    (sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg hκ (hf 2 k)) (mul_nonneg hκ (hf 2 (-k))))
    (by positivity)) hD)
  have hT112 := t112.trans (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul
    (mul_le_mul h3 hk1 hk0 (by positivity)) hk1 hk0 (by positivity)) le_rfl
    (mul_nonneg hκ hS₂0) (by positivity)) hD)
  have hκ1 : κ ≤ (1 + κ) ^ 3 := by nlinarith [sq_nonneg κ]
  have hκ2 : κ ^ 2 ≤ (1 + κ) ^ 3 := by nlinarith [sq_nonneg κ]
  have hκ3 : κ ^ 3 ≤ (1 + κ) ^ 3 := pow_le_pow_left₀ hκ (by linarith) 3
  have hDX : 0 ≤ D * X := by positivity
  have hK : 0 ≤ (1 + κ) ^ 3 := by positivity
  have key : ∀ {Y c : ℝ} (k : ℝ), 0 ≤ Y → c ≤ (1 + κ) ^ 3 → k ≤ 12 → 0 ≤ k →
      k * (Y * c) ≤ 12 * (Y * (1 + κ) ^ 3) := fun {Y c} k hY hc hk hk0 ↦
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hY) hk0).trans
      (mul_le_mul_of_nonneg_right hk (mul_nonneg hY hK))
  have a1 : D * (X * (κ * S₄)) ≤ 12 * D * X * (1 + κ) ^ 3 * S₄ := by
    calc D * (X * (κ * S₄)) = 1 * ((D * X * S₄) * κ) := by ring
      _ ≤ 12 * ((D * X * S₄) * (1 + κ) ^ 3) :=
        key 1 (mul_nonneg hDX hS₄0) hκ1 (by norm_num) (by norm_num)
      _ = _ := by ring
  have a2 : 4 * (D * (X * (κ ^ 2 * (F₁ * S₃)))) ≤ 12 * D * X * (1 + κ) ^ 3 * (F₁ * S₃) := by
    calc 4 * (D * (X * (κ ^ 2 * (F₁ * S₃)))) = 4 * ((D * X * (F₁ * S₃)) * κ ^ 2) := by ring
      _ ≤ 12 * ((D * X * (F₁ * S₃)) * (1 + κ) ^ 3) :=
        key 4 (mul_nonneg hDX (mul_nonneg hF₁0 hS₃0)) hκ2 (by norm_num) (by norm_num)
      _ = _ := by ring
  have a3 : 3 * (D * (X * (κ ^ 2 * Q₂))) ≤ 12 * D * X * (1 + κ) ^ 3 * Q₂ := by
    calc 3 * (D * (X * (κ ^ 2 * Q₂))) = 3 * ((D * X * Q₂) * κ ^ 2) := by ring
      _ ≤ 12 * ((D * X * Q₂) * (1 + κ) ^ 3) :=
        key 3 (mul_nonneg hDX hQ₂0) hκ2 (by norm_num) (by norm_num)
      _ = _ := by ring
  have a4 : 12 * (D * (X * L * (κ * F₁) * (κ * F₁) * (κ * S₂))) ≤
      12 * D * X * (1 + κ) ^ 3 * (F₁ ^ 2 * S₂ * L) := by
    have hFS : 0 ≤ F₁ ^ 2 * S₂ * L := by positivity
    calc 12 * (D * (X * L * (κ * F₁) * (κ * F₁) * (κ * S₂))) =
          12 * ((D * X * (F₁ ^ 2 * S₂ * L)) * κ ^ 3) := by ring
      _ ≤ 12 * ((D * X * (F₁ ^ 2 * S₂ * L)) * (1 + κ) ^ 3) :=
        key 12 (mul_nonneg hDX hFS) hκ3 le_rfl (by norm_num)
      _ = _ := by ring
  have hsum := add_le_add (add_le_add (add_le_add hT4 (mul_le_mul_of_nonneg_left hT13
    (by norm_num : (0 : ℝ) ≤ 4))) (mul_le_mul_of_nonneg_left hT22 (by norm_num : (0 : ℝ) ≤ 3)))
    (mul_le_mul_of_nonneg_left hT112 (by norm_num : (0 : ℝ) ≤ 12))
  refine hsum.trans ?_
  have e : 12 * D * Cs * (1 + κ) ^ 3 * (N : ℝ) ^ 3 * (S₄ + F₁ * S₃ + Q₂ + F₁ ^ 2 * S₂ * L) =
      12 * D * X * (1 + κ) ^ 3 * S₄ + 12 * D * X * (1 + κ) ^ 3 * (F₁ * S₃) +
        12 * D * X * (1 + κ) ^ 3 * Q₂ + 12 * D * X * (1 + κ) ^ 3 * (F₁ ^ 2 * S₂ * L) := by
    simp only [X]; ring
  rw [e]
  linarith

end AffineSignedPerm
