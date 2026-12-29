/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceVarianceTracePauli
public import GibbsMeasure.Model.AbelianGauge.ChamberLaw
public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.Ratio

/-!
# The positive-law bound for slice variance moments

The variance corrections have a uniform bound with one factor `sqrt 2` per
selected electric plaquette. Positivity of the existing photon–fermion weight
then bounds their determinant integral by the unchanged partition function.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain Matrix ContinuousLinearMap ExteriorAlgebra
  AffineSignedPerm Complex
open scoped ENNReal InnerProductSpace

namespace AbelianGauge

/-- The electric variance corrections, including arbitrary unitary phases, cost
one factor `sqrt 2` per selected link and time slice. -/
theorem norm_prod_varianceCorrection_le
    {T B : Type*} [Fintype T] (S : Finset B) (θ : T → ℝ) (F : T → B → ℝ) :
    ‖∏ t, (Complex.exp ((θ t : ℂ) * Complex.I) *
      ((∏ b ∈ S, Real.sqrt 2 * Real.exp (-F t b ^ 2 / 2) : ℝ) : ℂ))‖ ≤
        (2 : ℝ) ^ ((S.card : ℝ) * Fintype.card T / 2) := by
  have hn (t : T) : 0 ≤ ∏ b ∈ S, Real.sqrt 2 * Real.exp (-F t b ^ 2 / 2) :=
    Finset.prod_nonneg fun _ _ ↦
      mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  calc
    _ = ∏ t, ∏ b ∈ S, Real.sqrt 2 * Real.exp (-F t b ^ 2 / 2) := by
      rw [norm_prod]
      apply Finset.prod_congr rfl
      intro t _
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (hn t)]
    _ = ∏ p ∈ (Finset.univ : Finset T) ×ˢ S,
        Real.sqrt 2 * Real.exp (-F p.1 p.2 ^ 2 / 2) := by
      rw [Finset.prod_product]
    _ ≤ (2 : ℝ) ^ ((((Finset.univ : Finset T) ×ˢ S).card : ℝ) / 2) :=
      ProbabilityTheory.prod_sqrt_two_mul_exp_neg_sq_div_two_le
        ((Finset.univ : Finset T) ×ˢ S) (fun p ↦ F p.1 p.2)
    _ = _ := by simp only [Finset.card_product, Finset.card_univ, Nat.cast_mul, mul_comm]

/-- Bounded scalar insertions in the positive photon–fermion integral are bounded
by their uniform norm times the actual partition function, in every dimension. -/
theorem norm_integral_mul_photonFermionWeight_le
    {X spin : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
    [Fintype spin] [DecidableEq spin] {n : ℕ}
    (p : (Fin (n + 1) → ℤ) →+ X) (σ : Fin (n + 1) → Matrix spin spin ℂ)
    (w : Fin (n + 2) → ℝ) (ρ mass : ℝ)
    (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) {r : ℝ} (hr : 0 < r)
    (f : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ)
    {C : ℝ} (hf : ∀ c, ‖f c‖ ≤ C) :
    ‖∫ c, f c * (photonFermionWeight p σ w ρ mass τ c : ℂ)‖ ≤
      C * ∫ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
        photonFermionWeight p σ w ρ mass τ c := by
  refine (norm_integral_le_of_norm_le
    ((integrable_photonFermionWeight p σ w ρ mass τ hr).const_mul C)
      (ae_of_all _ fun c ↦ ?_)).trans_eq (integral_const_mul _ _)
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (photonFermionWeight_nonneg p σ w ρ mass τ c)]
  exact mul_le_mul_of_nonneg_right (hf c)
    (photonFermionWeight_nonneg p σ w ρ mass τ c)

local notation "spin" => (Fin 2 ⊕ Fin 2)

/-- The positive-law moment bound at the source site-crossing space `H^s`,
QED3/QED3.tex, edition 31a47c5:3206–3207. The scalar partition function is
`∫ photonFermionWeight`, whose doubled-Pauli determinant expression is
`ofReal_photonFermionWeight`. All masks, electric shifts and boundary characters
are admitted, and the factor `r^card(cells_0)` remains inside the Gaussian root.

Verbatim source: "The positive bosonic law bounds the absolute value by
$2^{|S_j|n_1/2}(2\pi)^{-|T|}Z_T[1]$." -/
theorem norm_varianceTrace_pauli_boundary_le
    {T : Type*} [AddCommGroup T] [DecidableEq T] [Fintype T]
    (τ : T) (m : Fin 2 → ℕ) [∀ i, NeZero (m i)] {r : ℝ} (hr : 0 < r)
    (t₀ : T) {steps : ℕ} (e : Fin (steps + 2) ≃ T)
    (he : ∀ i, e (finRotate (steps + 2) i) + τ = e i)
    (χ : Set.powersetCard (Fin 2) 1 → ℤ)
    (w : Fin 4 → ℝ) (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last 3))
    (ρ mass : ℝ) (hρ : |ρ| ≤ 1)
    (S : Finset (CubicalCell (∀ i : Fin 2, ZMod (m i)) (Fin 2) (0 + 1)))
    (β : CubicalCell (∀ i : Fin 2, ZMod (m i)) (Fin 2) (0 + 1) → ℝ)
    [MeasurableSpace (Finset (SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2))]
    [MeasurableSingletonClass
      (Finset (SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2))]
    [∀ j : Fin 3, MeasurableSpace (Finset
      {z : SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2 //
        (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = j})]
    [∀ j : Fin 3, MeasurableSingletonClass (Finset
      {z : SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2 //
        (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = j})]
    {κ : Type*} (v : HilbertBasis κ ℂ (Lp ℂ 2
      (sliceMeasure (torusSteps m) r (0 + 1) (Finset
        {z : SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2 //
          (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = Fin.last 2})))) :
    let Y := ∀ i : Fin 2, ZMod (m i)
    let γ : Fin 3 → Matrix spin spin ℂ :=
      fun μ ↦ fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ)
    let ev : spin → ℝ := Sum.elim
      (fun i ↦ if i = 0 then 1 else -1) (fun i ↦ if i = 0 then -1 else 1)
    let hev2 : ∀ σ, ev σ ^ 2 = 1 := by
      rintro (i | i) <;> fin_cases i <;> norm_num [ev]
    let d := fun z : SlabIndex spin 2 Y ×ₗ Fin 2 ↦
      I * (ev (slabLabel (ofLex z).1).2 : ℂ)
    let hd : ∀ z, d z ∈ unitary ℂ := fun _ ↦ crossingPhase_mem_unitary hev2 _
    let data := exists_slabMatrix_boundary_magneticOp (r := r)
      τ (torusSteps m) γ w ρ mass ev 1 hr d hd
    let N := fun c : Configuration (torusSteps m) r (0 + 1) ↦
      (fockWeight d)ᴴ * slabMatrix τ (torusSteps m) γ w ρ mass ev 1 c
    let hN : ∀ i j, Measurable fun c ↦ N c i j := data.choose
    let hNC : ∀ c i j, ‖N c i j‖ ≤
        (exists_norm_slabMatrix_le (r := r) τ (torusSteps m) γ w ρ mass ev 1).choose :=
      data.choose_spec.choose
    let Modes := SlabIndex spin 2 Y ×ₗ Fin 2
    let JL := Finset {z : Modes // (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = 0}
    let JS := Finset {z : Modes // (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = Fin.last 2}
    let embL := slabBoundaryOccupationEmbedding (s := spin) (Y := Y) (0 : Fin 3)
    let embS := slabBoundaryOccupationEmbedding (s := spin) (Y := Y) (Fin.last 2)
    let M₀ : Lp ℂ 2 (sliceMeasure (torusSteps m) r (0 + 1) JS) →L[ℂ]
        Lp ℂ 2 (sliceMeasure (torusSteps m) r (0 + 1) JL) := sliceMagneticOp hr 0
      (fun i j ↦ hN (embL i) (embS j)) (fun c i j ↦ hNC c (embL i) (embS j))
    let B := diagonal fun b ↦ if b ∈ S then (1 / 4 : ℝ) else 1 / 2
    let ξ := WithLp.toLp 2 fun b ↦ -(2 * Real.pi)⁻¹ * β b
    let A := sliceGaussianRoot hr B ξ (slabCharge spin ∘ embL) ∘L M₀
    ‖∑' i, ⟪v i, ((adjoint A ∘L A) ^ (steps + 2)) (v i)⟫_ℂ‖ ≤
      (2 : ℝ) ^ ((S.card : ℝ) * (steps + 2) / 2) *
        ((2 * Real.pi) ^ Fintype.card (T × Y))⁻¹ *
          ∫ c, photonFermionWeight (r := r) (timeHom τ (torusSteps m)) pauli w ρ mass
              (slabBackground (cubicBackground m χ) t₀) c := by
  intro Y γ ev hev2 d hd data N hN hNC Modes JL JS embL embS M₀ B ξ A
  let corr := fun F : CubicalCell (T × Y) (Fin 3) 2 → ℝ ↦
    ∏ t, (Complex.exp ((∑ b, β b * temporalSlice t F b : ℝ) * Complex.I) *
      ((∏ b ∈ S, Real.sqrt 2 * Real.exp (-temporalSlice t F b ^ 2 / 2) : ℝ) : ℂ))
  let Z := ∫ c, photonFermionWeight (r := r) (timeHom τ (torusSteps m)) pauli w ρ mass
      (slabBackground (cubicBackground m χ) t₀) c
  have hcard : Fintype.card T = steps + 2 := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm
  have hcorr (c : Configuration (fun μ ↦ timeHom τ (torusSteps m) (Pi.single μ 1)) r 1) :
      ‖corr (fieldStrength _ r 1 c)‖ ≤
        (2 : ℝ) ^ ((S.card : ℝ) * (steps + 2) / 2) := by
    simpa only [corr, hcard, Nat.cast_add, Nat.cast_ofNat] using
      norm_prod_varianceCorrection_le S
      (fun t ↦ ∑ b, β b * temporalSlice t
        (fieldStrength _ r 1 c) b)
      (fun t ↦ temporalSlice t (fieldStrength _ r 1 c))
  have hbound := norm_integral_mul_photonFermionWeight_le
    (timeHom τ (torusSteps m)) pauli w ρ mass
    (slabBackground (cubicBackground m χ) t₀) hr
    (fun c ↦ corr (fieldStrength _ r 1 c)) hcorr
  have htrace := integral_varianceTrace_pauli_boundary
    τ m hr t₀ e he χ w hw0 hwl ρ mass hρ S β v
  dsimp only at htrace
  have hfunction :
      (∫ c : Configuration (timeSteps τ (torusSteps m)) r 1,
        ((Real.exp (-(∑ σ, fieldStrength (timeSteps τ (torusSteps m)) r 1 c σ ^ 2) /
            2) : ℂ) * corr (fieldStrength (timeSteps τ (torusSteps m)) r 1 c)) *
          Matrix.det (chamberDirac (timeHom τ (torusSteps m))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ mass
            (slabBackground (cubicBackground m χ) t₀ * linkField c))) =
        ∫ c, corr (fieldStrength _ r 1 c) *
            (photonFermionWeight (r := r) (timeHom τ (torusSteps m)) pauli w ρ mass
              (slabBackground (cubicBackground m χ) t₀) c : ℂ) := by
    let stepEq := (fun_timeHom_single τ (torusSteps m)).symm
    refine Eq.trans ?_ (integral_configurationCongr (r := r) (k := 1) stepEq
      (fun c ↦ corr (fieldStrength _ r 1 c) *
        (photonFermionWeight (r := r) (timeHom τ (torusSteps m)) pauli w ρ mass
          (slabBackground (cubicBackground m χ) t₀) c : ℂ)))
    apply integral_congr_ae
    filter_upwards [] with c
    have hlink : linkField (configurationCongr r 1 stepEq c) = linkField c := by
      funext b
      simp only [linkField, phase_configurationCongr]
    rw [ofReal_photonFermionWeight _ _ _ _ _ _ (fun μ ↦ isHermitian_pauli μ)]
    simp only [fieldStrength_configurationCongr, hlink]
    rw [mul_assoc, mul_left_comm]
  have hnorm : ‖∑' i, ⟪v i, ((adjoint A ∘L A) ^ (steps + 2)) (v i)⟫_ℂ‖ =
      ((2 * Real.pi) ^ Fintype.card (T × Y))⁻¹ *
        ‖∫ c, corr (fieldStrength _ r 1 c) *
            (photonFermionWeight (r := r) (timeHom τ (torusSteps m)) pauli w ρ mass
              (slabBackground (cubicBackground m χ) t₀) c : ℂ)‖ := by
    rw [htrace, hfunction, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg Real.two_pi_pos.le _)]
  calc
    _ ≤ ((2 * Real.pi) ^ Fintype.card (T × Y))⁻¹ *
        ((2 : ℝ) ^ ((S.card : ℝ) * (steps + 2) / 2) * Z) := by
      rw [hnorm]
      exact mul_le_mul_of_nonneg_left hbound
        (inv_nonneg.2 (pow_nonneg Real.two_pi_pos.le _))
    _ = _ := by ring

end AbelianGauge
