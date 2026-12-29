/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceVarianceTrace
public import GibbsMeasure.Model.AbelianGauge.SliceBoundaryTrace
public import GibbsMeasure.Model.AbelianGauge.SliceInsertionSector
public import GibbsMeasure.Model.AbelianGauge.CrossingSpinFrame
public import GibbsMeasure.Model.AbelianGauge.SliceDisjointKernel

/-!
# Curvature observables and the Pauli variance trace

The original doubled-Pauli curvature functional is the positive Gram moment of
the normalized rectangular site-to-link crossing transfer, with its exact Fourier
scalar. Flat backgrounds and occupation phases are removed by proved identities
on the existing configuration quotient, retaining every flux sector.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell CubicalCochain Complex ContinuousLinearMap
  ExteriorAlgebra AffineSignedPerm
open scoped ENNReal InnerProductSpace

namespace AbelianGauge

/-- A flat configuration removes its link background from every curvature
functional. Translation invariance applies without an integrability premise. -/
theorem integral_curvature_mul_det_chamberDirac_flat
    {X spin : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
    [Fintype spin] [DecidableEq spin] {n : ℕ} {e : Fin (n + 1) → X} {r : ℝ}
    (hr : 0 < r) (p : (Fin (n + 1) → ℤ) →+ X)
    (γ : Fin (n + 1) → Matrix spin spin ℂ) (w : Fin (n + 2) → ℝ) (ρ mass : ℝ)
    (δ : Configuration e r 1) (hδ : fieldStrength e r 1 δ = 0)
    (f : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ) :
    ∫ c : Configuration e r 1, f (fieldStrength e r 1 c) *
        Matrix.det (chamberDirac p γ w ρ mass (linkField δ * linkField c)) =
      ∫ c : Configuration e r 1, f (fieldStrength e r 1 c) *
        Matrix.det (chamberDirac p γ w ρ mass (linkField c)) := by
  let shift : Configuration e r 1 ≃ᵐ Configuration e r 1 :=
    { toEquiv := Equiv.addRight δ
      measurable_toFun := (measurePreserving_add_right hr δ).measurable
      measurable_invFun := (measurePreserving_add_right hr (-δ)).measurable }
  have h := (measurePreserving_add_right hr δ).integral_comp'
    (f := shift) (fun c ↦ f (fieldStrength e r 1 c) *
      Matrix.det (chamberDirac p γ w ρ mass (linkField c)))
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards [] with c
  change f (fieldStrength e r 1 c) *
    Matrix.det (chamberDirac p γ w ρ mass (linkField δ * linkField c)) =
      f (fieldStrength e r 1 (c + δ)) *
        Matrix.det (chamberDirac p γ w ρ mass (linkField (c + δ)))
  rw [map_add, hδ, add_zero, linkField_add, mul_comm (linkField c)]

/-- Every cubic spatial character has the same curvature functional as the trivial
spatial character, with the temporal antiperiodic seam retained on both sides. -/
theorem integral_curvature_mul_det_chamberDirac_slabBackground
    {T spin : Type*} [AddCommGroup T] [DecidableEq T] [Fintype T]
    [Fintype spin] [DecidableEq spin] {n : ℕ} (τ : T) (m : Fin (n + 1) → ℕ) [∀ i, NeZero (m i)]
    {r : ℝ} (hr : 0 < r)
    (t₀ : T) (χ : Set.powersetCard (Fin (n + 1)) 1 → ℤ)
    (γ : Fin (n + 2) → Matrix spin spin ℂ) (w : Fin (n + 3) → ℝ) (ρ mass : ℝ)
    (f : (CubicalCell (T × (∀ i, ZMod (m i))) (Fin (n + 2)) 2 → ℝ) → ℂ) :
    ∫ c : Configuration (timeSteps τ (torusSteps m)) r 1,
      f (fieldStrength (timeSteps τ (torusSteps m)) r 1 c) *
        Matrix.det (chamberDirac (timeHom τ (torusSteps m)) γ w ρ mass
          (slabBackground (cubicBackground m χ) t₀ * linkField c)) =
      ∫ c : Configuration (timeSteps τ (torusSteps m)) r 1,
        f (fieldStrength (timeSteps τ (torusSteps m)) r 1 c) *
          Matrix.det (chamberDirac (timeHom τ (torusSteps m)) γ w ρ mass
            (slabBackground 1 t₀ * linkField c)) := by
  have hzero : cubicBackground m (fun _ ↦ 0) = 1 := by
    funext b
    obtain ⟨⟨y, ν⟩, rfl⟩ := linkEquiv.surjective b
    simp only [cubicBackground_linkEquiv, zpow_zero, ite_self, Pi.one_apply]
  obtain ⟨δ, hflat, hlink⟩ :=
    exists_linkField_eq_slabBackground_cubicBackground (r := r) τ m hr.ne' t₀ χ
  obtain ⟨δ₀, hflat₀, hlink₀⟩ :=
    exists_linkField_eq_slabBackground_cubicBackground (r := r) τ m hr.ne' t₀ (fun _ ↦ 0)
  have hχ := integral_curvature_mul_det_chamberDirac_flat hr
    (timeHom τ (torusSteps m)) γ w ρ mass δ hflat f
  have h₀ := integral_curvature_mul_det_chamberDirac_flat hr
    (timeHom τ (torusSteps m)) γ w ρ mass δ₀ hflat₀ f
  rw [hlink] at hχ
  rw [hlink₀, hzero] at h₀
  exact hχ.trans h₀.symm

/-- Crossing-mode phases cancel from the scalar slice weight. The charge matrix
is diagonal in the existing occupation basis, so it commutes with the Fock phases. -/
theorem sliceTransferWeight_fockWeight
    {T Y K J : Type*} [AddCommGroup T] [AddCommGroup Y] [Fintype Y]
    [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]
    {n steps : ℕ} {τ : T} {e' : Fin n → Y} {r : ℝ}
    (e : Fin (steps + 2) ≃ T) (ζ : Finset K → CubicalCell Y (Fin n) 0 → ℤ)
    (N : Configuration e' r 1 → Matrix (Finset K) J ℂ)
    (d : K → ℂ) (hd : ∀ z, d z ∈ unitary ℂ)
    (s : T → Configuration e' r 1) (θ : T → CubicalCell Y (Fin n) 0 → AddCircle r) :
    sliceTransferWeight τ e' r e ζ (fun c ↦ (fockWeight d)ᴴ * N c) s θ =
      sliceTransferWeight τ e' r e ζ N s θ := by
  let U : unitaryGroup (Finset K) ℂ := ⟨fockWeight d, fockWeight_mem_unitaryGroup hd⟩
  let Φ := fun i : Fin (steps + 2) ↦ diagonal fun z ↦ phaseCharacter r (ζ z) (θ (e i))
  have hdprod (z : Finset K) : star (∏ k ∈ z, d k) * ∏ k ∈ z, d k = 1 := by
    induction z using Finset.induction_on with
    | empty => simp
    | insert k z hk ih =>
      rw [Finset.prod_insert hk, star_mul]
      calc
        _ = star (∏ k ∈ z, d k) * (star (d k) * d k) * ∏ k ∈ z, d k := by ring
        _ = 1 := by rw [(hd k).1, mul_one, ih]
  have hΦ (i) : (U : Matrix (Finset K) (Finset K) ℂ)ᴴ * Φ i *
      (U : Matrix (Finset K) (Finset K) ℂ) = Φ i := by
    simp only [U, Φ, fockWeight, diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext z
    change star (∏ k ∈ z, d k) * phaseCharacter r (ζ z) (θ (e i)) *
      (∏ k ∈ z, d k) = phaseCharacter r (ζ z) (θ (e i))
    calc
      _ = (star (∏ k ∈ z, d k) * ∏ k ∈ z, d k) *
          phaseCharacter r (ζ z) (θ (e i)) := by ring
      _ = _ := by rw [hdprod, one_mul]
  have h := sliceInsTransferWeight_unitary (τ := τ) e N s Φ U
  simp only [hΦ] at h
  exact h

local notation "spin" => (Fin 2 ⊕ Fin 2)

/-- The scalar crossing weight is the determinant of the original doubled Pauli
operator. The source eigenframe and its occupation phases are both constructed. -/
theorem sliceTransferWeight_pauliFrame_fockWeight_eq_det
    {T Y : Type*} [AddCommGroup T] [DecidableEq T] [Fintype T]
    [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
    (τ : T) (e' : Fin 2 → Y) {r : ℝ} {steps : ℕ}
    (e : Fin (steps + 2) ≃ T) (he : ∀ i, e (finRotate (steps + 2) i) + τ = e i)
    (w : Fin 4 → ℝ) (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last 3))
    (ρ mass : ℝ) (hρ : |ρ| ≤ 1) (t₀ : T)
    (c : Configuration (timeSteps τ e') r 1) :
    let γ : Fin 3 → Matrix spin spin ℂ :=
      fun μ ↦ fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ)
    let ev : spin → ℝ := Sum.elim
      (fun i ↦ if i = 0 then 1 else -1) (fun i ↦ if i = 0 then -1 else 1)
    let d := fun z : SlabIndex spin 2 Y ×ₗ Fin 2 ↦
      I * (ev (slabLabel (ofLex z).1).2 : ℂ)
    sliceTransferWeight τ e' r e (slabCharge spin)
      (fun c ↦ (fockWeight d)ᴴ * slabMatrix τ e' γ w ρ mass ev 1 c)
      (fun t ↦ configurationSlice τ e' r 1 t c) (fun t ↦ temporalPhase τ e' r t c) =
        Matrix.det (chamberDirac (timeHom τ e')
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ mass
          (slabBackground 1 t₀ * linkField c)) := by
  intro γ ev d
  have hev : ∀ σ, ev σ = 1 ∨ ev σ = -1 := by
    rintro (i | i) <;> fin_cases i <;> simp [ev]
  have hev2 : ∀ σ, ev σ ^ 2 = 1 := by
    intro σ
    rcases hev σ with h | h <;> rw [h] <;> norm_num
  have hγ : ∀ μ, (γ μ).IsHermitian := fun μ ↦
    (isHermitian_pauliFrame μ).fromBlocks (by simp) (isHermitian_pauliFrame μ).neg
  have hγγ := fromBlocks_neg_anticomm pauliFrame_mul_add_pauliFrame_mul
  have hγ0 : γ 0 = diagonal (fun σ ↦ (ev σ : ℂ)) := by
    dsimp only [γ]
    rw [pauliFrame_zero]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [pauli, ev]
  have hdet := det_chamberDirac_conj (timeHom τ e')
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ mass
    (slabBackground 1 t₀ * linkField c) hadamardUnitaryDouble
  have hΓ : (fun μ : Fin 3 ↦
      star (hadamardUnitaryDouble : Matrix spin spin ℂ) *
        fromBlocks (pauli μ) 0 0 (-pauli μ) *
        (hadamardUnitaryDouble : Matrix spin spin ℂ)) = γ := by
    funext μ
    exact (fromBlocks_pauliFrame_eq μ).symm
  rw [hΓ] at hdet
  have hphase := sliceTransferWeight_fockWeight (τ := τ) e (slabCharge spin)
    (slabMatrix τ e' γ w ρ mass ev 1) d (fun _ ↦ crossingPhase_mem_unitary hev2 _)
    (fun t ↦ configurationSlice τ e' r 1 t c) (fun t ↦ temporalPhase τ e' r t c)
  exact hphase.trans ((det_chamberDirac_eq_sliceTransferWeight τ e' e he hγ hγγ hγ0
    hev hw0 hwl hρ mass 1 t₀ c).symm.trans hdet)

/-- The original-Pauli variance trace on the manuscript site-crossing Hilbert
space, `QED3/QED3.tex` (31a47c5):3197–3203, `eq:diag-variance-trace`.
Every selected-link set and electric character is allowed. The transfer is the
same normalized Gaussian root followed by the rectangular crossing matrix.

Verbatim source display:
```tex
 \operatorname{Tr}(T_j^*T_j)^{n_1}
 =(2\pi)^{-|T|}Z_T\left[
    \prod_{l=0}^{n_1-1}e^{i\langle\beta_j,F_l^{\mathrm{el}}\rangle}
    \prod_{l=0}^{n_1-1}\prod_{b\in S_j}
                     \sqrt2e^{-F_l^{\mathrm{el}}(b)^2/2}\right].
``` -/
theorem integral_varianceTrace_pauli_boundary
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
    let f := fun F : CubicalCell (T × Y) (Fin 3) 2 → ℝ ↦
      (Real.exp (-(∑ σ, F σ ^ 2) / 2) : ℂ) *
        ∏ t, (Complex.exp ((∑ b, β b * temporalSlice t F b : ℝ) * Complex.I) *
          ((∏ b ∈ S, Real.sqrt 2 * Real.exp (-temporalSlice t F b ^ 2 / 2) : ℝ) : ℂ))
    (∑' i, ⟪v i, ((adjoint A ∘L A) ^ (steps + 2)) (v i)⟫_ℂ) =
      (((2 * Real.pi) ^ Fintype.card (T × Y) : ℝ) : ℂ)⁻¹ *
        ∫ c : Configuration (timeSteps τ (torusSteps m)) r 1,
          f (fieldStrength (timeSteps τ (torusSteps m)) r 1 c) *
            Matrix.det (chamberDirac (timeHom τ (torusSteps m))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ mass
              (slabBackground (cubicBackground m χ) t₀ * linkField c)) := by
  intro Y γ ev hev2 d hd data N hN hNC Modes JL JS embL embS M₀ B ξ A f
  have hrows (c i j) (hi : i ∉ Set.range embL) : N c i j = 0 :=
    fockWeight_slabMatrix_eq_zero_of_not_mem_link_boundary
      τ (torusSteps m) γ w ρ mass ev 1 c d i j hi
  have hcols (c i j) (hj : j ∉ Set.range embS) : N c i j = 0 :=
    fockWeight_slabMatrix_eq_zero_of_not_mem_site_boundary
      τ (torusSteps m) γ w ρ mass ev 1 c d i j hj
  have hraw := integral_sliceTransferWeight_variance_eq_boundary_trace
    (τ := τ) (e' := torusSteps m) (N := N)
    hr e he embL embS (slabCharge spin) S β hN hNC hrows hcols v
  dsimp only at hraw
  have hcard : Fintype.card T = steps + 2 := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm
  have hz : (Real.sqrt (2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin 2) (0 + 1))) ^
      (steps + 2) = (2 * Real.pi) ^ Fintype.card (T × Y) := by
    simpa only [Finset.prod_const, Finset.card_univ, hcard] using
      (prod_sqrt_two_pi_pow_card_spatialLinks (T := T) (Y := Y))
  have hfunctional :
      (∫ c : Configuration (timeSteps τ (torusSteps m)) r 1,
        f (fieldStrength (timeSteps τ (torusSteps m)) r 1 c) *
          Matrix.det (chamberDirac (timeHom τ (torusSteps m))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ mass
            (slabBackground 1 t₀ * linkField c))) =
        (((2 * Real.pi) ^ Fintype.card (T × Y) : ℝ) : ℂ) *
          ∑' i, ⟪v i, ((adjoint A ∘L A) ^ (steps + 2)) (v i)⟫_ℂ := by
    refine Eq.trans ?_ (hraw.trans ?_)
    · apply integral_congr_ae
      filter_upwards [] with c
      have hw := sliceTransferWeight_pauliFrame_fockWeight_eq_det
        τ (torusSteps m) e he w hw0 hwl ρ mass hρ t₀ c
      let F := fieldStrength (timeSteps τ (torusSteps m)) r 1 c
      let corr := ∏ t, (Complex.exp ((∑ b, β b * temporalSlice t F b : ℝ) * Complex.I) *
        ((∏ b ∈ S, Real.sqrt 2 * Real.exp (-temporalSlice t F b ^ 2 / 2) : ℝ) : ℂ))
      have heq := congrArg (fun z : ℂ ↦ (Real.exp (-(∑ σ, F σ ^ 2) / 2) : ℂ) * z * corr) hw
      refine Eq.trans ?_ heq.symm
      exact mul_right_comm _ _ _
    · with_reducible_and_instances
        exact congrArg (fun z : ℂ ↦ z *
          ∑' i, ⟪v i, ((adjoint A ∘L A) ^ (steps + 2)) (v i)⟫_ℂ)
            (congrArg Complex.ofReal hz)
  have hχ := integral_curvature_mul_det_chamberDirac_slabBackground τ m hr t₀ χ
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ mass f
  have hsource := hχ.trans hfunctional
  have hzne : (((2 * Real.pi) ^ Fintype.card (T × Y) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ Real.two_pi_pos.ne')
  calc
    _ = (((2 * Real.pi) ^ Fintype.card (T × Y) : ℝ) : ℂ)⁻¹ *
        ((((2 * Real.pi) ^ Fintype.card (T × Y) : ℝ) : ℂ) *
          ∑' i, ⟪v i, ((adjoint A ∘L A) ^ (steps + 2)) (v i)⟫_ℂ) := by
      exact (inv_mul_cancel_left₀ hzne _).symm
    _ = _ := congrArg
      (fun z : ℂ ↦ (((2 * Real.pi) ^ Fintype.card (T × Y) : ℝ) : ℂ)⁻¹ * z) hsource.symm

end AbelianGauge
