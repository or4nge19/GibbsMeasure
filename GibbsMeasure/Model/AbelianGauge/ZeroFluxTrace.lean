/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlicePeriods
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Torus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import GibbsMeasure.Model.AbelianGauge.ChamberFunctional

/-!
# The Bloch trace of the zero-flux sector

On the rectangular torus `X = ∏ᵢ ℤ/mᵢ` the field strength `F` of a configuration has the periods
`r k_I`, `k_I ∈ ℤ` the integer fluxes through the coordinate two-tori (`exists_periods_eq_mul`).
The **zero-flux sector** is `k = 0`. In the time slices of a coordinate direction `μ`, the fluxes
through the tori containing `μ` are the windings of the electric field along the spatial cycles,
and the indicator of their vanishing is the Bloch average
`1[k = 0] = ∫_{[0, 1]^n} e^{2πi ⟨ξ, k⟩} dξ` (`integral_unitCube_exp_two_pi_I`), whose phase is the
product over the times of the characters `e^{i⟨b_ξ, F^el_t⟩}` of the electric field: the twisted
electric kernels of the slice trace. The fluxes through the spatial tori are the magnetic fluxes of
the slices.

## Main results

* `integral_exp_two_pi_I_int_mul`: `∫₀¹ e^{2πi k ξ} dξ = 1[k = 0]` for `k ∈ ℤ`.
* `integral_unitCube_exp_two_pi_I`: `∫_{[0, 1]^n} e^{2πi ⟨ξ, k⟩} dξ = 1[k = 0]` for `k ∈ ℤⁿ`.
* `exists_periods_fieldStrength_eq_mul`: the periods of the field strength of a configuration of
  `chamberLaw` on `X` are `r` times integers (flux quantization for the steps `cubicProjHom`).
* `integral_mul_twist_eq_trace`: the external-field trace on `X` with an electric Bloch twist and
  a real factor of the magnetic slices.

## References

* [TP] *Terminal measure and pressure* (paper host, `TPM1`), §2:
  `eq:interacting-zero-flux-Bloch`, Proposition `prop:interacting-zero-flux-domination`.
-/

@[expose] public section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm Set

namespace AbelianGauge

/-! ### The Bloch average of a lattice of fluxes -/

/-- **`∫₀¹ e^{2πi k ξ} dξ = 1[k = 0]`** for an integer `k`. -/
theorem integral_exp_two_pi_I_int_mul (k : ℤ) :
    ∫ ξ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * k * ξ) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · simp [hk]
  · have hc : (2 * Real.pi * Complex.I * k : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hk]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * k * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_one, mul_one, show (2 * Real.pi * Complex.I * k : ℂ) =
        k * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

/-- **The Bloch average on the unit cube**: `∫_{[0, 1]^n} e^{2πi ⟨ξ, k⟩} dξ = 1[k = 0]` for
`k ∈ ℤⁿ`, the unit cube carrying the product of the Lebesgue measures of `(0, 1]`. -/
theorem integral_unitCube_exp_two_pi_I {ι : Type*} [Fintype ι] (k : ι → ℤ) :
    ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * ∑ j, (k j : ℂ) * ξ j)
        ∂(Measure.pi fun _ : ι ↦ (volume : Measure ℝ).restrict (Ioc 0 1)) =
      if k = 0 then 1 else 0 := by
  have h1 : ∀ ξ : ι → ℝ, Complex.exp (2 * Real.pi * Complex.I * ∑ j, (k j : ℂ) * ξ j) =
      ∏ j, Complex.exp (2 * Real.pi * Complex.I * k j * ξ j) := fun ξ ↦ by
    rw [← Complex.exp_sum, Finset.mul_sum]
    simp only [mul_assoc]
  simp only [h1]
  rw [integral_fintype_prod_eq_prod (f := fun j (x : ℝ) ↦
    Complex.exp (2 * Real.pi * Complex.I * k j * x))]
  have h2 : ∀ j, ∫ x, Complex.exp (2 * Real.pi * Complex.I * k j * x)
      ∂((volume : Measure ℝ).restrict (Ioc 0 1)) = if k j = 0 then 1 else 0 := fun j ↦ by
    rw [← integral_exp_two_pi_I_int_mul (k j), intervalIntegral.integral_of_le zero_le_one]
  simp only [h2]
  split_ifs with hk
  · simp [hk]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hk
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simpa using hj)

/-! ### Flux quantization on the rectangular torus -/

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {r : ℝ}

/-- **Flux quantization** for the configurations of the rectangular torus with the steps
`cubicProjHom`: the periods of the field strength are `r` times integers. -/
theorem exists_periods_fieldStrength_eq_mul
    (c : Configuration (fun μ ↦ cubicProjHom m (Pi.single μ 1)) r 1) :
    ∃ k : Set.powersetCard (Fin (n + 1)) 2 → ℤ,
      periods 0 (fieldStrength (fun μ ↦ cubicProjHom m (Pi.single μ 1)) r 1 c) =
        fun I ↦ r * k I := by
  have he : (fun μ ↦ cubicProjHom m (Pi.single μ 1)) =
      fun μ ↦ Pi.single (M := fun i ↦ ZMod (m i)) μ 1 := funext fun μ ↦ cubicProjHom_single m μ
  induction c using QuotientAddGroup.induction_on with
  | H p =>
    obtain ⟨A, z⟩ := p
    refine ⟨periods 0 (fun σ ↦ ((z : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℤ) σ : ℤ)),
      ?_⟩
    rw [fieldStrength_mk, map_add]
    have h0 : periods 0 (coboundary (fun μ ↦ cubicProjHom m (Pi.single μ 1)) 1 A) = 0 := by
      rw [he]
      exact periods_coboundary 0 A
    rw [h0, zero_add]
    funext I
    simp only [periods_apply, Int.cast_sum, Finset.mul_sum]

/-! ### The twisted external-field trace on the rectangular torus -/

section Trace

variable {s : Type*} [Fintype s] [DecidableEq s]

open scoped InnerProductSpace in
/-- **The external-field trace on the rectangular torus with an electric Bloch twist and a factor
of the slices** in the time direction `μ`, `m_μ ≥ 2`: for a Hermitian Clifford family `σ`,
nonnegative crossing weights `w₀, w_{n+1}`, `|ρ| ≤ 1`, the antiperiodic background, a unitary frame
`V` diagonalizing `diag(σ₀, -σ₀)` with signs `ev`, a twist `tw` of the electric kernels of the
slices and a bounded measurable real function `uF` of the magnetic field of a slice,

`∫ e^{-‖F + β‖²/2} |det 𝒟̄|² ∏ₜ uF(F_t^mag)² e^{i ∑ₜ ⟨tw, F_t^el⟩} =
  c₀^{m_μ} e^{-i ∑ₜ ⟨tw, β_t^el⟩} tr (∏ⱼ U_{t_j} X_{t_j} X_{t_j}⋆)`,

`F_t^mag`, `F_t^el` the slices of the field strength pulled back to the time direction `μ`, the
times `t_j = -j` decreasing, `X_t` the slice operator with the twisted half kernels and the
matrices `uF · slabMatrix`, and `U_t` the translation by the electric slice of `β` at `t`. -/
theorem integral_mul_twist_eq_trace {σ : Fin (n + 1) → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin (n + 2) → ℝ}
    (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    (hr : 0 < r) (μ : Fin (n + 1)) (hm : 2 ≤ m μ) (V : Matrix.unitaryGroup (s ⊕ s) ℂ)
    {ev : s ⊕ s → ℝ}
    (hV : star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * Matrix.fromBlocks (σ 0) 0 0 (-σ 0) *
      (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) = Matrix.diagonal fun a ↦ (ev a : ℂ))
    (hev : ∀ a, ev a = 1 ∨ ev a = -1) (tw : CubicalCell (SliceSpace m μ) (Fin n) 1 → ℝ)
    {uF : (CubicalCell (SliceSpace m μ) (Fin n) 2 → ℝ) → ℝ} (huF : Measurable uF) {U : ℝ}
    (huU : ∀ F, |uF F| ≤ U)
    {Nu : Configuration (sliceSteps m μ) r 1 →
      Matrix (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2))
        (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2)) ℂ}
    (hNu : ∀ v, Nu v = (uF (fieldStrength (sliceSteps m μ) r 1 v) : ℂ) •
      slabMatrix (1 : ZMod (m μ)) (sliceSteps m μ)
        (fun ν ↦ star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * Matrix.fromBlocks (σ ν) 0 0 (-σ ν) *
          (V : Matrix (s ⊕ s) (s ⊕ s) ℂ)) w ρ M ev (sliceBackground m μ) v)
    [MeasurableSpace (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2))]
    {κ : Type*} (c : HilbertBasis κ ℂ (Lp ℂ 2 (sliceMeasure (sliceSteps m μ) r (0 + 1)
      (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2)))))
    (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) :
    ∫ x : Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1,
      ((Real.exp (-(∑ σ, (fieldStrength _ r 1 x σ + β σ) ^ 2) / 2) *
          chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) x : ℝ) : ℂ) *
        ((((∏ t, uF (spatialSlice t (slicePullback m μ (fieldStrength _ r 1 x))) ^ 2 : ℝ) : ℂ) *
          Complex.exp ((∑ t, ∑ b, tw b *
            temporalSlice t (slicePullback m μ (fieldStrength _ r 1 x)) b : ℝ) * Complex.I))) =
      (((√(2 * Real.pi) ^ Fintype.card (CubicalCell (SliceSpace m μ) (Fin n) 1) *
          r ^ Fintype.card (CubicalCell (SliceSpace m μ) (Fin n) 0)) ^ m μ : ℝ) : ℂ) *
        Complex.exp (-(∑ t, ∑ b, tw b * temporalSlice t (slicePullback m μ β) b : ℝ) *
          Complex.I) *
        ∑' j, ⟪c j, (List.ofFn fun i ↦
          (sliceTranslation (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2)) hr
            (realShift (sliceSteps m μ) r (0 + 1)
              (temporalSlice (decreasingEquiv (m μ) i) (slicePullback m μ β))) :
            Lp ℂ 2 (sliceMeasure (sliceSteps m μ) r (0 + 1)
              (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2))) →L[ℂ]
              Lp ℂ 2 (sliceMeasure (sliceSteps m μ) r (0 + 1)
                (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2)))) *
          (sliceX (sliceSteps m μ) r 0 (slabCharge (s ⊕ s)) tw
              (spatialSlice (decreasingEquiv (m μ) i) (slicePullback m μ β)) Nu ∘L
            ContinuousLinearMap.adjoint (sliceX (sliceSteps m μ) r 0 (slabCharge (s ⊕ s)) tw
              (spatialSlice (decreasingEquiv (m μ) i) (slicePullback m μ β)) Nu))).prod
            (c j)⟫_ℂ := by
  have hγ' : ∀ ν, (star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * fromBlocks (σ ν) 0 0 (-σ ν) *
      (V : Matrix (s ⊕ s) (s ⊕ s) ℂ)).IsHermitian :=
    isHermitian_conj (fun ν ↦ (hσ ν).fromBlocks (by simp) (hσ ν).neg) V
  have hγγ' := clifford_conj (fromBlocks_neg_anticomm hσσ) V
  have hmp := measurePreserving_pullbackConfig (sliceIsometry m μ) (k := 1) hr (r := r)
  have hme := measurableEmbedding_pullbackConfig (sliceIsometry m μ) (k := 1) hr (r := r)
  -- the integrand of the time slices
  let Φ : (CubicalCell (ZMod (m μ) × SliceSpace m μ) (Fin (n + 1)) 2 → ℝ) → ℂ := fun F ↦
    ((∏ t, uF (spatialSlice t F) ^ 2 : ℝ) : ℂ) *
      Complex.exp ((∑ t, ∑ b, tw b * temporalSlice t F b : ℝ) * Complex.I)
  let G : (CubicalCell (ZMod (m μ) × SliceSpace m μ) (Fin (n + 1)) 2 → ℝ) →
      (CubicalCell (ZMod (m μ) × SliceSpace m μ) (Fin (n + 1)) 1 → Circle) → ℂ := fun F v ↦
    (Real.exp (-(∑ b, (F b + slicePullback m μ β b) ^ 2) / 2) : ℂ) *
      (Complex.normSq (det (chamberDirac (timeHom (1 : ZMod (m μ)) (sliceSteps m μ)) σ w ρ M
        (slabBackground (sliceBackground m μ) (-1 : ZMod (m μ)) * v))) : ℂ) * Φ F
  have hpt : ∀ x : Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1,
      ((Real.exp (-(∑ σ, (fieldStrength _ r 1 x σ + β σ) ^ 2) / 2) *
          chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) x : ℝ) : ℂ) *
        ((((∏ t, uF (spatialSlice t (slicePullback m μ (fieldStrength _ r 1 x))) ^ 2 : ℝ) : ℂ) *
          Complex.exp ((∑ t, ∑ b, tw b *
            temporalSlice t (slicePullback m μ (fieldStrength _ r 1 x)) b : ℝ) * Complex.I))) =
      G (fieldStrength _ r 1 (pullbackConfig (sliceIsometry m μ) r 1 x))
        (linkField (pullbackConfig (sliceIsometry m μ) r 1 x)) := fun x ↦ by
    have hsq : ∑ b, (fieldStrength _ r 1 (pullbackConfig (sliceIsometry m μ) r 1 x) b +
        slicePullback m μ β b) ^ 2 = ∑ b, (fieldStrength _ r 1 x b + β b) ^ 2 := by
      have h := (sliceIsometry m μ).sum_pullback_mul_pullback (R := ℝ) (k := 2)
        (fieldStrength _ r 1 x + β) (fieldStrength _ r 1 x + β)
      simp only [map_add, Pi.add_apply] at h
      simp only [sq, fieldStrength_pullbackConfig]
      exact h
    have hdet : chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) x =
        Complex.normSq (det (chamberDirac (timeHom (1 : ZMod (m μ)) (sliceSteps m μ)) σ w ρ M
          (slabBackground (sliceBackground m μ) (-1 : ZMod (m μ)) *
            linkField (pullbackConfig (sliceIsometry m μ) r 1 x)))) := by
      rw [chamberWeight, linkField_pullbackConfig,
        ← pullbackLinkField_sliceIsometry_cubicBackground, ← pullbackLinkField_mul,
        normSq_det_chamberDirac_pullbackLinkField (sliceIsometry m μ) hσ hσσ]
    change _ = (Real.exp (-(∑ b, (fieldStrength _ r 1 (pullbackConfig (sliceIsometry m μ) r 1 x) b +
        slicePullback m μ β b) ^ 2) / 2) : ℂ) * _ * Φ _
    rw [hsq, hdet, fieldStrength_pullbackConfig, Complex.ofReal_mul]
    rfl
  refine Eq.trans (integral_congr_ae (ae_of_all _ hpt)) ?_
  refine Eq.trans (hmp.integral_comp hme (fun c' ↦ G (fieldStrength _ r 1 c') (linkField c'))) ?_
  refine Eq.trans (integral_configuration_congr (fun_timeHom_single (1 : ZMod (m μ))
    (sliceSteps m μ)) G) ?_
  have hu : Measurable fun v : Configuration (sliceSteps m μ) r 1 ↦
      uF (fieldStrength (sliceSteps m μ) r 1 v) := huF.comp measurable_fieldStrength
  refine Eq.trans ?_ (integral_exp_mul_det_chamberDirac_mul_eq_trace' (1 : ZMod (m μ))
    (sliceSteps m μ) hr hm (decreasingEquiv (m μ)) (decreasingEquiv_finRotate _) hγ' hγγ' hV hev
    hw0 hwl hρ M (sliceBackground m μ) (-1) tw hu (fun v ↦ huU _) hNu (slicePullback m μ β) c)
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change (Real.exp (-(∑ b, (fieldStrength _ r 1 x b + slicePullback m μ β b) ^ 2) / 2) : ℂ) *
      (Complex.normSq (det (chamberDirac (timeHom (1 : ZMod (m μ)) (sliceSteps m μ)) σ w ρ M
        (slabBackground (sliceBackground m μ) (-1 : ZMod (m μ)) * linkField x))) : ℂ) *
      (((∏ t, uF (spatialSlice t (fieldStrength _ r 1 x)) ^ 2 : ℝ) : ℂ) *
        Complex.exp ((∑ t, ∑ b, tw b * temporalSlice t (fieldStrength _ r 1 x) b : ℝ) *
          Complex.I)) = _
  rw [← det_chamberDirac_fromBlocks_neg_eq_normSq _ w ρ M _ hσ, ← det_chamberDirac_conj _ _ w ρ M
    _ V]
  simp only [fieldStrength_configurationSlice]
  ring

end Trace

end AbelianGauge
