/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ZeroFluxTrace
public import GibbsMeasure.Specification.RandomField.GaussianDominationSubspace

/-!
# Gaussian domination in the zero-flux sector

The Bloch trace of the zero-flux sector (`toReal_shiftedPartition_zeroFlux_eq_integral_trace`)
is the parameter-integrated transfer-operator trace of
`RandomField.pow_le_prod_timeSlice_of_integral_trace_eq`, with the phases of the electric
external field absorbed in the unitaries `U_ξ` (`blochPhase`). This gives the slice Hölder
inequality of the zero-flux partition function in each coordinate direction, hence Gaussian
domination of the normalized zero-flux law ([TP] Proposition
`prop:interacting-zero-flux-domination`).

## Main results

* `tsum_inner_list_ofFn_smul_mul`: scalar factors leave a transfer trace.
* `blochPhase`, `prod_blochPhase_electricSlice`: the unitary phases of the electric slices.
* `toReal_shiftedPartition_zeroFlux_eq_integral_trace_slices`: the Bloch trace in the form
  `htr` of `RandomField.pow_le_prod_timeSlice_of_integral_trace_eq`;
  `integrable_tsum_inner_pow_sliceX_blochTwist`: the traces of the powers of the slice operators
  are integrable in the Bloch parameter.
* `shiftedPartition_zeroFlux_lt_top`, `shiftedPartition_zeroFlux_zero_ne_zero`: the zero-flux
  partition function is finite and positive.
* `zeroFluxLaw`: the zero-flux law of the photon–chamber-fermion law, supported on the exact
  curvatures `F_N = d C¹` (`exactCurvatures`, `ae_mem_exactCurvatures_zeroFluxLaw`);
  `zeroFluxLaw_eq_cond`: it is `chamberLaw` conditioned on the zero-flux sector `zeroFluxSet`
  (W111's `fluxSector = 0`). Its harmonic-average form is `AbelianGauge.ZeroFluxHarmonic`.
* `isGaussianDominated_map_fieldStrength_zeroFlux_cubicBackground`: **Gaussian domination of the
  zero-flux law** ([TP] Proposition `prop:interacting-zero-flux-domination`), and
  `lintegral_exp_pairing_map_zeroFluxLaw_le`: **[TP] `eq:interacting-zero-flux-Gaussian`**,
  `μ̄(e^{⟨g, F⟩}) ≤ e^{‖P_{F_N} g‖²/2}`.

## References

* [TP] *Terminal measure and pressure* (paper host, `TPM1`), §2:
  `eq:interacting-zero-flux-Bloch`, Proposition `prop:interacting-zero-flux-domination`.
-/

@[expose] public section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm Set
open scoped InnerProductSpace ProbabilityTheory

namespace AbelianGauge

/-! ### Scalars in a transfer trace -/

section Scalars

variable {F κ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **Scalar factors leave a transfer trace**:
`tr ∏ⱼ ((aⱼ • Pⱼ) Qⱼ) = (∏ⱼ aⱼ) tr ∏ⱼ (Pⱼ Qⱼ)`. -/
theorem tsum_inner_list_ofFn_smul_mul (c : HilbertBasis κ ℂ F) {N : ℕ} (a : Fin N → ℂ)
    (P Q : Fin N → F →L[ℂ] F) :
    ∑' k, ⟪c k, (List.ofFn fun j ↦ (a j • P j) * Q j).prod (c k)⟫_ℂ =
      (∏ j, a j) * ∑' k, ⟪c k, (List.ofFn fun j ↦ P j * Q j).prod (c k)⟫_ℂ := by
  simp only [smul_mul_assoc]
  rw [List.prod_ofFn_smul, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, inner_smul_right]

end Scalars

/-! ### The phases of the electric external field -/

/-- A product of unitary scalars and unitaries is `1` when both factors are. -/
theorem unitary_smul_eq_one {R A : Type*} [Monoid R] [Monoid A] [MulAction R A]
    [SMulCommClass R A A] [IsScalarTower R A A] [StarMul R] [StarMul A] [StarModule R A]
    {u : unitary R} {a : unitary A} (hu : u = 1) (ha : a = 1) : u • a = 1 := by
  subst hu ha
  exact Subtype.ext (by rw [Unitary.coe_smul, Submonoid.smul_def]; simp)


theorem exp_mul_I_mem_unitary (x : ℝ) : Complex.exp (x * Complex.I) ∈ unitary ℂ := by
  rw [Unitary.mem_iff_star_mul_self, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  simp

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {r : ℝ}

variable (m r) in
/-- **The phase of the electric external field** in the Bloch trace:
`e^{-i ∑ₜ ⟨b_ξ, β_t^el⟩}`, a unitary scalar. -/
noncomputable def blochPhase (μ : Fin (n + 1)) (ξ : Fin n → ℝ)
    (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) : unitary ℂ :=
  ⟨Complex.exp (-(∑ t, ∑ b, blochTwist m r μ ξ b * temporalSlice t (slicePullback m μ β) b : ℝ) *
    Complex.I), by
      rw [← Complex.ofReal_neg]
      exact exp_mul_I_mem_unitary _⟩

theorem coe_blochPhase (μ : Fin (n + 1)) (ξ : Fin n → ℝ)
    (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) :
    (blochPhase m r μ ξ β : ℂ) = Complex.exp (-(∑ t, ∑ b, blochTwist m r μ ξ b *
      temporalSlice t (slicePullback m μ β) b : ℝ) * Complex.I) :=
  rfl

theorem blochPhase_zero (μ : Fin (n + 1)) (ξ : Fin n → ℝ) :
    blochPhase m r μ ξ 0 = 1 := by
  apply Subtype.ext
  simp [coe_blochPhase, slicePullback, temporalSlice]

/-- **The phases of the electric slices multiply to the phase of the electric field.** -/
theorem prod_blochPhase_electricSlice (μ : Fin (n + 1)) (ξ : Fin n → ℝ)
    (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) :
    ∏ j, (blochPhase m r μ ξ (RandomField.electricSlice μ (decreasingEquiv (m μ) j) β) : ℂ) =
      Complex.exp (-(∑ t, ∑ b, blochTwist m r μ ξ b *
        temporalSlice t (slicePullback m μ β) b : ℝ) * Complex.I) := by
  simp only [coe_blochPhase, ← Complex.exp_sum]
  congr 1
  simp only [← Finset.sum_mul]
  congr 3
  simp only [temporalSlice_slicePullback_electricSlice]
  have h : ∀ j : Fin (m μ), (∑ t, ∑ b, blochTwist m r μ ξ b *
      (if t = decreasingEquiv (m μ) j then temporalSlice t (slicePullback m μ β) else 0) b) =
      ∑ b, blochTwist m r μ ξ b *
        temporalSlice (decreasingEquiv (m μ) j) (slicePullback m μ β) b := fun j ↦ by
    rw [Finset.sum_eq_single (decreasingEquiv (m μ) j)]
    · simp
    · intro t _ ht
      simp [ht]
    · simp
  simp only [h]
  rw [Finset.sum_neg_distrib, ← Complex.ofReal_sum]
  congr 2
  exact Fintype.sum_equiv (decreasingEquiv (m μ))
    (fun j ↦ ∑ b, blochTwist m r μ ξ b *
      temporalSlice (decreasingEquiv (m μ) j) (slicePullback m μ β) b)
    (fun t ↦ ∑ b, blochTwist m r μ ξ b * temporalSlice t (slicePullback m μ β) b) fun j ↦ rfl

/-! ### The Bloch trace in the slice form -/

omit [∀ i, NeZero (m i)] in
/-- **The spatial slices of a time slice have no electric part.** -/
theorem temporalSlice_slicePullback_timeSlice (μ : Fin (n + 1))
    (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) (t t' : ZMod (m μ)) :
    temporalSlice t (slicePullback m μ (RandomField.timeSlice μ t' β)) = 0 := by
  funext b
  simp only [temporalSlice, slicePullback_temporalCell, RandomField.timeSlice,
    mem_map_temporalCell, ite_true, mul_zero, Pi.zero_apply]


omit [∀ i, NeZero (m i)] in
/-- `temporalSlice_slicePullback_timeSlice` in the degree `0 + 1` of the slice operators. -/
theorem temporalSlice_slicePullback_timeSlice' (μ : Fin (n + 1))
    (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) (t t' : ZMod (m μ)) :
    temporalSlice (k := 0 + 1) t (slicePullback m μ (RandomField.timeSlice μ t' β)) = 0 :=
  temporalSlice_slicePullback_timeSlice μ β t t'

section Trace

variable {s : Type*} [Fintype s] [DecidableEq s]

/-- **The Bloch trace of the zero-flux sector in the slice form** `htr` of
`RandomField.pow_le_prod_timeSlice_of_integral_trace_eq`: with the unitaries
`U_ξ(β) = e^{-i ∑ₜ ⟨b_ξ, β_t^el⟩} e^{i ⟨β^el, E⟩}` (`blochPhase`) and the slice operators
`X_ξ(β)` of the magnetic slice of `β` at the time `0`. -/
theorem toReal_shiftedPartition_zeroFlux_eq_integral_trace_slices
    {σ : Fin (n + 1) → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin (n + 2) → ℝ}
    (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    (hr : 0 < r) (μ : Fin (n + 1)) (hm : 2 ≤ m μ) (V : Matrix.unitaryGroup (s ⊕ s) ℂ)
    {ev : s ⊕ s → ℝ}
    (hV : star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * Matrix.fromBlocks (σ 0) 0 0 (-σ 0) *
      (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) = Matrix.diagonal fun a ↦ (ev a : ℂ))
    (hev : ∀ a, ev a = 1 ∨ ev a = -1)
    {Nu : Configuration (sliceSteps m μ) r 1 →
      Matrix (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2))
        (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2)) ℂ}
    (hNu : ∀ v, Nu v = (sliceFluxIndicator m μ (fieldStrength (sliceSteps m μ) r 1 v) : ℂ) •
      slabMatrix (1 : ZMod (m μ)) (sliceSteps m μ)
        (fun ν ↦ star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * Matrix.fromBlocks (σ ν) 0 0 (-σ ν) *
          (V : Matrix (s ⊕ s) (s ⊕ s) ℂ)) w ρ M ev (sliceBackground m μ) v)
    [MeasurableSpace (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2))]
    {κ : Type*} (c : HilbertBasis κ ℂ (Lp ℂ 2 (sliceMeasure (sliceSteps m μ) r (0 + 1)
      (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2)))))
    (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) :
    ((RandomField.shiftedPartition volume
        (fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1)
        (fun x ↦ chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) x *
          zeroFluxIndicator m r x) β).toReal : ℂ) =
      (((√(2 * Real.pi) ^ Fintype.card (CubicalCell (SliceSpace m μ) (Fin n) 1) *
          r ^ Fintype.card (CubicalCell (SliceSpace m μ) (Fin n) 0)) ^ m μ : ℝ) : ℂ) *
        ∫ ξ, ∑' k, ⟪c k, (List.ofFn fun j ↦
            ((blochPhase m r μ ξ (RandomField.electricSlice μ (decreasingEquiv (m μ) j) β) •
              sliceTranslation (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2)) hr
                (realShift (sliceSteps m μ) r (0 + 1) (∑ t, temporalSlice t
                  (slicePullback m μ (RandomField.electricSlice μ (decreasingEquiv (m μ) j) β))))
              : unitary (Lp ℂ 2 (sliceMeasure (sliceSteps m μ) r (0 + 1)
                (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2))) →L[ℂ]
                Lp ℂ 2 (sliceMeasure (sliceSteps m μ) r (0 + 1)
                  (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2))))) :
              Lp ℂ 2 (sliceMeasure (sliceSteps m μ) r (0 + 1)
                (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2))) →L[ℂ]
                Lp ℂ 2 (sliceMeasure (sliceSteps m μ) r (0 + 1)
                  (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2)))) *
            (sliceX (sliceSteps m μ) r 0 (slabCharge (s ⊕ s)) (blochTwist m r μ ξ)
                (spatialSlice 0 (slicePullback m μ
                  (RandomField.timeSlice μ (decreasingEquiv (m μ) j) β))) Nu ∘L
              ContinuousLinearMap.adjoint (sliceX (sliceSteps m μ) r 0 (slabCharge (s ⊕ s))
                (blochTwist m r μ ξ) (spatialSlice 0 (slicePullback m μ
                  (RandomField.timeSlice μ (decreasingEquiv (m μ) j) β))) Nu))).prod
              (c k)⟫_ℂ
          ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ).restrict (Ioc 0 1)) := by
  refine (toReal_shiftedPartition_zeroFlux_eq_integral_trace hσ hσσ hw0 hwl hρ M hr μ hm V hV hev
    hNu c β).trans (congrArg (fun z ↦ _ * z) (integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)))
  simp only [sum_temporalSlice_slicePullback_electricSlice', spatialSlice_slicePullback_timeSlice,
    Unitary.coe_smul]
  simp only [Submonoid.smul_def]
  have key := tsum_inner_list_ofFn_smul_mul c
    (fun j ↦ (blochPhase m r μ ξ (RandomField.electricSlice μ (decreasingEquiv (m μ) j) β) : ℂ))
    (fun j ↦ (sliceTranslation (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2)) hr
      (realShift (sliceSteps m μ) r (0 + 1)
        (temporalSlice (decreasingEquiv (m μ) j) (slicePullback m μ β))) :
      Lp ℂ 2 (sliceMeasure (sliceSteps m μ) r (0 + 1)
        (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2))) →L[ℂ]
        Lp ℂ 2 (sliceMeasure (sliceSteps m μ) r (0 + 1)
          (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2)))))
    (fun j ↦ sliceX (sliceSteps m μ) r 0 (slabCharge (s ⊕ s)) (blochTwist m r μ ξ)
        (spatialSlice (decreasingEquiv (m μ) j) (slicePullback m μ β)) Nu ∘L
      ContinuousLinearMap.adjoint (sliceX (sliceSteps m μ) r 0 (slabCharge (s ⊕ s))
        (blochTwist m r μ ξ) (spatialSlice (decreasingEquiv (m μ) j) (slicePullback m μ β)) Nu))
  exact (congrArg (· * _) (prod_blochPhase_electricSlice μ ξ β).symm).trans key.symm

open scoped InnerProductSpace in
/-- **The traces of the powers of the slice operators are integrable in the Bloch parameter**:
by the twisted trace at the time slice of `β` at `0` they are, up to the constant `c₀^{m_μ}`, the
integrals over the configurations of the Bloch integrand, which is integrable on the product. -/
theorem integrable_tsum_inner_pow_sliceX_blochTwist
    {σ : Fin (n + 1) → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin (n + 2) → ℝ}
    (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    (hr : 0 < r) (μ : Fin (n + 1)) (hm : 2 ≤ m μ) (V : Matrix.unitaryGroup (s ⊕ s) ℂ)
    {ev : s ⊕ s → ℝ}
    (hV : star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * Matrix.fromBlocks (σ 0) 0 0 (-σ 0) *
      (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) = Matrix.diagonal fun a ↦ (ev a : ℂ))
    (hev : ∀ a, ev a = 1 ∨ ev a = -1)
    {Nu : Configuration (sliceSteps m μ) r 1 →
      Matrix (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2))
        (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2)) ℂ}
    (hNu : ∀ v, Nu v = (sliceFluxIndicator m μ (fieldStrength (sliceSteps m μ) r 1 v) : ℂ) •
      slabMatrix (1 : ZMod (m μ)) (sliceSteps m μ)
        (fun ν ↦ star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * Matrix.fromBlocks (σ ν) 0 0 (-σ ν) *
          (V : Matrix (s ⊕ s) (s ⊕ s) ℂ)) w ρ M ev (sliceBackground m μ) v)
    [MeasurableSpace (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2))]
    {κ : Type*} (c : HilbertBasis κ ℂ (Lp ℂ 2 (sliceMeasure (sliceSteps m μ) r (0 + 1)
      (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2)))))
    (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) :
    Integrable (fun ξ ↦ ∑' k, ⟪c k, ((sliceX (sliceSteps m μ) r 0 (slabCharge (s ⊕ s))
        (blochTwist m r μ ξ) (spatialSlice 0 (slicePullback m μ β)) Nu ∘L
      ContinuousLinearMap.adjoint (sliceX (sliceSteps m μ) r 0 (slabCharge (s ⊕ s))
        (blochTwist m r μ ξ) (spatialSlice 0 (slicePullback m μ β)) Nu)) ^ m μ) (c k)⟫_ℂ)
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ).restrict (Ioc 0 1)) := by
  have hC0 : (((√(2 * Real.pi) ^ Fintype.card (CubicalCell (SliceSpace m μ) (Fin n) 1) *
      r ^ Fintype.card (CubicalCell (SliceSpace m μ) (Fin n) 0)) ^ m μ : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    positivity
  have hfun : ∀ ξ, ∑' k, ⟪c k, ((sliceX (sliceSteps m μ) r 0 (slabCharge (s ⊕ s))
      (blochTwist m r μ ξ) (spatialSlice 0 (slicePullback m μ β)) Nu ∘L
        ContinuousLinearMap.adjoint (sliceX (sliceSteps m μ) r 0 (slabCharge (s ⊕ s))
          (blochTwist m r μ ξ) (spatialSlice 0 (slicePullback m μ β)) Nu)) ^ m μ) (c k)⟫_ℂ =
      (((√(2 * Real.pi) ^ Fintype.card (CubicalCell (SliceSpace m μ) (Fin n) 1) *
        r ^ Fintype.card (CubicalCell (SliceSpace m μ) (Fin n) 0)) ^ m μ : ℝ) : ℂ)⁻¹ *
        ∫ x, blochIntegrand σ w ρ M μ (RandomField.timeSlice μ 0 β) x ξ := fun ξ ↦ by
    have h := integral_mul_twist_eq_trace hσ hσσ hw0 hwl hρ M hr μ hm V hV hev
      (blochTwist m r μ ξ) (uF := sliceFluxIndicator m μ) measurable_sliceFluxIndicator
      (U := 1) abs_sliceFluxIndicator_le hNu c (RandomField.timeSlice μ 0 β)
    have h0 : realShift (sliceSteps m μ) r (0 + 1) (0 : CubicalCell (SliceSpace m μ) (Fin n)
        (0 + 1) → ℝ) = 0 := map_zero _
    simp only [temporalSlice_slicePullback_timeSlice',
      spatialSlice_slicePullback_timeSlice, h0, sliceTranslation_zero hr, OneMemClass.coe_one,
      one_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero, Complex.ofReal_zero, neg_zero,
      zero_mul, Complex.exp_zero, mul_one, List.ofFn_const, List.prod_replicate] at h
    exact (eq_inv_mul_iff_mul_eq₀ hC0).2 h.symm
  simp only [hfun]
  exact ((integrable_uncurry_blochIntegrand σ w ρ M hr μ
    (RandomField.timeSlice μ 0 β)).integral_prod_right).const_mul _

end Trace

/-! ### The zero-flux partition function -/

section Partition

variable {s : Type*} [Fintype s] [DecidableEq s]

/-- **The configurations without integer flux are in the zero-flux sector.** -/
theorem zeroFluxIndicator_mk_zero (A : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 1 → ℝ) :
    zeroFluxIndicator m r ((A, (0 : cocycles ℤ (fun ν ↦ cubicProjHom m (Pi.single ν 1)) (1 + 1))) :
      Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1) = 1 := by
  rw [zeroFluxIndicator, configurationCongr_mk, Set.indicator_of_mem]
  · rfl
  · change periods 0 _ = 0
    exact map_zero _

theorem shiftedPartition_zeroFlux_lt_top (σ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (hr : 0 < r) (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) :
    RandomField.shiftedPartition volume (fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1)
      (fun x ↦ chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) x *
        zeroFluxIndicator m r x) β < ⊤ := by
  have h2 := shiftedPartition_photonFermion_lt_top (cubicProjHom m) σ w ρ M
    (cubicBackground m 1) hr β
  unfold RandomField.shiftedPartition at h2 ⊢
  refine lt_of_le_of_lt (lintegral_mono fun c ↦ ENNReal.ofReal_le_ofReal ?_) h2
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Complex.normSq_nonneg _)
    (zeroFluxIndicator_le_one c)) (Real.exp_pos _).le

/-- **The zero-flux partition function is positive**: the sector without integer flux carries a
positive weight on an open set of potentials (as for `integral_photonFermionWeight_pos`). -/
theorem shiftedPartition_zeroFlux_zero_ne_zero {σ : Fin (n + 1) → Matrix s s ℂ}
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin (n + 2) → ℝ}
    (hw : ∀ i, w i ≠ 0) {ρ : ℝ} (hρ : ρ ^ 2 ≠ 1) (M : ℝ) (hr : 0 < r) :
    RandomField.shiftedPartition volume (fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1)
      (fun x ↦ chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) x *
        zeroFluxIndicator m r x) 0 ≠ 0 := by
  obtain ⟨t, ht⟩ := exists_det_chamberDirac_ne_zero (cubicProjHom m) hσσ hw hρ M 0
  set τ := cubicBackground m 1
  set u₀ : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 1 → Circle :=
    fun b ↦ if (linkEquiv.symm b).2 = 0 then t else 1
  have : Fact (0 < r) := ⟨hr⟩
  set A₀ : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 1 → ℝ := fun b ↦
    (AddCircle.equivIco r 0 ((AddCircle.homeomorphCircle hr.ne').symm ((τ⁻¹ * u₀) b)) : ℝ)
  have hA₀ : ∀ b, A₀ b ∈ Ico 0 r := fun b ↦ by
    have h := (AddCircle.equivIco r 0 ((AddCircle.homeomorphCircle hr.ne').symm
      ((τ⁻¹ * u₀) b))).2
    exact ⟨h.1, h.2.trans_eq (zero_add r)⟩
  have hu : τ * (fun b ↦ Circle.exp (2 * Real.pi / r * A₀ b)) = u₀ := by
    funext b
    rw [Pi.mul_apply, ← AddCircle.toCircle_apply_mk, AddCircle.coe_equivIco,
      ← AddCircle.homeomorphCircle_apply hr.ne', Homeomorph.apply_symm_apply, Pi.mul_apply,
      Pi.inv_apply, mul_inv_cancel_left]
  set f : (CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 1 → ℝ) → ℝ := fun A ↦
    Real.exp (-(∑ b, fieldStrength _ r 1 ((A,
      (0 : cocycles ℤ (fun ν ↦ cubicProjHom m (Pi.single ν 1)) (1 + 1))) :
        Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1) b ^ 2) / 2) *
      Complex.normSq (det (chamberDirac (cubicProjHom m) σ w ρ M
        (τ * fun b ↦ Circle.exp (2 * Real.pi / r * A b))))
  have hF : Continuous fun A : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 1 → ℝ ↦
      fieldStrength _ r 1 ((A, (0 : cocycles ℤ (fun ν ↦ cubicProjHom m (Pi.single ν 1)) (1 + 1))) :
        Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1) := by
    simp only [fieldStrength_mk]
    exact (coboundaryₗ ℝ (R := ℝ) _ 1).continuous_of_finiteDimensional.add continuous_const
  have hf : Continuous f :=
    (Real.continuous_exp.comp ((continuous_finsetSum _ fun b _ ↦
      ((continuous_apply b).comp hF).pow 2).neg.div_const 2)).mul
      (continuous_normSq_det_chamberDirac_exp (cubicProjHom m) σ w ρ M τ (2 * Real.pi / r))
  have hf₀ : 0 < f A₀ := by
    simp only [f, hu]
    exact mul_pos (Real.exp_pos _) (Complex.normSq_pos.2 ht)
  have hmeas : Measurable fun x : Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1 ↦
      ENNReal.ofReal (Real.exp (-(∑ b, (fieldStrength _ r 1 x b + (0 : CubicalCell
        (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) b) ^ 2) / 2) *
          (chamberWeight (cubicProjHom m) σ w ρ M τ x * zeroFluxIndicator m r x)) :=
    ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp ((Finset.measurable_sum _
      fun b _ ↦ ((measurable_pi_apply b).comp measurable_fieldStrength |>.add_const _).pow_const
        2).neg.div_const 2)).mul ((measurable_normSq_det_chamberDirac_linkField (cubicProjHom m)
          σ w ρ M τ).mul measurable_zeroFluxIndicator))
  have hfA : ∀ A : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 1 → ℝ,
      ENNReal.ofReal (Real.exp (-(∑ b, (fieldStrength _ r 1 ((A,
        (0 : cocycles ℤ (fun ν ↦ cubicProjHom m (Pi.single ν 1)) (1 + 1))) :
          Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1) b +
            (0 : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) b) ^ 2) / 2) *
        (chamberWeight (cubicProjHom m) σ w ρ M τ ((A,
          (0 : cocycles ℤ (fun ν ↦ cubicProjHom m (Pi.single ν 1)) (1 + 1))) :
            Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1) *
          zeroFluxIndicator m r ((A,
            (0 : cocycles ℤ (fun ν ↦ cubicProjHom m (Pi.single ν 1)) (1 + 1))) :
              Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1))) =
        ENNReal.ofReal (f A) := fun A ↦ by
    rw [zeroFluxIndicator_mk_zero, mul_one]
    simp only [Pi.zero_apply, add_zero, f, chamberWeight, linkField_mk]
  have key : 0 < ∫⁻ A in univ.pi fun _ ↦ Ico 0 r, ENNReal.ofReal (f A) := by
    rw [lintegral_pos_iff_support hf.measurable.ennreal_ofReal,
      Measure.restrict_apply' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)]
    have hU : IsOpen {A | 0 < f A} := isOpen_lt continuous_const hf
    have hcl : A₀ ∈ closure (univ.pi fun _ : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 1 ↦
        Ioo 0 r) := by
      rw [closure_pi_set]
      exact fun b _ ↦ by rw [closure_Ioo hr.ne]; exact Ico_subset_Icc_self (hA₀ b)
    obtain ⟨A₁, hA₁⟩ := mem_closure_iff.1 hcl _ hU hf₀
    refine ((hU.inter (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo)).measure_pos volume
      ⟨A₁, hA₁⟩).trans_le (measure_mono fun A hA ↦ ⟨?_, fun b _ ↦ Ioo_subset_Ico_self (hA.2 b ⟨⟩)⟩)
    exact (ENNReal.ofReal_pos.2 hA.1).ne'
  have hz : ∫⁻ A in univ.pi fun _ ↦ Ico 0 r, ENNReal.ofReal (f A) ≤
      RandomField.shiftedPartition volume
        (fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1)
        (fun x ↦ chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) x *
          zeroFluxIndicator m r x) 0 := by
    rw [RandomField.shiftedPartition, lintegral_eq_tsum hmeas]
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum 0)
    exact setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)
      fun A _ ↦ (hfA A).symm
  exact (key.trans_le hz).ne'

end Partition

/-! ### The zero-flux law -/

section Law

variable {s : Type*} [Fintype s] [DecidableEq s]

/-- **The zero-flux law** of the photon–chamber-fermion law on the rectangular torus with the
antiperiodic background: the weight `e^{-‖F‖²/2} |det 𝒟̄|²` restricted to the zero-flux sector
(`zeroFluxIndicator`, the configurations with `fluxSector = 0`), normalized ([TP] `μ̄`, before the
harmonic averaging of [RR1] eq:external-zero-unfolding). -/
noncomputable def zeroFluxLaw (σ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M r : ℝ) :
    Measure (Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1) :=
  volume.withDensity fun x ↦ ENNReal.ofReal
    (Real.exp (-(∑ b, fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1 x b ^ 2) / 2) *
      (chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) x * zeroFluxIndicator m r x) /
      (RandomField.shiftedPartition volume (fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1))
        r 1) (fun x ↦ chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) x *
          zeroFluxIndicator m r x) 0).toReal)

variable (m) in
/-- **The exact curvatures** `F_N = d C¹` of the rectangular torus, in the Euclidean structure of
the plaquette cochains. -/
noncomputable def exactCurvatures :
    Submodule ℝ (EuclideanSpace ℝ (CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2)) :=
  (LinearMap.range (coboundaryₗ ℝ (R := ℝ) (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (m i))) 1)).map
    (WithLp.linearEquiv 2 ℝ (CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ)).symm.toLinearMap

/-- **The zero-flux law is supported on the exact curvatures**: a configuration of the zero-flux
sector has a real potential and no integer flux (`fluxSector_eq_zero_iff`), so its field strength
is a coboundary. -/
theorem ae_mem_exactCurvatures_zeroFluxLaw (σ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) :
    ∀ᵐ x ∂zeroFluxLaw σ w ρ M r,
      WithLp.toLp 2 (fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1 x) ∈
        exactCurvatures m := by
  have hW := measurable_normSq_det_chamberDirac_linkField (cubicProjHom m) σ w ρ M
    (cubicBackground m 1) (r := r)
  have hd : Measurable fun x : Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1 ↦
      ENNReal.ofReal (Real.exp (-(∑ b, fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1))
        r 1 x b ^ 2) / 2) * (chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) x *
          zeroFluxIndicator m r x) / (RandomField.shiftedPartition volume
            (fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1)
            (fun x ↦ chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) x *
              zeroFluxIndicator m r x) 0).toReal) :=
    ENNReal.measurable_ofReal.comp (((Real.measurable_exp.comp ((Finset.measurable_sum _
      fun b _ ↦ ((measurable_pi_apply b).comp measurable_fieldStrength).pow_const
        2).neg.div_const 2)).mul (hW.mul measurable_zeroFluxIndicator)).div_const _)
  rw [zeroFluxLaw, ae_withDensity_iff hd]
  refine ae_of_all _ fun x hx ↦ ?_
  have hZ : zeroFluxIndicator m r x ≠ 0 := fun h ↦ hx (by simp [h])
  rw [zeroFluxIndicator, Set.indicator_apply] at hZ
  split_ifs at hZ with h
  · obtain ⟨A, hA⟩ := (fluxSector_eq_zero_iff _).1 h
    refine Submodule.mem_map.2 ⟨_, LinearMap.mem_range_self _ A, ?_⟩
    change WithLp.toLp 2 (coboundary (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (m i))) 1 A) =
      WithLp.toLp 2 (fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1 x)
    rw [← fieldStrength_configurationCongr (cubicProjHom_steps m).symm, hA, fieldStrength_mk]
    congr 1
    funext σ
    simp
  · exact absurd rfl hZ
variable (m r) in
/-- **The zero-flux sector** of the configurations of the chamber law: `fluxSector = 0` after the
identification of the steps (`zeroFluxIndicator` is its indicator). -/
def zeroFluxSet : Set (Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1) :=
  configurationCongr r 1 (cubicProjHom_steps m).symm ⁻¹' {c' | fluxSector m r 1 c' = 0}

theorem zeroFluxIndicator_eq_indicator :
    zeroFluxIndicator m r = (zeroFluxSet m r).indicator 1 := by
  funext c
  by_cases h : c ∈ zeroFluxSet m r
  · rw [Set.indicator_of_mem h, zeroFluxIndicator,
      Set.indicator_of_mem (by exact h)]
    rfl
  · rw [Set.indicator_of_notMem h, zeroFluxIndicator,
      Set.indicator_of_notMem (by exact h)]

theorem measurableSet_zeroFluxSet : MeasurableSet (zeroFluxSet m r) :=
  measurableSet_fluxSector_eq_zero.preimage
    (measurePreserving_configurationCongr (cubicProjHom_steps m).symm 1).measurable

/-- **The zero-flux law is the chamber law conditioned on the zero-flux sector**:
`μ̄ = μ[· | k = 0]`. -/
theorem zeroFluxLaw_eq_cond {σ : Fin (n + 1) → Matrix s s ℂ}
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin (n + 2) → ℝ}
    (hw : ∀ i, w i ≠ 0) {ρ : ℝ} (hρ : ρ ^ 2 ≠ 1) (M : ℝ) (hr : 0 < r) :
    zeroFluxLaw σ w ρ M r =
      (chamberLaw (cubicProjHom m) σ w ρ M (cubicBackground m 1) r)[|zeroFluxSet m r] := by
  set F := fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1
  set W := chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) (r := r)
  set E : Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1 → ℝ :=
    fun x ↦ Real.exp (-(∑ b, F x b ^ 2) / 2) with hE
  set Ztot := (RandomField.shiftedPartition volume F W 0).toReal
  set Z0 := RandomField.shiftedPartition volume F (fun x ↦ W x * zeroFluxIndicator m r x) 0
  have hs := measurableSet_zeroFluxSet (m := m) (r := r)
  have hZtot : 0 < Ztot := by
    have h := integral_photonFermionWeight_pos (cubicProjHom m) σ w ρ M (cubicBackground m 1) hr
      hσσ hw hρ
    rwa [← toReal_shiftedPartition_photonFermion_zero] at h
  have hZ0 : Z0 ≠ 0 := shiftedPartition_zeroFlux_zero_ne_zero hσσ hw hρ M hr
  have hZ0' : Z0 ≠ ⊤ := (shiftedPartition_zeroFlux_lt_top σ w ρ M hr 0).ne
  have hz0 : 0 < Z0.toReal := ENNReal.toReal_pos hZ0 hZ0'
  have hW0 : ∀ x, 0 ≤ W x := fun x ↦ Complex.normSq_nonneg _
  have hEW : ∀ x, 0 ≤ E x * W x := fun x ↦ mul_nonneg (Real.exp_pos _).le (hW0 x)
  set f : Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1 → ENNReal :=
    fun x ↦ ENNReal.ofReal (E x * W x / Ztot) with hf
  have hlaw : chamberLaw (cubicProjHom m) σ w ρ M (cubicBackground m 1) r =
      volume.withDensity f := chamberLaw_eq_withDensity _ _ _ _ _ _
  have hind : ∀ x, (zeroFluxSet m r).indicator f x =
      ENNReal.ofReal Ztot⁻¹ * ENNReal.ofReal (E x * (W x * zeroFluxIndicator m r x)) := fun x ↦ by
    by_cases h : x ∈ zeroFluxSet m r
    · rw [Set.indicator_of_mem h, zeroFluxIndicator_eq_indicator, Set.indicator_of_mem h,
        Pi.one_apply, mul_one, ← ENNReal.ofReal_mul (inv_nonneg.2 hZtot.le)]
      change ENNReal.ofReal (E x * W x / Ztot) = _
      rw [div_eq_mul_inv, mul_comm]
    · rw [Set.indicator_of_notMem h, zeroFluxIndicator_eq_indicator, Set.indicator_of_notMem h]
      simp
  have hμs : chamberLaw (cubicProjHom m) σ w ρ M (cubicBackground m 1) r (zeroFluxSet m r) =
      ENNReal.ofReal Ztot⁻¹ * Z0 := by
    rw [hlaw, withDensity_apply _ hs, ← lintegral_indicator hs]
    simp only [hind]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    simp only [hE, Pi.zero_apply, add_zero]
  have hne : (ENNReal.ofReal Ztot⁻¹ * Z0)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.2 (mul_ne_zero (ENNReal.ofReal_pos.2 (inv_pos.2 hZtot)).ne' hZ0)
  have key : ∀ x, (ENNReal.ofReal Ztot⁻¹ * Z0)⁻¹ * (zeroFluxSet m r).indicator f x =
      ENNReal.ofReal (E x * (W x * zeroFluxIndicator m r x) / Z0.toReal) := fun x ↦ by
    rw [hind, ← mul_assoc]
    conv_lhs => rw [← ENNReal.ofReal_toReal hZ0']
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hZtot.le), ← ENNReal.ofReal_inv_of_pos
      (mul_pos (inv_pos.2 hZtot) hz0), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [ProbabilityTheory.cond, hμs, hlaw, restrict_withDensity hs, ← withDensity_indicator hs,
    ← withDensity_smul' _ _ hne, zeroFluxLaw]
  congr 1
  funext x
  rw [Pi.smul_apply, smul_eq_mul, key]

end Law

/-! ### Gaussian domination -/

section GaussianDomination

variable {s : Type*} [Fintype s] [DecidableEq s]

/-- **Coordinate Gaussian domination of the zero-flux sector** ([TP] Proposition
`prop:interacting-zero-flux-domination`, the slice inequalities of its proof): on the rectangular
torus `∏ᵢ ℤ/mᵢ` with the antiperiodic background, for a Hermitian Clifford family `σ`, nonzero
weights with `w₀, w_{n+1} ≥ 0`, `|ρ| < 1`, and distinct directions `l` with `2 + |l| > d` and
`m_μ ≥ 2` for `μ ∈ l`, the field-strength law of the zero-flux sector of `chamberLaw` (the
photon–fermion weight restricted to the configurations with vanishing fluxes `k = 0`,
normalized, `zeroFluxLaw`) is Gaussian dominated with constant `1/2`:
`∫ e^{⟨β, F⟩} ≤ e^{‖β‖²/2}`. In each direction the slice inequality is the Bloch trace
(`toReal_shiftedPartition_zeroFlux_eq_integral_trace_slices`) with Schatten's inequality at each
`ξ` and Hölder's inequality in `ξ` (`RandomField.pow_le_prod_timeSlice_of_integral_trace_eq`). -/
theorem isGaussianDominated_map_fieldStrength_zeroFlux_cubicBackground
    {σ : Fin (n + 1) → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin (n + 2) → ℝ}
    (hw : ∀ i, w i ≠ 0) (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ}
    (hρ : |ρ| < 1) (M : ℝ) (hr : 0 < r) {l : List (Fin (n + 1))} (hl : l.Nodup)
    (hk : n + 1 < 2 + l.length) (hm : ∀ μ ∈ l, 2 ≤ m μ) :
    RandomField.IsGaussianDominated (1 / 2)
      ((zeroFluxLaw σ w ρ M r).map
        (fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1)) := by
  unfold zeroFluxLaw
  obtain ⟨V, ev, hV, hev⟩ := exists_unitary_conj_diagonal
    (γ := fun ν ↦ Matrix.fromBlocks (σ ν) 0 0 (-σ ν))
    (fun ν ↦ (hσ ν).fromBlocks (by simp) (hσ ν).neg) (fromBlocks_neg_anticomm hσσ)
  let _ (μ : Fin (n + 1)) :
      MeasurableSpace (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2)) := ⊤
  have (μ : Fin (n + 1)) :
      MeasurableSingletonClass (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2)) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have hρ2 : ρ ^ 2 ≠ 1 := by
    intro h
    have := abs_lt.1 hρ
    nlinarith
  have hW := measurable_normSq_det_chamberDirac_linkField (cubicProjHom m) σ w ρ M
    (cubicBackground m 1) (r := r)
  refine RandomField.isGaussianDominated_of_forall_mem_pow_le_prod_timeSlice
    measurable_fieldStrength (hW.mul measurable_zeroFluxIndicator)
    (fun β ↦ (shiftedPartition_zeroFlux_lt_top σ w ρ M hr β).ne)
    (shiftedPartition_zeroFlux_zero_ne_zero hσσ hw hρ2 M hr) hl (by simpa using hk)
    fun μ hμ β ↦ ?_
  rw [ZMod.card]
  obtain ⟨_, b, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (sliceMeasure (sliceSteps m μ) r
    (0 + 1) (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2))))
  have hNm := measurable_slabMatrix_apply (1 : ZMod (m μ)) (sliceSteps m μ)
    (fun ν ↦ star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * Matrix.fromBlocks (σ ν) 0 0 (-σ ν) *
      (V : Matrix (s ⊕ s) (s ⊕ s) ℂ)) w ρ M ev (sliceBackground m μ) (r := r)
  obtain ⟨K, hK⟩ := exists_norm_slabMatrix_le (1 : ZMod (m μ)) (sliceSteps m μ)
    (fun ν ↦ star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * Matrix.fromBlocks (σ ν) 0 0 (-σ ν) *
      (V : Matrix (s ⊕ s) (s ⊕ s) ℂ)) w ρ M ev (sliceBackground m μ) (r := r)
  let Nu : Configuration (sliceSteps m μ) r 1 →
      Matrix (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2))
        (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2)) ℂ := fun v ↦
    (sliceFluxIndicator m μ (fieldStrength (sliceSteps m μ) r 1 v) : ℂ) •
      slabMatrix (1 : ZMod (m μ)) (sliceSteps m μ)
        (fun ν ↦ star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * Matrix.fromBlocks (σ ν) 0 0 (-σ ν) *
          (V : Matrix (s ⊕ s) (s ⊕ s) ℂ)) w ρ M ev (sliceBackground m μ) v
  have hNm' : ∀ i j, Measurable fun v ↦ Nu v i j := fun i j ↦ by
    simp only [Nu, Matrix.smul_apply, smul_eq_mul]
    exact (Complex.measurable_ofReal.comp (measurable_sliceFluxIndicator.comp
      measurable_fieldStrength)).mul (hNm i j)
  have hNC : ∀ v i j, ‖Nu v i j‖ ≤ 1 * K := fun v i j ↦ by
    simp only [Nu, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (abs_sliceFluxIndicator_le _) (hK v i j) (norm_nonneg _) zero_le_one
  have hmμ := hm μ hμ
  have hU : ∀ ξ : Fin n → ℝ, blochPhase m r μ ξ 0 •
      sliceTranslation (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2)) hr
        (realShift (sliceSteps m μ) r (0 + 1) (∑ t, temporalSlice t (slicePullback m μ 0))) = 1 :=
    fun ξ ↦ by
      exact unitary_smul_eq_one (blochPhase_zero μ ξ) (sliceTranslation_slicePullback_zero μ hr)
  exact RandomField.pow_le_prod_timeSlice_of_integral_trace_eq (A := fun i ↦ ZMod (m i)) (k := 2)
    μ (decreasingEquiv (m μ)) (fun _ ↦ ENNReal.toReal_nonneg) b b
    (C := (√(2 * Real.pi) ^ Fintype.card (CubicalCell (SliceSpace m μ) (Fin n) 1) *
      r ^ Fintype.card (CubicalCell (SliceSpace m μ) (Fin n) 0)) ^ m μ) (by positivity)
    (ν := Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ).restrict (Ioc 0 1))
    (fun ξ β' ↦ blochPhase m r μ ξ β' •
      sliceTranslation (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2)) hr
        (realShift (sliceSteps m μ) r (0 + 1) (∑ t, temporalSlice t (slicePullback m μ β'))))
    hU
    (fun ξ β' ↦ sliceX (sliceSteps m μ) r 0 (slabCharge (s ⊕ s)) (blochTwist m r μ ξ)
      (spatialSlice 0 (slicePullback m μ β')) Nu)
    (fun ξ β' ↦ by
      have hk := memLp_halfKernelMul hr (slabCharge (s ⊕ s)) (blochTwist m r μ ξ)
        (spatialSlice 0 (slicePullback m μ β')) hNm' hNC
      exact tsum_enorm_apply_sq_ne_top_of_hasL2Kernel (hasL2Kernel_sliceX hk) hk _)
    (fun β' ↦ integrable_tsum_inner_pow_sliceX_blochTwist hσ hσσ hw0 hwl hρ.le M hr μ hmμ V hV
      hev (fun v ↦ rfl) b β')
    (fun β' ↦ toReal_shiftedPartition_zeroFlux_eq_integral_trace_slices hσ hσσ hw0 hwl hρ.le M hr
      μ hmμ V hV hev (fun v ↦ rfl) b β') β

/-- **[TP] `eq:interacting-zero-flux-Gaussian`**: on the rectangular torus `∏ᵢ ℤ/mᵢ` with the
antiperiodic background, under the hypotheses of
`isGaussianDominated_map_fieldStrength_zeroFlux_cubicBackground`, the zero-flux law satisfies
`μ̄(e^{⟨g, F⟩}) ≤ e^{‖P_{F_N} g‖²/2}` for every real plaquette cochain `g`, `P_{F_N}` the
orthogonal projection onto the exact curvatures `F_N = d C¹` (`exactCurvatures`): the law is
supported on `F_N` (`ae_mem_exactCurvatures_zeroFluxLaw`), so the pairing only sees `P_{F_N} g`
(`RandomField.IsGaussianDominated.lintegral_exp_pairing_le_starProjection`). -/
theorem lintegral_exp_pairing_map_zeroFluxLaw_le
    {σ : Fin (n + 1) → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin (n + 2) → ℝ}
    (hw : ∀ i, w i ≠ 0) (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ}
    (hρ : |ρ| < 1) (M : ℝ) (hr : 0 < r) {l : List (Fin (n + 1))} (hl : l.Nodup)
    (hk : n + 1 < 2 + l.length) (hm : ∀ μ ∈ l, 2 ≤ m μ)
    (g : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 →₀ ℝ) :
    ∫⁻ F, ENNReal.ofReal (Real.exp (RandomField.pairing g F))
        ∂(zeroFluxLaw σ w ρ M r).map
          (fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1) ≤
      ENNReal.ofReal (Real.exp (1 / 2 *
        ‖(exactCurvatures m).starProjection (WithLp.toLp 2 ⇑g)‖ ^ 2)) := by
  have hGD := isGaussianDominated_map_fieldStrength_zeroFlux_cubicBackground hσ hσσ hw hw0 hwl hρ
    M hr hl hk hm
  have hK : ∀ᵐ F ∂(zeroFluxLaw σ w ρ M r).map
      (fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1),
      WithLp.toLp 2 F ∈ exactCurvatures m := by
    have hmeas : MeasurableSet {F : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ |
        WithLp.toLp 2 F ∈ exactCurvatures m} :=
      ((Submodule.closed_of_finiteDimensional (exactCurvatures m)).preimage
        (PiLp.continuous_toLp 2 _)).measurableSet
    rw [ae_map_iff measurable_fieldStrength.aemeasurable hmeas]
    exact ae_mem_exactCurvatures_zeroFluxLaw σ w ρ M
  have h := hGD.lintegral_exp_pairing_le_starProjection (exactCurvatures m) hK g
  simpa using h

end GaussianDomination

end AbelianGauge
