/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ZeroFluxTrace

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
  `htr` of `RandomField.pow_le_prod_timeSlice_of_integral_trace_eq`.

## References

* [TP] *Terminal measure and pressure* (paper host, `TPM1`), §2:
  `eq:interacting-zero-flux-Bloch`, Proposition `prop:interacting-zero-flux-domination`.
-/

@[expose] public section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm Set
open scoped InnerProductSpace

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

end Trace

end AbelianGauge
