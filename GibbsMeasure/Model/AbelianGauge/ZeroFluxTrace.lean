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
public import GibbsMeasure.Model.AbelianGauge.ZeroFluxConfiguration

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
* `zeroFluxIndicator_eq_integral`: the indicator of the zero-flux sector is
  `∏ₜ 1[k(F_t^mag) = 0]² ∫_{(0, 1]^n} e^{i ∑ₜ ⟨b_ξ, F_t^el⟩} dξ`, with the Bloch twist
  `b_ξ = 2π/r ∑ⱼ ±ξⱼ 1_{S_j}` (`blochTwist`) and the magnetic flux indicator of the slices
  (`sliceFluxIndicator`).
* `toReal_shiftedPartition_zeroFlux_eq_integral_trace`: **[TP] `eq:interacting-zero-flux-Bloch`**,
  the partition function of the zero-flux sector with a Maxwell shift as the Bloch average of the
  twisted traces, with the half-slab matrices restricted to the slices without flux (`P₀`).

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

/-! ### The zero-flux indicator as a Bloch average -/

section Bloch

variable {μ : Fin (n + 1)}

omit [∀ i, NeZero (m i)] in
variable (m) in
/-- **The steps of the chamber law on the rectangular torus are the unit steps.** -/
theorem cubicProjHom_steps :
    (fun ν ↦ cubicProjHom m (Pi.single ν 1)) = fun i ↦ (Pi.single i 1 : ∀ i, ZMod (m i)) :=
  funext fun ν ↦ cubicProjHom_single m ν

omit [∀ i, NeZero (m i)] in
theorem measurePreserving_configurationCongr {X ι : Type*} [AddCommGroup X] [Fintype X]
    [LinearOrder ι] [Fintype ι] {e₁ e₂ : ι → X} (h : e₁ = e₂) (k : ℕ) :
    MeasurePreserving (configurationCongr r k h) volume volume := by
  subst h
  exact MeasurePreserving.id _

variable (m r) in
/-- **The indicator of the zero-flux sector** (`fluxSector … = 0`) on the configurations of the
chamber law of the rectangular torus, whose steps `cubicProjHom m (Pi.single ν 1)` are the unit
steps (`cubicProjHom_steps`, `configurationCongr`). -/
noncomputable def zeroFluxIndicator
    (c : Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1) : ℝ :=
  {c' : Configuration (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (m i))) r 1 |
    fluxSector m r 1 c' = 0}.indicator 1 (configurationCongr r 1 (cubicProjHom_steps m) c)

/-- **The zero-flux sector by the field strength**: the periods of the field strength vanish. -/
theorem zeroFluxIndicator_eq_ite (hr : r ≠ 0)
    (c : Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1) :
    zeroFluxIndicator m r c =
      if periods 0 (fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1 c) = 0 then 1
      else 0 := by
  rw [zeroFluxIndicator, Set.indicator_apply]
  have h := fluxSector_eq_zero_iff_periods_fieldStrength hr
    (configurationCongr r 1 (cubicProjHom_steps m) c)
  rw [fieldStrength_configurationCongr] at h
  simp only [Set.mem_ofPred_eq, h, Pi.one_apply]

theorem zeroFluxIndicator_nonneg
    (c : Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1) :
    0 ≤ zeroFluxIndicator m r c := by
  rw [zeroFluxIndicator, Set.indicator_apply]
  split_ifs <;> norm_num

theorem zeroFluxIndicator_le_one
    (c : Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1) :
    zeroFluxIndicator m r c ≤ 1 := by
  rw [zeroFluxIndicator, Set.indicator_apply]
  split_ifs <;> norm_num

variable (m μ) in
/-- **The indicator of the slices without magnetic flux**: the periods of a magnetic field of the
slice torus vanish. -/
noncomputable def sliceFluxIndicator (F : CubicalCell (SliceSpace m μ) (Fin n) 2 → ℝ) : ℝ :=
  if periods 0 F = 0 then 1 else 0

variable (m μ) in
/-- The orientation sign of the temporal pair `{μ, μ.succAbove j}` in the time slices
(`periods_temporalPair`). -/
noncomputable def blochSign (j : Fin n) : ℝ :=
  (periods_temporalPair m μ j).choose

variable (m μ r) in
/-- **The Bloch twist** `b_ξ = 2π/r ∑ⱼ ±ξⱼ 1_{S_j}` of the electric kernels of the slices, with
the cycles `S_j` of the spatial directions through `0` (`temporalLine`). -/
noncomputable def blochTwist (ξ : Fin n → ℝ) : CubicalCell (SliceSpace m μ) (Fin n) 1 → ℝ :=
  fun b ↦ 2 * Real.pi / r * ∑ j, if b ∈ temporalLine m μ j then blochSign m μ j * ξ j else 0

theorem sum_blochTwist_mul (ξ : Fin n → ℝ) (T : CubicalCell (SliceSpace m μ) (Fin n) 1 → ℝ) :
    ∑ b, blochTwist m r μ ξ b * T b =
      2 * Real.pi / r * ∑ j, blochSign m μ j * ξ j * ∑ b ∈ temporalLine m μ j, T b := by
  simp only [blochTwist, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

theorem measurable_sliceFluxIndicator : Measurable (sliceFluxIndicator m μ) := by
  unfold sliceFluxIndicator
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_eq_fun (periods (R := ℝ) (ι := Fin n) (k := 2)
    (0 : SliceSpace m μ)).continuous_of_finiteDimensional.measurable measurable_const

theorem abs_sliceFluxIndicator_le (F : CubicalCell (SliceSpace m μ) (Fin n) 2 → ℝ) :
    |sliceFluxIndicator m μ F| ≤ 1 := by
  unfold sliceFluxIndicator
  split_ifs <;> simp

variable (μ) in
/-- **The zero-flux indicator as a Bloch average** in the time slices of the direction `μ`:
`1[k = 0] = ∏ₜ 1[k(F_t^mag) = 0]² ∫_{[0, 1]^n} e^{i ∑ₜ ⟨b_ξ, F_t^el⟩} dξ` ([TP]
`eq:interacting-zero-flux-Bloch`): the fluxes through the pairs `{μ, μ.succAbove j}` are the
windings of the electric field along the cycles `S_j`, and those through the spatial pairs the
magnetic fluxes of the slices, the same at every time. -/
theorem zeroFluxIndicator_eq_integral (hr : 0 < r)
    (c : Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1) :
    (zeroFluxIndicator m r c : ℂ) =
      ((∏ t, sliceFluxIndicator m μ
          (spatialSlice t (slicePullback m μ (fieldStrength _ r 1 c))) ^ 2 : ℝ) : ℂ) *
        ∫ ξ, Complex.exp ((∑ t, ∑ b, blochTwist m r μ ξ b *
            temporalSlice t (slicePullback m μ (fieldStrength _ r 1 c)) b : ℝ) * Complex.I)
          ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ).restrict (Ioc 0 1)) := by
  set F := fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1 c
  obtain ⟨k, hk⟩ := exists_periods_fieldStrength_eq_mul c
  have he : (fun μ ↦ cubicProjHom m (Pi.single μ 1)) =
      fun μ ↦ Pi.single (M := fun i ↦ ZMod (m i)) μ 1 := funext fun μ ↦ cubicProjHom_single m μ
  have hcl : F ∈ cocycles ℝ (fun i ↦ Pi.single (M := fun i ↦ ZMod (m i)) i 1) 2 := by
    rw [mem_cocycles_iff, ← he]
    exact coboundary_fieldStrength c
  -- the temporal fluxes
  have hS : ∀ j, ∑ t, ∑ b ∈ temporalLine m μ j, temporalSlice t (slicePullback m μ F) b =
      blochSign m μ j * (r * k (temporalPair μ j)) := fun j ↦ by
    have hj := (periods_temporalPair m μ j).choose_spec
    have h1 := hj.2 F
    rw [hk] at h1
    have ho : blochSign m μ j * blochSign m μ j = 1 := by
      rcases hj.1 with h | h <;> simp only [blochSign, h] <;> norm_num
    change r * k (temporalPair μ j) = blochSign m μ j * _ at h1
    rw [h1, ← mul_assoc, ho, one_mul]
  have hsq : ∀ j, blochSign m μ j * blochSign m μ j = 1 := fun j ↦ by
    rcases (periods_temporalPair m μ j).choose_spec.1 with h | h <;>
      simp only [blochSign, h] <;> norm_num
  have htemp : ∀ ξ : Fin n → ℝ, (∑ t, ∑ b, blochTwist m r μ ξ b *
      temporalSlice t (slicePullback m μ F) b : ℝ) =
      2 * Real.pi * ∑ j, (k (temporalPair μ j) : ℝ) * ξ j := fun ξ ↦ by
    rw [Finset.sum_congr rfl fun t _ ↦ sum_blochTwist_mul ξ (temporalSlice t (slicePullback m μ F)),
      ← Finset.mul_sum, Finset.sum_comm]
    have hj' : ∀ j, ∑ t, blochSign m μ j * ξ j *
        ∑ b ∈ temporalLine m μ j, temporalSlice t (slicePullback m μ F) b =
          ξ j * (r * k (temporalPair μ j)) := fun j ↦ by
      rw [← Finset.mul_sum, hS j]
      linear_combination (ξ j * (r * k (temporalPair μ j))) * hsq j
    simp only [hj']
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp
  -- the spatial fluxes
  have hspat : ∀ t, sliceFluxIndicator m μ (spatialSlice t (slicePullback m μ F)) =
      if ∀ I, periods 0 F (spatialPair μ I) = 0 then 1 else 0 := fun t ↦ by
    unfold sliceFluxIndicator
    congr 1
    refine propext ⟨fun h I ↦ ?_, fun h ↦ funext fun I ↦ ?_⟩
    · obtain ⟨o, ho, hI⟩ := periods_spatialPair m μ t I
      have h1 := hI F
      rw [periods_eq_of_mem_cocycles hcl, congrFun h I, Pi.zero_apply, mul_zero] at h1
      exact h1
    · obtain ⟨o, ho, hI⟩ := periods_spatialPair m μ t I
      have h1 := hI F
      rw [periods_eq_of_mem_cocycles hcl, h I] at h1
      rcases ho with rfl | rfl
      · simpa using h1.symm
      · simpa using h1.symm
  simp only [htemp, hspat]
  have hcube := integral_unitCube_exp_two_pi_I (fun j ↦ k (temporalPair μ j))
  have hint : ∀ ξ : Fin n → ℝ, Complex.exp (((2 * Real.pi * ∑ j, (k (temporalPair μ j) : ℝ) *
      ξ j : ℝ) : ℂ) * Complex.I) = Complex.exp (2 * Real.pi * Complex.I *
        ∑ j, ((k (temporalPair μ j) : ℤ) : ℂ) * ξ j) := fun ξ ↦ by
    congr 1
    push_cast
    ring
  simp only [hint, hcube]
  rw [show zeroFluxIndicator m r c = if periods 0 F = 0 then 1 else 0 from
    zeroFluxIndicator_eq_ite hr.ne' c]
  have hiff : periods 0 F = 0 ↔ (fun j ↦ k (temporalPair μ j)) = 0 ∧
      ∀ I, periods 0 F (spatialPair μ I) = 0 := by
    constructor
    · intro h
      refine ⟨funext fun j ↦ ?_, fun I ↦ congrFun h _⟩
      have := congrFun (hk.symm.trans h) (temporalPair μ j)
      simpa [hr.ne'] using this
    · rintro ⟨h1, h2⟩
      funext I
      rcases powersetCard_two_cases μ I with ⟨j, rfl⟩ | ⟨I', rfl⟩
      · rw [hk]
        simp [congrFun h1 j]
      · exact h2 I'
  by_cases h : periods 0 F = 0
  · have h' := hiff.1 h
    simp only [h, h'.1, h'.2, ite_true, implies_true]
    simp
  · by_cases h2 : ∀ I, periods 0 F (spatialPair μ I) = 0
    · have h1 : ¬(fun j ↦ k (temporalPair μ j)) = 0 := fun h1 ↦ h (hiff.2 ⟨h1, h2⟩)
      simp only [h, h1, h2, ite_false, implies_true, ite_true]
      simp
    · simp only [h, h2, ite_false]
      simp [zero_pow (NeZero.ne (m μ))]

end Bloch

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

theorem measurable_slicePullback (μ : Fin (n + 1)) :
    Measurable (slicePullback m μ) :=
  (pullback (R := ℝ) (sliceIsometry m μ).toFun (sliceIsometry m μ).dirs (sliceIsometry m μ).sign
    (fun i ↦ cubicProjHom m (Pi.single i 1)) 2).continuous_of_finiteDimensional.measurable

theorem measurable_zeroFluxIndicator :
    Measurable (zeroFluxIndicator m r) :=
  (measurable_one.indicator measurableSet_fluxSector_eq_zero).comp
    (measurePreserving_configurationCongr (cubicProjHom_steps m) 1).measurable

instance isProbabilityMeasure_restrict_Ioc_zero_one :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioc 0 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩

variable (σ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) in
/-- **The Bloch integrand** of the zero-flux sector in the time direction `μ`: the shifted
photon–fermion weight times the magnetic flux indicators of the slices and the Bloch phase of the
electric windings, as a function of the configuration and of `ξ`. -/
noncomputable def blochIntegrand (μ : Fin (n + 1))
    (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ)
    (x : Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1) (ξ : Fin n → ℝ) : ℂ :=
  ((Real.exp (-(∑ σ, (fieldStrength _ r 1 x σ + β σ) ^ 2) / 2) *
      chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) x : ℝ) : ℂ) *
    ((((∏ t, sliceFluxIndicator m μ
        (spatialSlice t (slicePullback m μ (fieldStrength _ r 1 x))) ^ 2 : ℝ) : ℂ) *
      Complex.exp ((∑ t, ∑ b, blochTwist m r μ ξ b *
        temporalSlice t (slicePullback m μ (fieldStrength _ r 1 x)) b : ℝ) * Complex.I)))

theorem integrable_exp_mul_chamberWeight (σ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (hr : 0 < r) (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) :
    Integrable (fun x : Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1 ↦
      Real.exp (-(∑ σ, (fieldStrength _ r 1 x σ + β σ) ^ 2) / 2) *
        chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) x) := by
  have hW := measurable_normSq_det_chamberDirac_linkField (cubicProjHom m) σ w ρ M
    (cubicBackground m 1) (r := r)
  have hm : Measurable fun x : Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1 ↦
      Real.exp (-(∑ σ, (fieldStrength _ r 1 x σ + β σ) ^ 2) / 2) *
        chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) x :=
    (Real.measurable_exp.comp ((Finset.measurable_sum _ fun b _ ↦
      ((measurable_pi_apply b).comp measurable_fieldStrength |>.add_const _).pow_const
        2).neg.div_const 2)).mul hW
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦
    mul_nonneg (Real.exp_pos _).le (Complex.normSq_nonneg _))).2 ?_⟩
  exact shiftedPartition_photonFermion_lt_top (cubicProjHom m) σ w ρ M (cubicBackground m 1) hr β

theorem measurable_uncurry_blochIntegrand (σ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (μ : Fin (n + 1))
    (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) :
    Measurable (Function.uncurry (blochIntegrand σ w ρ M μ β (r := r))) := by
  have hW := measurable_normSq_det_chamberDirac_linkField (cubicProjHom m) σ w ρ M
    (cubicBackground m 1) (r := r)
  have h1 : Measurable fun p : Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1 ×
      (Fin n → ℝ) ↦ slicePullback m μ (fieldStrength _ r 1 p.1) :=
    (measurable_slicePullback μ).comp (measurable_fieldStrength.comp measurable_fst)
  have h2 : Measurable fun p : Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1 ×
      (Fin n → ℝ) ↦ ∏ t, sliceFluxIndicator m μ
        (spatialSlice t (slicePullback m μ (fieldStrength _ r 1 p.1))) ^ 2 :=
    Finset.measurable_prod _ fun t _ ↦ ((measurable_sliceFluxIndicator (m := m) (μ := μ)).comp
      (Measurable.of_eval fun b ↦ (measurable_pi_apply _).comp h1)).pow_const 2
  have h3 : Measurable fun p : Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1 ×
      (Fin n → ℝ) ↦ (∑ t, ∑ b, blochTwist m r μ p.2 b *
        temporalSlice t (slicePullback m μ (fieldStrength _ r 1 p.1)) b : ℝ) := by
    refine Finset.measurable_sum _ fun t _ ↦ Finset.measurable_sum _ fun b _ ↦ ?_
    refine Measurable.mul ?_ ((measurable_pi_apply _).comp h1)
    simp only [blochTwist]
    refine measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ ?_)
    exact Measurable.ite (MeasurableSet.const _) (measurable_const.mul
      ((measurable_pi_apply j).comp measurable_snd)) measurable_const
  have h0 : Measurable fun p : Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1 ×
      (Fin n → ℝ) ↦ Real.exp (-(∑ σ, (fieldStrength _ r 1 p.1 σ + β σ) ^ 2) / 2) *
        chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) p.1 :=
    ((Real.measurable_exp.comp ((Finset.measurable_sum _ fun b _ ↦
      ((measurable_pi_apply b).comp measurable_fieldStrength |>.add_const _).pow_const
        2).neg.div_const 2)).mul hW).comp measurable_fst
  exact (Complex.measurable_ofReal.comp h0).mul ((Complex.measurable_ofReal.comp h2).mul
    (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h3).mul_const _)))

/-- **The Bloch integrand is bounded by the shifted photon–fermion weight.** -/
theorem norm_blochIntegrand_le (σ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (μ : Fin (n + 1)) (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ)
    (x : Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1) (ξ : Fin n → ℝ) :
    ‖blochIntegrand σ w ρ M μ β x ξ‖ ≤ Real.exp (-(∑ σ, (fieldStrength _ r 1 x σ + β σ) ^ 2) / 2) *
      chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) x := by
  have hu : |∏ t, sliceFluxIndicator m μ
      (spatialSlice t (slicePullback m μ (fieldStrength _ r 1 x))) ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun t _ ↦ sq_nonneg _)]
    refine Finset.prod_le_one₀ (fun t _ ↦ sq_nonneg _) fun t _ ↦ ?_
    rw [sq_le_one_iff_abs_le_one]
    exact abs_sliceFluxIndicator_le _
  have h0 : 0 ≤ Real.exp (-(∑ σ, (fieldStrength _ r 1 x σ + β σ) ^ 2) / 2) *
      chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) x :=
    mul_nonneg (Real.exp_pos _).le (Complex.normSq_nonneg _)
  simp only [blochIntegrand, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [← abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_right h0 hu

theorem integrable_uncurry_blochIntegrand (σ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (hr : 0 < r) (μ : Fin (n + 1))
    (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) :
    Integrable (Function.uncurry (blochIntegrand σ w ρ M μ β (r := r)))
      ((volume : Measure (Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1)).prod
        (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ).restrict (Ioc 0 1))) := by
  refine Integrable.mono' ((integrable_exp_mul_chamberWeight σ w ρ M hr β).mul_prod
    (integrable_const (1 : ℝ))) (measurable_uncurry_blochIntegrand σ w ρ M μ β).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  rw [mul_one]
  exact norm_blochIntegrand_le σ w ρ M μ β p.1 p.2

open scoped InnerProductSpace in
/-- **The Bloch trace of the zero-flux sector** ([TP] `eq:interacting-zero-flux-Bloch`) on the
rectangular torus, in the time direction `μ`, `m_μ ≥ 2`: the partition function of the zero-flux
sector with a Maxwell shift,
`Z⁰(β) = ∫ e^{-‖F + β‖²/2} |det 𝒟̄|² 1[k = 0]`, is the Bloch average over `ξ ∈ (0, 1]^n` of the
twisted traces,

`Z⁰(β) = c₀^{m_μ} ∫ e^{-i ∑ₜ ⟨b_ξ, β_t^el⟩} tr (∏ⱼ U_{t_j} X^ξ_{t_j} X^ξ_{t_j}⋆) dξ`,

`X^ξ_t` the slice operator with the half kernels of the Bloch twist `b_ξ` (`blochTwist`) and the
half-slab matrices restricted to the slices without magnetic flux, `P₀ · slabMatrix`
(`sliceFluxIndicator`). -/
theorem toReal_shiftedPartition_zeroFlux_eq_integral_trace {σ : Fin (n + 1) → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian)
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
        ∫ ξ, Complex.exp (-(∑ t, ∑ b, blochTwist m r μ ξ b *
            temporalSlice t (slicePullback m μ β) b : ℝ) * Complex.I) *
          ∑' j, ⟪c j, (List.ofFn fun i ↦
            (sliceTranslation (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2)) hr
              (realShift (sliceSteps m μ) r (0 + 1)
                (temporalSlice (decreasingEquiv (m μ) i) (slicePullback m μ β))) :
              Lp ℂ 2 (sliceMeasure (sliceSteps m μ) r (0 + 1)
                (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2))) →L[ℂ]
                Lp ℂ 2 (sliceMeasure (sliceSteps m μ) r (0 + 1)
                  (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2)))) *
            (sliceX (sliceSteps m μ) r 0 (slabCharge (s ⊕ s)) (blochTwist m r μ ξ)
                (spatialSlice (decreasingEquiv (m μ) i) (slicePullback m μ β)) Nu ∘L
              ContinuousLinearMap.adjoint (sliceX (sliceSteps m μ) r 0 (slabCharge (s ⊕ s))
                (blochTwist m r μ ξ)
                (spatialSlice (decreasingEquiv (m μ) i) (slicePullback m μ β)) Nu))).prod
              (c j)⟫_ℂ
          ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ).restrict (Ioc 0 1)) := by
  have hW := measurable_normSq_det_chamberDirac_linkField (cubicProjHom m) σ w ρ M
    (cubicBackground m 1) (r := r)
  have hZ := measurable_zeroFluxIndicator (m := m) (r := r)
  have hZ0 : ∀ x, 0 ≤ zeroFluxIndicator m r x := zeroFluxIndicator_nonneg
  have hpt : ∀ x, ((Real.exp (-(∑ σ, (fieldStrength _ r 1 x σ + β σ) ^ 2) / 2) *
      (chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) x *
        zeroFluxIndicator m r x) : ℝ) : ℂ) = ∫ ξ, blochIntegrand σ w ρ M μ β x ξ
          ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ).restrict (Ioc 0 1)) := fun x ↦ by
    rw [← mul_assoc, Complex.ofReal_mul, zeroFluxIndicator_eq_integral μ hr x, ← mul_assoc,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [blochIntegrand]
    ring
  -- assemble
  refine Eq.trans (ofReal_toReal_shiftedPartition volume measurable_fieldStrength
    (hW.mul hZ) (fun x ↦ mul_nonneg (Complex.normSq_nonneg _) (hZ0 x)) β) ?_
  refine Eq.trans (integral_congr_ae (ae_of_all _ hpt)) ?_
  refine Eq.trans (integral_integral_swap
    (integrable_uncurry_blochIntegrand σ w ρ M hr μ β)) ?_
  refine Eq.trans ?_ (integral_const_mul _ _)
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  exact (integral_mul_twist_eq_trace hσ hσσ hw0 hwl hρ M hr μ hm V hV hev
    (blochTwist m r μ ξ) (uF := sliceFluxIndicator m μ) measurable_sliceFluxIndicator
    (U := 1) abs_sliceFluxIndicator_le hNu c β).trans (mul_assoc _ _ _)

end Trace

end AbelianGauge
