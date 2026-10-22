/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticHeatTrace
public import GibbsMeasure.Mathlib.GroupTheory.SignedPerm.Basic

/-!
# Hypercubic symmetry of the heat coefficients

The signed permutations `r = ⟨t, σ⟩ ∈ SignedPerm ι` act on `ℝ^ι` by `(r • κ)_a = t_a κ_{σ⁻¹a}`
and on bilinear forms by `signedConj r θ = r θ rᵀ`.

* `SignedPerm.measurePreserving_smul`, `SignedPerm.smul_mem_brillouinZone_iff`,
  `SignedPerm.setIntegral_brillouinZone_smul`: the action preserves Lebesgue measure (its
  determinant is `±1`) and the Brillouin zone `[-π, π]^ι`, so Brillouin-zone integrals are
  invariant.
* `MagneticSymbol.latticeLaplaceSymbol_smul`, `curvS_signedConj`, `curvR_signedConj`,
  `curvatureTerm_signedConj`: the lattice Laplace symbol and the magnetic curvature terms of the
  functional calculus are invariant under `(θ, κ) ↦ (r θ rᵀ, r κ)`.
* `MagneticKernel.heatCoeff_two_signedConj`: **the heat coefficient of order two of a kernel jet
  with Laplacian symbol of order zero is invariant under `θ ↦ r θ rᵀ`**, when the traces
  `tr H₂` and `tr H₁²` of the symbols of orders two and one are carried by `κ ↦ r κ`;
  `MagneticKernel.heatCoeff_one_eq_zero_of_odd`: the heat coefficient of order one vanishes when
  `tr H₁` is odd.
-/

@[expose] public section

open MeasureTheory Set Finset

namespace SignedPerm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Signs as real numbers -/

theorem units_cast_eq_one_or (u : ℤˣ) : ((u : ℤ) : ℝ) = 1 ∨ ((u : ℤ) : ℝ) = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

theorem units_cast_mul_self (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  rcases units_cast_eq_one_or u with h | h <;> rw [h] <;> norm_num

theorem abs_units_cast (u : ℤˣ) : |((u : ℤ) : ℝ)| = 1 := by
  rcases units_cast_eq_one_or u with h | h <;> rw [h] <;> norm_num

omit [Fintype ι] [DecidableEq ι] in
theorem smul_apply_real (r : SignedPerm ι) (κ : ι → ℝ) (a : ι) :
    (r • κ) a = ((r.left a : ℤ) : ℝ) * κ (r.right⁻¹ a) := by
  rw [smul_apply, Units.smul_def, zsmul_eq_mul]

/-! ### The action on `ℝ^ι` preserves Lebesgue measure and the Brillouin zone -/

/-- The linear map `κ ↦ r • κ` of `ℝ^ι`. -/
noncomputable def toLin (r : SignedPerm ι) : (ι → ℝ) →ₗ[ℝ] ι → ℝ :=
  Matrix.toLin' (toMatrix ℝ r)

theorem toLin_apply (r : SignedPerm ι) (κ : ι → ℝ) : toLin r κ = r • κ := by
  rw [toLin, Matrix.toLin'_apply, toMatrix_mulVec]

theorem abs_det_toLin (r : SignedPerm ι) : |LinearMap.det (toLin r)| = 1 := by
  rw [toLin, LinearMap.det_toLin', det_toMatrix, abs_units_cast]

theorem continuous_smul_real (r : SignedPerm ι) : Continuous fun κ : ι → ℝ ↦ r • κ := by
  simp_rw [← toLin_apply]
  exact (toLin r).continuous_of_finiteDimensional

/-- The action of a signed permutation on `ℝ^ι` as a measurable equivalence. -/
noncomputable def measurableEquiv (r : SignedPerm ι) : (ι → ℝ) ≃ᵐ (ι → ℝ) where
  toFun κ := r • κ
  invFun κ := r⁻¹ • κ
  left_inv κ := inv_smul_smul r κ
  right_inv κ := smul_inv_smul r κ
  measurable_toFun := (continuous_smul_real r).measurable
  measurable_invFun := (continuous_smul_real r⁻¹).measurable

/-- **Signed permutations preserve Lebesgue measure.** -/
theorem measurePreserving_smul (r : SignedPerm ι) :
    MeasurePreserving (fun κ : ι → ℝ ↦ r • κ) volume volume := by
  refine ⟨(continuous_smul_real r).measurable, ?_⟩
  have hdet : LinearMap.det (toLin r) ≠ 0 := by
    intro h
    have := abs_det_toLin r
    rw [h, abs_zero] at this
    exact zero_ne_one this
  have h := Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet
  rw [abs_inv, abs_det_toLin, inv_one, ENNReal.ofReal_one, one_smul] at h
  have e : (fun κ : ι → ℝ ↦ r • κ) = ⇑(toLin r) := funext fun κ ↦ (toLin_apply r κ).symm
  rw [e]
  exact h

omit [Fintype ι] [DecidableEq ι] in
theorem smul_apply_apply (r : SignedPerm ι) (κ : ι → ℝ) (a : ι) :
    (r • κ) (r.right a) = ((r.left (r.right a) : ℤ) : ℝ) * κ a := by
  rw [smul_apply_real]
  change _ * κ (r.right.symm (r.right a)) = _
  rw [Equiv.symm_apply_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem smul_mem_brillouinZone_iff (r : SignedPerm ι) (κ : ι → ℝ) :
    r • κ ∈ brillouinZone ι ↔ κ ∈ brillouinZone ι := by
  have key (x : ℝ) (u : ℤˣ) :
      (-Real.pi ≤ ((u : ℤ) : ℝ) * x ∧ ((u : ℤ) : ℝ) * x ≤ Real.pi) ↔
        (-Real.pi ≤ x ∧ x ≤ Real.pi) := by
    rw [← abs_le, ← abs_le, abs_mul, abs_units_cast, one_mul]
  simp only [brillouinZone, Set.mem_univ_pi, Set.mem_Icc]
  constructor
  · intro h a
    have := h (r.right a)
    rwa [smul_apply_apply, key] at this
  · intro h a
    rw [smul_apply_real, key]
    exact h _

/-- **Brillouin-zone integrals are invariant under the signed permutations.** -/
theorem setIntegral_brillouinZone_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : SignedPerm ι) (g : (ι → ℝ) → E) :
    ∫ κ in brillouinZone ι, g (r • κ) = ∫ κ in brillouinZone ι, g κ := by
  have hm : MeasurableSet (brillouinZone ι) := isClosed_brillouinZone.measurableSet
  rw [← integral_indicator hm, ← integral_indicator hm]
  have e : (brillouinZone ι).indicator (fun κ ↦ g (r • κ)) =
      fun κ ↦ (brillouinZone ι).indicator g (r • κ) := by
    funext κ
    by_cases h : κ ∈ brillouinZone ι
    · rw [indicator_of_mem h, indicator_of_mem ((smul_mem_brillouinZone_iff r κ).2 h)]
    · rw [indicator_of_notMem h,
        indicator_of_notMem fun h' ↦ h ((smul_mem_brillouinZone_iff r κ).1 h')]
  rw [e]
  exact (measurePreserving_smul r).integral_comp' (f := measurableEquiv r) _

end SignedPerm

namespace MagneticSymbol

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open SignedPerm

/-- **The conjugation `θ ↦ r θ rᵀ` of a bilinear form by a signed permutation**:
`(r · θ)_{ab} = t_a t_b θ_{σ⁻¹a, σ⁻¹b}` for `r = ⟨t, σ⟩`. -/
noncomputable def signedConj (r : SignedPerm ι) (θ : ι → ι → ℝ) : ι → ι → ℝ :=
  fun a b ↦ ((r.left a : ℤ) : ℝ) * ((r.left b : ℤ) : ℝ) * θ (r.right⁻¹ a) (r.right⁻¹ b)

omit [Fintype ι] [DecidableEq ι] in
theorem signedConj_antisymm (r : SignedPerm ι) {θ : ι → ι → ℝ} (hθ : ∀ a b, θ b a = -θ a b)
    (a b : ι) : signedConj r θ b a = -signedConj r θ a b := by
  simp only [signedConj, hθ (r.right⁻¹ a)]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem signedConj_apply_apply (r : SignedPerm ι) (θ : ι → ι → ℝ) (a b : ι) :
    signedConj r θ (r.right a) (r.right b) =
      ((r.left (r.right a) : ℤ) : ℝ) * ((r.left (r.right b) : ℤ) : ℝ) * θ a b := by
  simp [signedConj]

theorem sin_units_mul (u : ℤˣ) (x : ℝ) :
    Real.sin (((u : ℤ) : ℝ) * x) = ((u : ℤ) : ℝ) * Real.sin x := by
  rcases units_cast_eq_one_or u with h | h <;> simp [h]

theorem cos_units_mul (u : ℤˣ) (x : ℝ) : Real.cos (((u : ℤ) : ℝ) * x) = Real.cos x := by
  rcases units_cast_eq_one_or u with h | h <;> simp [h]

omit [DecidableEq ι] in
theorem latticeLaplaceSymbol_smul (r : SignedPerm ι) (κ : ι → ℝ) :
    latticeLaplaceSymbol (r • κ) = latticeLaplaceSymbol κ := by
  unfold latticeLaplaceSymbol
  rw [← Equiv.sum_comp r.right]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_apply_apply]
  rcases units_cast_eq_one_or (r.left (r.right a)) with h | h <;> simp [h, neg_div]

theorem curvS_signedConj (r : SignedPerm ι) (θ : ι → ι → ℝ) (κ : ι → ℝ) :
    curvS (signedConj r θ) latticeLaplaceSymbol (r • κ) = curvS θ latticeLaplaceSymbol κ := by
  rw [curvS_latticeLaplaceSymbol, curvS_latticeLaplaceSymbol]
  congr 1
  rw [← Equiv.sum_comp r.right]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Equiv.sum_comp r.right]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Equiv.sum_comp r.right]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [signedConj_apply_apply, smul_apply_apply, sin_units_mul, cos_units_mul]
  have ha := units_cast_mul_self (r.left (r.right a))
  have hb := units_cast_mul_self (r.left (r.right b))
  have hd := units_cast_mul_self (r.left (r.right d))
  set ta := ((r.left (r.right a) : ℤ) : ℝ)
  set tb := ((r.left (r.right b) : ℤ) : ℝ)
  set td := ((r.left (r.right d) : ℤ) : ℝ)
  linear_combination θ a b * θ a d * (Real.cos (κ a) * Real.sin (κ b) * Real.sin (κ d)) *
    (tb * tb * td * td * ha + td * td * hb + hd)

theorem curvR_signedConj (r : SignedPerm ι) (θ : ι → ι → ℝ) (κ : ι → ℝ) :
    curvR (signedConj r θ) latticeLaplaceSymbol (r • κ) = curvR θ latticeLaplaceSymbol κ := by
  rw [curvR_latticeLaplaceSymbol, curvR_latticeLaplaceSymbol]
  congr 1
  rw [← Equiv.sum_comp r.right]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Equiv.sum_comp r.right]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [signedConj_apply_apply, smul_apply_apply, cos_units_mul]
  have ha := units_cast_mul_self (r.left (r.right a))
  have hb := units_cast_mul_self (r.left (r.right b))
  set ta := ((r.left (r.right a) : ℤ) : ℝ)
  set tb := ((r.left (r.right b) : ℤ) : ℝ)
  linear_combination θ a b * θ a b * (Real.cos (κ a) * Real.cos (κ b)) *
    (tb * tb * ha + hb)

theorem curvatureTerm_signedConj (r : SignedPerm ι) (θ : ι → ι → ℝ) (φ : Jet3) (κ : ι → ℝ) :
    curvatureTerm (signedConj r θ) latticeLaplaceSymbol φ (r • κ) =
      curvatureTerm θ latticeLaplaceSymbol φ κ := by
  simp only [curvatureTerm, latticeLaplaceSymbol_smul, curvS_signedConj, curvR_signedConj]

end MagneticSymbol

namespace MagneticKernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

open MagneticSymbol SignedPerm
open scoped Matrix.Norms.L2Operator

theorem trace_funCalc_c₂ (θ : ι → ι → ℝ) (ε : (ι → ℝ) → ℝ) (H₁ H₂ : (ι → ℝ) → Matrix n n ℂ)
    (φ : Jet3) (κ : ι → ℝ) :
    ((funCalc θ ε H₁ H₂ φ).c₂ κ).trace = (φ.f₁ (ε κ) : ℂ) * (H₂ κ).trace +
      ((φ.f₂ (ε κ) / 2 : ℝ) : ℂ) * (H₁ κ * H₁ κ).trace -
        (curvatureTerm θ ε φ κ : ℂ) * Fintype.card n := by
  simp only [funCalc, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul]

/-- **The heat coefficient of order two is invariant under a signed permutation `r`** of the
phase and of the symbols: if the symbols of order zero are `ε • 1`, `ε` the lattice Laplace
symbol, and `tr H₂' (r κ) = tr H₂ κ`, `tr H₁'(r κ)² = tr H₁(κ)²`, then the heat coefficients of
order two of the jets for the phases `r · Θ` and `Θ` agree. -/
theorem heatCoeff_two_signedConj (r : SignedPerm ι) (Θ : ι → ι → ℝ)
    (hΘ : ∀ a b, Θ b a = -Θ a b) (J J' : KJet ι n)
    (h₀ : ∀ κ, symb J.k₀ κ = (latticeLaplaceSymbol κ : ℂ) • 1)
    (h₀' : ∀ κ, symb J'.k₀ κ = (latticeLaplaceSymbol κ : ℂ) • 1) {r₁ r₂ : ℕ}
    (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r₁)
    (hJ' : ∀ i, ∀ v ∈ (J'.comp i).support, rad v ≤ r₂)
    (h₂ : ∀ κ, (symb J'.k₂ (r • κ)).trace = (symb J.k₂ κ).trace)
    (h₁ : ∀ κ, (symb J'.k₁ (r • κ) * symb J'.k₁ (r • κ)).trace =
      (symb J.k₁ κ * symb J.k₁ κ).trace) (σ : ℝ) :
    heatCoeff (signedConj r Θ) J' σ 2 = heatCoeff Θ J σ 2 := by
  have hε : ∀ κ (a : ι), LineDifferentiableAt ℝ latticeLaplaceSymbol κ (Pi.single a 1) :=
    fun κ a ↦ (hasLineDerivAt_latticeLaplaceSymbol κ a).lineDifferentiableAt
  have hε' : ∀ κ (a c : ι), LineDifferentiableAt ℝ (pderiv a latticeLaplaceSymbol) κ
      (Pi.single c 1) :=
    fun κ a c ↦ (hasLineDerivAt_pderiv_latticeLaplaceSymbol κ a c).lineDifferentiableAt
  rw [heatCoeff_eq_integral (signedConj r Θ) (signedConj_antisymm r hΘ) _ hε hε' J' h₀' hJ' σ 2,
    heatCoeff_eq_integral Θ hΘ _ hε hε' J h₀ hJ σ 2]
  congr 1
  rw [← setIntegral_brillouinZone_smul r]
  refine setIntegral_congr_fun isClosed_brillouinZone.measurableSet fun κ _ ↦ ?_
  simp only [Fin.isValue, Matrix.cons_val]
  rw [trace_funCalc_c₂, trace_funCalc_c₂, latticeLaplaceSymbol_smul, curvatureTerm_signedConj,
    h₁, h₂]

omit [DecidableEq ι] [Fintype ι] in
theorem SignedPerm.inl_neg_one_smul (κ : ι → ℝ) :
    (SemidirectProduct.inl (fun _ ↦ -1) : SignedPerm ι) • κ = -κ := by
  funext a
  simp [smul_apply_real]

/-- **The heat coefficient of order one vanishes when the trace of the symbol of order one is
odd**: `tr H₁(-κ) = -tr H₁(κ)` and an even symbol of order zero make the Brillouin-zone integral
of `φ'(ε) tr H₁` vanish. -/
theorem heatCoeff_one_eq_zero_of_odd (Θ : ι → ι → ℝ) (hΘ : ∀ a b, Θ b a = -Θ a b)
    (J : KJet ι n) (h₀ : ∀ κ, symb J.k₀ κ = (latticeLaplaceSymbol κ : ℂ) • 1) {r : ℕ}
    (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r)
    (hodd : ∀ κ, (symb J.k₁ (-κ)).trace = -(symb J.k₁ κ).trace) (σ : ℝ) :
    heatCoeff Θ J σ 1 = 0 := by
  have hε : ∀ κ (a : ι), LineDifferentiableAt ℝ latticeLaplaceSymbol κ (Pi.single a 1) :=
    fun κ a ↦ (hasLineDerivAt_latticeLaplaceSymbol κ a).lineDifferentiableAt
  have hε' : ∀ κ (a c : ι), LineDifferentiableAt ℝ (pderiv a latticeLaplaceSymbol) κ
      (Pi.single c 1) :=
    fun κ a c ↦ (hasLineDerivAt_pderiv_latticeLaplaceSymbol κ a c).lineDifferentiableAt
  rw [heatCoeff_eq_integral Θ hΘ _ hε hε' J h₀ hJ σ 1]
  simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
  set g : (ι → ℝ) → ℂ := fun κ ↦
    ((funCalc Θ latticeLaplaceSymbol (symb J.k₁) (symb J.k₂) (Jet3.expNeg σ)).c₁ κ).trace
  have hg (κ : ι → ℝ) : g (-κ) = -g κ := by
    simp only [g, funCalc, Matrix.trace_smul, smul_eq_mul, hodd]
    rw [← SignedPerm.inl_neg_one_smul, latticeLaplaceSymbol_smul]
    ring
  have h := setIntegral_brillouinZone_smul (SemidirectProduct.inl (fun _ ↦ -1)) g
  simp only [SignedPerm.inl_neg_one_smul, hg, MeasureTheory.integral_neg] at h
  have h0 : ∫ κ in brillouinZone ι, g κ = 0 := by
    have := congrArg (· * (1 / 2 : ℂ)) (neg_eq_iff_add_eq_zero.1 h)
    simp only [zero_mul] at this
    rw [← this]
    ring
  rw [h0, mul_zero]

end MagneticKernel
