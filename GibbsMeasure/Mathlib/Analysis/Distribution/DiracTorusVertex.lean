/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracTorusCutoff
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.CoercivePerturbation
public import GibbsMeasure.Mathlib.Analysis.PSeries.LatticeScaled

/-!
# The torus vertex in the momentum basis

For a Schwartz operator field `A` vanishing off the antiperiodic box `c + [0, R)³`, the torus
vertex `V^R = ι A ι†` (`MeasureTheory.Lp.diracTorusVertex`) has the matrix elements

  `⟪δ_m ⊗ v, V^R (δ_n ⊗ u)⟫ = R⁻³ ⟪v, 𝓕 A (ξ_m - ξ_n) u⟫`

(`MeasureTheory.Lp.inner_single_diracTorusVertex_single`): it is the multiplication by the
periodization of `A` in the momentum basis of the antiperiodic torus, and does not depend on the
box holding the support of `A` (`MeasureTheory.Lp.diracTorusVertex_eq_of_vanishing`). With the
torus resolvent `S^R` (`MeasureTheory.Lp.diracTorusResolvent`), every diagonal sandwich
`d₁ V^R d₂` with `‖dᵢ n‖ ≤ w n`, `∑ₙ w n⁴ < ∞`, is Hilbert–Schmidt
(`MeasureTheory.Lp.isSchatten_two_diagonal_comp_diracTorusVertex_comp_diagonal`):
`‖d₁ V^R d₂‖₂² ≤ dim F R⁻⁶ ∑_{m,n} w m² ‖𝓕 A(ξ_m - ξ_n)‖² w n²`, and
`∑_{m,n} t_m a_{m-n} t_n ≤ (∑ a) (∑ t²)` (`ENNReal.tsum_tsum_mul_sub_mul_le`, by Cauchy–Schwarz).
In particular `S^R V^R S^R` is Hilbert–Schmidt
(`MeasureTheory.Lp.isSchatten_two_diracTorusSandwich`), with `w n = ‖s(ξ_n)‖`.
-/

@[expose] public section

open MeasureTheory Real Module Filter Set
open scoped FourierTransform InnerProductSpace ComplexInnerProductSpace SchwartzMap
  Topology BoundedContinuousFunction ENNReal

noncomputable section

/-- **A Young inequality on an additive group**: `∑_{m,n} t_m a_{m-n} t_n ≤ (∑ a) (∑ t²)`. -/
theorem ENNReal.tsum_tsum_mul_sub_mul_le {G : Type*} [AddCommGroup G] (t a : G → ℝ≥0∞) :
    ∑' n, ∑' m, t m * a (m - n) * t n ≤ (∑' k, a k) * ∑' n, t n ^ 2 := by
  have h1 : ∀ n, ∑' m, t m * a (m - n) * t n = ∑' k, a k * (t (k + n) * t n) := fun n ↦ by
    rw [← (Equiv.addRight n).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    ring
  simp_rw [h1]
  rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun k ↦ ?_
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  have h2 := ENNReal.tsum_mul_sq_le (fun n ↦ t (k + n)) t
  have h3 : ∑' n, t (k + n) ^ 2 = ∑' n, t n ^ 2 :=
    (Equiv.addLeft k).tsum_eq (fun n ↦ t n ^ 2)
  rw [h3, ← sq] at h2
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h2

namespace MeasureTheory.Lp

open ContinuousLinearMap EuclideanSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] {γ : Fin 3 → F →L[ℂ] F}

local notation "V3" => EuclideanSpace ℝ (Fin 3)

omit [FiniteDimensional ℂ F] in
theorem inner_boxWave_mulL_boxWave {R : ℝ} (c : Fin 3 → ℝ) (A : 𝓢(V3, F →L[ℂ] F))
    (hA : ∀ x ∉ boxIco c R, A x = 0) (m n : Fin 3 → ℤ) (v u : F) :
    ⟪boxWave R halfShift c m v, mulL 2 volume A.toBoundedContinuousFunction
        (boxWave R halfShift c n u)⟫ =
      ((boxScale (Fin 3) R ^ 2 : ℝ) : ℂ) *
        ⟪v, 𝓕 (A : V3 → F →L[ℂ] F) (shiftedFreq R halfShift m - shiftedFreq R halfShift n) u⟫ := by
  rw [L2.inner_def]
  have h1 := (memLp_boxWaveFun R halfShift c m v).coeFn_toLp
  have h2 := (memLp_boxWaveFun R halfShift c n u).coeFn_toLp
  have h3 := coeFn_mulL A.toBoundedContinuousFunction (boxWave R halfShift c n u)
  rw [integral_congr_ae (g := fun x ↦ ⟪boxWaveFun R halfShift c m v x,
    A x (boxWaveFun R halfShift c n u x)⟫) ?hae]
  case hae =>
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [hx3, boxWave, hx1, boxWave, hx2]
    rfl
  -- the integrand is the transform integrand of `⟪v, A · u⟫`
  have hpt : ∀ x, ⟪boxWaveFun R halfShift c m v x, A x (boxWaveFun R halfShift c n u x)⟫ =
      ((boxScale (Fin 3) R ^ 2 : ℝ) : ℂ) * (((Real.fourierChar
        (-⟪x, shiftedFreq R halfShift m - shiftedFreq R halfShift n⟫_ℝ) : Circle) : ℂ) *
          ⟪v, A x u⟫) := fun x ↦ by
    unfold boxWaveFun
    by_cases hx : x ∈ boxIco c R
    · rw [indicator_of_mem hx, indicator_of_mem hx, map_smul, inner_smul_left, inner_smul_right,
        map_mul, Complex.conj_ofReal, inner_sub_right, sub_eq_add_neg, neg_add, neg_neg,
        AddChar.map_add_eq_mul, Circle.coe_mul, ← Circle.coe_inv_eq_conj,
        ← AddChar.map_neg_eq_inv]
      push_cast
      ring
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, hA x hx]
      simp
  simp_rw [hpt]
  rw [integral_const_mul]
  congr 1
  set ξ := shiftedFreq R halfShift m - shiftedFreq R halfShift n
  have hint : Integrable fun x : V3 ↦ (Real.fourierChar (-⟪x, ξ⟫_ℝ) : Circle) • A x :=
    (Real.fourierIntegral_convergent_iff ξ).2 A.integrable
  rw [Real.fourier_eq, ContinuousLinearMap.integral_apply hint,
    ← integral_inner (hint.apply_continuousLinearMap u)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [Circle.smul_def, _root_.smul_apply, inner_smul_right]

theorem boxScale_sq_eq {R : ℝ} (hR : 0 < R) : boxScale (Fin 3) R ^ 2 = (R ^ 3)⁻¹ := by
  have h := boxScale_sq_mul (ι := Fin 3) hR
  rw [Fintype.card_fin] at h
  exact eq_inv_of_mul_eq_one_left h

/-- **Matrix elements of the torus vertex**:
`⟪δ_m ⊗ v, V^R (δ_n ⊗ u)⟫ = R⁻³ ⟪v, 𝓕 A (ξ_m - ξ_n) u⟫`. -/
theorem inner_single_diracTorusVertex_single {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ)
    (A : 𝓢(V3, F →L[ℂ] F)) (hA : ∀ x ∉ boxIco c R, A x = 0) (m n : Fin 3 → ℤ) (v u : F) :
    ⟪(lp.single 2 m v : lp (fun _ : Fin 3 → ℤ ↦ F) 2),
        diracTorusVertex hR c A.toBoundedContinuousFunction (lp.single 2 n u)⟫ =
      (((R ^ 3)⁻¹ : ℝ) : ℂ) *
        ⟪v, 𝓕 (A : V3 → F →L[ℂ] F) (shiftedFreq R halfShift m - shiftedFreq R halfShift n) u⟫ := by
  rw [diracTorusVertex, comp_apply, comp_apply, ← adjoint_inner_left, adjoint_boxFourier_single,
    adjoint_boxFourier_single, inner_boxWave_mulL_boxWave c A hA, boxScale_sq_eq hR]

/-- **The columns of the torus vertex**: `(V^R (δ_n ⊗ u))_m = R⁻³ 𝓕 A (ξ_m - ξ_n) u`. -/
theorem diracTorusVertex_single_apply {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ)
    (A : 𝓢(V3, F →L[ℂ] F)) (hA : ∀ x ∉ boxIco c R, A x = 0) (m n : Fin 3 → ℤ) (u : F) :
    diracTorusVertex hR c A.toBoundedContinuousFunction (lp.single 2 n u) m =
      (((R ^ 3)⁻¹ : ℝ) : ℂ) •
        𝓕 (A : V3 → F →L[ℂ] F) (shiftedFreq R halfShift m - shiftedFreq R halfShift n) u := by
  classical
  refine ext_inner_left ℂ fun v ↦ ?_
  have h := lp.inner_single_left (𝕜 := ℂ) (G := fun _ : Fin 3 → ℤ ↦ F) m v
    (diracTorusVertex hR c A.toBoundedContinuousFunction (lp.single 2 n u))
  rw [← h, inner_single_diracTorusVertex_single hR c A hA, inner_smul_right]

/-- **The torus vertex does not depend on the box**: for `A` vanishing off two boxes of side `R`,
the two vertices agree; both have the matrix elements `R⁻³ ⟪v, 𝓕 A (ξ_m - ξ_n) u⟫` of the
multiplication by the periodization `∑_z A(· + R z)` in the antiperiodic momentum basis. -/
theorem diracTorusVertex_eq_of_vanishing {R : ℝ} (hR : 0 < R) {c c' : Fin 3 → ℝ}
    (A : 𝓢(V3, F →L[ℂ] F)) (hA : ∀ x ∉ boxIco c R, A x = 0)
    (hA' : ∀ x ∉ boxIco c' R, A x = 0) :
    diracTorusVertex hR c A.toBoundedContinuousFunction =
      diracTorusVertex hR c' A.toBoundedContinuousFunction := by
  classical
  set b := lp.singleHilbertBasis (I := Fin 3 → ℤ) (stdOrthonormalBasis ℂ F)
  refine ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span) ?_
  rintro _ ⟨⟨n, j⟩, rfl⟩
  ext m
  rw [lp.singleHilbertBasis_apply, diracTorusVertex_single_apply hR c A hA,
    diracTorusVertex_single_apply hR c' A hA']

/-! ### The resolvent sandwich is Hilbert–Schmidt -/

/-- `((M² + 4π² u²)²)⁻¹ ≤ 4 (M⁻² + (4π²)⁻¹)² ((1 + v)⁴)⁻¹` for `0 ≤ v ≤ u`, `M > 0`. -/
theorem inv_sq_add_sq_le {M u v : ℝ} (hM : 0 < M) (hv : 0 ≤ v) (hvu : v ≤ u) :
    ((M ^ 2 + 4 * π ^ 2 * u ^ 2) ^ 2)⁻¹ ≤
      4 * (M⁻¹ ^ 2 + (4 * π ^ 2)⁻¹) ^ 2 * ((1 + v) ^ 4)⁻¹ := by
  have hπ := pi_pos
  set K := M⁻¹ ^ 2 + (4 * π ^ 2)⁻¹
  have hK : 1 + u ^ 2 ≤ K * (M ^ 2 + 4 * π ^ 2 * u ^ 2) := by
    have h1 : M⁻¹ ^ 2 * M ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hM.ne', one_pow]
    have h2 : (4 * π ^ 2)⁻¹ * (4 * π ^ 2 * u ^ 2) = u ^ 2 := by field_simp
    have h3 : 0 ≤ M⁻¹ ^ 2 * (4 * π ^ 2 * u ^ 2) := by positivity
    have h4 : 0 ≤ (4 * π ^ 2)⁻¹ * M ^ 2 := by positivity
    nlinarith
  have hpos : 0 < M ^ 2 + 4 * π ^ 2 * u ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← div_eq_inv_mul,
    div_le_iff₀ (by positivity)]
  have h5 : (1 + v) ^ 4 ≤ (1 + u) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  have h6 : (1 + u) ^ 2 ≤ 2 * (1 + u ^ 2) := by nlinarith [sq_nonneg (u - 1)]
  have h7 : (1 + u) ^ 4 ≤ 4 * (1 + u ^ 2) ^ 2 := by
    calc (1 + u) ^ 4 = ((1 + u) ^ 2) ^ 2 := by ring
      _ ≤ (2 * (1 + u ^ 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h6 2
      _ = 4 * (1 + u ^ 2) ^ 2 := by ring
  have h8 : (1 + u ^ 2) ^ 2 ≤ (K * (M ^ 2 + 4 * π ^ 2 * u ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hK 2
  calc (1 + v) ^ 4 ≤ 4 * (1 + u ^ 2) ^ 2 := h5.trans h7
    _ ≤ 4 * (K * (M ^ 2 + 4 * π ^ 2 * u ^ 2)) ^ 2 := by gcongr
    _ = 4 * K ^ 2 * (M ^ 2 + 4 * π ^ 2 * u ^ 2) ^ 2 := by ring

omit [FiniteDimensional ℂ F] in
/-- `∑_n ‖s(ξ_n)‖⁴ < ∞` over the antiperiodic lattice. -/
theorem tsum_ofReal_norm_diracSymbol_sq_sq_ne_top (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : 0 < M) {R : ℝ} (hR : 0 < R) :
    ∑' n : Fin 3 → ℤ,
      ENNReal.ofReal (‖diracSymbol γ M (shiftedFreq R halfShift n)‖ ^ 2) ^ 2 ≠ ⊤ := by
  have hπ := pi_pos
  set K := M⁻¹ ^ 2 + (4 * π ^ 2)⁻¹
  have hs := summable_one_add_norm_rpow (ι := Fin 3) (p := 4) (by norm_num) (1 / (2 * R))
    (inv_pos.2 hR)
  have hle : ∀ n : Fin 3 → ℤ, (‖diracSymbol γ M (shiftedFreq R halfShift n)‖ ^ 2) ^ 2 ≤
      4 * K ^ 2 * (1 + ‖fun μ ↦ 1 / (2 * R) + R⁻¹ * (n μ : ℝ)‖) ^ (-(4 : ℝ)) := by
    intro n
    have h1 := hγ.norm_diracSymbol_sq_le hM.ne' (shiftedFreq R halfShift n)
    have hcoord : (fun μ ↦ 1 / (2 * R) + R⁻¹ * (n μ : ℝ)) =
        WithLp.ofLp (shiftedFreq R halfShift n) := by
      funext μ
      simp only [shiftedFreq, halfShift]
      field_simp
      ring
    have hv : ‖fun μ ↦ 1 / (2 * R) + R⁻¹ * (n μ : ℝ)‖ ≤ ‖shiftedFreq R halfShift n‖ := by
      rw [hcoord]
      exact PiLp.norm_ofLp_le _
    have h2 := inv_sq_add_sq_le hM (norm_nonneg _) hv
    rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    calc (‖diracSymbol γ M (shiftedFreq R halfShift n)‖ ^ 2) ^ 2
        ≤ ((M ^ 2 + 4 * π ^ 2 * ‖shiftedFreq R halfShift n‖ ^ 2)⁻¹) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = ((M ^ 2 + 4 * π ^ 2 * ‖shiftedFreq R halfShift n‖ ^ 2) ^ 2)⁻¹ := by rw [inv_pow]
      _ ≤ _ := h2
  have hg := hs.mul_left (4 * K ^ 2)
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' n : Fin 3 → ℤ,
    4 * K ^ 2 * (1 + ‖fun μ ↦ 1 / (2 * R) + R⁻¹ * (n μ : ℝ)‖) ^ (-(4 : ℝ)))) ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hg]
  refine ENNReal.tsum_le_tsum fun n ↦ ?_
  rw [← ENNReal.ofReal_pow (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hle n)

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
/-- A Schwartz function is at most `C (1 + ‖ξ‖)^{-4}`. -/
theorem exists_norm_le_inv_one_add_norm_pow_four {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : 𝓢(V3, E)) :
    ∃ C, 0 ≤ C ∧ ∀ ξ, ‖f ξ‖ ≤ C * ((1 + ‖ξ‖) ^ 4)⁻¹ := by
  set C := 2 ^ 4 * ((Finset.Iic ((4 : ℕ), (0 : ℕ))).sup fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f
  refine ⟨C, by positivity, fun ξ ↦ ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (4, 0)) (k := 4) (n := 0)
    le_rfl le_rfl f ξ
  rw [norm_iteratedFDeriv_zero] at h
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact h

omit [FiniteDimensional ℂ F] in
/-- `∑_k ‖𝓕 A (k/R)‖² < ∞`. -/
theorem tsum_ofReal_norm_fourier_sq_ne_top (A : 𝓢(V3, F →L[ℂ] F)) {R : ℝ} (hR : 0 < R)
    (a : ℝ) :
    ∑' k : Fin 3 → ℤ, ENNReal.ofReal ((a * ‖𝓕 (A : V3 → F →L[ℂ] F)
      (WithLp.toLp 2 fun μ ↦ (k μ : ℝ) / R)‖) ^ 2) ≠ ⊤ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_inv_one_add_norm_pow_four (𝓕 A)
  have hs := summable_one_add_norm_rpow (ι := Fin 3) (p := 4) (by norm_num) 0 (inv_pos.2 hR)
  have hg := hs.mul_left (a ^ 2 * C ^ 2)
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' k : Fin 3 → ℤ,
    a ^ 2 * C ^ 2 * (1 + ‖fun μ ↦ 0 + R⁻¹ * (k μ : ℝ)‖) ^ (-(4 : ℝ)))) ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hg]
  refine ENNReal.tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal ?_
  set ξ : V3 := WithLp.toLp 2 fun μ ↦ (k μ : ℝ) / R
  have hcoord : (fun μ ↦ 0 + R⁻¹ * (k μ : ℝ)) = WithLp.ofLp ξ := by
    funext μ
    simp only [ξ, zero_add]
    field_simp
  have hv : ‖fun μ ↦ 0 + R⁻¹ * (k μ : ℝ)‖ ≤ ‖ξ‖ := by
    rw [hcoord]
    exact PiLp.norm_ofLp_le _
  have h1 := hC ξ
  rw [SchwartzMap.fourier_coe] at h1
  have hp : 1 ≤ (1 + ‖ξ‖) ^ 4 := one_le_pow₀ (by linarith [norm_nonneg ξ])
  have h2 : ((1 + ‖ξ‖) ^ 4)⁻¹ ≤ ((1 + ‖fun μ ↦ 0 + R⁻¹ * (k μ : ℝ)‖) ^ 4)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 4)
  have h3 : ((1 + ‖ξ‖) ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, mul_pow]
  calc a ^ 2 * ‖𝓕 (A : V3 → F →L[ℂ] F) ξ‖ ^ 2
      ≤ a ^ 2 * (C * ((1 + ‖ξ‖) ^ 4)⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) (sq_nonneg a)
    _ = a ^ 2 * C ^ 2 * (((1 + ‖ξ‖) ^ 4)⁻¹ * ((1 + ‖ξ‖) ^ 4)⁻¹) := by ring
    _ ≤ a ^ 2 * C ^ 2 * (1 * ((1 + ‖fun μ ↦ 0 + R⁻¹ * (k μ : ℝ)‖) ^ 4)⁻¹) := by
        gcongr
    _ = _ := by ring

/-- **A diagonal sandwich of the torus vertex is Hilbert–Schmidt** on `ℓ²(ℤ³; F)`: for diagonal
multipliers `d₁`, `d₂` with `‖dᵢ n‖ ≤ w n` and `∑ₙ w n⁴ < ∞`,
`‖d₁ V^R d₂‖₂² ≤ dim F (∑_k R⁻⁶ ‖𝓕 A (k/R)‖²) ∑ₙ w n⁴`. -/
theorem isSchatten_two_diagonal_comp_diracTorusVertex_comp_diagonal {R : ℝ} (hR : 0 < R)
    (c : Fin 3 → ℝ) (A : 𝓢(V3, F →L[ℂ] F)) (hA : ∀ x ∉ boxIco c R, A x = 0)
    (d₁ d₂ : (Fin 3 → ℤ) → F →L[ℂ] F) {C₁ C₂ : ℝ} (hd₁ : ∀ n, ‖d₁ n‖ ≤ C₁)
    (hd₂ : ∀ n, ‖d₂ n‖ ≤ C₂) (w : (Fin 3 → ℤ) → ℝ) (hw₁ : ∀ n, ‖d₁ n‖ ≤ w n)
    (hw₂ : ∀ n, ‖d₂ n‖ ≤ w n) (hw : ∑' n, ENNReal.ofReal (w n ^ 2) ^ 2 ≠ ⊤) :
    (lp.diagonal d₁ hd₁ ∘L diracTorusVertex hR c A.toBoundedContinuousFunction ∘L
      lp.diagonal d₂ hd₂).IsSchatten 2 := by
  classical
  set e := stdOrthonormalBasis ℂ F
  set b := lp.singleHilbertBasis (I := Fin 3 → ℤ) e
  rw [isSchatten_two_iff b]
  set W := lp.diagonal d₁ hd₁ ∘L diracTorusVertex hR c A.toBoundedContinuousFunction ∘L
    lp.diagonal d₂ hd₂
  set T : (Fin 3 → ℤ) → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (w n ^ 2)
  set a : (Fin 3 → ℤ) → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (((R ^ 3)⁻¹ *
    ‖𝓕 (A : V3 → F →L[ℂ] F) (WithLp.toLp 2 fun μ ↦ (k μ : ℝ) / R)‖) ^ 2)
  have hcol : ∀ n j m, ‖W (b (n, j)) m‖ₑ ^ 2 ≤ T m * a (m - n) * T n := by
    intro n j m
    rw [lp.singleHilbertBasis_apply]
    simp only [W, comp_apply]
    rw [lp.diagonal_single, lp.diagonal_apply, diracTorusVertex_single_apply hR c A hA,
      shiftedFreq_sub]
    set X := 𝓕 (A : V3 → F →L[ℂ] F) (WithLp.toLp 2 fun μ ↦ ((m - n) μ : ℝ) / R)
    have he : ‖e j‖ = 1 := e.orthonormal.1 j
    have hw0 : ∀ k, 0 ≤ w k := fun k ↦ (norm_nonneg _).trans (hw₁ k)
    have hb : ‖d₁ m ((((R ^ 3)⁻¹ : ℝ) : ℂ) • X (d₂ n (e j)))‖ ≤
        w m * (((R ^ 3)⁻¹ * ‖X‖) * w n) := by
      refine ((d₁ m).le_opNorm _).trans (mul_le_mul (hw₁ m) ?_ (norm_nonneg _) (hw0 m))
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (X.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact ((d₂ n).le_opNorm _).trans (by rw [he, mul_one]; exact hw₂ n)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    simp only [T, a, Pi.sub_apply]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖d₁ m ((((R ^ 3)⁻¹ : ℝ) : ℂ) • X (d₂ n (e j)))‖ ^ 2
        ≤ (w m * (((R ^ 3)⁻¹ * ‖X‖) * w n)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = w m ^ 2 * ((R ^ 3)⁻¹ * ‖X‖) ^ 2 * w n ^ 2 := by ring
  have hfin : (∑' k, a k) * ∑' n, T n ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top (tsum_ofReal_norm_fourier_sq_ne_top A hR _) hw
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (finrank ℂ F)) hfin) ?_
  calc ∑' p, ‖W (b p)‖ₑ ^ 2 = ∑' n, ∑' j, ∑' m, ‖W (b (n, j)) m‖ₑ ^ 2 := by
        rw [ENNReal.tsum_prod']
        simp_rw [lp.enorm_sq_eq_tsum]
    _ ≤ ∑' n, ∑' _j : Fin (finrank ℂ F), ∑' m, T m * a (m - n) * T n :=
        ENNReal.tsum_le_tsum fun n ↦ ENNReal.tsum_le_tsum fun j ↦
          ENNReal.tsum_le_tsum fun m ↦ hcol n j m
    _ = finrank ℂ F * ∑' n, ∑' m, T m * a (m - n) * T n := by
        simp_rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [ENNReal.tsum_mul_left]
    _ ≤ finrank ℂ F * ((∑' k, a k) * ∑' n, T n ^ 2) :=
        mul_le_mul_of_nonneg_left (ENNReal.tsum_tsum_mul_sub_mul_le T a) zero_le

/-- **The resolvent sandwich `S^R V^R S^R` is Hilbert–Schmidt** on `ℓ²(ℤ³; F)`. -/
theorem isSchatten_two_diracTorusSandwich (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M)
    {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ) (A : 𝓢(V3, F →L[ℂ] F))
    (hA : ∀ x ∉ boxIco c R, A x = 0) :
    (diracTorusResolvent hγ hM R ∘L diracTorusVertex hR c A.toBoundedContinuousFunction ∘L
      diracTorusResolvent hγ hM R).IsSchatten 2 :=
  isSchatten_two_diagonal_comp_diracTorusVertex_comp_diagonal hR c A hA _ _ _ _
    (fun n ↦ ‖diracSymbol γ M (shiftedFreq R halfShift n)‖) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (tsum_ofReal_norm_diracSymbol_sq_sq_ne_top hγ hM hR)

end MeasureTheory.Lp
