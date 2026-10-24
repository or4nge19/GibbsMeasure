/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlabChamberThickFold
public import GibbsMeasure.Model.AbelianGauge.ZeroFluxConfiguration

/-!
# The fold inequality for thick slab insertions with bosonic coefficients

The insertion of a thick slab may depend on the photon data of the slab (`SlabData`: its slices,
temporal phases and electric fields): `X D = ∑_S X_S(D) ψ^S` with coefficients `X_S(D)` in the
basis monomials `ψ^S` of the Grassmann algebra of the thick slab, for instance a product of cell
fields `f(F) G` with a bosonic factor `f` of the field strength. The symmetric thick slab
integrand is linear in the insertion (`thickSymIntegrand_eq_sum_repr`), so for measurable bounded
coefficients it has measurable entries and is Gaussian dominated, and the slab operator is
Hilbert–Schmidt (`measurable_thickSymIntegrand_of_repr`,
`lintegral_slabAbsKernel_thickSymIntegrand_sq_ne_top_of_repr`). The same holds for the class of
[LP] `eq:slab-integrand-growth`, coefficients of growth `C e^{(1/2 - ε) ∑ F²}`, `ε > 0`, in the
field strength of the open slab (polynomials in it): the Maxwell weights absorb the growth into
the Gaussians `e^{-ε F²}` (`slabInteriorFieldSq`, `exp_mul_slabInteriorFieldSq_mul_le`,
`lintegral_slabAbsKernel_thickSymIntegrand_sq_ne_top_of_growth`). The slab Hölder inequality is
then the **fold inequality with bosonic coefficients**
(`norm_chamberFunctional_thick_pow_le_prod_fold_of_growth`, bounded coefficients
`norm_chamberFunctional_thick_pow_le_prod_fold_of_repr`, [LP] `eq:slab-fold-holder`):

`|Z_𝕋[X]|^{2N+2} ≤ ∏ᵢ |Z_𝕋[fold_i X]|`,

the fold of the thick slab `i` carrying `X i` on the odd thick slabs and `D ↦ Θ X_i(Θ D)` on the
even ones, `Θ D = reflectSlabData D` the reflected photon data (`foldInsertion`).

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §4 `eq:slab-kernel-bound`, `eq:slab-integrand-growth`, `eq:slab-trace`, Proposition
  `prop:slab-fold-holder`.
-/

@[expose] public section

open Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra MeasureTheory
open scoped ENNReal

namespace AbelianGauge

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y]
  [Fintype T] [Fintype Y] {n : ℕ} (τ : T) (e' : Fin n → Y) {r : ℝ} {s : Type*} [Fintype s]
  [DecidableEq s] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] {L : ℕ}

omit [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y] [Fintype T] [Fintype Y]
  [DecidableEq s] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The thick slab fermion matrix is linear in the insertion.** -/
theorem thickSlabMatrix_mul_sum_smul {κ : Type*} [Fintype κ] [LinearOrder κ] {H : ℕ} {ι : Type*}
    (t : Finset ι) (y : ExteriorAlgebra ℂ ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2 → ℂ)) (c : ι → ℂ)
    (Z : ι → ExteriorAlgebra ℂ ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2 → ℂ)) :
    thickSlabMatrix (y * ∑ a ∈ t, c a • Z a) = ∑ a ∈ t, c a • thickSlabMatrix (y * Z a) := by
  ext I I'
  simp only [thickSlabMatrix_apply, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The symmetric thick slab integrand in the basis monomials of the insertion**:
`G♯[X](D) = ∑_S X_S(D) G♯[ψ^S](D)`. -/
theorem thickSymIntegrand_eq_sum_repr (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (X : SlabData e' r L →
      ExteriorAlgebra ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ))
    (D : SlabData e' r L) :
    thickSymIntegrand τ e' s γ w ρ M ev bgs X D =
      ∑ S, (Pi.basisFun ℂ _).ExteriorAlgebra.repr (X D) S •
        thickSymIntegrand τ e' s γ w ρ M ev bgs
          (fun _ ↦ (Pi.basisFun ℂ _).ExteriorAlgebra S) D := by
  have hX := ((Pi.basisFun ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2)).ExteriorAlgebra
    ).sum_repr (X D)
  simp only [thickSymIntegrand]
  conv_lhs => rw [← hX, thickSlabMatrix_mul_sum_smul]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [smul_comm]

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **Measurable coefficients give a measurable symmetric thick slab integrand.** -/
theorem measurable_thickSymIntegrand_of_repr (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    {X : SlabData e' r L →
      ExteriorAlgebra ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ)}
    (hX : ∀ S, Measurable fun D ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (X D) S)
    (I I' : Finset (SlabIndex s n Y ×ₗ Fin 2)) :
    Measurable fun D : SlabData e' r L ↦ thickSymIntegrand τ e' s γ w ρ M ev bgs X D I I' := by
  have h : (fun D ↦ thickSymIntegrand τ e' s γ w ρ M ev bgs X D I I') = fun D ↦
      ∑ S, (Pi.basisFun ℂ _).ExteriorAlgebra.repr (X D) S * thickSymIntegrand τ e' s γ w ρ M ev
        bgs (fun _ ↦ (Pi.basisFun ℂ _).ExteriorAlgebra S) D I I' := funext fun D ↦ by
    rw [thickSymIntegrand_eq_sum_repr, Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul]
  rw [h]
  exact Finset.measurable_sum _ fun S _ ↦ (hX S).mul
    (measurable_thickSymIntegrand_const τ e' γ w ρ M ev bgs _ I I')

/-! ### Insertions of quadratic exponential growth -/

variable {e'} in
/-- **The quadratic form of the interior field strength of a slab**: `∑ₗ ‖F(yₗ)‖² + ∑ₗ ‖F^el_l‖²`
over its interior slices and its electric fields, the plaquettes `𝓑²(c, c')` of the open slab. -/
noncomputable def slabInteriorFieldSq (D : SlabData e' r L) : ℝ :=
  ∑ l : Fin L, ∑ q, fieldStrength e' r 1 (D.1 l.succ.castSucc) q ^ 2 + ∑ l, ∑ b, D.2.2 l b ^ 2

omit [DecidableEq Y] in
/-- **The Maxwell weights of the symmetric thick slab integrand absorb a growth
`e^{(1/2 - ε) ∑ F²}` of the interior field strength** into the Gaussians `e^{-ε‖F(yₗ)‖²}` of the
interior slices and `e^{-ε‖F^el_l‖²}` of the steps; the weight `e^{-‖F‖²/4}` of the upper mirror
is at most one. -/
theorem exp_mul_slabInteriorFieldSq_mul_le (ε : ℝ) (D : SlabData e' r L) :
    Real.exp ((1 / 2 - ε) * slabInteriorFieldSq D) *
        (Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 (Fin.last (L + 1))) q ^ 2) / 4) *
          Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 0) q ^ 2) / 4) *
          (∏ m : Fin L, Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 m.succ.castSucc) q ^ 2) / 2)) *
          ∏ l : Fin (L + 1), Real.exp (-(∑ b, D.2.2 l b ^ 2) / 2)) ≤
      Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 0) q ^ 2) / 4) *
        (∏ m : Fin L, Real.exp (-(ε * ∑ q, fieldStrength e' r 1 (D.1 m.succ.castSucc) q ^ 2))) *
        ∏ l : Fin (L + 1), Real.exp (-(ε * ∑ b, D.2.2 l b ^ 2)) := by
  set a : Fin (L + 2) → ℝ := fun m ↦ ∑ q, fieldStrength e' r 1 (D.1 m) q ^ 2 with ha
  set b : Fin (L + 1) → ℝ := fun l ↦ ∑ q, D.2.2 l q ^ 2 with hb
  have hlast : 0 ≤ a (Fin.last (L + 1)) := Finset.sum_nonneg fun q _ ↦ sq_nonneg _
  change Real.exp ((1 / 2 - ε) * (∑ l : Fin L, a l.succ.castSucc + ∑ l, b l)) *
      (Real.exp (-a (Fin.last (L + 1)) / 4) * Real.exp (-a 0 / 4) *
        (∏ m : Fin L, Real.exp (-a m.succ.castSucc / 2)) * ∏ l, Real.exp (-b l / 2)) ≤
      Real.exp (-a 0 / 4) * (∏ m : Fin L, Real.exp (-(ε * a m.succ.castSucc))) *
        ∏ l, Real.exp (-(ε * b l))
  simp only [← Real.exp_sum, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : ∑ m : Fin L, -a m.succ.castSucc / 2 = -(∑ m : Fin L, a m.succ.castSucc) / 2 := by
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    simp only [neg_div]
  have h2 : ∑ l, -b l / 2 = -(∑ l, b l) / 2 := by
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    simp only [neg_div]
  rw [h1, h2, Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **Coefficients of quadratic exponential growth give a Hilbert–Schmidt symmetric thick slab
operator** ([LP] `eq:slab-integrand-growth`): if `|X_S(D)| ≤ C e^{(1/2 - ε) ∑ F²}`, `ε > 0`, the
sum over the plaquettes of the open slab (`slabInteriorFieldSq`; polynomials in its field
strength), the Maxwell weights of the slab absorb the growth
(`exp_mul_slabInteriorFieldSq_mul_le`) and the remaining Gaussians are integrable over all flux
sectors (`lintegral_exp_neg_mul_sum_sq_fieldStrength_le`, `fibreDensity_gaussWeight_le`). -/
theorem lintegral_slabAbsKernel_thickSymIntegrand_sq_ne_top_of_growth (hr : 0 < r)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ)
    (bgs : CubicalCell Y (Fin n) 1 → Circle)
    {X : SlabData e' r L →
      ExteriorAlgebra ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ)} {C ε : ℝ}
    (hε : 0 < ε)
    (hXg : ∀ D S, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (X D) S‖ ≤
      C * Real.exp ((1 / 2 - ε) * slabInteriorFieldSq D))
    [MeasurableSpace (Finset (SlabIndex s n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex s n Y ×ₗ Fin 2))] :
    ∫⁻ p, slabAbsKernel (thickSymIntegrand τ e' s γ w ρ M ev bgs X) p ^ 2
      ∂((sliceMeasure e' r 1 (Finset (SlabIndex s n Y ×ₗ Fin 2))).prod
        (sliceMeasure e' r 1 (Finset (SlabIndex s n Y ×ₗ Fin 2)))) ≠ ⊤ := by
  classical
  choose K hK using fun S : Finset ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2) ↦
    exists_norm_thickSymMatrix_le τ e' (r := r) hr γ w ρ M ev
      ((Pi.basisFun ℂ _).ExteriorAlgebra S)
  have hK0 (S : Finset ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2)) : 0 ≤ K S :=
    (norm_nonneg _).trans (hK S (fun _ _ ↦ 1, fun _ _ ↦ 0) ∅ ∅)
  have hC0 : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hXg (fun _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0) ∅)
    exact (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 h
  set ω : Configuration e' r 1 → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 x q ^ 2) / 4)) with hω
  set g : Configuration e' r 1 → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (Real.exp (-(ε * ∑ q, fieldStrength e' r 1 x q ^ 2))) with hg
  set h : (CubicalCell Y (Fin n) 1 → ℝ) → ℝ≥0∞ := fun v ↦
    ENNReal.ofReal (Real.exp (-(ε * ∑ b, v b ^ 2))) with hh
  have hhg : h = gaussWeight (fun _ ↦ ε) := funext fun v ↦ by
    simp only [hh, gaussWeight, Finset.mul_sum]
  have hωm : Measurable ω := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((Finset.measurable_sum _ fun q _ ↦
      ((measurable_pi_apply q).comp measurable_fieldStrength).pow_const 2).neg.div_const 4))
  have hωi : ∫⁻ x, ω x ^ 2 ≠ ⊤ := by
    have hsq (x : Configuration e' r 1) : ω x ^ 2 =
        ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 x q ^ 2) / 2)) := by
      simp only [hω]
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    simp only [hsq]
    have := lintegral_exp_neg_sum_sq_fieldStrength_add_lt_top (e := e') (k := 1) hr 0
    simp only [Pi.zero_apply, add_zero] at this
    exact this.ne
  have hgm : Measurable g :=
    ENNReal.measurable_ofReal.comp (measurable_exp_neg_mul_sum_sq_fieldStrength ε)
  have hgi : ∫⁻ x, g x ≠ ⊤ := ((lintegral_exp_neg_mul_sum_sq_fieldStrength_le hε hr).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))).ne
  have hle (D : SlabData e' r L) (I' I : Finset (SlabIndex s n Y ×ₗ Fin 2)) :
      ‖thickSymIntegrand τ e' s γ w ρ M ev bgs X D I' I‖ₑ ≤
        (∑ S, ENNReal.ofReal C * ENNReal.ofReal (K S)) * ω (D.1 0) *
          (∏ l : Fin L, g (D.1 l.succ.castSucc)) * ∏ l : Fin (L + 1), h (D.2.2 l) := by
    rw [thickSymIntegrand_eq_sum_repr, Matrix.sum_apply]
    refine (enorm_sum_le _ _).trans ?_
    simp only [Finset.sum_mul]
    refine Finset.sum_le_sum fun S _ ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, enorm_mul, thickSymIntegrand_const_apply,
      Matrix.smul_apply, smul_eq_mul, enorm_mul, enorm_complex_ofReal,
      abs_of_nonneg (by positivity)]
    have h1 : ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (X D) S‖ₑ ≤
        ENNReal.ofReal (C * Real.exp ((1 / 2 - ε) * slabInteriorFieldSq D)) := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hXg D S)
    have h2 : ‖thickSymMatrix τ e' s γ w ρ M ev ((Pi.basisFun ℂ _).ExteriorAlgebra S)
        (fun m ↦ bgs * linkField (D.1 m), D.2.1) I' I‖ₑ ≤ ENNReal.ofReal (K S) := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hK S _ _ _)
    refine (mul_le_mul' h1 (mul_le_mul' le_rfl h2)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    calc ENNReal.ofReal (C * Real.exp ((1 / 2 - ε) * slabInteriorFieldSq D) *
          ((Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 (Fin.last (L + 1))) q ^ 2) / 4) *
            Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 0) q ^ 2) / 4) *
            (∏ m : Fin L,
              Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 m.succ.castSucc) q ^ 2) / 2)) *
            ∏ l : Fin (L + 1), Real.exp (-(∑ b, D.2.2 l b ^ 2) / 2)) * K S))
        = ENNReal.ofReal (C * K S * (Real.exp ((1 / 2 - ε) * slabInteriorFieldSq D) *
          (Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 (Fin.last (L + 1))) q ^ 2) / 4) *
            Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 0) q ^ 2) / 4) *
            (∏ m : Fin L,
              Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 m.succ.castSucc) q ^ 2) / 2)) *
            ∏ l : Fin (L + 1), Real.exp (-(∑ b, D.2.2 l b ^ 2) / 2)))) := by
          congr 1
          ring
      _ ≤ ENNReal.ofReal (C * K S *
          (Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 0) q ^ 2) / 4) *
            (∏ m : Fin L, Real.exp (-(ε *
              ∑ q, fieldStrength e' r 1 (D.1 m.succ.castSucc) q ^ 2))) *
            ∏ l : Fin (L + 1), Real.exp (-(ε * ∑ b, D.2.2 l b ^ 2)))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (exp_mul_slabInteriorFieldSq_mul_le e' ε D) (mul_nonneg hC0 (hK0 S)))
      _ = ENNReal.ofReal C * ENNReal.ofReal (K S) * ω (D.1 0) *
          (∏ l : Fin L, g (D.1 l.succ.castSucc)) * ∏ l : Fin (L + 1), h (D.2.2 l) := by
          rw [ENNReal.ofReal_mul (mul_nonneg hC0 (hK0 S)), ENNReal.ofReal_mul hC0,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le,
            ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
          simp only [hω, hg, hh, mul_assoc]
  have hhm : Measurable h := by
    rw [hhg]
    exact measurable_gaussWeight _
  have hA (c : Configuration e' r 1) : fibreDensity e' r 1 h c ≤
      ENNReal.ofReal (2 + √(Real.pi / ε) / r) ^ Fintype.card (CubicalCell Y (Fin n) 1) := by
    rw [hhg]
    exact fibreDensity_gaussWeight_le hr hε (fun _ ↦ le_rfl) c
  have hhi : ∫⁻ v, h v ≠ ⊤ := by
    rw [hhg]
    exact (lintegral_gaussWeight_lt_top fun _ ↦ hε).ne
  exact lintegral_slabAbsKernel_sq_ne_top_of_le_steps hr
    (ENNReal.sum_ne_top.2 fun S _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top) hωm hωi hgm hgi hhm
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hA hhi hle

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **Bounded measurable coefficients give a Hilbert–Schmidt symmetric thick slab operator.** -/
theorem lintegral_slabAbsKernel_thickSymIntegrand_sq_ne_top_of_repr (hr : 0 < r)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ)
    (bgs : CubicalCell Y (Fin n) 1 → Circle)
    {X : SlabData e' r L →
      ExteriorAlgebra ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ)} {C : ℝ}
    (hXb : ∀ D S, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (X D) S‖ ≤ C)
    [MeasurableSpace (Finset (SlabIndex s n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex s n Y ×ₗ Fin 2))] :
    ∫⁻ p, slabAbsKernel (thickSymIntegrand τ e' s γ w ρ M ev bgs X) p ^ 2
      ∂((sliceMeasure e' r 1 (Finset (SlabIndex s n Y ×ₗ Fin 2))).prod
        (sliceMeasure e' r 1 (Finset (SlabIndex s n Y ×ₗ Fin 2)))) ≠ ⊤ :=
  lintegral_slabAbsKernel_thickSymIntegrand_sq_ne_top_of_growth τ e' hr γ w ρ M ev bgs
    (ε := 1 / 2) (by norm_num) fun D S ↦ by simpa using hXb D S

variable (s) in
/-- **The fold of the thick slab `i`** with insertions depending on the photon data: `X i` on the
odd thick slabs, `D ↦ Θ X_i(Θ D)` on the even ones. -/
noncomputable def foldInsertion {N : ℕ}
    (X : Fin (2 * N + 2) → SlabData e' r L →
      ExteriorAlgebra ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ))
    (i J : Fin (2 * N + 2)) (D : SlabData e' r L) :
    ExteriorAlgebra ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ) :=
  if (J : ℕ) % 2 = 0 then thickReflect (X i (reflectSlabData D)) else X i D

/-- **The fold inequality of the chamber functional for thick slab insertions with bosonic
coefficients** ([LP] `eq:slab-fold-holder`, the time direction): with `k + 2 = (2N + 2)(L + 1)`
slabs of one step grouped into `2N + 2` thick slabs of `L + 1` steps, and even insertions
`X J (D)` of the thick slabs depending on their photon data `D`, with measurable coefficients of
growth at most `C e^{(1/2 - ε) ∑ F²}`, `ε > 0`, in the field strength of the open slab ([LP]
`eq:slab-integrand-growth`), not involving their lowest half-slabs,

`|Z_𝕋[X]|^{2N+2} ≤ ∏ᵢ |Z_𝕋[fold_i X]|`

(`foldInsertion`: the reflected photon data on the even thick slabs). -/
theorem norm_chamberFunctional_thick_pow_le_prod_fold_of_growth (hr : 0 < r) {k N : ℕ}
    (hk : k + 2 = (2 * N + 2) * (L + 1)) (e : Fin (k + 2) ≃ T)
    (he : ∀ i, e (finRotate (k + 2) i) + τ = e i) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (X : Fin (2 * N + 2) → SlabData e' r L →
      ExteriorAlgebra ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ))
    (hX : ∀ J D, X J D ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ)))
    (hXs : ∀ J D, ExteriorAlgebra.map (pairMap (lastSign ℂ (SlabIndex s n Y) (2 * L))
      (lastSign ℂ (SlabIndex s n Y) (2 * L))) (X J D) = X J D)
    (hXm : ∀ J S, Measurable fun D ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (X J D) S)
    (hXg : ∀ J, ∃ C ε : ℝ, 0 < ε ∧ ∀ D S, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (X J D) S‖ ≤
      C * Real.exp ((1 / 2 - ε) * slabInteriorFieldSq D))
    [MeasurableSpace (Finset (SlabIndex s n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex s n Y ×ₗ Fin 2))] :
    ‖chamberFunctional (timeHom τ e') γ w ρ M (slabBackground bgs (e (Fin.last (k + 1)))) r
      (fun c ↦ (List.ofFn fun J ↦ ExteriorAlgebra.map
        (thickSlabEmb τ e ev (two_mul_add_eq_of_eq hk) J)
          (X J (restrictSlab τ e' r (thickTimes hk e) J (sliceData τ e' r
            (configurationCongr r 1 (fun_timeHom_single τ e') c))))).prod)‖ ^ (2 * (N + 1)) ≤
      ∏ i, ‖chamberFunctional (timeHom τ e') γ w ρ M (slabBackground bgs (e (Fin.last (k + 1)))) r
        (fun c ↦ (List.ofFn fun J ↦ ExteriorAlgebra.map
          (thickSlabEmb τ e ev (two_mul_add_eq_of_eq hk) J)
            (foldInsertion e' s X i J (restrictSlab τ e' r (thickTimes hk e) J (sliceData τ e' r
              (configurationCongr r 1 (fun_timeHom_single τ e') c))))).prod)‖ := by
  have hodd : ((Fin.last (2 * N + 1) : Fin (2 * N + 2)) : ℕ) % 2 ≠ 0 := by
    rw [Fin.val_last]
    omega
  have hfe (i J : Fin (2 * N + 2)) (D : SlabData e' r L) :
      foldInsertion e' s X i J D ∈ CliffordAlgebra.even
        (0 : QuadraticForm ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ)) := by
    unfold foldInsertion
    split_ifs
    exacts [thickReflect_mem_even (hX i _), hX i D]
  have hfs (i : Fin (2 * N + 2)) (D : SlabData e' r L) :
      ExteriorAlgebra.map (pairMap (lastSign ℂ (SlabIndex s n Y) (2 * L))
        (lastSign ℂ (SlabIndex s n Y) (2 * L))) (foldInsertion e' s X i (Fin.last (2 * N + 1)) D) =
        foldInsertion e' s X i (Fin.last (2 * N + 1)) D := by
    unfold foldInsertion
    rw [ite_eq_right hodd]
    exact hXs i D
  rw [chamberFunctional_thick_eq_integral_trace_sym τ e' (K := 2 * N) hk e he hγ hγγ hγ0 hev hw0
    hρ M bgs X hX fun D ↦ hXs _ D]
  refine (norm_integral_trace_pow_le_prod_fold (τ := τ) hr (e := thickTimes hk e)
    (thickTimes_castSucc_add τ hk he) (thickTimes_last_add τ hk he)
    (G := fun J ↦ thickSymIntegrand τ e' s γ w ρ M ev bgs (X J))
    (fun J ↦ measurable_thickSymIntegrand_of_repr τ e' γ w ρ M ev bgs (hXm J))
    (fun J ↦ lintegral_slabAbsKernel_thickSymIntegrand_sq_ne_top_of_growth τ e' hr γ w ρ M ev bgs
      (hXg J).choose_spec.choose_spec.1 (hXg J).choose_spec.choose_spec.2)).trans
    (le_of_eq (Finset.prod_congr rfl fun i _ ↦ ?_))
  rw [chamberFunctional_thick_eq_integral_trace_sym τ e' (K := 2 * N) hk e he hγ hγγ hγ0 hev hw0
    hρ M bgs (foldInsertion e' s X i) (hfe i) (hfs i)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  refine congrArg trace (congrArg List.prod (List.ofFn_inj.2 (funext fun J ↦ ?_)))
  by_cases hJ : (J : ℕ) % 2 = 0
  · have h : foldInsertion e' s X i J = fun D ↦ thickReflect (X i (reflectSlabData D)) :=
      funext fun D ↦ by simp [foldInsertion, hJ]
    simp only [foldIntegrand, hJ, ↓reduceIte, h]
    rw [reflectIntegrand_thickSymIntegrand]
  · have h : foldInsertion e' s X i J = X i := funext fun D ↦ by simp [foldInsertion, hJ]
    simp only [foldIntegrand, hJ, ↓reduceIte, h]

/-- **The fold inequality for thick slab insertions with bounded bosonic coefficients**
(`norm_chamberFunctional_thick_pow_le_prod_fold_of_growth` with `ε = 1/2`). -/
theorem norm_chamberFunctional_thick_pow_le_prod_fold_of_repr (hr : 0 < r) {k N : ℕ}
    (hk : k + 2 = (2 * N + 2) * (L + 1)) (e : Fin (k + 2) ≃ T)
    (he : ∀ i, e (finRotate (k + 2) i) + τ = e i) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (X : Fin (2 * N + 2) → SlabData e' r L →
      ExteriorAlgebra ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ))
    (hX : ∀ J D, X J D ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ)))
    (hXs : ∀ J D, ExteriorAlgebra.map (pairMap (lastSign ℂ (SlabIndex s n Y) (2 * L))
      (lastSign ℂ (SlabIndex s n Y) (2 * L))) (X J D) = X J D)
    (hXm : ∀ J S, Measurable fun D ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (X J D) S)
    (hXb : ∀ J, ∃ C, ∀ D S, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (X J D) S‖ ≤ C)
    [MeasurableSpace (Finset (SlabIndex s n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex s n Y ×ₗ Fin 2))] :
    ‖chamberFunctional (timeHom τ e') γ w ρ M (slabBackground bgs (e (Fin.last (k + 1)))) r
      (fun c ↦ (List.ofFn fun J ↦ ExteriorAlgebra.map
        (thickSlabEmb τ e ev (two_mul_add_eq_of_eq hk) J)
          (X J (restrictSlab τ e' r (thickTimes hk e) J (sliceData τ e' r
            (configurationCongr r 1 (fun_timeHom_single τ e') c))))).prod)‖ ^ (2 * (N + 1)) ≤
      ∏ i, ‖chamberFunctional (timeHom τ e') γ w ρ M (slabBackground bgs (e (Fin.last (k + 1)))) r
        (fun c ↦ (List.ofFn fun J ↦ ExteriorAlgebra.map
          (thickSlabEmb τ e ev (two_mul_add_eq_of_eq hk) J)
            (foldInsertion e' s X i J (restrictSlab τ e' r (thickTimes hk e) J (sliceData τ e' r
              (configurationCongr r 1 (fun_timeHom_single τ e') c))))).prod)‖ :=
  norm_chamberFunctional_thick_pow_le_prod_fold_of_growth τ e' hr hk e he hγ hγγ hγ0 hev hw0 hρ M
    bgs X hX hXs hXm fun J ↦ ⟨(hXb J).choose, 1 / 2, by norm_num, fun D S ↦ by
      simpa using (hXb J).choose_spec D S⟩

end AbelianGauge
