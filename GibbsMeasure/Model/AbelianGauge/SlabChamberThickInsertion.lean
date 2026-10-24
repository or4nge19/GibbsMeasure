/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlabChamberThickFold

/-!
# The fold inequality for thick slab insertions with bosonic coefficients

The insertion of a thick slab may depend on the photon data of the slab (`SlabData`: its slices,
temporal phases and electric fields): `X D = ∑_S X_S(D) ψ^S` with coefficients `X_S(D)` in the
basis monomials `ψ^S` of the Grassmann algebra of the thick slab, for instance a product of cell
fields `f(F) G` with a bosonic factor `f` of the field strength. The symmetric thick slab
integrand is linear in the insertion (`thickSymIntegrand_eq_sum_repr`), so for measurable bounded
coefficients it has measurable entries and is Gaussian dominated, and the slab operator is
Hilbert–Schmidt (`measurable_thickSymIntegrand_of_repr`,
`lintegral_slabAbsKernel_thickSymIntegrand_sq_ne_top_of_repr`). The slab Hölder inequality is
then the **fold inequality with bosonic coefficients**
(`norm_chamberFunctional_thick_pow_le_prod_fold_of_repr`, [LP] `eq:slab-fold-holder`):

`|Z_𝕋[X]|^{2N+2} ≤ ∏ᵢ |Z_𝕋[fold_i X]|`,

the fold of the thick slab `i` carrying `X i` on the odd thick slabs and `D ↦ Θ X_i(Θ D)` on the
even ones, `Θ D = reflectSlabData D` the reflected photon data (`foldInsertion`).

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §4 `eq:slab-kernel-bound`, `eq:slab-trace`, Proposition `prop:slab-fold-holder`.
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
        (sliceMeasure e' r 1 (Finset (SlabIndex s n Y ×ₗ Fin 2)))) ≠ ⊤ := by
  classical
  choose K hK using fun S : Finset ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2) ↦
    exists_norm_thickSymMatrix_le τ e' (r := r) hr γ w ρ M ev
      ((Pi.basisFun ℂ _).ExteriorAlgebra S)
  have hmeas (c : ℝ) : Measurable fun x : Configuration e' r 1 ↦
      ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 x q ^ 2) / c)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((Finset.measurable_sum _
      fun q _ ↦ ((measurable_pi_apply q).comp measurable_fieldStrength).pow_const 2).neg.div_const
        c))
  have hint : ∫⁻ x : Configuration e' r 1,
      ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 x q ^ 2) / 2)) ≠ ⊤ := by
    have := lintegral_exp_neg_sum_sq_fieldStrength_add_lt_top (e := e') (k := 1) hr 0
    simp only [Pi.zero_apply, add_zero] at this
    exact this.ne
  have hsq (x : Configuration e' r 1) :
      ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 x q ^ 2) / 4)) ^ 2 =
        ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 x q ^ 2) / 2)) := by
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2
    ring
  have hle (D : SlabData e' r L) (I' I : Finset (SlabIndex s n Y ×ₗ Fin 2)) :
      ‖thickSymIntegrand τ e' s γ w ρ M ev bgs X D I' I‖ₑ ≤
        (∑ S, ENNReal.ofReal C * ENNReal.ofReal (K S)) *
          ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 0) q ^ 2) / 4)) *
          (∏ m : Fin L, ENNReal.ofReal (Real.exp
            (-(∑ q, fieldStrength e' r 1 (D.1 m.succ.castSucc) q ^ 2) / 2))) *
          ∏ l : Fin (L + 1), ENNReal.ofReal (Real.exp (-(∑ b, D.2.2 l b ^ 2) / 2)) := by
    rw [thickSymIntegrand_eq_sum_repr, Matrix.sum_apply]
    refine (enorm_sum_le _ _).trans ?_
    simp only [Finset.sum_mul]
    refine Finset.sum_le_sum fun S _ ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, enorm_mul]
    have h1 : ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (X D) S‖ₑ ≤ ENNReal.ofReal C := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hXb D S)
    calc ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (X D) S‖ₑ *
          ‖thickSymIntegrand τ e' s γ w ρ M ev bgs
            (fun _ ↦ (Pi.basisFun ℂ _).ExteriorAlgebra S) D I' I‖ₑ
        ≤ ENNReal.ofReal C * (ENNReal.ofReal (K S) *
          ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 0) q ^ 2) / 4)) *
          (∏ m : Fin L, ENNReal.ofReal (Real.exp
            (-(∑ q, fieldStrength e' r 1 (D.1 m.succ.castSucc) q ^ 2) / 2))) *
          ∏ l : Fin (L + 1), ENNReal.ofReal (Real.exp (-(∑ b, D.2.2 l b ^ 2) / 2))) :=
          mul_le_mul' h1 (enorm_thickSymIntegrand_const_le τ e' γ w ρ M ev bgs _ (hK S) D I' I)
      _ = _ := by ring
  exact lintegral_slabAbsKernel_sq_ne_top_of_le_steps hr
    (ENNReal.sum_ne_top.2 fun S _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top) (hmeas 4) (by simp only [hsq]; exact hint) (hmeas 2) hint hle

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
`X J (D)` of the thick slabs depending on their photon data `D`, with measurable bounded
coefficients and not involving their lowest half-slabs,

`|Z_𝕋[X]|^{2N+2} ≤ ∏ᵢ |Z_𝕋[fold_i X]|`

(`foldInsertion`: the reflected photon data on the even thick slabs). -/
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
    (fun J ↦ lintegral_slabAbsKernel_thickSymIntegrand_sq_ne_top_of_repr τ e' hr γ w ρ M ev bgs
      (hXb J).choose_spec)).trans (le_of_eq (Finset.prod_congr rfl fun i _ ↦ ?_))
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

end AbelianGauge
