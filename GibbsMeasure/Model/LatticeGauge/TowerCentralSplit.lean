/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerRegulated
public import GibbsMeasure.Model.LatticeGauge.TowerAxialSlice
public import GibbsMeasure.Mathlib.Analysis.Matrix.QuaternionicStructure
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.Equiv
public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerRegulated
public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerSaddle
public import GibbsMeasure.Model.LatticeGauge.FlatTowerCoercive
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.DetExp
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TowerClassDiagonal
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.PauliTracelessBasis
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.HermitianCoordinates

/-!
# The centre and `su(2)` in the tower of `U(2)` at the backgrounds on `SU(2)`

The tower objects of the carrier (`towerHessianMatrix`, `gaussianStepMatrix`, `levelAxialSlice`)
are those of the unitary group of a C⋆-algebra; on `A = Matrix (Fin 2) (Fin 2) ℂ` they are those
of `U(2)`, in a real basis `b` of all Hermitian matrices, while the one-loop computation is one
of `SU(2)` (traceless fluctuations). This file proves that at the backgrounds whose links lie in
`SU(2)` (at every flux, not only at the flat field) the central direction decouples from
`su(2)`: the Lagrangian and its Hessian at zero multipliers at every such background, the step
matrices and the saddle matrix where the loops of the averages are within `min(r₀, 2)` of `1`
(`exists_gaussianStepMatrix_eq_zero_of_traceless_of_central`). The mechanism is the quaternionic
structure `M ↦ J M̄ J⋆` (`Matrix.quaternionicStructure`): it fixes `SU(2)`, preserves `re tr`, and
acts on the fluctuations as the trace reflection `r Y = Y - tr Y • 1`, `-1` on the centre and `1`
on `su(2)`.

* `exists_traceReflection`: `r` as a continuous real linear involution;
* `quaternionicStructure_twistField`, `plaquetteAction_map_quaternionicStructure`,
  `towerLagrangian_traceReflection`: **the Lagrangian with zero multipliers is invariant under
  `r`** at every background on `SU(2)` and for `τ = α re tr` (an exact symmetry, not only at the
  level of the Hessian; with nonzero multipliers it is not claimed);
* `towerHessianMatrix_eq_zero_of_traceless_of_central`: **the Hessian matrix has no entry between
  a traceless and a central basis vector**, for every set of plaquettes, every depth and every
  background on `SU(2)`; no regularity is asked;
* `blockAverage_map_quaternionicStructure`, `stepCoord_traceReflection`,
  `exists_stepAverageDeriv_traceReflection`: the double-contour average commutes with the
  quaternionic structure where its loops are within `2` of `1`, so the one-step linearised average
  commutes with `r` at the backgrounds on `SU(2)` whose loops are near `1`;
* `det_levelFieldN_eq_one`: the averaged fields of a field on `SU(2)` are on `SU(2)`;
* `exists_gaussianStepMatrix_eq_zero_of_traceless_of_central`: **the step matrices of the Gaussian
  tower have no entry between a traceless and a central basis vector** at those backgrounds, for a
  basis each of whose vectors is traceless or central (`repr_traceReflection_of_traceless`,
  `repr_traceReflection_of_central`);
* `det_coe_curvatureBackground_eq_one`: the constant curvature backgrounds along a traceless
  generator are on `SU(2)`;
* `exists_fromBlocks_curvatureBackground_apply_eq_zero_of_not_iff`,
  `exists_det_fromBlocks_curvatureBackground_eq_mul_toSquareBlockProp`: **the saddle matrix
  `Σ = [[A + σ_totᵀ σ_tot, Q_kᵀ], [-Q_k, 0]]` of the tower at the constant curvature backgrounds
  along a traceless `t₀` does not couple the centre and `su(2)`, and its determinant is the
  product of the determinants of its `su(2)` block and of its central block**, at every flux of
  the regime of `CurvatureTowerSaddle`;
* `exists_basis_one_pauli`: the basis `(1, σ₁, σ₂, σ₃)`, orthonormal for `½ re tr`, each of whose
  vectors is traceless or central (the witness of the hypothesis `hb` of the statements above);
* `trace_gaugeDirection_apply_eq_zero`, `exists_gaugeDirection_apply_eq_smul_one`,
  `towerGaugeMatrix_apply_eq_zero_of_not_iff`: the gauge directions of a traceless (central)
  generator are traceless (central), so **the gauge-direction matrix `D` does not couple the
  centre and `su(2)`**, at every background on `U(2)`
  (`repr_apply_eq_zero_of_trace_eq_zero`, `repr_apply_eq_zero_of_eq_smul_one`);
* `towerLogNormaliser_traceless_eq_sub_log_det_curvatureBackground`: **the normaliser of the
  tower of `SU(2)` at the constant curvature backgrounds along a traceless generator is one
  determinant**: the steps, the Hessian and the axial slices of the tower of `U(2)` restricted to
  the traceless basis vectors have
  `∑_{j<k} log Z^{(j)}_{su(2)} = (n_0' - n_k')/2 log 2π - ½ log det Σ_{su(2)}`, `det Σ_{su(2)} > 0`
  (`Matrix.towerLogNormaliser_submatrix_eq_sub_log_det_toSquareBlockProp`);
* `exists_gaussianStepMatrix_curvatureBackground_eq_one`, `exists_gaussianStepMatrix_one_eq_ite`:
  **the columns of the step matrices at `U_s` along a basis vector commuting with `t₀` are those
  of the flat background, which are colourwise**, `q_j(1) (l, a) (l', a') = g l l' δ_{a a'}`
  (for any `C⋆`-algebra; the step towards the commuting-direction comparison of the central and
  the `σ₃` blocks of `Σ`).

The `su(2)` block is the saddle matrix of the tower of `SU(2)` in the traceless vectors of `b`.
The per-site limit of `log det Σ_{su(2)}` with its coefficient of `s²` (the `SU(2)` form of
`exists_tendsto_towerLogNormaliser_curvatureBackground_normalisedCurvatureCoeff`) is
`exists_tendsto_towerLogNormaliser_traceless_normalisedCurvatureCoeff` (`TowerNeutralSector`).
-/

@[expose] public section


namespace LatticeGauge

open Complex
open scoped Matrix.Norms.L2Operator

/-- **The trace reflection of the Hermitian `2 × 2` matrices**: a continuous real linear
involution `r` with `r Y = Y - tr Y • 1`; it is `-1` on the centre and `1` on the traceless part,
and `quaternionicStructure (i Y) = i r(Y)`
(`Matrix.quaternionicStructure_I_smul_of_isSelfAdjoint`). -/
theorem exists_traceReflection : ∃ r : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ≃L[ℝ]
    selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ),
    ∀ Y, (r Y : Matrix (Fin 2) (Fin 2) ℂ) =
      Y - Matrix.trace (Y : Matrix (Fin 2) (Fin 2) ℂ) • 1 := by
  have htr (Y : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) :
      Matrix.trace (Y : Matrix (Fin 2) (Fin 2) ℂ) =
        ((Matrix.trace (Y : Matrix (Fin 2) (Fin 2) ℂ)).re : ℂ) := by
    have h := Matrix.trace_conjTranspose (Y : Matrix (Fin 2) (Fin 2) ℂ)
    rw [← Matrix.star_eq_conjTranspose, Y.2.star_eq] at h
    exact (Complex.conj_eq_iff_re.1 h.symm).symm
  let f : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) :=
    { toFun := fun Y ↦ Y - (Matrix.trace (Y : Matrix (Fin 2) (Fin 2) ℂ)).re • 1
      map_add' := fun Y Y' ↦ by
        simp only [AddSubgroup.coe_add, Matrix.trace_add, Complex.add_re, add_smul]
        abel
      map_smul' := fun c Y ↦ by
        simp only [selfAdjoint.val_smul, Matrix.trace_smul, RingHom.id_apply]
        rw [Complex.real_smul, Complex.re_ofReal_mul, smul_sub, mul_smul] }
  have hf (Y : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) :
      (f Y : Matrix (Fin 2) (Fin 2) ℂ) = Y - Matrix.trace (Y : Matrix (Fin 2) (Fin 2) ℂ) • 1 := by
    change ((Y - (Matrix.trace (Y : Matrix (Fin 2) (Fin 2) ℂ)).re • 1 :
      selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [AddSubgroup.coe_sub, selfAdjoint.val_smul, selfAdjoint.val_one]
    conv_rhs => rw [htr Y, Complex.coe_smul]
  have hinv : Function.Involutive f := fun Y ↦ by
    refine Subtype.ext ?_
    rw [hf, hf, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    module
  refine ⟨(LinearEquiv.ofInvolutive f hinv).toContinuousLinearEquiv, fun Y ↦ ?_⟩
  exact hf Y

end LatticeGauge


namespace LatticeGauge

open Complex
open scoped Matrix.Norms.L2Operator

/-- **The quaternionic structure carries the twisted field over an `SU(2)` background to the
twist by the trace reflection**: if every link of `W` has determinant `1` and `r Y = Y - tr Y • 1`,
then `J (exp (i Y) W)‾ J⋆ = exp (i r(Y)) W` on every link. -/
theorem quaternionicStructure_twistField {X ι : Type*}
    (W : LatticeLink X ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
    (hW : ∀ l, (W l : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
    {r : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)}
    (hr : ∀ Y, (r Y : Matrix (Fin 2) (Fin 2) ℂ) =
      Y - Matrix.trace (Y : Matrix (Fin 2) (Fin 2) ℂ) • 1)
    (Y : LatticeLink X ι → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (l : LatticeLink X ι) :
    Matrix.quaternionicStructure (twistField W Y l : Matrix (Fin 2) (Fin 2) ℂ) =
      (twistField W (fun l ↦ r (Y l)) l : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hWl : (W l : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    Matrix.mem_specialUnitaryGroup_iff.2 ⟨(W l).2, hW l⟩
  simp only [twistField, Submonoid.coe_mul, selfAdjoint.expUnitary_coe, map_mul]
  rw [Matrix.quaternionicStructure_of_mem_specialUnitaryGroup hWl,
    Matrix.quaternionicStructure_exp_I_smul (Y l).2, hr]

end LatticeGauge


namespace LatticeGauge

open Complex
open scoped Matrix.Norms.L2Operator

/-- **The plaquette action of `α re tr` is invariant under the quaternionic structure**: for every
unitary field `V` on `2 × 2` matrices, `S(J V̄ J⋆) = S(V)` (the holonomies are mapped by the
group homomorphism and `re tr` is invariant, `Matrix.re_trace_quaternionicStructure`). -/
theorem plaquetteAction_map_quaternionicStructure {X ι : Type*} [AddCommGroup X] [LinearOrder ι]
    (e : ι → X) {τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ} {α : ℝ}
    (hτ : ∀ x, τ x = α * (Matrix.trace x).re) (P : Finset (LatticePlaquette X ι))
    (V : LatticeLink X ι → unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
    plaquetteAction e τ P
        (Unitary.map (StarMonoidHom.ofClass Matrix.quaternionicStructure) ∘ V) =
      plaquetteAction e τ P V := by
  unfold plaquetteAction
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hp : plaquetteHolonomy e
      (Unitary.map (StarMonoidHom.ofClass Matrix.quaternionicStructure) ∘ V) p =
      Unitary.map (StarMonoidHom.ofClass Matrix.quaternionicStructure)
        (plaquetteHolonomy e V p) := by
    simp only [plaquetteHolonomy, squareHolonomy, Function.comp_apply, map_mul, map_inv]
  rw [hp, Unitary.coe_map, hτ, hτ]
  change α * (Matrix.trace (1 - Matrix.quaternionicStructure
    ((plaquetteHolonomy e V p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ))).re = _
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) - Matrix.quaternionicStructure
      ((plaquetteHolonomy e V p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) = Matrix.quaternionicStructure (1 -
      ((plaquetteHolonomy e V p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [map_sub, map_one]
  rw [h1, Matrix.re_trace_quaternionicStructure]

end LatticeGauge


namespace LatticeGauge

open Complex
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The Lagrangian with zero multipliers is invariant under the trace reflection** at every
background on `SU(2)`: if every link of `U` has determinant `1`, `τ = α re tr` and
`r Y = Y - tr Y • 1`, then `Λ(r ∘ Y) = Λ(Y)` for every fluctuation `Y`, over every set of
plaquettes and at every depth (`quaternionicStructure_twistField`,
`plaquetteAction_map_quaternionicStructure`). -/
theorem towerLagrangian_traceReflection {τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ} {α : ℝ}
    (hτ : ∀ x, τ x = α * (Matrix.trace x).re)
    (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
    (hU : ∀ l, (U l : Matrix (Fin 2) (Fin 2) ℂ).det = 1) (m : ℕ)
    {r : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)}
    (hr : ∀ Y, (r Y : Matrix (Fin 2) (Fin 2) ℂ) =
      Y - Matrix.trace (Y : Matrix (Fin 2) (Fin 2) ℂ) • 1)
    (Y : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L N K) :
    towerLagrangian τ P U m 0 (fun l ↦ r (Y l)) = towerLagrangian τ P U m 0 Y := by
  have htw : twistField U (fun l ↦ r (Y l)) =
      Unitary.map (StarMonoidHom.ofClass Matrix.quaternionicStructure) ∘ twistField U Y := by
    funext l
    refine Subtype.ext ?_
    rw [Function.comp_apply, Unitary.coe_map]
    exact (quaternionicStructure_twistField U hU hr Y l).symm
  simp only [towerLagrangian, Pi.zero_apply, _root_.zero_apply, Finset.sum_const_zero, sub_zero]
  rw [htw, plaquetteAction_map_quaternionicStructure _ hτ]

/-- **The trace reflection of a central element is its opposite**: `r (c • 1) = -(c • 1)`. -/
theorem traceReflection_smul_one
    {r : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)}
    (hr : ∀ Y, (r Y : Matrix (Fin 2) (Fin 2) ℂ) =
      Y - Matrix.trace (Y : Matrix (Fin 2) (Fin 2) ℂ) • 1) (c : ℝ) :
    r (c • 1) = -(c • 1) := by
  refine Subtype.ext ?_
  rw [hr, AddSubgroup.coe_neg, selfAdjoint.val_smul, selfAdjoint.val_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **The second derivative of the Lagrangian vanishes on an odd pair of an invariance**: for a
continuous real linear equivalence `r` of `selfAdjoint A` such that the Lagrangian with zero
multipliers is invariant under `Y ↦ r ∘ Y`, `r v = v` and `r w = -w`, the second derivative at `0`
vanishes at `(δ_x v, δ_y w)` and at `(δ_y w, δ_x v)`
(`fderiv_fderiv_comp_equiv_of_eventuallyEq`). -/
theorem fderiv_fderiv_towerLagrangian_single_eq_zero_of_invariant {A : Type*} [CStarAlgebra A]
    (τ : A →L[ℝ] ℝ) (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (m : ℕ)
    (r : selfAdjoint A ≃L[ℝ] selfAdjoint A)
    (hinv : ∀ Y : FineField ι A L N K,
      towerLagrangian τ P U m 0 (fun l ↦ r (Y l)) = towerLagrangian τ P U m 0 Y)
    {v w : selfAdjoint A} (hv : r v = v) (hw : r w = -w)
    (x y : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    fderiv ℝ (fderiv ℝ (towerLagrangian τ P U m 0)) 0 (Pi.single x v) (Pi.single y w) = 0 ∧
      fderiv ℝ (fderiv ℝ (towerLagrangian τ P U m 0)) 0 (Pi.single y w) (Pi.single x v) = 0 := by
  obtain ⟨R, hR⟩ : ∃ R : (LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) ≃L[ℝ]
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A), ∀ Y l, R Y l = r (Y l) :=
    ⟨ContinuousLinearEquiv.piCongrRight fun _ ↦ r,
      fun Y l ↦ ContinuousLinearEquiv.piCongrRight_apply (fun _ ↦ r) Y l⟩
  have hRY (Y : FineField ι A L N K) : R Y = fun l ↦ r (Y l) := funext (hR Y)
  have hev : towerLagrangian τ P U m 0 ∘ R =ᶠ[nhds 0]
      ContinuousLinearEquiv.refl ℝ ℝ ∘ towerLagrangian τ P U m 0 :=
    Filter.Eventually.of_forall fun Y ↦ by
      rw [Function.comp_apply, hRY]
      exact hinv Y
  have hsingle (z : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : selfAdjoint A) :
      R (Pi.single z u) = Pi.single z (r u) := by
    rw [hRY]
    exact funext fun l ↦ Pi.apply_single (fun _ ↦ r) (fun _ ↦ map_zero r) z u l
  have h₁ : R (Pi.single x v) = Pi.single x v := by rw [hsingle, hv]
  have h₂ : R (Pi.single y w) = -Pi.single y w := by rw [hsingle, hw, Pi.single_neg]
  have k₁ := fderiv_fderiv_comp_equiv_of_eventuallyEq (𝕜 := ℝ)
    (E₀ := FineField ι A L N K) (E₁ := FineField ι A L N K) (F₀ := ℝ) (F₁ := ℝ) R
    (ContinuousLinearEquiv.refl ℝ ℝ) hev (Pi.single x v) (Pi.single y w)
  have k₂ := fderiv_fderiv_comp_equiv_of_eventuallyEq (𝕜 := ℝ)
    (E₀ := FineField ι A L N K) (E₁ := FineField ι A L N K) (F₀ := ℝ) (F₁ := ℝ) R
    (ContinuousLinearEquiv.refl ℝ ℝ) hev (Pi.single y w) (Pi.single x v)
  rw [map_zero, h₁, h₂, map_neg, ContinuousLinearEquiv.refl_apply] at k₁
  rw [map_zero, h₁, h₂, map_neg, _root_.neg_apply, ContinuousLinearEquiv.refl_apply] at k₂
  constructor <;> linarith

/-- **The Hessian matrix does not couple the centre and `su(2)`** at every background on `SU(2)`
(the trace direction decouples at every flux, not only at the flat field): for `τ = α re tr`, a
real basis `b` of the Hermitian `2 × 2` matrices, a traceless `b a` and a central `b a' = c • 1`,
the entries of `towerHessianMatrix b τ P U m 0` at `((x, a), (y, a'))` and at `((y, a'), (x, a))`
vanish, for every set of plaquettes, every depth and every `U` with `det U(l) = 1` on every
link (`fderiv_fderiv_towerLagrangian_single_eq_zero_of_invariant` at the trace
reflection `Y ↦ Y - tr Y • 1`, `1` on `b a` and `-1` on `b a'`, leaves the Lagrangian invariant).
No regularity is asked. -/
theorem towerHessianMatrix_eq_zero_of_traceless_of_central
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    {τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ} {α : ℝ} (hτ : ∀ x, τ x = α * (Matrix.trace x).re)
    (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
    (hU : ∀ l, (U l : Matrix (Fin 2) (Fin 2) ℂ).det = 1) (m : ℕ) {a a' : κ}
    (ha : Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0) (ha' : ∃ c : ℝ, b a' = c • 1)
    (x y : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    towerHessianMatrix b τ P U m 0 (x, a) (y, a') = 0 ∧
      towerHessianMatrix b τ P U m 0 (y, a') (x, a) = 0 := by
  obtain ⟨c, hc⟩ := ha'
  obtain ⟨r, hr⟩ := exists_traceReflection
  have hbasis (z : LatticeLink (ι → ZMod (towerSize L N K)) ι) (a₀ : κ) :
      levelBasis b K (z, a₀) = Pi.single z (b a₀) := by
    rw [levelBasis, Module.Basis.reindex_apply, Equiv.sigmaEquivProd_symm_apply, Pi.basis_apply]
  have hra : r (b a) = b a := Subtype.ext (by rw [hr, ha, zero_smul, sub_zero])
  have hra' : r (b a') = -b a' := by
    rw [hc]
    exact traceReflection_smul_one (fun Y ↦ hr Y) c
  have key := fderiv_fderiv_towerLagrangian_single_eq_zero_of_invariant τ P U m r
    (towerLagrangian_traceReflection hτ P U hU m (fun Y ↦ hr Y)) hra hra' x y
  rw [towerHessianMatrix, Matrix.of_apply, Matrix.of_apply, hbasis, hbasis]
  exact key

end LatticeGauge

namespace LatticeGauge

open Complex
open scoped Matrix.Norms.L2Operator

/-- **The double-contour average commutes with the quaternionic structure**: for a unitary field
`V` on `2 × 2` matrices whose loops of the average from `y` in the direction `μ` are within `2`
of `1`, the average of `J V̄ J⋆` is `J M̄ J⋆` for the average `M` of `V`: the generator is a real
weighted sum of arguments of loop transports (`blockAverageGenerator_eq_sum`), each argument is
mapped to itself minus its trace (`Matrix.coe_argSelfAdjoint_map_quaternionicStructure`), and
`J exp (i Y)‾ J⋆ = exp (i (Y - tr Y • 1))`. -/
theorem blockAverage_map_quaternionicStructure {X ι : Type*} [AddGroup X] [Fintype ι]
    [DecidableEq ι] (e : ι → X) (L : ℕ) (V : LatticeLink X ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
    (y : X) (μ : ι)
    (hloops : ∀ t ∈ loopIndex L, ‖((pathHolonomy e V y (blockLoopWord L μ t.2.1 t.2.2) :
      unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ < 2) :
    blockAverage e L (Unitary.map (StarMonoidHom.ofClass Matrix.quaternionicStructure) ∘ V) y μ =
      Unitary.map (StarMonoidHom.ofClass Matrix.quaternionicStructure)
        (blockAverage e L V y μ) := by
  have hhol (w : List (ι × Bool)) :
      pathHolonomy e (Unitary.map (StarMonoidHom.ofClass Matrix.quaternionicStructure) ∘ V) y w =
        Unitary.map (StarMonoidHom.ofClass Matrix.quaternionicStructure)
          (pathHolonomy e V y w) :=
    (map_pathHolonomy V _ y w).symm
  have hgen : blockAverageGenerator e L
      (Unitary.map (StarMonoidHom.ofClass Matrix.quaternionicStructure) ∘ V) y μ =
      blockAverageGenerator e L V y μ - Matrix.trace (blockAverageGenerator e L V y μ) • 1 := by
    rw [blockAverageGenerator_eq_sum, blockAverageGenerator_eq_sum]
    simp only [hhol]
    rw [Finset.sum_congr rfl fun t ht ↦ by
      rw [Matrix.coe_argSelfAdjoint_map_quaternionicStructure (hloops t ht)]]
    simp only [smul_sub, Finset.sum_sub_distrib, Matrix.trace_sum, Matrix.trace_smul,
      Finset.sum_smul, smul_assoc]
  unfold blockAverage
  rw [hhol, map_mul]
  congr 1
  refine Subtype.ext ?_
  rw [Unitary.coe_map, selfAdjoint.expUnitary_coe, selfAdjoint.expUnitary_coe]
  change NormedSpace.exp (I • blockAverageGenerator e L
      (Unitary.map (StarMonoidHom.ofClass Matrix.quaternionicStructure) ∘ V) y μ) =
    Matrix.quaternionicStructure (NormedSpace.exp (I • blockAverageGenerator e L V y μ))
  rw [Matrix.quaternionicStructure_exp_I_smul (blockAverageGenerator_mem_selfAdjoint e L V y μ),
    hgen]

end LatticeGauge

namespace LatticeGauge

open Complex
open scoped Matrix.Norms.L2Operator

/-- **The quaternionic structure fixes a field on `SU(2)`.** -/
theorem map_quaternionicStructure_comp_of_det {X ι : Type*}
    (W : LatticeLink X ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
    (hW : ∀ l, (W l : Matrix (Fin 2) (Fin 2) ℂ).det = 1) :
    Unitary.map (StarMonoidHom.ofClass Matrix.quaternionicStructure) ∘ W = W := by
  funext l
  refine Subtype.ext ?_
  rw [Function.comp_apply, Unitary.coe_map]
  exact Matrix.quaternionicStructure_of_mem_specialUnitaryGroup
    (Matrix.mem_specialUnitaryGroup_iff.2 ⟨(W l).2, hW l⟩)

/-- **The one-step coordinate commutes with the trace reflection** at a background on `SU(2)`:
if every link of `W` has determinant `1`, the loops of the average of `c` of `W` and of
`exp (i Y) W` are within `2` of `1` and `M(exp (i Y) W)(c) M(W)(c)⁻¹` is within `2` of `1`, then
`stepCoord W (r ∘ Y) c = r (stepCoord W Y c)` (`blockAverage_map_quaternionicStructure`,
`quaternionicStructure_twistField`, `Matrix.coe_argSelfAdjoint_map_quaternionicStructure`). -/
theorem stepCoord_traceReflection {ι : Type*} [Fintype ι] [LinearOrder ι] (L M : ℕ)
    (W : LatticeLink (ι → ZMod (L * M)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
    (hW : ∀ l, (W l : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
    {r : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)}
    (hr : ∀ Y, (r Y : Matrix (Fin 2) (Fin 2) ℂ) =
      Y - Matrix.trace (Y : Matrix (Fin 2) (Fin 2) ℂ) • 1)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))
    (c : LatticeLink (ι → ZMod M) ι)
    (hV : ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (twistField W Y)
      (torusBlockCenter L M c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ < 2)
    (hW₂ : ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) W
      (torusBlockCenter L M c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ < 2)
    (hq : ‖((torusBlockAverageMap L M (twistField W Y) c * (torusBlockAverageMap L M W c)⁻¹ :
      unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ < 2) :
    stepCoord L M W (fun l ↦ r (Y l)) c = r (stepCoord L M W Y c) := by
  have htw : twistField W (fun l ↦ r (Y l)) =
      Unitary.map (StarMonoidHom.ofClass Matrix.quaternionicStructure) ∘ twistField W Y := by
    funext l
    refine Subtype.ext ?_
    rw [Function.comp_apply, Unitary.coe_map]
    exact (quaternionicStructure_twistField W hW hr Y l).symm
  have hB₁ : torusBlockAverageMap L M
      (Unitary.map (StarMonoidHom.ofClass Matrix.quaternionicStructure) ∘ twistField W Y) c =
      Unitary.map (StarMonoidHom.ofClass Matrix.quaternionicStructure)
        (torusBlockAverageMap L M (twistField W Y) c) :=
    blockAverage_map_quaternionicStructure _ L _ _ _ hV
  have hB₂ : torusBlockAverageMap L M W c =
      Unitary.map (StarMonoidHom.ofClass Matrix.quaternionicStructure)
        (torusBlockAverageMap L M W c) := by
    have h := blockAverage_map_quaternionicStructure (Pi.single · 1) L W
      (torusBlockCenter L M c.site) c.dir hW₂
    rw [map_quaternionicStructure_comp_of_det W hW] at h
    exact h
  have key : torusBlockAverageMap L M (twistField W fun l ↦ r (Y l)) c *
      (torusBlockAverageMap L M W c)⁻¹ =
      Unitary.map (StarMonoidHom.ofClass Matrix.quaternionicStructure)
        (torusBlockAverageMap L M (twistField W Y) c * (torusBlockAverageMap L M W c)⁻¹) := by
    rw [htw, hB₁, map_mul, map_inv, ← hB₂]
  refine Subtype.ext ?_
  unfold stepCoord
  rw [key, hr, Matrix.coe_argSelfAdjoint_map_quaternionicStructure hq]

end LatticeGauge


namespace LatticeGauge

open Complex Filter Topology
open scoped Matrix.Norms.L2Operator

/-- **The one-step linearised average commutes with the trace reflection** at the backgrounds on
`SU(2)` whose loops are near `1`: there is `r₀ > 0` such that for every `L`, `M`, every `W` with
`det W(l) = 1` on every link and every loop of the average of every coarse link within `r₀` of
`1`, and the trace reflection `r` (`r Y = Y - tr Y • 1`), `q(W) (r ∘ Y) = r ∘ (q(W) Y)`: the
coordinates agree near `Y = 0` (`stepCoord_traceReflection`; the loops and the averages are
analytic in `Y`, `analyticAt_coe_blockAverage_of_arg`), so their derivatives at `0` do. -/
theorem exists_stepAverageDeriv_traceReflection {ι : Type*} [Fintype ι] [LinearOrder ι] :
    ∃ r₀ > 0, ∀ (L M : ℕ) [NeZero L] [NeZero M]
      (W : LatticeLink (ι → ZMod (L * M)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ)),
      (∀ l, (W l : Matrix (Fin 2) (Fin 2) ℂ).det = 1) →
      (∀ c : LatticeLink (ι → ZMod M) ι, ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) W
        (torusBlockCenter L M c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
          unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ < r₀) →
      ∀ r : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ≃L[ℝ] selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ),
      (∀ Y, (r Y : Matrix (Fin 2) (Fin 2) ℂ) =
        Y - Matrix.trace (Y : Matrix (Fin 2) (Fin 2) ℂ) • 1) →
      ∀ (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))
        (c : LatticeLink (ι → ZMod M) ι),
        stepAverageDeriv L M W (fun l ↦ r (Y l)) c = r (stepAverageDeriv L M W Y c) := by
  obtain ⟨ra, hra, harg⟩ :=
    Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := Matrix (Fin 2) (Fin 2) ℂ)
  refine ⟨min ra 2, lt_min hra two_pos, fun L M _ _ W hW hloops r hr Y c ↦ ?_⟩
  obtain ⟨R, hR⟩ : ∃ R : (LatticeLink (ι → ZMod (L * M)) ι →
      selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) ≃L[ℝ]
      (LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)),
      ∀ Y l, R Y l = r (Y l) :=
    ⟨ContinuousLinearEquiv.piCongrRight fun _ ↦ r,
      fun Y l ↦ ContinuousLinearEquiv.piCongrRight_apply (fun _ ↦ r) Y l⟩
  have hF : ∀ l, AnalyticAt ℝ (fun Y : LatticeLink (ι → ZMod (L * M)) ι →
      selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ↦ (twistField W Y l : Matrix (Fin 2) (Fin 2) ℂ)) 0 :=
    fun l ↦ analyticAt_coe_twistField W l 0
  have hev₁ : ∀ᶠ Y in 𝓝 (0 : LatticeLink (ι → ZMod (L * M)) ι →
      selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)), ∀ t ∈ loopIndex L,
      ‖((pathHolonomy (Pi.single · 1) (twistField W Y) (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ < 2 := by
    refine (Filter.eventually_all_finset _).2 fun t ht ↦ ?_
    have hc : ContinuousAt (fun Y : LatticeLink (ι → ZMod (L * M)) ι →
        selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ↦
        ‖((pathHolonomy (Pi.single · 1) (twistField W Y) (torusBlockCenter L M c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
            Matrix (Fin 2) (Fin 2) ℂ) - 1‖) 0 :=
      (((analyticAt_coe_pathHolonomy (Pi.single · 1) hF (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2)).continuousAt).sub continuousAt_const).norm
    have h0 : ‖((pathHolonomy (Pi.single · 1) (twistField W 0) (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ < 2 := by
      rw [twistField_zero]
      exact (hloops c t ht).trans_le (min_le_right _ _)
    exact hc.eventually_lt continuousAt_const h0
  have hB : ContinuousAt (fun Y : LatticeLink (ι → ZMod (L * M)) ι →
      selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ↦
      (torusBlockAverageMap L M (twistField W Y) c : Matrix (Fin 2) (Fin 2) ℂ)) 0 := by
    refine (analyticAt_coe_blockAverage_of_arg (Pi.single · 1) (fun hf h₀ ↦ harg hf h₀) L hF _ _
      fun t ht ↦ ?_).continuousAt
    rw [twistField_zero]
    exact (hloops c t ht).trans_le (min_le_left _ _)
  have hev₂ : ∀ᶠ Y in 𝓝 (0 : LatticeLink (ι → ZMod (L * M)) ι →
      selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)),
      ‖((torusBlockAverageMap L M (twistField W Y) c * (torusBlockAverageMap L M W c)⁻¹ :
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ < 2 := by
    have hc : ContinuousAt (fun Y : LatticeLink (ι → ZMod (L * M)) ι →
        selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ↦
        ‖((torusBlockAverageMap L M (twistField W Y) c * (torusBlockAverageMap L M W c)⁻¹ :
          unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖) 0 :=
      ((hB.mul continuousAt_const).sub continuousAt_const).norm
    have h0 : ‖((torusBlockAverageMap L M (twistField W 0) c *
        (torusBlockAverageMap L M W c)⁻¹ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ < 2 := by
      rw [twistField_zero, mul_inv_cancel, OneMemClass.coe_one, sub_self, norm_zero]
      exact two_pos
    exact hc.eventually_lt continuousAt_const h0
  have hev : (fun Y ↦ stepCoord L M W Y c) ∘ R =ᶠ[𝓝 0]
      r ∘ (fun Y ↦ stepCoord L M W Y c) := by
    filter_upwards [hev₁, hev₂] with Y h₁ h₂
    rw [Function.comp_apply, Function.comp_apply, show R Y = fun l ↦ r (Y l) from funext (hR Y)]
    exact stepCoord_traceReflection L M W hW (fun Y ↦ hr Y) Y c h₁
      (fun t ht ↦ (hloops c t ht).trans_le (min_le_right _ _)) h₂
  have hRY : (fun l ↦ r (Y l)) = R Y := (funext (hR Y)).symm
  rw [hRY, stepAverageDeriv_apply_eq_fderiv_apply, stepAverageDeriv_apply_eq_fderiv_apply]
  have h₁ := ContinuousLinearEquiv.comp_right_fderiv (𝕜 := ℝ) (iso := R)
    (f := fun Y ↦ stepCoord L M W Y c)
    (x := (0 : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
  have h₂ := ContinuousLinearEquiv.comp_fderiv (𝕜 := ℝ) (iso := r)
    (f := fun Y ↦ stepCoord L M W Y c)
    (x := (0 : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
  rw [map_zero] at h₁
  calc fderiv ℝ (fun Y ↦ stepCoord L M W Y c) 0 (R Y)
      = fderiv ℝ ((fun Y ↦ stepCoord L M W Y c) ∘ R) 0 Y := by rw [h₁]; rfl
    _ = fderiv ℝ (r ∘ (fun Y ↦ stepCoord L M W Y c)) 0 Y := by rw [hev.fderiv_eq]
    _ = r (fderiv ℝ (fun Y ↦ stepCoord L M W Y c) 0 Y) := by rw [h₂]; rfl

end LatticeGauge


namespace LatticeGauge

open Complex
open scoped Matrix.Norms.L2Operator

/-- **The coordinate of a traceless basis vector is fixed by the trace reflection**: for a basis
`b` of the Hermitian `2 × 2` matrices each of whose vectors is traceless or central, and the trace
reflection `r Y = Y - tr Y • 1`, `b.repr (r v) a = b.repr v a` for a traceless `b a`. -/
theorem repr_traceReflection_of_traceless {κ : Type*}
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (hb : ∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1)
    {r : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ≃L[ℝ] selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)}
    (hr : ∀ Y, (r Y : Matrix (Fin 2) (Fin 2) ℂ) =
      Y - Matrix.trace (Y : Matrix (Fin 2) (Fin 2) ℂ) • 1)
    (v : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) {a : κ}
    (ha : Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0) : b.repr (r v) a = b.repr v a := by
  have hlin : (b.coord a).comp (r : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ]
      selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)).toLinearMap = b.coord a := by
    refine b.ext fun a'' ↦ ?_
    rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearEquiv.coe_coe]
    rcases hb a'' with h | ⟨c, hc⟩
    · rw [show r (b a'') = b a'' from Subtype.ext (by rw [hr, h, zero_smul, sub_zero])]
    · have hne : a'' ≠ a := by
        rintro rfl
        rw [hc, selfAdjoint.val_smul, selfAdjoint.val_one, Matrix.trace_smul, Matrix.trace_one,
          Fintype.card_fin] at ha
        have hc0 : c = 0 := by simpa using congrArg Complex.re ha
        exact b.ne_zero a'' (by rw [hc, hc0, zero_smul])
      rw [hc, traceReflection_smul_one (fun Y ↦ hr Y), map_neg, ← hc]
      simp only [Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hne.symm, neg_zero]
  exact LinearMap.congr_fun hlin v

/-- **The coordinate of a central basis vector is reversed by the trace reflection**: for a basis
`b` of the Hermitian `2 × 2` matrices each of whose vectors is traceless or central, and the trace
reflection `r Y = Y - tr Y • 1`, `b.repr (r v) a = -b.repr v a` for a central `b a`. -/
theorem repr_traceReflection_of_central {κ : Type*}
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (hb : ∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1)
    {r : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ≃L[ℝ] selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)}
    (hr : ∀ Y, (r Y : Matrix (Fin 2) (Fin 2) ℂ) =
      Y - Matrix.trace (Y : Matrix (Fin 2) (Fin 2) ℂ) • 1)
    (v : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) {a : κ} (ha : ∃ c : ℝ, b a = c • 1) :
    b.repr (r v) a = -b.repr v a := by
  obtain ⟨c₀, hc₀⟩ := ha
  have hlin : (b.coord a).comp (r : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ]
      selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)).toLinearMap = -b.coord a := by
    refine b.ext fun a'' ↦ ?_
    rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearEquiv.coe_coe,
      LinearMap.neg_apply]
    rcases hb a'' with h | ⟨c, hc⟩
    · have hne : a'' ≠ a := by
        rintro rfl
        rw [hc₀, selfAdjoint.val_smul, selfAdjoint.val_one, Matrix.trace_smul, Matrix.trace_one,
          Fintype.card_fin] at h
        have hc0 : c₀ = 0 := by simpa using congrArg Complex.re h
        exact b.ne_zero a'' (by rw [hc₀, hc0, zero_smul])
      rw [show r (b a'') = b a'' from Subtype.ext (by rw [hr, h, zero_smul, sub_zero])]
      simp only [Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hne.symm, neg_zero]
    · rw [hc, traceReflection_smul_one (fun Y ↦ hr Y), map_neg]
  simpa using LinearMap.congr_fun hlin v

end LatticeGauge


namespace LatticeGauge

open Complex
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ}

/-- **The averaged fields of a field on `SU(2)` are on `SU(2)`**, where the loops of every level
are within `2` of `1`: each level is the double-contour average of the next, which commutes with
the quaternionic structure (`blockAverage_map_quaternionicStructure`), and a unitary fixed by it
has determinant `1` (`Matrix.det_eq_one_of_quaternionicStructure_eq`). -/
theorem det_levelFieldN_eq_one {N K : ℕ} [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
    (hU : ∀ l, (U l : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
    (hloops : TowerLoopsNear (Matrix (Fin 2) (Fin 2) ℂ) L N K 2 U) :
    ∀ d i, i + d = K → ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      (levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) L N K U i l : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
  intro d
  induction d with
  | zero =>
    intro i hi l
    obtain rfl : i = K := by omega
    rw [levelFieldN_self]
    exact hU l
  | succ d ih =>
    intro i hi l
    have hiK : i < K := by omega
    have hfix := map_quaternionicStructure_comp_of_det _ (ih (i + 1) (by omega))
    have hB := blockAverage_map_quaternionicStructure (Pi.single · 1) L
      (levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) L N K U (i + 1))
      (torusBlockCenter L (towerSize L N i) l.site) l.dir (hloops i hiK l)
    rw [hfix] at hB
    rw [levelFieldN_succ U hiK]
    exact Matrix.det_eq_one_of_quaternionicStructure_eq
      (torusBlockAverageMap L (towerSize L N i)
        (levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) L N K U (i + 1)) l).2
      (congrArg Subtype.val hB).symm

omit [Fintype ι] [LinearOrder ι] in
/-- The transport along an equality of levels commutes with a pointwise map. -/
theorem levelCast_comp {A : Type*} [CStarAlgebra A] {N : ℕ} {m n : ℕ} (h : m = n)
    (f : selfAdjoint A → selfAdjoint A) (Y : LatticeLink (ι → ZMod (towerSize L N m)) ι →
      selfAdjoint A) :
    levelCast ι A L N h (fun l ↦ f (Y l)) = fun l ↦ f (levelCast ι A L N h Y l) := by
  subst h
  rfl

end LatticeGauge


namespace LatticeGauge

open Complex
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **The step matrices of the Gaussian tower do not couple the centre and `su(2)`** at the
backgrounds on `SU(2)` whose loops are near `1`: for a basis `b` of the Hermitian `2 × 2` matrices
each of whose vectors is traceless or central, there is `r₀ > 0` such that on every tower, at every
`U` with `det U(l) = 1` on every link and loops of every level within `r₀` of `1`, every step matrix
`gaussianStepMatrix b U j` vanishes at `((x, a), (y, a'))` and at `((x, a'), (y, a))` for a
traceless `b a` and a central `b a'`. Every averaged field is on `SU(2)`
(`det_levelFieldN_eq_one`), and the one-step linearised average commutes with the trace reflection
(`exists_stepAverageDeriv_traceReflection`), which is `1` on the traceless and `-1` on the central
coordinates (`repr_traceReflection_of_traceless`, `repr_traceReflection_of_central`). -/
theorem exists_gaussianStepMatrix_eq_zero_of_traceless_of_central {κ : Type*} [Fintype κ]
    [DecidableEq κ] (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (hb : ∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1) :
    ∃ r₀ > 0, ∀ (N K : ℕ) [NeZero N]
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ)),
      (∀ l, (U l : Matrix (Fin 2) (Fin 2) ℂ).det = 1) →
      TowerLoopsNear (Matrix (Fin 2) (Fin 2) ℂ) L N K r₀ U → ∀ (j : ℕ) {a a' : κ},
      Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 → (∃ c : ℝ, b a' = c • 1) →
      ∀ x y, gaussianStepMatrix b U j (x, a) (y, a') = 0 ∧
        gaussianStepMatrix b U j (x, a') (y, a) = 0 := by
  obtain ⟨r₀, hr₀, H⟩ := exists_stepAverageDeriv_traceReflection (ι := ι)
  obtain ⟨r, hr⟩ := exists_traceReflection
  refine ⟨min r₀ 2, lt_min hr₀ two_pos, fun N K _ U hU hloops j a a' ha ha' x y ↦ ?_⟩
  by_cases hj : j < K
  swap
  · simp [gaussianStepMatrix, hj]
  have hlev := det_levelFieldN_eq_one U hU
    (fun i hi c t ht ↦ (hloops i hi c t ht).trans_le (min_le_right _ _))
  have hW : ∀ l, (levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) L N K U (K - (j + 1) + 1) l :
      Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
    hlev (K - (K - (j + 1) + 1)) (K - (j + 1) + 1) (by omega)
  have hq₀ := H L (towerSize L N (K - (j + 1)))
    (levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) L N K U (K - (j + 1) + 1)) hW
    (fun c t ht ↦ (hloops (K - (j + 1)) (by omega) c t ht).trans_le (min_le_left _ _)) r hr
  have hq : ∀ (Y : LatticeLink (ι → ZMod (towerSize L N (K - (j + 1) + 1))) ι →
      selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))
      (c : LatticeLink (ι → ZMod (towerSize L N (K - (j + 1)))) ι),
      stepAverageDeriv L (towerSize L N (K - (j + 1)))
        (levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) L N K U (K - (j + 1) + 1)) (fun l ↦ r (Y l)) c =
      r (stepAverageDeriv L (towerSize L N (K - (j + 1)))
        (levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) L N K U (K - (j + 1) + 1)) Y c) :=
    fun Y c ↦ hq₀ Y c
  have hbasis (i : ℕ) (z : LatticeLink (ι → ZMod (towerSize L N i)) ι) (a₀ : κ) :
      levelBasis b i (z, a₀) = Pi.single z (b a₀) := by
    rw [levelBasis, Module.Basis.reindex_apply, Equiv.sigmaEquivProd_symm_apply, Pi.basis_apply]
  have hK : K - j = K - (j + 1) + 1 := by omega
  have hentry (u : κ) (z : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι)
      (c : levelCoordIndex ι κ L N (K - (j + 1))) :
      gaussianStepMatrix b U j c (z, u) = b.repr (stepAverageDeriv L (towerSize L N (K - (j + 1)))
        (levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) L N K U (K - (j + 1) + 1))
        (levelCast ι (Matrix (Fin 2) (Fin 2) ℂ) L N hK (Pi.single z (b u))) c.1) c.2 := by
    unfold gaussianStepMatrix
    rw [dite_eq_left hj, LinearMap.toMatrix_apply, hbasis, levelBasis_repr_apply]
    rfl
  have hodd (u : κ) (z : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι) (ε : ℝ)
      (hu : r (b u) = ε • b u) (c : LatticeLink (ι → ZMod (towerSize L N (K - (j + 1)))) ι) :
      r (stepAverageDeriv L (towerSize L N (K - (j + 1)))
        (levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) L N K U (K - (j + 1) + 1))
        (levelCast ι (Matrix (Fin 2) (Fin 2) ℂ) L N hK (Pi.single z (b u))) c) =
      ε • stepAverageDeriv L (towerSize L N (K - (j + 1)))
        (levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) L N K U (K - (j + 1) + 1))
        (levelCast ι (Matrix (Fin 2) (Fin 2) ℂ) L N hK (Pi.single z (b u))) c := by
    have e₂ : (fun l ↦ r (levelCast ι (Matrix (Fin 2) (Fin 2) ℂ) L N hK (Pi.single z (b u)) l)) =
        ε • levelCast ι (Matrix (Fin 2) (Fin 2) ℂ) L N hK (Pi.single z (b u)) := by
      refine (levelCast_comp hK (⇑r) (Pi.single z (b u))).symm.trans ?_
      rw [show (fun l : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι ↦
          r ((Pi.single z (b u) : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι →
            selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) l)) = ε • Pi.single z (b u) from
        funext fun l ↦ by rw [Pi.apply_single (fun _ ↦ r) (fun _ ↦ map_zero r), hu,
          Pi.single_smul, Pi.smul_apply], map_smul]
    refine (hq _ c).symm.trans ?_
    refine (congrArg (fun Y ↦ stepAverageDeriv L (towerSize L N (K - (j + 1)))
      (levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) L N K U (K - (j + 1) + 1)) Y c) e₂).trans ?_
    exact congrFun (map_smul (stepAverageDeriv L (towerSize L N (K - (j + 1)))
      (levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) L N K U (K - (j + 1) + 1))) ε
      (levelCast ι (Matrix (Fin 2) (Fin 2) ℂ) L N hK (Pi.single z (b u)))) c
  obtain ⟨c, hc⟩ := ha'
  have hra : r (b a) = (1 : ℝ) • b a := by
    rw [one_smul]
    exact Subtype.ext (by rw [hr, ha, zero_smul, sub_zero])
  have hra' : r (b a') = (-1 : ℝ) • b a' := by
    rw [neg_one_smul, hc]
    exact traceReflection_smul_one (fun Y ↦ hr Y) c
  constructor
  · rw [hentry]
    have h1 := hodd a' y (-1) hra' x
    have h2 := repr_traceReflection_of_traceless b hb hr (stepAverageDeriv L
      (towerSize L N (K - (j + 1))) (levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) L N K U
        (K - (j + 1) + 1)) (levelCast ι (Matrix (Fin 2) (Fin 2) ℂ) L N hK
          (Pi.single y (b a'))) x) ha
    rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
    change _ = 0
    linarith
  · rw [hentry]
    have h1 := hodd a y 1 hra x
    have h2 := repr_traceReflection_of_central b hb hr (stepAverageDeriv L
      (towerSize L N (K - (j + 1))) (levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) L N K U
        (K - (j + 1) + 1)) (levelCast ι (Matrix (Fin 2) (Fin 2) ℂ) L N hK
          (Pi.single y (b a))) x) ⟨c, hc⟩
    rw [h1, one_smul] at h2
    change _ = 0
    linarith

end LatticeGauge

namespace LatticeGauge

open Complex
open scoped _root_.Matrix Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

omit [Fintype ι] [NeZero L] in
/-- **The constant curvature backgrounds along a traceless generator are on `SU(2)`**:
`det exp (i B t₀) = exp (i B tr t₀) = 1` (`Matrix.det_exp_l2Op`). -/
theorem det_coe_curvatureBackground_eq_one {N K : ℕ} [NeZero N]
    {t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)}
    (ht₀ : Matrix.trace (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = 0) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
    (c : ι → ℝ) (s : ℝ) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    (curvatureBackground L N K t₀ θ c s l : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
  rw [coe_curvatureBackground_apply, Matrix.det_exp_l2Op, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul, ht₀]
  simp

/-- **The saddle matrix of the tower at the constant curvature backgrounds along a traceless
generator does not couple the centre and `su(2)`**: for a basis `b` of the Hermitian `2 × 2`
matrices each of whose vectors is traceless or central and `τ = α re tr`, there is `κ₀ > 0` such
that on every tower with fluxes quantized along a traceless `t₀` and `|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`,
every entry of `Σ = [[A + σ_totᵀ σ_tot, Q_kᵀ], [-Q_k, 0]]` at `U_s` between an index whose basis
vector is traceless and one whose basis vector is not vanishes, at every `s` in the regime
(`towerHessianMatrix_eq_zero_of_traceless_of_central`,
`exists_gaussianStepMatrix_eq_zero_of_traceless_of_central`; the axial slices select one basis
index; `Matrix.towerConstraint_apply_eq_zero_of_not_iff`,
`Matrix.towerSlice_apply_eq_zero_of_not_iff`). -/
theorem exists_fromBlocks_curvatureBackground_apply_eq_zero_of_not_iff [Nonempty ι] {κ : Type*}
    [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (hb : ∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1)
    {τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ} {α : ℝ} (hτ : ∀ x, τ x = α * (Matrix.trace x).re)
    (o : List ι) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N] (t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)),
      Matrix.trace (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = 0 →
      ∀ (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s Θ : ℝ),
      IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ → ∀ k ≤ K,
      ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s)) k →
      ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s))
        (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
      ∀ i j, ¬(Sum.elim (fun x : levelCoordIndex ι κ L N (K - 0) ↦
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)
          (fun x : levelCoordIndex ι κ L N (K - k) ↦
            Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) i ↔
        Sum.elim (fun x : levelCoordIndex ι κ L N (K - 0) ↦
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)
          (fun x : levelCoordIndex ι κ L N (K - k) ↦
            Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) j) →
      Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ (curvatureBackground L N K t₀ θ c s)
        k 0 + Sᵀ * S) Qᵀ (-Q) 0 i j = 0 := by
  obtain ⟨r₀, hr₀, Hq⟩ := exists_gaussianStepMatrix_eq_zero_of_traceless_of_central (ι := ι)
    (L := L) b hb
  obtain ⟨κ₁, hκ₁, Hl⟩ := exists_towerLoopsNear_curvatureBackground (ι := ι)
    (A := Matrix (Fin 2) (Fin 2) ℂ) L hr₀
  refine ⟨κ₁, hκ₁, fun N K _ t₀ ht₀ θ c s Θ hq hΘ hκ k hk Q hQ S hS ↦ ?_⟩
  have hU := det_coe_curvatureBackground_eq_one (L := L) (N := N) (K := K) ht₀ θ c s
  have hloops := Hl N K t₀ θ c s Θ hq hΘ hκ
  have hcls : ∀ a a' : κ, ¬(Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
      Matrix.trace (b a' : Matrix (Fin 2) (Fin 2) ℂ) = 0) →
      (Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∧ ∃ c : ℝ, b a' = c • 1) ∨
      (Matrix.trace (b a' : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∧ ∃ c : ℝ, b a = c • 1) := by
    intro a a' h
    rcases hb a with ha | ha <;> rcases hb a' with ha' | ha'
    · exact absurd (iff_of_true ha ha') h
    · exact Or.inl ⟨ha, ha'⟩
    · exact Or.inr ⟨ha', ha⟩
    · exfalso
      refine h (iff_of_false (fun h₀ ↦ ?_) (fun h₀ ↦ ?_))
      · obtain ⟨c₁, hc₁⟩ := ha
        rw [hc₁, selfAdjoint.val_smul, selfAdjoint.val_one, Matrix.trace_smul, Matrix.trace_one,
          Fintype.card_fin] at h₀
        have hc0 : c₁ = 0 := by simpa using congrArg Complex.re h₀
        exact b.ne_zero a (by rw [hc₁, hc0, zero_smul])
      · obtain ⟨c₁, hc₁⟩ := ha'
        rw [hc₁, selfAdjoint.val_smul, selfAdjoint.val_one, Matrix.trace_smul, Matrix.trace_one,
          Fintype.card_fin] at h₀
        have hc0 : c₁ = 0 := by simpa using congrArg Complex.re h₀
        exact b.ne_zero a' (by rw [hc₁, hc0, zero_smul])
  have hstep : ∀ j (x : levelCoordIndex ι κ L N (K - (j + 1)))
      (y : levelCoordIndex ι κ L N (K - j)),
      ¬(Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) →
      gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s) j x y = 0 := by
    rintro j ⟨x, a⟩ ⟨y, a'⟩ h
    rcases hcls a a' h with ⟨ha, ha'⟩ | ⟨ha', ha⟩
    · exact (Hq N K _ hU hloops j ha ha' x y).1
    · exact (Hq N K _ hU hloops j ha' ha x y).2
  have hH : ∀ x y : levelCoordIndex ι κ L N K,
      ¬(Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) →
      towerHessianMatrix b τ Finset.univ (curvatureBackground L N K t₀ θ c s) k 0 x y = 0 := by
    rintro ⟨x, a⟩ ⟨y, a'⟩ h
    rcases hcls a a' h with ⟨ha, ha'⟩ | ⟨ha', ha⟩
    · exact (towerHessianMatrix_eq_zero_of_traceless_of_central b hτ _ _ hU k ha ha' x y).1
    · exact (towerHessianMatrix_eq_zero_of_traceless_of_central b hτ _ _ hU k ha' ha y x).2
  have hσ : ∀ d (g : towerGaugeIndex ι κ L N K k d) (x : levelCoordIndex ι κ L N (K - d)),
      ¬(Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) →
      levelAxialSlice ι κ L N K o k d g x = 0 := by
    intro d g x h
    simp only [levelAxialSlice, Matrix.of_apply]
    rw [ite_eq_right_iff]
    rintro ⟨-, h'⟩
    exact absurd (by rw [h']) h
  have hQc := Matrix.towerConstraint_apply_eq_zero_of_not_iff
    (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
    (fun j x ↦ Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)
    (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s)) hstep k
  have hSc := Matrix.towerSlice_apply_eq_zero_of_not_iff
    (Y := fun j ↦ levelCoordIndex ι κ L N (K - j)) (G := fun j ↦ towerGaugeIndex ι κ L N K k j)
    (fun j x ↦ Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)
    (fun j g ↦ Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)
    (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s)) hstep
    (levelAxialSlice ι κ L N K o k 0) (hσ 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1))
    (fun j ↦ hσ (j + 1)) k
  rw [← hQ] at hQc
  rw [← hS] at hSc
  rintro (i | i) (j | j) hij
  · rw [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, hH i j hij, zero_add]
    exact Matrix.mul_apply_eq_zero_of_not_iff (fun i' k' h' ↦ hSc k' i' fun h'' ↦ h' h''.symm)
      hSc i j hij
  · rw [Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply]
    exact hQc j i fun h' ↦ hij h'.symm
  · rw [Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, hQc i j hij, neg_zero]
  · rw [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]

end LatticeGauge


namespace LatticeGauge

open Complex
open scoped _root_.Matrix Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **The saddle determinant of the tower of `U(2)` at the constant curvature backgrounds along a
traceless generator is the product of its `su(2)` and its central parts** (the factorisation of
the sector determinant, at every flux of the regime): for a basis `b` of the Hermitian `2 × 2`
matrices each of whose vectors is traceless or central and `τ = α re tr`, there is `κ₀ > 0` such
that on every tower with fluxes quantized along a traceless `t₀` and `|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`,
`det Σ = det Σ_{su(2)} · det Σ_c` for `Σ = [[A + σ_totᵀ σ_tot, Q_kᵀ], [-Q_k, 0]]` at `U_s`,
`Σ_{su(2)}` its block on the indices whose basis vector is traceless (the saddle matrix of the
tower of `SU(2)` in the basis of the traceless vectors of `b`) and `Σ_c` its block on the others
(`exists_fromBlocks_curvatureBackground_apply_eq_zero_of_not_iff`, `Matrix.twoBlockTriangular_det`).
-/
theorem exists_det_fromBlocks_curvatureBackground_eq_mul_toSquareBlockProp [Nonempty ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (hb : ∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1)
    {τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ} {α : ℝ} (hτ : ∀ x, τ x = α * (Matrix.trace x).re)
    (o : List ι) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N] (t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)),
      Matrix.trace (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = 0 →
      ∀ (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s Θ : ℝ),
      IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ → ∀ k ≤ K,
      ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s)) k →
      ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s))
        (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
      ∀ [DecidableEq (levelCoordIndex ι κ L N (K - 0) ⊕ levelCoordIndex ι κ L N (K - k))],
      ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
        (curvatureBackground L N K t₀ θ c s) k 0 + Sᵀ * S) Qᵀ (-Q) 0 →
      ∀ p, p = Sum.elim (fun x : levelCoordIndex ι κ L N (K - 0) ↦
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)
          (fun x : levelCoordIndex ι κ L N (K - k) ↦
            Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) →
      ∀ [DecidablePred p],
        R.det = (R.toSquareBlockProp p).det * (R.toSquareBlockProp fun i ↦ ¬p i).det := by
  refine (exists_fromBlocks_curvatureBackground_apply_eq_zero_of_not_iff (L := L) b hb hτ
    o).elim fun κ₀ hκ₀ ↦ ⟨κ₀, hκ₀.1, fun N K _ t₀ ht₀ θ c s Θ hq hΘ hκ k hk Q hQ S hS _ R hR p hp
      _ ↦ ?_⟩
  have H := hκ₀.2 N K t₀ ht₀ θ c s Θ hq hΘ hκ k hk Q hQ S hS
  rw [← hR, ← hp] at H
  exact Matrix.twoBlockTriangular_det R p fun i hi j hj ↦ H i j fun h ↦ hi (h.2 hj)

end LatticeGauge

namespace LatticeGauge

open Complex

/-- **The basis `(1, σ₁, σ₂, σ₃)` of the Hermitian `2 × 2` matrices** (witness of the hypothesis
`hb` of `exists_gaussianStepMatrix_eq_zero_of_traceless_of_central` and of
`exists_det_fromBlocks_curvatureBackground_eq_mul_toSquareBlockProp`): there is a real basis
indexed by `Option (Fin 3)` with `b none = 1` and `b (some a)` the Pauli matrix `σ_a`, each of its
vectors is traceless or central, and it is orthonormal for the print's `τ = ½ re tr`
(`Matrix.trace_pauli`, `Matrix.trace_pauli_mul_pauli`); its traceless vectors are the print's
`t_a` ([CA] I `original.tex` L3882-3893: `tr` with `tr 1 = 1`, an orthonormal basis `t_a` of the
traceless Hermitian matrices). -/
theorem exists_basis_one_pauli :
    ∃ b : Module.Basis (Option (Fin 3)) ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)),
      (b none : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∧
      (∀ a, (b (some a) : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.pauli a) ∧
      (∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1) ∧
      ∀ a a', (1 / 2 : ℝ) * (Matrix.trace ((b a : Matrix (Fin 2) (Fin 2) ℂ) *
        (b a' : Matrix (Fin 2) (Fin 2) ℂ))).re =
        if a = a' then 1 else 0 := by
  let v : Option (Fin 3) → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := fun o ↦
    o.elim 1 fun a ↦ ⟨Matrix.pauli a, Matrix.isHermitian_pauli a⟩
  have hv : ∀ a a', (1 / 2 : ℝ) * (Matrix.trace ((v a : Matrix (Fin 2) (Fin 2) ℂ) *
      (v a' : Matrix (Fin 2) (Fin 2) ℂ))).re =
      if a = a' then 1 else 0 := by
    rintro (_ | a) (_ | a')
    · simp [v, Matrix.trace_one]
    · simp [v, Matrix.trace_pauli]
    · simp [v, Matrix.trace_pauli]
    · simp only [v, Option.elim_some, Matrix.trace_pauli_mul_pauli, Option.some.injEq]
      split_ifs <;> norm_num
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a'
    have h := congrArg (fun Y : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ↦
      (1 / 2 : ℝ) * (Matrix.trace ((Y : Matrix (Fin 2) (Fin 2) ℂ) *
        (v a' : Matrix (Fin 2) (Fin 2) ℂ))).re) hg
    simp only [AddSubmonoidClass.coe_finsetSum, selfAdjoint.val_smul, Finset.sum_mul,
      Matrix.trace_sum, Complex.re_sum, Finset.mul_sum, Matrix.smul_mul, Matrix.trace_smul,
      Complex.real_smul, Complex.re_ofReal_mul, ZeroMemClass.coe_zero, zero_mul,
      Matrix.trace_zero, Complex.zero_re, mul_zero] at h
    have h' : ∀ a, (1 / 2 : ℝ) * (g a * (Matrix.trace ((v a : Matrix (Fin 2) (Fin 2) ℂ) *
        (v a' : Matrix (Fin 2) (Fin 2) ℂ))).re) = g a * (if a = a' then 1 else 0) := fun a ↦ by
      rw [← hv a a']
      ring
    rw [Finset.sum_congr rfl fun a _ ↦ h' a] at h
    simpa using h
  have hcard : Fintype.card (Option (Fin 3)) =
      Module.finrank ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [Module.finrank_eq_card_basis Matrix.hermitianBasis]
    simp
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli hcard, ?_, fun a ↦ ?_, fun a ↦ ?_,
    fun a a' ↦ ?_⟩
  · rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    rfl
  · rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    rfl
  · rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    rcases a with _ | a
    · exact Or.inr ⟨1, by simp [v]⟩
    · exact Or.inl (Matrix.trace_pauli a)
  · rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact hv a a'

end LatticeGauge

namespace LatticeGauge

open Complex
open scoped Matrix.Norms.L2Operator

/-- **The coordinates of a traceless element on a central basis vector vanish**: for a basis `b`
of the Hermitian `2 × 2` matrices each of whose vectors is traceless or central, `b.repr v a = 0`
when `tr v = 0` and `b a` is central (`repr_traceReflection_of_central`). -/
theorem repr_apply_eq_zero_of_trace_eq_zero {κ : Type*}
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (hb : ∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1)
    {v : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)}
    (hv : Matrix.trace (v : Matrix (Fin 2) (Fin 2) ℂ) = 0) {a : κ} (ha : ∃ c : ℝ, b a = c • 1) :
    b.repr v a = 0 := by
  obtain ⟨r, hr⟩ := exists_traceReflection
  have hrv : r v = v := Subtype.ext (by rw [hr, hv, zero_smul, sub_zero])
  have H := repr_traceReflection_of_central b hb hr v ha
  rw [hrv] at H
  linarith

/-- **The coordinates of a central element on a traceless basis vector vanish**: for a basis `b`
of the Hermitian `2 × 2` matrices each of whose vectors is traceless or central, `b.repr v a = 0`
when `v` is central and `tr (b a) = 0` (`repr_traceReflection_of_traceless`). -/
theorem repr_apply_eq_zero_of_eq_smul_one {κ : Type*}
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (hb : ∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1)
    {v : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)} (hv : ∃ c : ℝ, v = c • 1) {a : κ}
    (ha : Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0) : b.repr v a = 0 := by
  obtain ⟨r, hr⟩ := exists_traceReflection
  obtain ⟨c, rfl⟩ := hv
  have H := repr_traceReflection_of_traceless b hb hr (c • 1) ha
  rw [traceReflection_smul_one (fun Y ↦ hr Y), map_neg, Finsupp.neg_apply] at H
  linarith

end LatticeGauge

namespace LatticeGauge

open Complex
open scoped Matrix.Norms.L2Operator

/-- **The gauge direction of a traceless generator is traceless**: the conjugation by a unitary
preserves the trace. -/
theorem trace_gaugeDirection_apply_eq_zero {X ι : Type*} [AddGroup X] (e : ι → X)
    (W : LatticeLink X ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
    {ω : X → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)}
    (hω : ∀ x, Matrix.trace (ω x : Matrix (Fin 2) (Fin 2) ℂ) = 0) (l : LatticeLink X ι) :
    Matrix.trace (gaugeDirection e W ω l : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  rw [coe_gaugeDirection_apply, Matrix.trace_sub, Matrix.trace_mul_cycle,
    Unitary.star_mul_self_of_mem (W l).2, Matrix.one_mul, hω, hω, sub_zero]

/-- **The gauge direction of a central generator is central**: the conjugation by a unitary fixes
the centre. -/
theorem exists_gaugeDirection_apply_eq_smul_one {X ι : Type*} [AddGroup X] (e : ι → X)
    (W : LatticeLink X ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
    {ω : X → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)} (hω : ∀ x, ∃ c : ℝ, ω x = c • 1)
    (l : LatticeLink X ι) : ∃ c : ℝ, gaugeDirection e W ω l = c • 1 := by
  obtain ⟨c₁, h₁⟩ := hω l.site
  obtain ⟨c₂, h₂⟩ := hω (l.target e)
  refine ⟨c₁ - c₂, Subtype.ext ?_⟩
  simp only [coe_gaugeDirection_apply, h₁, h₂, selfAdjoint.val_smul, selfAdjoint.val_one,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Unitary.mul_star_self_of_mem (W l).2,
    sub_smul, AddSubgroupClass.coe_sub]

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **The gauge-direction matrix of the tower of `U(2)` does not couple the centre and `su(2)`**:
for a basis `b` of the Hermitian `2 × 2` matrices each of whose vectors is traceless or central,
at every background `U` on `U(2)` and every depth `k`, the entry of `D(U)` between a coordinate
`(l, a)` and a column whose basis vector is traceless while `b a` is not, or conversely,
vanishes (`trace_gaugeDirection_apply_eq_zero`, `exists_gaugeDirection_apply_eq_smul_one`,
`repr_apply_eq_zero_of_trace_eq_zero`, `repr_apply_eq_zero_of_eq_smul_one`). -/
theorem towerGaugeMatrix_apply_eq_zero_of_not_iff {κ : Type*}
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (hb : ∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1)
    {N K : ℕ} [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
    (k : ℕ) (i : levelCoordIndex ι κ L N K)
    (g : towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1))
    (h : ¬(Matrix.trace (b i.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
      Matrix.trace (b (towerGaugeIndex.basisIndex g) : Matrix (Fin 2) (Fin 2) ℂ) = 0)) :
    towerGaugeMatrix b U k i g = 0 := by
  have hcen : ∀ a : κ, (∃ c : ℝ, b a = c • 1) →
      Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by
    rintro a ⟨c, hc⟩ h0
    rw [hc, selfAdjoint.val_smul, selfAdjoint.val_one, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin] at h0
    have hc0 : c = 0 := by simpa using congrArg Complex.re h0
    exact b.ne_zero a (by rw [hc, hc0, zero_smul])
  rw [towerGaugeMatrix, Matrix.of_apply, levelBasis_repr_apply]
  rcases hb (towerGaugeIndex.basisIndex g) with ht | hc
  · refine repr_apply_eq_zero_of_trace_eq_zero b hb
      (trace_gaugeDirection_apply_eq_zero _ U (fun x ↦ ?_) i.1)
      ((hb i.2).resolve_left fun h0 ↦ h (iff_of_true h0 ht))
    by_cases hx : x = towerGaugeIndex.site g
    · rw [hx, Pi.single_eq_same]
      exact ht
    · rw [Pi.single_eq_of_ne hx, ZeroMemClass.coe_zero, Matrix.trace_zero]
  · refine repr_apply_eq_zero_of_eq_smul_one b hb
      (exists_gaugeDirection_apply_eq_smul_one _ U (fun x ↦ ?_) i.1)
      ((hb i.2).resolve_right fun hci ↦ h (iff_of_false (hcen _ hci) (hcen _ hc)))
    by_cases hx : x = towerGaugeIndex.site g
    · rw [hx, Pi.single_eq_same]
      exact hc
    · exact ⟨0, by rw [Pi.single_eq_of_ne hx, zero_smul]⟩

end LatticeGauge

namespace LatticeGauge

open Complex
open scoped _root_.Matrix Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **The normaliser of the tower of `SU(2)` at the constant curvature backgrounds is one
determinant**: for `L ≥ 2`, a basis `b` of the Hermitian `2 × 2` matrices each of whose vectors is
traceless or central and orthonormal for `τ = α re tr`, there is `κ₀ > 0` such that on every tower
with `2 R < L N`, fluxes quantized along a traceless `t₀` and `|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`, for every
`k ≤ K`, the tower of `SU(2)` (the steps `q_j`, the Hessian `A` and the axial slices of the tower
of `U(2)` at `U_s`, restricted to the coordinates and the gauge parameters whose basis vector is
traceless) has the normaliser
`∑_{j<k} log Z^{(j)}_{su(2)} = (n_0' - n_k')/2 log 2π - ½ log det Σ_{su(2)}`, with
`Σ_{su(2)}` the block on the traceless indices of the saddle matrix
`Σ = [[A + σ_totᵀ σ_tot, Q_kᵀ], [-Q_k, 0]]` of the tower of `U(2)` at `U_s`, and
`det Σ_{su(2)} > 0` (`Matrix.towerLogNormaliser_submatrix_eq_sub_log_det_toSquareBlockProp`; the
class-diagonality of the steps, the Hessian, the slices and the gauge directions:
`exists_gaussianStepMatrix_eq_zero_of_traceless_of_central`,
`towerHessianMatrix_eq_zero_of_traceless_of_central`, `towerGaugeMatrix_apply_eq_zero_of_not_iff`;
the hypotheses of the tower of `U(2)`:
`towerLogNormaliser_eq_sub_log_det_fromBlocks_curvatureBackground`).
-/
theorem towerLogNormaliser_traceless_eq_sub_log_det_curvatureBackground [Nonempty ι]
    (hL : 2 ≤ L) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (hb : ∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1)
    [DecidablePred fun a : κ ↦ Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0]
    {τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ} {α : ℝ} (hτ : ∀ x, τ x = α * (Matrix.trace x).re)
    (hbτ : ∀ a a', τ ((b a : Matrix (Fin 2) (Fin 2) ℂ) * b a') = if a = a' then 1 else 0)
    {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N], 2 * stepFrameRadius ι L < L * N →
      ∀ (t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)),
      Matrix.trace (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = 0 →
      ∀ (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s Θ : ℝ),
      IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ → ∀ k ≤ K,
      ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s)) k →
      ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s))
        (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
      ∀ [DecidableEq (levelCoordIndex ι κ L N (K - 0) ⊕ levelCoordIndex ι κ L N (K - k))],
      ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
        (curvatureBackground L N K t₀ θ c s) k 0 + Sᵀ * S) Qᵀ (-Q) 0 →
      ∀ p, p = Sum.elim (fun x : levelCoordIndex ι κ L N (K - 0) ↦
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)
          (fun x : levelCoordIndex ι κ L N (K - k) ↦
            Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) →
      ∀ [DecidablePred p],
      0 < (R.toSquareBlockProp p).det ∧
      Matrix.towerLogNormaliser (Y := fun j ↦ {x : levelCoordIndex ι κ L N (K - j) //
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0})
        (fun j ↦ (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s) j).submatrix
          Subtype.val Subtype.val)
        (fun j ↦ ((levelAxialSlice ι κ L N K o k (j + 1)).submatrix
          (Subtype.val : {g : towerGaugeIndex ι κ L N K k (j + 1) //
            Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} → _) Subtype.val)ᵀ *
          (levelAxialSlice ι κ L N K o k (j + 1)).submatrix Subtype.val Subtype.val)
        ((towerHessianMatrix b τ Finset.univ (curvatureBackground L N K t₀ θ c s) k 0).submatrix
          Subtype.val Subtype.val +
          ((levelAxialSlice ι κ L N K o k 0).submatrix
            (Subtype.val : {g : towerGaugeIndex ι κ L N K k 0 //
              Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} → _) Subtype.val)ᵀ *
          (levelAxialSlice ι κ L N K o k 0).submatrix Subtype.val Subtype.val) k =
        ((Fintype.card {x : levelCoordIndex ι κ L N (K - 0) //
            Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} : ℝ) -
          Fintype.card {x : levelCoordIndex ι κ L N (K - k) //
            Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0}) / 2 *
            Real.log (2 * Real.pi) -
          Real.log (R.toSquareBlockProp p).det / 2 := by
  have hτc : ∀ x y : Matrix (Fin 2) (Fin 2) ℂ, τ (x * y) = τ (y * x) := fun x y ↦ by
    rw [hτ, hτ, Matrix.trace_mul_comm]
  obtain ⟨κ₁, hκ₁, Hσ⟩ := exists_curvatureBackground_abs_det_towerSlice_mul_towerGaugeMatrix
    (A := Matrix (Fin 2) (Fin 2) ℂ) L b ho ho'
  obtain ⟨κ₂, hκ₂, Hq⟩ := exists_curvatureBackground_isUnit_det_gaussianStepMatrix (ι := ι) L b
  obtain ⟨r₃, hr₃, HQ⟩ := exists_towerConstraint_mul_towerGaugeMatrix_uniform (ι := ι)
    (A := Matrix (Fin 2) (Fin 2) ℂ) (L := L) b
  obtain ⟨κ₃, hκ₃, Hl⟩ := exists_towerLoopsNear_curvatureBackground (ι := ι)
    (A := Matrix (Fin 2) (Fin 2) ℂ) L hr₃
  obtain ⟨κ₄, hκ₄, HP⟩ :=
    posDef_towerHessianMatrix_add_curvatureBackground (ι := ι) hL b τ hτc hbτ ho ho'
  obtain ⟨r₀, hr₀, Hc⟩ := exists_gaussianStepMatrix_eq_zero_of_traceless_of_central (ι := ι)
    (L := L) b hb
  obtain ⟨κ₅, hκ₅, Hl'⟩ := exists_towerLoopsNear_curvatureBackground (ι := ι)
    (A := Matrix (Fin 2) (Fin 2) ℂ) L hr₀
  refine ⟨min κ₁ (min κ₂ (min κ₃ (min κ₄ κ₅))),
    lt_min hκ₁ (lt_min hκ₂ (lt_min hκ₃ (lt_min hκ₄ hκ₅))),
    fun N K _ hN t₀ ht₀ θ c s Θ hq hΘ hκ k hk Q hQ S hS _ R hR p hp _ ↦ ?_⟩
  have h₁ := hκ.trans (min_le_left _ _)
  have h₂ := (hκ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have h₃ := ((hκ.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have h₄ := (((hκ.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_left _ _)
  have h₅ := (((hκ.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_right _ _)
  have hPD := HP N K hN t₀ θ c s Θ hq hΘ h₄ _ rfl k hk Q hQ S hS
  have e : Qᵀ * (((L : ℝ) ^ k) ^ ((Fintype.card ι : ℤ) - 4) •
      (1 : Matrix (levelCoordIndex ι κ L N (K - k)) (levelCoordIndex ι κ L N (K - k)) ℝ)) * Q =
      ((L : ℝ) ^ k) ^ ((Fintype.card ι : ℤ) - 4) • (Qᵀ * Q) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [← e] at hPD
  have hU := det_coe_curvatureBackground_eq_one (L := L) (N := N) (K := K) ht₀ θ c s
  have hloops := Hl' N K t₀ θ c s Θ hq hΘ h₅
  have hcen : ∀ a : κ, (∃ c : ℝ, b a = c • 1) →
      Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by
    rintro a ⟨c, hc⟩ h0
    rw [hc, selfAdjoint.val_smul, selfAdjoint.val_one, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin] at h0
    have hc0 : c = 0 := by simpa using congrArg Complex.re h0
    exact b.ne_zero a (by rw [hc, hc0, zero_smul])
  have hstep : ∀ j (x : levelCoordIndex ι κ L N (K - (j + 1)))
      (y : levelCoordIndex ι κ L N (K - j)),
      ¬(Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) →
      gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s) j x y = 0 := by
    rintro j ⟨x, a⟩ ⟨y, a'⟩ h
    rcases hb a with ha | ha
    · exact (Hc N K _ hU hloops j ha ((hb a').resolve_left fun h' ↦ h (iff_of_true ha h'))
        x y).1
    · exact (Hc N K _ hU hloops j ((hb a').resolve_right fun h' ↦
        h (iff_of_false (hcen a ha) (hcen a' h'))) ha x y).2
  have hH : ∀ x y : levelCoordIndex ι κ L N (K - 0),
      ¬(Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) →
      towerHessianMatrix b τ Finset.univ (curvatureBackground L N K t₀ θ c s) k 0 x y = 0 := by
    rintro ⟨x, a⟩ ⟨y, a'⟩ h
    rcases hb a with ha | ha
    · exact (towerHessianMatrix_eq_zero_of_traceless_of_central b hτ _ _ hU k ha
        ((hb a').resolve_left fun h' ↦ h (iff_of_true ha h')) x y).1
    · exact (towerHessianMatrix_eq_zero_of_traceless_of_central b hτ _ _ hU k
        ((hb a').resolve_right fun h' ↦ h (iff_of_false (hcen a ha) (hcen a' h'))) ha y x).2
  have hσ : ∀ d (g : towerGaugeIndex ι κ L N K k d) (x : levelCoordIndex ι κ L N (K - d)),
      ¬(Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) →
      levelAxialSlice ι κ L N K o k d g x = 0 := by
    intro d g x h
    simp only [levelAxialSlice, Matrix.of_apply]
    rw [ite_eq_right_iff]
    rintro ⟨-, h'⟩
    exact absurd (by rw [h']) h
  obtain ⟨hA, hAD⟩ := towerHessianMatrix_curvatureBackground b τ hτc c hq k k
  have hqk : ∀ j < k, IsUnit (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s) j *
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s) j)ᵀ).det :=
    fun j hj ↦ Hq N K hN t₀ θ c s Θ hq hΘ h₂ j (hj.trans_le hk)
  have hσD := Hσ N K t₀ θ c s Θ hq hΘ h₁ k hk
  subst hQ hS hR hp
  have H := Matrix.towerLogNormaliser_submatrix_eq_sub_log_det_toSquareBlockProp
    (Y := fun j ↦ levelCoordIndex ι κ L N (K - j)) (G := fun j ↦ towerGaugeIndex ι κ L N K k j)
    (fun j (x : levelCoordIndex ι κ L N (K - j)) ↦
      Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)
    (fun j (g : towerGaugeIndex ι κ L N K k j) ↦
      Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)
    (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s)) hstep hA hH
    (levelAxialSlice ι κ L N K o k 0) (hσ 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1))
    (fun j ↦ hσ (j + 1)) k hqk (D := towerGaugeMatrix b (curvatureBackground L N K t₀ θ c s) k)
    (fun i r h ↦ towerGaugeMatrix_apply_eq_zero_of_not_iff b hb _ k i r (by
      rcases r with r | r <;> exact h))
    hAD (HQ N K _ (Hl N K t₀ θ c s Θ hq hΘ h₃) k hk)
    (Ne.isUnit fun h0 ↦ by rw [h0, abs_zero] at hσD; exact zero_ne_one hσD)
    (((L : ℝ) ^ k) ^ ((Fintype.card ι : ℤ) - 4) • 1)
    (fun i i' h ↦ by
      rw [Matrix.smul_apply, Matrix.one_apply_ne (fun h' ↦ h (by rw [h'])), smul_zero])
    hPD
  convert H using 3
  congr

end LatticeGauge

namespace LatticeGauge

open selfAdjoint

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ]

/-- **The columns of the step matrices of the tower at `U_s` along a basis vector commuting with
`t₀` are flat**: there is `κ₀ > 0` such that on every tower with fluxes quantized along `t₀` and
`|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`, for every depth `j` and every column `y` whose basis vector `b y.2`
commutes with `t₀`, `q_j(U_s) x y = q_j(1) x y`: the averaged fields of `U_s` are exponentials of
multiples of `t₀` (`levelFieldN_curvatureBackground`), so the one-step linearised average is flat on
the centraliser-valued generator `δ_y b_{y.2}` (`stepAverageDeriv_eq_one_of_commute`). -/
theorem exists_gaussianStepMatrix_curvatureBackground_eq_one (L : ℕ) [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint A)) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N] (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
      (c : ι → ℝ) (s Θ : ℝ), IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ →
      ∀ (j : ℕ) (x : levelCoordIndex ι κ L N (K - (j + 1)))
        (y : levelCoordIndex ι κ L N (K - j)), Commute (t₀ : A) (b y.2) →
        gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s) j x y =
          gaussianStepMatrix b (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) j
            x y := by
  obtain ⟨r₁, hr₁, Hd⟩ := exists_differentiableAt_stepCoord_levelFieldN (ι := ι) (A := A) (L := L)
  set r := min r₁ (1 / 2)
  have hr : 0 < r := lt_min hr₁ (by norm_num)
  obtain ⟨κ₁, hκ₁, Hl⟩ := exists_towerLoopsNear_curvatureBackground (ι := ι) (A := A) L hr
  have hCl : 0 < Real.pi / (2 * (loopFluxConst ι L + 1)) := by
    have := loopFluxConst_nonneg (ι := ι) L
    positivity
  refine ⟨min κ₁ (Real.pi / (2 * (loopFluxConst ι L + 1))), lt_min hκ₁ hCl,
    fun N K _ t₀ θ c s Θ hq hΘ hκ j x y hy ↦ ?_⟩
  have hUr := Hl N K t₀ θ c s Θ hq hΘ (hκ.trans (min_le_left _ _))
  have hκπ := hκ.trans (min_le_right _ _)
  have hcast : ∀ {m n : ℕ} (h : m = n)
      (Y : LatticeLink (ι → ZMod (towerSize L N m)) ι → selfAdjoint A),
      (∀ l, Commute (t₀ : A) (Y l)) → ∀ l, Commute (t₀ : A) (levelCast ι A L N h Y l) := by
    intro m n h Y hY
    subst h
    exact hY
  unfold gaussianStepMatrix
  split_ifs with hj
  · have hiK : K - (j + 1) < K := by omega
    have hd1 := Hd N K 1 (towerLoopsNear_one hr₁) hiK
    rw [levelFieldN_one] at hd1
    have hY : ∀ l, Commute (t₀ : A) ((levelBasis b (K - j) y : LatticeLink
        (ι → ZMod (towerSize L N (K - j))) ι → selfAdjoint A) l) := fun l ↦ by
      rw [show y = (y.1, y.2) from rfl, levelBasis_apply]
      by_cases hl : l = y.1
      · rw [hl, Pi.single_eq_same]
        exact hy
      · rw [Pi.single_eq_of_ne hl, ZeroMemClass.coe_zero]
        exact Commute.zero_right _
    have hV : ∀ l (a : A), Commute (t₀ : A) a → Commute
        (levelFieldN A L N K (curvatureBackground L N K t₀ θ c s) (K - (j + 1) + 1) l : A) a := by
      intro l a ha
      rw [levelFieldN_curvatureBackground hq hΘ hκπ (by omega : K - (j + 1) + 1 ≤ K)]
      exact commute_coe_expUnitary_smul ha _
    have hq' := stepAverageDeriv_eq_one_of_commute (L := L) (M := towerSize L N (K - (j + 1)))
      (t₀ := t₀) (V := levelFieldN A L N K (curvatureBackground L N K t₀ θ c s) (K - (j + 1) + 1))
      hV (fun c' t ht ↦ (hUr _ hiK c' t ht).trans_le (min_le_right _ _))
      (Hd N K _ (fun j' hj' c' t ht ↦ (hUr j' hj' c' t ht).trans_le (min_le_left _ _)) hiK) hd1
      (Y := levelCast ι A L N (by omega : K - j = K - (j + 1) + 1) (levelBasis b (K - j) y))
      (hcast (n := K - (j + 1) + 1) (by omega) _ hY)
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, levelFieldN_one]
    exact congrArg (fun w ↦ (levelBasis b (K - (j + 1))).repr w x) hq'
  · rfl

omit [Nonempty ι] in
/-- **At the flat background the step matrices of the tower are colourwise**: for every depth
`j` there is a matrix `g` of the links with `q_j(1) (l, a) (l', a') = g l l'` if `a = a'` and `0`
otherwise (`toMatrix_levelBasis_stepAverageDeriv_one`: `q(1) = Q ⊗ 1` through `levelCast`). -/
theorem exists_gaussianStepMatrix_one_eq_ite (L N K : ℕ) [NeZero L] [NeZero N]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (j : ℕ) :
    ∃ g : Matrix (LatticeLink (ι → ZMod (towerSize L N (K - (j + 1)))) ι)
      (LatticeLink (ι → ZMod (towerSize L N (K - j))) ι) ℝ, ∀ l a l' a',
      gaussianStepMatrix b (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) j
        (l, a) (l', a') = if a = a' then g l l' else 0 := by
  unfold gaussianStepMatrix
  split_ifs with hj
  · have key : ∀ {m n : ℕ} (h : m = n + 1),
        ∃ g : Matrix (LatticeLink (ι → ZMod (towerSize L N n)) ι)
          (LatticeLink (ι → ZMod (towerSize L N m)) ι) ℝ, ∀ l a l' a',
          LinearMap.toMatrix (levelBasis b m) (levelBasis b n)
            ((stepAverageDeriv L (towerSize L N n)
              (1 : LatticeLink (ι → ZMod (L * towerSize L N n)) ι → unitary A)).toLinearMap ∘ₗ
                (levelCast ι A L N h).toLinearMap) (l, a) (l', a') =
            if a = a' then g l l' else 0 := by
      intro m n h
      subst h
      refine ⟨Abelian.blockAverageMatrix ι L (towerSize L N n), fun l a l' a' ↦ ?_⟩
      have hc : (levelCast ι A L N (rfl : n + 1 = n + 1)).toLinearMap = LinearMap.id := rfl
      rw [hc]
      refine (congrFun (congrFun (toMatrix_levelBasis_stepAverageDeriv_one (L := L) (N := N) b n)
        (l, a)) (l', a')).trans ?_
      change Abelian.blockAverageMatrix ι L (towerSize L N n) l l' * (1 : Matrix κ κ ℝ) a a' = _
      rw [Matrix.one_apply]
      split_ifs <;> simp
    obtain ⟨g, hg⟩ := key (by omega : K - j = K - (j + 1) + 1)
    refine ⟨g, fun l a l' a' ↦ ?_⟩
    rw [levelFieldN_one]
    exact hg l a l' a'
  · exact ⟨0, fun l a l' a' ↦ by simp⟩

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.exists_traceReflection' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_traceReflection

/-- info:
'LatticeGauge.quaternionicStructure_twistField' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.quaternionicStructure_twistField

/-- info:
'LatticeGauge.plaquetteAction_map_quaternionicStructure' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.plaquetteAction_map_quaternionicStructure

/-- info:
'LatticeGauge.blockAverage_map_quaternionicStructure' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.blockAverage_map_quaternionicStructure

/-- info:
'LatticeGauge.towerLagrangian_traceReflection' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerLagrangian_traceReflection

/-- info:
'LatticeGauge.traceReflection_smul_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.traceReflection_smul_one

/-- info:
'LatticeGauge.fderiv_fderiv_towerLagrangian_single_eq_zero_of_invariant' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.fderiv_fderiv_towerLagrangian_single_eq_zero_of_invariant

/-- info:
'LatticeGauge.towerHessianMatrix_eq_zero_of_traceless_of_central' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerHessianMatrix_eq_zero_of_traceless_of_central

/-- info:
'LatticeGauge.map_quaternionicStructure_comp_of_det' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.map_quaternionicStructure_comp_of_det

/-- info:
'LatticeGauge.stepCoord_traceReflection' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepCoord_traceReflection

/-- info:
'LatticeGauge.exists_stepAverageDeriv_traceReflection' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_stepAverageDeriv_traceReflection

/-- info:
'LatticeGauge.repr_traceReflection_of_traceless' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.repr_traceReflection_of_traceless

/-- info:
'LatticeGauge.repr_traceReflection_of_central' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.repr_traceReflection_of_central

/-- info:
'LatticeGauge.det_levelFieldN_eq_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.det_levelFieldN_eq_one

/-- info:
'LatticeGauge.levelCast_comp' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.levelCast_comp

/-- info:
'LatticeGauge.exists_gaussianStepMatrix_eq_zero_of_traceless_of_central' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_gaussianStepMatrix_eq_zero_of_traceless_of_central

/-- info:
'LatticeGauge.det_coe_curvatureBackground_eq_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.det_coe_curvatureBackground_eq_one

/-- info:
'LatticeGauge.exists_fromBlocks_curvatureBackground_apply_eq_zero_of_not_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_fromBlocks_curvatureBackground_apply_eq_zero_of_not_iff

/-- info:
'LatticeGauge.exists_det_fromBlocks_curvatureBackground_eq_mul_toSquareBlockProp' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_det_fromBlocks_curvatureBackground_eq_mul_toSquareBlockProp

/-- info:
'LatticeGauge.exists_basis_one_pauli' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_basis_one_pauli

/-- info:
'LatticeGauge.repr_apply_eq_zero_of_trace_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.repr_apply_eq_zero_of_trace_eq_zero

/-- info:
'LatticeGauge.repr_apply_eq_zero_of_eq_smul_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.repr_apply_eq_zero_of_eq_smul_one

/-- info:
'LatticeGauge.trace_gaugeDirection_apply_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.trace_gaugeDirection_apply_eq_zero

/-- info:
'LatticeGauge.exists_gaugeDirection_apply_eq_smul_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_gaugeDirection_apply_eq_smul_one

/-- info:
'LatticeGauge.towerGaugeMatrix_apply_eq_zero_of_not_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerGaugeMatrix_apply_eq_zero_of_not_iff

/-- info:
'LatticeGauge.towerLogNormaliser_traceless_eq_sub_log_det_curvatureBackground' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerLogNormaliser_traceless_eq_sub_log_det_curvatureBackground

/-- info:
'LatticeGauge.exists_gaussianStepMatrix_curvatureBackground_eq_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_gaussianStepMatrix_curvatureBackground_eq_one

/-- info:
'LatticeGauge.exists_gaussianStepMatrix_one_eq_ite' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_gaussianStepMatrix_one_eq_ite
