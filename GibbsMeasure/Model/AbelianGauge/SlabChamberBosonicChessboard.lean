/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlabChamberBosonic
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffBound

/-!
# The chessboard estimate with bosonic cell integrands on a rectangular torus

A **cell array** (`IsCellArray`, [LP] the class `𝓘_Ξ` of `eq:slab-integrand-growth` on the
open cells) assigns to every open cell `κ` of the thick slabs of all coordinate directions of
`∏ᵢ ℤ/mᵢ` an even Grassmann integrand `G_κ(A mod r, F)` of the cell data (`CubicData`: the link
phases and the field strength of the configuration): its fermion fields lie in the cell
(`cellAlg`), it depends only on the phases on the links and the field on the plaquettes of the
open cell (`cellPlaquettes`), its coefficients are measurable, and they grow at most like
`C e^{(1/2 - ε) ∑_{Q_κ} F²}`, `0 < ε ≤ 1/2`. Its chamber functional is
`Z_𝕋[∏_κ G_κ(A mod r, F)]` (`cellFieldFunctional`).

The **move** of the layer `I` to the layer `J` of the direction `μ` (`fieldCellMoves`) moves the
fermion fields by `thickMove`, the phases by `movePhase` and the field by `moveField`: the slab
data of `J`, reflected for an even `J` (`reflectSlabData`), read in `I`. It keeps the class
(`IsCellArray.layerMove`). The fold inequality in
each direction with slab-data insertions
(`norm_chamberFunctional_cubic_thick_pow_le_prod_fold_of_growth`) gives the comparison of each
direction (`norm_cellFieldFunctional_pow_le_prod_layerMove`), and its iteration is the
**chessboard estimate with bosonic cell integrands** ([LP] `eq:slab-chessboard-rectangular`,
`norm_cellFieldFunctional_pow_le_prod_cellMove`):

`|Z_𝕋[∏_κ G_κ]|^N ≤ ∏_κ |Z_𝕋[Fold G_κ]|`, `N = ∏_μ (2N_μ + 2)`.

For scalar cell integrands `O_κ(F)` (`IsScalarCellArray`: local, measurable, of growth
`C e^{(1/2 - ε) ∑_{Q_κ} F²}`) the folds are scalar: the moves conjugate the values on the even
layers (`scalarCellMoves`, [VT] the antilinear reflection action, "including conjugation of
scalar coefficients"), and the chessboard estimate reads
`|Z_𝕋[∏_κ O_κ]|^N ≤ ∏_κ |Z_𝕋[Fold O_κ]|` (`norm_scalarFunctional_pow_le_prod_cellMove`), with
the normalized form `|Z[∏ O]| / z ≤ ∏_κ (|Z[Fold O_κ]| / z)^{1/N}`
(`norm_scalarFunctional_div_le_prod_rpow`, [VT] the "normalized rectangular chessboard
estimate").

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §4 `eq:slab-cells`, `eq:slab-integrand-growth`, Proposition `thm:slab-chessboard`.
* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions* (paper host,
  `VTM1`), §3.1, Proposition `prop:transfer-general`.
-/

@[expose] public section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra

namespace ExteriorAlgebra

section Reflect

variable {κ : Type*} {H : ℕ}

theorem thickReflect_add (x y : ExteriorAlgebra ℂ ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2 → ℂ)) :
    thickReflect (x + y) = thickReflect x + thickReflect y := by
  simp only [thickReflect, map_add]

theorem thickReflect_smul (c : ℂ) (x : ExteriorAlgebra ℂ ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2 → ℂ)) :
    thickReflect (c • x) = starRingEnd ℂ c • thickReflect x := by
  rw [thickReflect, mapSemilinear_smul, map_smul, map_smul, thickReflect]

theorem thickReflect_algebraMap (c : ℂ) :
    thickReflect (algebraMap ℂ (ExteriorAlgebra ℂ ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2 → ℂ)) c) =
      algebraMap ℂ _ (starRingEnd ℂ c) := by
  rw [Algebra.algebraMap_eq_smul_one, thickReflect_smul, AbelianGauge.thickReflect_one,
    ← Algebra.algebraMap_eq_smul_one]

end Reflect

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- **An additive map, semilinear for `τ`, is the combination of its values on the
monomials.** -/
theorem eq_sum_repr_of_add_smul {J : Type*} {F : ExteriorAlgebra ℂ (I → ℂ) →
      ExteriorAlgebra ℂ (J → ℂ)} {τ : ℂ → ℂ} (hadd : ∀ x y, F (x + y) = F x + F y)
    (hsmul : ∀ (c : ℂ) x, F (c • x) = τ c • F x) (x : ExteriorAlgebra ℂ (I → ℂ)) :
    F x = ∑ S, τ ((Pi.basisFun ℂ I).ExteriorAlgebra.repr x S) •
      F ((Pi.basisFun ℂ I).ExteriorAlgebra S) := by
  conv_lhs => rw [← (Pi.basisFun ℂ I).ExteriorAlgebra.sum_repr x]
  have h := map_sum (AddMonoidHom.mk' F hadd)
    (fun S ↦ (Pi.basisFun ℂ I).ExteriorAlgebra.repr x S • (Pi.basisFun ℂ I).ExteriorAlgebra S)
    Finset.univ
  simp only [AddMonoidHom.mk'_apply] at h
  rw [h]
  simp only [hsmul]

omit [Fintype I] in
/-- The coefficients of a product of even elements over a finite set depend measurably on a
parameter if those of the factors do. -/
theorem measurable_repr_coe_prod [Finite I] {α ι : Type*} [MeasurableSpace α] (t : Finset ι)
    (G : ι → α → CliffordAlgebra.even (0 : QuadraticForm ℂ (I → ℂ)))
    (hG : ∀ i ∈ t, ∀ S, Measurable fun a ↦
      (Pi.basisFun ℂ I).ExteriorAlgebra.repr (G i a : ExteriorAlgebra ℂ (I → ℂ)) S)
    (T : Finset I) :
    Measurable fun a ↦ (Pi.basisFun ℂ I).ExteriorAlgebra.repr
      ((∏ i ∈ t, G i a : CliffordAlgebra.even (0 : QuadraticForm ℂ (I → ℂ))) :
        ExteriorAlgebra ℂ (I → ℂ)) T := by
  classical
  induction t using Finset.induction_on generalizing T with
  | empty => simp
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact measurable_repr_mul (f := fun a ↦ (G i a : ExteriorAlgebra ℂ (I → ℂ)))
      (g := fun a ↦ ((∏ i ∈ t, G i a : CliffordAlgebra.even (0 : QuadraticForm ℂ (I → ℂ))) :
        ExteriorAlgebra ℂ (I → ℂ))) (hG i (Finset.mem_insert_self i t))
      (ih fun j hj ↦ hG j (Finset.mem_insert_of_mem hj)) T

/-- The `ℓ¹` coefficient norm of a product of even elements is at most the product of the
norms. -/
theorem weightedCoeffNorm_coe_prod_le {ι : Type*} (t : Finset ι)
    (G : ι → CliffordAlgebra.even (0 : QuadraticForm ℂ (I → ℂ))) :
    weightedCoeffNorm (Pi.basisFun ℂ I) (fun _ ↦ 1)
        ((∏ i ∈ t, G i : CliffordAlgebra.even (0 : QuadraticForm ℂ (I → ℂ))) :
          ExteriorAlgebra ℂ (I → ℂ)) ≤
      ∏ i ∈ t, weightedCoeffNorm (Pi.basisFun ℂ I) (fun _ ↦ 1) (G i : ExteriorAlgebra ℂ (I → ℂ))
    := by
  classical
  have hw : (0 : I → ℝ) ≤ fun _ ↦ 1 := fun _ ↦ zero_le_one
  induction t using Finset.induction_on with
  | empty => simp [weightedCoeffNorm_one]
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (weightedCoeffNorm_mul_le hw _ _).trans
      (mul_le_mul_of_nonneg_left ih (weightedCoeffNorm_nonneg hw _))

end ExteriorAlgebra

namespace AbelianGauge

/-! ### The moves of thick slabs on coefficients -/

section MoveCoeff

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s] (μ : Fin (n + 1)) {k N L : ℕ} (hk : k + 2 = (2 * N + 2) * (L + 1))
  (e : Fin (k + 2) ≃ ZMod (m μ)) (ev : s → ℝ) (S S' : Matrix s s ℂ)

/-- The coefficient map of the move to the layer `J`: the conjugation on an even layer. -/
def moveConj (J : Fin (2 * N + 2)) (c : ℂ) : ℂ :=
  if (J : ℕ) % 2 = 0 then starRingEnd ℂ c else c

theorem norm_moveConj (J : Fin (2 * N + 2)) (c : ℂ) : ‖moveConj (N := N) J c‖ = ‖c‖ := by
  unfold moveConj
  split_ifs
  · exact RCLike.norm_conj c
  · rfl

theorem measurable_moveConj (J : Fin (2 * N + 2)) : Measurable (moveConj (N := N) J) := by
  unfold moveConj
  split_ifs
  · exact Complex.continuous_conj.measurable
  · exact measurable_id

theorem thickMove_add (I J : Fin (2 * N + 2))
    (x y : ExteriorAlgebra ℂ ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ
      Fin 2 → ℂ)) :
    thickMove μ hk e ev S S' I J (x + y) =
      thickMove μ hk e ev S S' I J x + thickMove μ hk e ev S S' I J y := by
  unfold thickMove
  split_ifs <;> simp only [map_add, thickReflect_add]

theorem thickMove_smul (I J : Fin (2 * N + 2)) (c : ℂ)
    (x : ExteriorAlgebra ℂ ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ
      Fin 2 → ℂ)) :
    thickMove μ hk e ev S S' I J (c • x) = moveConj J c • thickMove μ hk e ev S S' I J x := by
  unfold thickMove moveConj
  split_ifs <;> simp only [map_smul, thickReflect_smul]

theorem thickMove_algebraMap (I J : Fin (2 * N + 2)) (c : ℂ) :
    thickMove μ hk e ev S S' I J (algebraMap ℂ _ c) = algebraMap ℂ _ (moveConj J c) := by
  unfold thickMove moveConj
  split_ifs <;> simp only [AlgHom.commutes, thickReflect_algebraMap]

variable [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s)]

theorem thickMove_eq_sum (I J : Fin (2 * N + 2))
    (x : ExteriorAlgebra ℂ ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ
      Fin 2 → ℂ)) :
    thickMove μ hk e ev S S' I J x = ∑ T, moveConj J ((Pi.basisFun ℂ _).ExteriorAlgebra.repr x T) •
      thickMove μ hk e ev S S' I J ((Pi.basisFun ℂ _).ExteriorAlgebra T) :=
  eq_sum_repr_of_add_smul (thickMove_add μ hk e ev S S' I J) (thickMove_smul μ hk e ev S S' I J) x

/-- **The `ℓ¹` coefficient norm under the moves of a thick slab** is multiplied by at most a
constant. -/
theorem exists_weightedCoeffNorm_thickMove_le (I : Fin (2 * N + 2)) :
    ∃ K, 0 ≤ K ∧ ∀ J x, weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1)
      (thickMove μ hk e ev S S' I J x) ≤ K * weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1) x
    := by
  have hw : (0 : ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2) → ℝ) ≤
      fun _ ↦ 1 := fun _ ↦ zero_le_one
  refine ⟨∑ J, ∑ T, weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1)
      (thickMove μ hk e ev S S' I J ((Pi.basisFun ℂ _).ExteriorAlgebra T)),
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ weightedCoeffNorm_nonneg hw _,
    fun J x ↦ ?_⟩
  refine (weightedCoeffNorm_le_of_expansion (fun c ↦ (norm_moveConj J c).le)
    (thickMove_eq_sum μ hk e ev S S' I J) x).trans
    (mul_le_mul_of_nonneg_right ?_ (weightedCoeffNorm_nonneg (fun _ ↦ zero_le_one) x))
  exact Finset.single_le_sum (f := fun J ↦ ∑ T, weightedCoeffNorm (Pi.basisFun ℂ _)
    (fun _ ↦ 1) (thickMove μ hk e ev S S' I J ((Pi.basisFun ℂ _).ExteriorAlgebra T)))
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ weightedCoeffNorm_nonneg hw _) (Finset.mem_univ J)

end MoveCoeff

/-! ### Cell arrays with bosonic integrands -/

section Chessboard

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s] {k N L : Fin (n + 1) → ℕ} (hk : ∀ μ, k μ + 2 = (2 * N μ + 2) * (L μ + 1))
  (e : ∀ μ, Fin (k μ + 2) ≃ ZMod (m μ)) (ev : s → ℝ) (S S' : Fin (n + 1) → Matrix s s ℂ)

variable (m s) in
/-- The chamber generators of `∏ᵢ ℤ/mᵢ`: the chambers (site and signed permutation), the spin,
and the index of the pair `ψ, ψ̄`. -/
abbrev CubicGen := (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2

variable (m) in
/-- The plaquette fields of `∏ᵢ ℤ/mᵢ`. -/
abbrev CubicField := CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ

variable (m) in
/-- **The cell data of `∏ᵢ ℤ/mᵢ`**: a link phase field and a plaquette field. A configuration
`ϖ = (A, z)` gives its link phases `A mod r` and its field strength `F = dA + rz` (`phase`,
`fieldStrength`), which determine it (`injective_phase_prod_fieldStrength`). -/
abbrev CubicData (r : ℝ) :=
  (CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 1 → AddCircle r) × CubicField m

variable (m s) in
/-- The even Grassmann algebra of the chamber generators of `∏ᵢ ℤ/mᵢ`. -/
abbrev CubicEven := CliffordAlgebra.even (0 : QuadraticForm ℂ (CubicGen m s → ℂ))

/-- **The move of a cell integrand from the layer `I` to the layer `J`** of the direction `μ`:
the fermion fields moved by `thickMove`, the link phases by `movePhase` and the field strength by
`moveField` (the slab data of `J`, reflected for an even `J`, read in `I`). -/
noncomputable def fieldCellMoves {r : ℝ} (μ : Fin (n + 1)) (I J : Fin (2 * N μ + 2))
    (g : CubicData m r → CubicEven m s) : CubicData m r → CubicEven m s :=
  fun d ↦ thickEvenMove μ (hk μ) (e μ) ev (S μ) (S' μ) I J
    (g (movePhase hk e μ I J d.1, moveField hk e μ I J d.2))

theorem coe_fieldCellMoves {r : ℝ} (μ : Fin (n + 1)) (I J : Fin (2 * N μ + 2))
    (g : CubicData m r → CubicEven m s) (d : CubicData m r) :
    (fieldCellMoves hk e ev S S' μ I J g d : ExteriorAlgebra ℂ (CubicGen m s → ℂ)) =
      thickMove μ (hk μ) (e μ) ev (S μ) (S' μ) I J
        (g (movePhase hk e μ I J d.1, moveField hk e μ I J d.2)) :=
  rfl

variable (s) in
/-- **The chamber functional of a cell array**: `Z_𝕋[∏_κ G_κ(A mod r, F)]` on `∏ᵢ ℤ/mᵢ` with
the antiperiodic background. -/
noncomputable def cellFieldFunctional [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1)))
    × s)] (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M r : ℝ)
    (G : (∀ ν, Fin (2 * N ν + 2)) → CubicData m r → CubicEven m s) : ℂ :=
  chamberFunctional (cubicProjHom m) γ w ρ M (cubicBackground m 1) r
    (fun c ↦ ((∏ κ, G κ (phase _ r 1 c, fieldStrength _ r 1 c) : CubicEven m s) :
      ExteriorAlgebra ℂ (CubicGen m s → ℂ)))

variable [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s)]

variable (s) in
/-- **The class of cell arrays** ([LP] the class `𝓘_Ξ` of `eq:slab-integrand-growth` on the open
cells of `eq:slab-cells`): `G_κ` is an even Grassmann-valued function of the configuration through
its link phases on the links of the open cell `κ` and its field strength on the plaquettes of the
open cell, with fermion fields in the cell (`cellAlg`), measurable coefficients of growth at most
`C e^{(1/2 - ε) ∑_{Q_κ} F²}`, `0 < ε ≤ 1/2`. -/
structure IsCellArray {r : ℝ} (G : (∀ ν, Fin (2 * N ν + 2)) → CubicData m r → CubicEven m s) :
    Prop where
  mem_cellAlg : ∀ κ d, (G κ d : ExteriorAlgebra ℂ (CubicGen m s → ℂ)) ∈ cellAlg s hk e κ
  eq_of_eqOn : ∀ κ d d', (∀ b ∈ cellPlaquettes hk e κ, d.1 b = d'.1 b) →
    (∀ σ ∈ cellPlaquettes hk e κ, d.2 σ = d'.2 σ) → G κ d = G κ d'
  measurable_repr : ∀ κ T, Measurable fun d ↦ (Pi.basisFun ℂ (CubicGen m s)).ExteriorAlgebra.repr
    (G κ d : ExteriorAlgebra ℂ (CubicGen m s → ℂ)) T
  growth : ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ κ d,
    weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1) (G κ d : ExteriorAlgebra ℂ (CubicGen m s → ℂ)) ≤
      C * Real.exp ((1 / 2 - ε) * cellFieldSq hk e κ d.2)

/-- **The moves of the layers keep the class of cell arrays.** -/
theorem IsCellArray.layerMove (he : ∀ μ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i) {r : ℝ}
    {G : (∀ ν, Fin (2 * N ν + 2)) → CubicData m r → CubicEven m s} (hG : IsCellArray s hk e G)
    (μ : Fin (n + 1)) (I : Fin (2 * N μ + 2)) :
    IsCellArray s hk e (GibbsMeasure.layerMove (fieldCellMoves hk e ev S S') μ I G) where
  mem_cellAlg κ d := by
    let _ : LinearOrder (((ZMod (m μ) × SliceSpace m μ) × SignedPerm (Fin (n + 1))) × s) :=
      LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
    have h := thickMove_mem_cellAlg hk e he μ ev (S μ) (S' μ) (κ := Function.update κ μ I)
      (Function.update_self μ I κ) (κ μ)
      (hG.mem_cellAlg _ (movePhase hk e μ I (κ μ) d.1, moveField hk e μ I (κ μ) d.2))
    rwa [Function.update_idem, Function.update_eq_self] at h
  eq_of_eqOn κ d d' h₁ h₂ := by
    change fieldCellMoves hk e ev S S' μ I (κ μ) (G (Function.update κ μ I)) d =
      fieldCellMoves hk e ev S S' μ I (κ μ) (G (Function.update κ μ I)) d'
    unfold fieldCellMoves
    rw [hG.eq_of_eqOn _ _ (movePhase hk e μ I (κ μ) d'.1, moveField hk e μ I (κ μ) d'.2)
      (fun b hb ↦ movePhase_eq_of_eqOn hk e μ I h₁ hb)
      fun σ hσ ↦ moveField_eq_of_eqOn hk e μ I h₂ hσ]
  measurable_repr κ T := by
    change Measurable fun d : CubicData m r ↦ (Pi.basisFun ℂ (CubicGen m s)).ExteriorAlgebra.repr
      (thickMove μ (hk μ) (e μ) ev (S μ) (S' μ) I (κ μ) (G (Function.update κ μ I)
        (movePhase hk e μ I (κ μ) d.1, moveField hk e μ I (κ μ) d.2))) T
    exact measurable_repr_of_expansion (measurable_moveConj _)
      (thickMove_eq_sum μ (hk μ) (e μ) ev (S μ) (S' μ) I (κ μ))
      (fun T' ↦ (hG.measurable_repr _ T').comp
        (((measurable_movePhase hk e μ I (κ μ)).comp measurable_fst).prodMk
          ((measurable_moveField hk e μ I (κ μ)).comp measurable_snd))) T
  growth := by
    obtain ⟨C, ε, hC, hε, hε', hCG⟩ := hG.growth
    obtain ⟨K, hK, hKb⟩ := exists_weightedCoeffNorm_thickMove_le μ (hk μ) (e μ) ev (S μ) (S' μ) I
    refine ⟨K * C, ε, mul_nonneg hK hC, hε, hε', fun κ d ↦ ?_⟩
    change weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1) (thickMove μ (hk μ) (e μ) ev (S μ)
      (S' μ) I (κ μ) (G (Function.update κ μ I)
        (movePhase hk e μ I (κ μ) d.1, moveField hk e μ I (κ μ) d.2))) ≤ _
    refine (hKb _ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hCG _ _).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (cellFieldSq_moveField_le hk e μ κ I d.2)
        (by linarith))) hC)) hK

/-- **The comparison in one direction for cell arrays** ([LP] `eq:slab-fold-holder` on the cell
arrays with bosonic integrands): `|Z_𝕋[∏_κ G_κ]|^{2N_μ + 2}` is at most the product over the
layers `I` of the direction `μ` of `|Z_𝕋[∏_κ (R_μ^I G)_κ]|`. -/
theorem norm_cellFieldFunctional_pow_le_prod_layerMove (μ : Fin (n + 1)) {r : ℝ} (hr : 0 < r)
    (he : ∀ μ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (he' : ∀ μ, e μ (Fin.last (k μ + 1)) = -1) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    (hSS' : ∀ μ, S μ * S' μ = 1)
    (hS : ∀ μ v, S μ * spinMatrix γ v * S' μ = spinMatrix γ ((sliceIsometry m μ).signedPerm • v))
    {G : (∀ ν, Fin (2 * N ν + 2)) → CubicData m r → CubicEven m s}
    (hG : IsCellArray s hk e G) :
    ‖cellFieldFunctional s γ w ρ M r G‖ ^ (2 * N μ + 2) ≤
      ∏ I, ‖cellFieldFunctional s γ w ρ M r
        (GibbsMeasure.layerMove (fieldCellMoves hk e ev S S') μ I G)‖ := by
  classical
  let _ : LinearOrder (((ZMod (m μ) × SliceSpace m μ) × SignedPerm (Fin (n + 1))) × s) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let _ : MeasurableSpace (Finset (SlabIndex s n (SliceSpace m μ) ×ₗ Fin 2)) := ⊤
  have _ : MeasurableSingletonClass (Finset (SlabIndex s n (SliceSpace m μ) ×ₗ Fin 2)) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have hw1 : (0 : CubicGen m s → ℝ) ≤ fun _ ↦ 1 := fun _ ↦ zero_le_one
  -- the field of slab data, the layer products and their coordinates in the thick slabs
  set βD : Fin (2 * N μ + 2) → SlabData (sliceSteps m μ) r (L μ) → CubicData m r :=
    fun J D ↦ (slabPhaseCubic m μ (hk μ) (e μ) J (slabPhaseDataOf D),
      slabFieldCubic m μ (hk μ) (e μ) J (slabFieldDataOf D)) with hβD
  have hβDm (J : Fin (2 * N μ + 2)) : Measurable (βD J) :=
    ((measurable_slabPhaseCubic m μ (hk μ) (e μ) J).comp measurable_slabPhaseDataOf).prodMk
      ((measurable_slabFieldCubic m μ (hk μ) (e μ) J).comp measurable_slabFieldDataOf)
  set Y : Fin (2 * N μ + 2) → CubicData m r → CubicEven m s :=
    fun J β ↦ ∏ κ ∈ Finset.univ.filter (fun κ ↦ κ μ = J), G κ β with hY
  set X := fun J D ↦ ExteriorAlgebra.map (thickCubicProj μ (hk μ) (e μ) ev (S μ) (S' μ) J)
    (Y J (βD J D) : ExteriorAlgebra ℂ (CubicGen m s → ℂ)) with hX
  have hYmem (J : Fin (2 * N μ + 2)) (β : CubicData m r) :
      (Y J β : ExteriorAlgebra ℂ (CubicGen m s → ℂ)) ∈
        supportAlg ℂ {c : ((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s |
          c.1.1 μ ∈ thickInterior (hk μ) (e μ) J} :=
    coe_prod_mem _ _ fun κ hκ ↦ supportAlg_mono (fun c hc ↦ (Finset.mem_filter.1 hκ).2 ▸ hc μ)
      (hG.mem_cellAlg κ β)
  have hYX (J : Fin (2 * N μ + 2)) (β : CubicData m r) :
      (Y J β : ExteriorAlgebra ℂ (CubicGen m s → ℂ)) =
        ExteriorAlgebra.map (thickCubicEmb μ (hk μ) (e μ) ev (S μ) (S' μ) J)
          (ExteriorAlgebra.map (thickCubicProj μ (hk μ) (e μ) ev (S μ) (S' μ) J)
            (Y J β : ExteriorAlgebra ℂ (CubicGen m s → ℂ))) := by
    have h := map_eq_self_of_mem_supportAlg
      (thickCubicEmb μ (hk μ) (e μ) ev (S μ) (S' μ) J ∘ₗ
        thickCubicProj μ (hk μ) (e μ) ev (S μ) (S' μ) J)
      (fun v hv ↦ thickCubicEmb_thickCubicProj μ (hk μ) (e μ) ev (S μ) (S' μ) (he μ) hev
        (hSS' μ) J hv) (hYmem J β)
    rw [← map_comp_map, AlgHom.comp_apply] at h
    exact h.symm
  have hloc (J : Fin (2 * N μ + 2))
      (c : Configuration (fun i ↦ cubicProjHom m (Pi.single i 1)) r 1) :
      Y J (phase _ r 1 c, fieldStrength _ r 1 c) = Y J (βD J (cubicSlabData μ (hk μ) (e μ) J c)) :=
    Finset.prod_congr rfl fun κ hκ ↦ hG.eq_of_eqOn κ _ _ (fun b hb ↦ by
      rw [hβD]
      dsimp only
      rw [slabPhaseDataOf_cubicSlabData, slabPhaseCubic_cubicSlabPhase m μ (hk μ) (e μ) _ _
        ((Finset.mem_filter.1 hκ).2 ▸ hb μ)]) fun σ hσ ↦ by
      rw [hβD]
      dsimp only
      rw [slabFieldDataOf_cubicSlabData, slabFieldCubic_cubicSlabField m μ (hk μ) (e μ) _ _
        ((Finset.mem_filter.1 hκ).2 ▸ hσ μ)]
  -- the hypotheses of the fold
  have hXev (J : Fin (2 * N μ + 2)) (D : SlabData (sliceSteps m μ) r (L μ)) :
      X J D ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
        ((Fin (2 * L μ + 1 + 1) ×ₗ SlabIndex s n (SliceSpace m μ)) ×ₗ Fin 2 → ℂ)) :=
    map_mem_even _ (Y J _).2
  have hXs (J : Fin (2 * N μ + 2)) (D : SlabData (sliceSteps m μ) r (L μ)) :
      ExteriorAlgebra.map (pairMap (lastSign ℂ (SlabIndex s n (SliceSpace m μ)) (2 * L μ))
        (lastSign ℂ (SlabIndex s n (SliceSpace m μ)) (2 * L μ))) (X J D) = X J D := by
    refine map_eq_self_of_mem_supportAlg _ (A := {q | (ofLex q).1 ≠ Fin.last (2 * L μ + 1)})
      (fun v hv ↦ apply_eq_self_of_mem_supportSpan _ (fun q hq ↦ ?_) hv) ?_
    · obtain ⟨⟨c, ε⟩, rfl⟩ := toLex.surjective q
      obtain ⟨⟨b, a⟩, rfl⟩ := toLex.surjective c
      have hs : (Pi.single (toLex (toLex (b, a), ε)) 1 :
          (Fin (2 * L μ + 1 + 1) ×ₗ SlabIndex s n (SliceSpace m μ)) ×ₗ Fin 2 → ℂ) =
          blockEmb b (Pi.single (toLex (a, ε)) 1) := by
        rw [blockEmb_single]
        rfl
      rw [hs, pairMap_lastSign_blockEmb, blockSgn, ite_eq_right (by simpa using hq), one_smul]
    · refine supportAlg_mono (fun q hq ↦ ?_) (map_mem_supportAlg _ (fun v hv ↦
        thickCubicProj_mem_supportSpan μ (hk μ) (e μ) ev (S μ) (S' μ) J
          (U := {x | x μ ∈ thickInterior (hk μ) (e μ) J}) hv) (hYmem J _))
      obtain ⟨⟨b, a⟩, rfl⟩ := toLex.surjective q
      have hq' : thickFrameSite μ (hk μ) (e μ) J (toLex (b, a)) μ ∈
          thickInterior (hk μ) (e μ) J := hq
      rw [thickFrameSite_apply_self,
        thickHalfTime_mem_thickInterior_iff (hk μ) (e μ) 1 (he μ)] at hq'
      simpa using hq'.2.2
  have hXm (J : Fin (2 * N μ + 2)) (T) :
      Measurable fun D ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (X J D) T :=
    measurable_repr_of_expansion (τ := id) measurable_id (map_eq_sum_repr_smul _)
      (f := fun D ↦ (Y J (βD J D) : ExteriorAlgebra ℂ (CubicGen m s → ℂ)))
      (fun T' ↦ (measurable_repr_coe_prod _ (fun κ β ↦ G κ β)
        (fun κ _ T'' ↦ hG.measurable_repr κ T'') T').comp (hβDm J)) T
  have hXg (J : Fin (2 * N μ + 2)) : ∃ C' ε : ℝ, 0 < ε ∧ ∀ D T,
      ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (X J D) T‖ ≤
        C' * Real.exp ((1 / 2 - ε) * slabInteriorFieldSq D) := by
    obtain ⟨C, ε, hC, hε, hε', hCG⟩ := hG.growth
    set KJ := ∑ T, weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1)
      (ExteriorAlgebra.map (thickCubicProj μ (hk μ) (e μ) ev (S μ) (S' μ) J)
        ((Pi.basisFun ℂ (CubicGen m s)).ExteriorAlgebra T))
    have hKJ : 0 ≤ KJ :=
      Finset.sum_nonneg fun _ _ ↦ weightedCoeffNorm_nonneg (fun _ ↦ zero_le_one) _
    set F := Finset.univ.filter (fun κ : ∀ ν, Fin (2 * N ν + 2) ↦ κ μ = J)
    refine ⟨KJ * C ^ F.card, ε, hε, fun D T ↦ ?_⟩
    have hsum : ∑ κ ∈ F, cellFieldSq hk e κ (βD J D).2 ≤ slabInteriorFieldSq D := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
        fun κ _ _ ↦ cellFieldSq_nonneg hk e κ _).trans ((sum_cellFieldSq_le hk e _).trans ?_)
      rw [hβD]
      dsimp only
      rw [sum_sq_slabFieldCubic, slabFieldInteriorSq_slabFieldDataOf]
    calc ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (X J D) T‖
        ≤ weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1) (X J D) :=
          norm_repr_le_weightedCoeffNorm _ _
      _ ≤ KJ * weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1)
          (Y J (βD J D) : ExteriorAlgebra ℂ (CubicGen m s → ℂ)) :=
          weightedCoeffNorm_le_of_expansion (τ := id) (fun _ ↦ le_rfl)
            (map_eq_sum_repr_smul _) _
      _ ≤ KJ * ∏ κ ∈ F, weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1)
          (G κ (βD J D) : ExteriorAlgebra ℂ (CubicGen m s → ℂ)) :=
          mul_le_mul_of_nonneg_left (weightedCoeffNorm_coe_prod_le _ _) hKJ
      _ ≤ KJ * ∏ κ ∈ F, (C * Real.exp ((1 / 2 - ε) * cellFieldSq hk e κ (βD J D).2)) :=
          mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦
            weightedCoeffNorm_nonneg hw1 _) fun κ _ ↦ hCG κ _) hKJ
      _ = KJ * C ^ F.card *
          Real.exp ((1 / 2 - ε) * ∑ κ ∈ F, cellFieldSq hk e κ (βD J D).2) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, ← Finset.mul_sum,
            mul_assoc]
      _ ≤ KJ * C ^ F.card * Real.exp ((1 / 2 - ε) * slabInteriorFieldSq D) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsum
            (by linarith))) (mul_nonneg hKJ (pow_nonneg hC _))
  -- the insertions as products over the thick slabs
  have hL : (fun c : Configuration (fun i ↦ cubicProjHom m (Pi.single i 1)) r 1 ↦
      ((∏ κ, G κ (phase _ r 1 c, fieldStrength _ r 1 c) : CliffordAlgebra.even _) :
        ExteriorAlgebra ℂ (CubicGen m s → ℂ))) = fun c ↦
      (List.ofFn fun J ↦ ExteriorAlgebra.map (thickCubicEmb μ (hk μ) (e μ) ev (S μ) (S' μ) J)
        (X J (cubicSlabData μ (hk μ) (e μ) J c))).prod := funext fun c ↦ by
    rw [← Finset.prod_fiberwise Finset.univ (fun κ ↦ κ μ)
      (fun κ ↦ G κ (phase _ r 1 c, fieldStrength _ r 1 c)), coe_prod_univ_eq_prod_ofFn]
    congr 2
    funext J
    change (Y J (phase _ r 1 c, fieldStrength _ r 1 c) : ExteriorAlgebra ℂ (CubicGen m s → ℂ)) = _
    rw [hloc, hYX]
  have hR (I : Fin (2 * N μ + 2)) : (fun c : Configuration (fun i ↦ cubicProjHom m
      (Pi.single i 1)) r 1 ↦ ((∏ κ, GibbsMeasure.layerMove (fieldCellMoves hk e ev S S') μ I G κ
        (phase _ r 1 c, fieldStrength _ r 1 c) : CliffordAlgebra.even _) :
        ExteriorAlgebra ℂ (CubicGen m s → ℂ))) = fun c ↦
      (List.ofFn fun J ↦ ExteriorAlgebra.map (thickCubicEmb μ (hk μ) (e μ) ev (S μ) (S' μ) J)
        (foldInsertion (sliceSteps m μ) s X I J (cubicSlabData μ (hk μ) (e μ) J c))).prod :=
      funext fun c ↦ by
    have hlayer : ∏ κ, GibbsMeasure.layerMove (fieldCellMoves hk e ev S S') μ I G κ
        (phase _ r 1 c, fieldStrength _ r 1 c) = ∏ J, thickEvenMove μ (hk μ) (e μ) ev (S μ) (S' μ)
          I J (Y I (movePhase hk e μ I J (phase _ r 1 c),
            moveField hk e μ I J (fieldStrength _ r 1 c))) := by
      rw [← Finset.prod_fiberwise Finset.univ (fun κ ↦ κ μ)]
      refine Finset.prod_congr rfl fun J _ ↦ ?_
      rw [hY, map_prod]
      refine Finset.prod_nbij' (fun κ ↦ Function.update κ μ I) (fun κ ↦ Function.update κ μ J)
        (fun κ _ ↦ by simp) (fun κ _ ↦ by simp) (fun κ hκ ↦ ?_) (fun κ hκ ↦ ?_) (fun κ hκ ↦ ?_)
      · rw [Function.update_idem, ← (Finset.mem_filter.1 hκ).2, Function.update_eq_self]
      · rw [Function.update_idem, ← (Finset.mem_filter.1 hκ).2, Function.update_eq_self]
      · rw [GibbsMeasure.layerMove, (Finset.mem_filter.1 hκ).2]
        rfl
    rw [hlayer, coe_prod_univ_eq_prod_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun J ↦ ?_))
    rw [coe_thickEvenMove]
    have hm : (movePhase hk e μ I J (phase _ r 1 c), moveField hk e μ I J (fieldStrength _ r 1 c)) =
        if (J : ℕ) % 2 = 0 then βD I (reflectSlabData (cubicSlabData μ (hk μ) (e μ) J c)) else
          βD I (cubicSlabData μ (hk μ) (e μ) J c) := by
      rw [hβD]
      dsimp only
      rw [slabPhaseDataOf_reflectSlabData, slabFieldDataOf_reflectSlabData,
        slabPhaseDataOf_cubicSlabData, slabFieldDataOf_cubicSlabData, movePhase, moveField]
      split_ifs <;> rfl
    rw [hm, thickMove, foldInsertion]
    split_ifs <;> rfl
  have h := norm_chamberFunctional_cubic_thick_pow_le_prod_fold_of_growth μ hr (hk μ) (e μ)
    (he μ) (he' μ) hγ hγγ hγ0 hev hw0 hρ M X hXev hXs hXm hXg (hSS' μ) (hS μ)
  unfold cellFieldFunctional
  rw [hL]
  simp only [hR]
  convert h using 2

/-- **The chessboard estimate with bosonic cell integrands on a rectangular torus** ([LP]
Proposition `thm:slab-chessboard`, `eq:slab-chessboard-rectangular` in the power form): on
`∏ᵢ ℤ/mᵢ` with the antiperiodic background, cut in every direction `μ` into `2N_μ + 2` thick slabs
of `L_μ + 1` steps, for a cell array `G` (`IsCellArray`: even integrands with fermion fields in
`𝒜(Q_κ)`, depending on the field strength on the plaquettes of the open cells, with measurable
coefficients of growth `C e^{(1/2 - ε) ∑_{Q_κ} F²}`),

`|Z_𝕋[∏_κ G_κ]|^N ≤ ∏_κ |Z_𝕋[Fold G_κ]|`, `N = ∏_μ (2N_μ + 2)`,

`Fold G_κ` the array of the moves of `G_κ` to all cells through the directions
(`GibbsMeasure.cellMove` of `fieldCellMoves`). -/
theorem norm_cellFieldFunctional_pow_le_prod_cellMove {r : ℝ} (hr : 0 < r)
    (he : ∀ μ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (he' : ∀ μ, e μ (Fin.last (k μ + 1)) = -1) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    (hSS' : ∀ μ, S μ * S' μ = 1)
    (hS : ∀ μ v, S μ * spinMatrix γ v * S' μ = spinMatrix γ ((sliceIsometry m μ).signedPerm • v))
    {G : (∀ ν, Fin (2 * N ν + 2)) → CubicData m r → CubicEven m s}
    (hG : IsCellArray s hk e G) :
    ‖cellFieldFunctional s γ w ρ M r G‖ ^ ∏ μ, (2 * N μ + 2) ≤
      ∏ κ, ‖cellFieldFunctional s γ w ρ M r
        (GibbsMeasure.cellMove (fieldCellMoves hk e ev S S') κ (G κ))‖ :=
  GibbsMeasure.norm_pow_prod_le_prod_cellMove (fieldCellMoves hk e ev S S') (IsCellArray s hk e)
    (fun _ ↦ cellFieldFunctional s γ w ρ M r) (fun μ I _ hG ↦ hG.layerMove hk e ev S S' he μ I)
    (fun μ _ hG ↦ norm_cellFieldFunctional_pow_le_prod_layerMove hk e ev S S' μ hr he he' hγ hγγ
      hγ0 hev hw0 hρ M hSS' hS hG) G hG

end Chessboard

end AbelianGauge
