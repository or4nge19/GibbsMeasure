/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlabChamberBosonicChessboard
public import GibbsMeasure.Model.AbelianGauge.ReferenceWickTransfer

/-!
# The chessboard estimate with scalar cell observables on a rectangular torus

For scalar cell observables `O_κ(F)` (`IsScalarCellArray`: functions of the field strength on the
plaquettes of the open cell `κ`, measurable, of growth `C e^{(1/2 - ε) ∑_{Q_κ} F²}`) the folds of
the cell arrays are scalar: the moves read the field strength through `moveField` and conjugate
the values on the even layers (`scalarCellMoves`, `fieldCellMoves_scalarCells`, `map_cellMove`;
[VT] the antilinear reflection action, "including conjugation of scalar coefficients"). The
chessboard estimate with bosonic cell integrands then reads

`|Z_𝕋[∏_κ O_κ]|^N ≤ ∏_κ |Z_𝕋[Fold O_κ]|`, `N = ∏_μ (2N_μ + 2)`

(`norm_scalarFunctional_pow_le_prod_cellMove`, [LP] `eq:slab-chessboard-rectangular`), with the
normalized form `|Z[∏ O]| / z ≤ ∏_κ (|Z[Fold O_κ]| / z)^{1/N}` for every `z > 0`
(`norm_scalarFunctional_div_le_prod_rpow`, [VT] `prop:transfer-general`, the "normalized
rectangular chessboard estimate").

Observables of quadratic polynomial growth in a smeared field `⟨f_κ, F⟩`, the cell source `f_κ`
supported on the plaquettes of the open cell, are scalar cell arrays
(`isScalarCellArray_of_smeared`); in particular the translated Wick observables
`e⁻ᵐ H_m(⟨f_κ, F⟩; v) - c_m`, `m = 2, 4`, of [VT] `eq:transfer-Wick-observable`
(`isScalarCellArray_translatedWickTwo`, `isScalarCellArray_translatedWickFour`).

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §4 Proposition `thm:slab-chessboard`.
* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions* (paper host,
  `VTM1`), §3.1 Proposition `prop:transfer-general`, §4 `eq:transfer-Wick-observable`.
-/

@[expose] public section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra

namespace AbelianGauge

/-! ### Scalar cell integrands -/

section Scalar

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s] {k N L : Fin (n + 1) → ℕ} (hk : ∀ μ, k μ + 2 = (2 * N μ + 2) * (L μ + 1))
  (e : ∀ μ, Fin (k μ + 2) ≃ ZMod (m μ)) (ev : s → ℝ) (S S' : Fin (n + 1) → Matrix s s ℂ)

/-- **The move of a scalar cell integrand from the layer `I` to the layer `J`** of the direction
`μ`: the field strength moved by `moveField`, the value conjugated for an even `J` ([VT] the
antilinear reflection action, "including conjugation of scalar coefficients"). -/
noncomputable def scalarCellMoves (μ : Fin (n + 1)) (I J : Fin (2 * N μ + 2))
    (o : CubicField m → ℂ) : CubicField m → ℂ :=
  fun β ↦ moveConj J (o (moveField hk e μ I J β))

/-- **The class of scalar cell arrays**: `O_κ(F)` depends only on the field strength on the
plaquettes of the open cell `κ`, is measurable, and grows at most like
`C e^{(1/2 - ε) ∑_{Q_κ} F²}`, `0 < ε ≤ 1/2`. -/
structure IsScalarCellArray (O : (∀ ν, Fin (2 * N ν + 2)) → CubicField m → ℂ) : Prop where
  eq_of_eqOn : ∀ κ β β', (∀ σ ∈ cellPlaquettes hk e κ, β σ = β' σ) → O κ β = O κ β'
  measurable : ∀ κ, Measurable (O κ)
  growth : ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ κ β,
    ‖O κ β‖ ≤ C * Real.exp ((1 / 2 - ε) * cellFieldSq hk e κ β)

variable (s) in
/-- A scalar cell integrand as an even Grassmann cell integrand of the cell data: a function of
the field strength. -/
noncomputable def scalarCells (r : ℝ) (o : CubicField m → ℂ) : CubicData m r → CubicEven m s :=
  fun d ↦ algebraMap ℂ (CubicEven m s) (o d.2)

theorem fieldCellMoves_scalarCells (r : ℝ) (μ : Fin (n + 1)) (I J : Fin (2 * N μ + 2))
    (o : CubicField m → ℂ) :
    fieldCellMoves hk e ev S S' μ I J (scalarCells s r o) =
      scalarCells s r (scalarCellMoves hk e μ I J o) :=
  funext fun d ↦ Subtype.ext ((coe_fieldCellMoves hk e ev S S' μ I J _ d).trans
    (thickMove_algebraMap μ (hk μ) (e μ) ev (S μ) (S' μ) I J _))

omit [∀ i, NeZero (m i)] [Fintype s] [DecidableEq s] in
/-- The coefficients of a scalar. -/
theorem repr_algebraMap {I : Type*} [Finite I] [LinearOrder I] (c : ℂ) :
    (Pi.basisFun ℂ I).ExteriorAlgebra.repr (algebraMap ℂ (ExteriorAlgebra ℂ (I → ℂ)) c) =
      Finsupp.single ∅ c := by
  rw [Algebra.algebraMap_eq_smul_one, ← basis_empty (Pi.basisFun ℂ I), map_smul,
    (Pi.basisFun ℂ I).ExteriorAlgebra.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]

variable [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s)]

omit [DecidableEq s] in
/-- **Scalar cell arrays are cell arrays**: the integrands of the field strength alone. -/
theorem IsScalarCellArray.isCellArray {r : ℝ} {O : (∀ ν, Fin (2 * N ν + 2)) → CubicField m → ℂ}
    (hO : IsScalarCellArray hk e O) : IsCellArray s hk e (fun κ ↦ scalarCells s r (O κ)) where
  mem_cellAlg κ d := Subalgebra.algebraMap_mem (cellAlg s hk e κ) (O κ d.2)
  eq_of_eqOn κ d d' _ h := congrArg (algebraMap ℂ (CubicEven m s)) (hO.eq_of_eqOn κ d.2 d'.2 h)
  measurable_repr κ T := by
    change Measurable fun d : CubicData m r ↦ (Pi.basisFun ℂ (CubicGen m s)).ExteriorAlgebra.repr
      (algebraMap ℂ (ExteriorAlgebra ℂ (CubicGen m s → ℂ)) (O κ d.2)) T
    simp only [repr_algebraMap, Finsupp.single_apply]
    split_ifs
    · exact (hO.measurable κ).comp measurable_snd
    · exact measurable_const
  growth := by
    obtain ⟨C, ε, hC, hε, hε', hCO⟩ := hO.growth
    refine ⟨C, ε, hC, hε, hε', fun κ d ↦ ?_⟩
    change weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1)
      (algebraMap ℂ (ExteriorAlgebra ℂ (CubicGen m s → ℂ)) (O κ d.2)) ≤ _
    rw [weightedCoeffNorm_algebraMap]
    exact hCO κ d.2

omit [DecidableEq s] in
/-- **A cell array of a link phase** (witness of the phase dependence of `IsCellArray`): a
bounded measurable function `f` of the phase on one link `b₀` of the open cell `κ₀` (e.g. a
character of `AddCircle r`), and `1` on the other cells. -/
theorem isCellArray_linkPhase {r : ℝ} {κ₀ : ∀ ν, Fin (2 * N ν + 2)}
    {b₀ : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 1} (hb₀ : b₀ ∈ cellPlaquettes hk e κ₀)
    {f : AddCircle r → ℂ} (hf : Measurable f) (hf1 : ∀ x, ‖f x‖ ≤ 1) :
    IsCellArray s hk e (fun κ (d : CubicData m r) ↦
      algebraMap ℂ (CubicEven m s) (if κ = κ₀ then f (d.1 b₀) else 1)) where
  mem_cellAlg κ _ := Subalgebra.algebraMap_mem (cellAlg s hk e κ) _
  eq_of_eqOn κ d d' h _ := by
    change algebraMap ℂ (CubicEven m s) (if κ = κ₀ then f (d.1 b₀) else 1) =
      algebraMap ℂ (CubicEven m s) (if κ = κ₀ then f (d'.1 b₀) else 1)
    by_cases hκ : κ = κ₀
    · subst hκ
      rw [ite_eq_left rfl, ite_eq_left rfl, h b₀ hb₀]
    · rw [ite_eq_right hκ, ite_eq_right hκ]
  measurable_repr κ T := by
    change Measurable fun d : CubicData m r ↦ (Pi.basisFun ℂ (CubicGen m s)).ExteriorAlgebra.repr
      (algebraMap ℂ (ExteriorAlgebra ℂ (CubicGen m s → ℂ)) (if κ = κ₀ then f (d.1 b₀) else 1)) T
    simp only [repr_algebraMap, Finsupp.single_apply]
    split_ifs
    · exact hf.comp ((measurable_pi_apply b₀).comp measurable_fst)
    all_goals exact measurable_const
  growth := ⟨1, 1 / 2, zero_le_one, one_half_pos, le_rfl, fun κ d ↦ by
    change weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1)
      (algebraMap ℂ (ExteriorAlgebra ℂ (CubicGen m s → ℂ)) (if κ = κ₀ then f (d.1 b₀) else 1)) ≤ _
    rw [weightedCoeffNorm_algebraMap, sub_self, zero_mul, Real.exp_zero, mul_one]
    split_ifs
    · exact hf1 _
    · exact norm_one.le⟩

variable (s) in
/-- **The chamber functional of a scalar cell array**: `Z_𝕋[∏_κ O_κ(F)]`. -/
noncomputable def scalarFunctional (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M r : ℝ) (O : (∀ ν, Fin (2 * N ν + 2)) → CubicField m → ℂ) : ℂ :=
  chamberFunctional (cubicProjHom m) γ w ρ M (cubicBackground m 1) r
    (fun c ↦ algebraMap ℂ _ (∏ κ, O κ (fieldStrength _ r 1 c)))

theorem cellFieldFunctional_scalarCells (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M r : ℝ) (O : (∀ ν, Fin (2 * N ν + 2)) → CubicField m → ℂ) :
    cellFieldFunctional s γ w ρ M r (fun κ ↦ scalarCells s r (O κ)) =
      scalarFunctional s γ w ρ M r O := by
  unfold cellFieldFunctional scalarFunctional scalarCells
  congr 1
  funext c
  rw [← map_prod]
  rfl

omit [∀ i, NeZero (m i)] [Fintype s] [DecidableEq s]
  [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s)] in
/-- **A map intertwining the moves intertwines the folds.** -/
theorem map_cellMove {d : ℕ} {N' : Fin d → ℕ} {A B : Type*}
    (θ : (a : Fin d) → Fin (N' a) → Fin (N' a) → A → A)
    (θ' : (a : Fin d) → Fin (N' a) → Fin (N' a) → B → B) (f : A → B)
    (hf : ∀ a i j x, f (θ a i j x) = θ' a i j (f x)) (κ₀ : ∀ a, Fin (N' a)) (g : A)
    (κ : ∀ a, Fin (N' a)) :
    f (GibbsMeasure.cellMove θ κ₀ g κ) = GibbsMeasure.cellMove θ' κ₀ (f g) κ := by
  unfold GibbsMeasure.cellMove
  have key : ∀ (p : ℕ) (F : A → Fin p → A) (F' : B → Fin p → B),
      (∀ x i, f (F x i) = F' (f x) i) → ∀ x, f (Fin.foldl p F x) = Fin.foldl p F' (f x) := by
    intro p
    induction p with
    | zero => intro F F' _ x; simp only [Fin.foldl_zero]
    | succ p ih =>
      intro F F' h x
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last, h,
        ih (fun x i ↦ F x i.castSucc) (fun x i ↦ F' x i.castSucc) (fun x i ↦ h x _)]
  exact key d _ _ (fun x a ↦ hf a _ _ x) g

/-- **The chessboard estimate with scalar cell integrands on a rectangular torus** ([LP]
`eq:slab-chessboard-rectangular`; [VT] `prop:transfer-general`, the rectangular chessboard
estimate for the cell observables `O^{[c]}`): for a scalar cell array `O`,

`|Z_𝕋[∏_κ O_κ]|^N ≤ ∏_κ |Z_𝕋[Fold O_κ]|`, `N = ∏_μ (2N_μ + 2)`,

`Fold O_κ` the array of the moves of `O_κ` to all cells (`GibbsMeasure.cellMove` of
`scalarCellMoves`: the field strength moved and the values conjugated on the even layers). -/
theorem norm_scalarFunctional_pow_le_prod_cellMove {r : ℝ} (hr : 0 < r)
    (he : ∀ μ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (he' : ∀ μ, e μ (Fin.last (k μ + 1)) = -1) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    (hSS' : ∀ μ, S μ * S' μ = 1)
    (hS : ∀ μ v, S μ * spinMatrix γ v * S' μ = spinMatrix γ ((sliceIsometry m μ).signedPerm • v))
    {O : (∀ ν, Fin (2 * N ν + 2)) → CubicField m → ℂ} (hO : IsScalarCellArray hk e O) :
    ‖scalarFunctional s γ w ρ M r O‖ ^ ∏ μ, (2 * N μ + 2) ≤
      ∏ κ, ‖scalarFunctional s γ w ρ M r
        (GibbsMeasure.cellMove (scalarCellMoves hk e) κ (O κ))‖ := by
  have h := norm_cellFieldFunctional_pow_le_prod_cellMove hk e ev S S' hr he he' hγ hγγ hγ0 hev
    hw0 hρ M hSS' hS (hO.isCellArray hk e (s := s) (r := r))
  rw [cellFieldFunctional_scalarCells] at h
  refine h.trans (le_of_eq (Finset.prod_congr rfl fun κ _ ↦ ?_))
  rw [← cellFieldFunctional_scalarCells]
  congr 3
  funext κ'
  exact (map_cellMove (scalarCellMoves hk e) (fieldCellMoves hk e ev S S') (scalarCells s r)
    (fun a i j o ↦ (fieldCellMoves_scalarCells hk e ev S S' r a i j o).symm) κ (O κ) κ').symm

/-- **The normalized chessboard estimate with scalar cell integrands** ([VT]
`prop:transfer-general`, the "normalized rectangular chessboard estimate"): for every `z > 0`
(the partition function `Z_𝕋[1]`),
`|Z_𝕋[∏_κ O_κ]| / z ≤ ∏_κ (|Z_𝕋[Fold O_κ]| / z)^{1/N}`, `N = ∏_μ (2N_μ + 2)`. -/
theorem norm_scalarFunctional_div_le_prod_rpow {r : ℝ} (hr : 0 < r)
    (he : ∀ μ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (he' : ∀ μ, e μ (Fin.last (k μ + 1)) = -1) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    (hSS' : ∀ μ, S μ * S' μ = 1)
    (hS : ∀ μ v, S μ * spinMatrix γ v * S' μ = spinMatrix γ ((sliceIsometry m μ).signedPerm • v))
    {O : (∀ ν, Fin (2 * N ν + 2)) → CubicField m → ℂ} (hO : IsScalarCellArray hk e O)
    {z : ℝ} (hz : 0 < z) :
    ‖scalarFunctional s γ w ρ M r O‖ / z ≤
      ∏ κ, (‖scalarFunctional s γ w ρ M r
        (GibbsMeasure.cellMove (scalarCellMoves hk e) κ (O κ))‖ / z) ^
          (1 / ((∏ μ, (2 * N μ + 2) : ℕ) : ℝ)) := by
  have hcard : Fintype.card (∀ ν, Fin (2 * N ν + 2)) = ∏ μ, (2 * N μ + 2) := by
    rw [Fintype.card_pi]
    simp
  have h := norm_scalarFunctional_pow_le_prod_cellMove hk e ev S S' hr he he' hγ hγγ hγ0 hev
    hw0 hρ M hSS' hS hO
  rw [← hcard] at h ⊢
  exact GibbsMeasure.norm_div_le_prod_rpow_of_pow_le_prod h (Fintype.card_pos) hz

end Scalar

/-! ### Translated Wick cell observables -/

section Wick

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {k N L : Fin (n + 1) → ℕ}
  (hk : ∀ μ, k μ + 2 = (2 * N μ + 2) * (L μ + 1)) (e : ∀ μ, Fin (k μ + 2) ≃ ZMod (m μ))

/-- `(1 + t)² ≤ 64 e^{t/4}` for `t ≥ 0`. -/
theorem one_add_sq_le_exp {t : ℝ} (ht : 0 ≤ t) : (1 + t) ^ 2 ≤ 64 * Real.exp (t / 4) := by
  have h := Real.add_one_le_exp (t / 8)
  have h1 : 1 + t ≤ 8 * Real.exp (t / 8) := by linarith
  have h2 : Real.exp (t / 8) ^ 2 = Real.exp (t / 4) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  calc (1 + t) ^ 2 ≤ (8 * Real.exp (t / 8)) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    _ = 64 * Real.exp (t / 4) := by rw [mul_pow, h2]; norm_num

/-- **Cell observables of quadratic polynomial growth in a smeared field form a scalar cell
array**: if `O_κ(F) = P_κ(⟨f_κ, F⟩)` with the cell source `f_κ` supported on the plaquettes of the
open cell `κ`, `P_κ` continuous and `|P_κ(x)| ≤ A (1 + x²)²`, the growth holds with `ε = 1/4`. -/
theorem isScalarCellArray_of_smeared (f : (∀ ν, Fin (2 * N ν + 2)) → CubicField m)
    (hf : ∀ κ σ, σ ∉ cellPlaquettes hk e κ → f κ σ = 0)
    (P : (∀ ν, Fin (2 * N ν + 2)) → ℝ → ℂ) (hP : ∀ κ, Continuous (P κ)) {A : ℝ} (hA : 0 ≤ A)
    (hPA : ∀ κ x, ‖P κ x‖ ≤ A * (1 + x ^ 2) ^ 2) :
    IsScalarCellArray hk e (fun κ β ↦ P κ (∑ σ, f κ σ * β σ)) where
  eq_of_eqOn κ β β' h := by
    refine congrArg (P κ) (Finset.sum_congr rfl fun σ _ ↦ ?_)
    by_cases hσ : σ ∈ cellPlaquettes hk e κ
    · rw [h σ hσ]
    · rw [hf κ σ hσ, zero_mul, zero_mul]
  measurable κ := (hP κ).measurable.comp (Finset.measurable_sum _ fun σ _ ↦
    (measurable_pi_apply σ).const_mul _)
  growth := by
    set K := ∑ κ, ∑ σ, f κ σ ^ 2
    have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine ⟨A * (1 + K) ^ 2 * 64, 1 / 4, by positivity, by norm_num, by norm_num,
      fun κ β ↦ ?_⟩
    set t := cellFieldSq hk e κ β
    have ht : 0 ≤ t := cellFieldSq_nonneg hk e κ β
    have hx : (∑ σ, f κ σ * β σ) ^ 2 ≤ K * t := by
      have hfs : ∀ σ, f κ σ * β σ = f κ σ * (cellPlaquettes hk e κ).indicator β σ := fun σ ↦ by
        by_cases hσ : σ ∈ cellPlaquettes hk e κ
        · rw [Set.indicator_of_mem hσ]
        · rw [hf κ σ hσ, zero_mul, zero_mul]
      have hts : ∑ σ, (cellPlaquettes hk e κ).indicator β σ ^ 2 = t := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        by_cases hσ : σ ∈ cellPlaquettes hk e κ
        · rw [Set.indicator_of_mem hσ, Set.indicator_of_mem hσ]
        · rw [Set.indicator_of_notMem hσ, Set.indicator_of_notMem hσ, sq, zero_mul]
      simp only [hfs]
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      rw [hts]
      exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun κ ↦ ∑ σ, f κ σ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ κ)) ht
    calc ‖P κ (∑ σ, f κ σ * β σ)‖ ≤ A * (1 + (∑ σ, f κ σ * β σ) ^ 2) ^ 2 := hPA κ _
      _ ≤ A * ((1 + K) * (1 + t)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) hA
          nlinarith
      _ = A * (1 + K) ^ 2 * (1 + t) ^ 2 := by ring
      _ ≤ A * (1 + K) ^ 2 * (64 * Real.exp (t / 4)) :=
          mul_le_mul_of_nonneg_left (one_add_sq_le_exp ht) (by positivity)
      _ = A * (1 + K) ^ 2 * 64 * Real.exp ((1 / 2 - 1 / 4) * t) := by
          rw [show (1 / 2 - 1 / 4 : ℝ) * t = t / 4 by ring]
          ring

/-- **The translated Wick cell observables of order two** ([VT] `eq:transfer-Wick-observable`,
`m = 2`): `O_κ(F) = e⁻² H₂(⟨f_κ, F⟩; v) - c₂`, `f_κ` a cell source supported on the plaquettes of
the open cell `κ`, form a scalar cell array. -/
theorem isScalarCellArray_translatedWickTwo (f : (∀ ν, Fin (2 * N ν + 2)) → CubicField m)
    (hf : ∀ κ σ, σ ∉ cellPlaquettes hk e κ → f κ σ = 0) (e₀ v c : ℝ) :
    IsScalarCellArray hk e
      (fun κ β ↦ (translatedWickTwo e₀ (∑ σ, f κ σ * β σ) v c : ℂ)) := by
  refine isScalarCellArray_of_smeared hk e f hf (fun _ x ↦ (translatedWickTwo e₀ x v c : ℂ))
    (fun _ ↦ Complex.continuous_ofReal.comp (by unfold translatedWickTwo hermiteTwo; fun_prop))
    (A := e₀⁻¹ ^ 2 * (1 + |v|) + |c|) (by positivity) fun _ x ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, translatedWickTwo, hermiteTwo]
  have hx : 0 ≤ x ^ 2 := sq_nonneg x
  have h1 : 1 ≤ (1 + x ^ 2) ^ 2 := one_le_pow₀ (by linarith)
  have h2 : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ 2 := by nlinarith
  calc |e₀⁻¹ ^ 2 * (x ^ 2 - v) - c| ≤ e₀⁻¹ ^ 2 * (x ^ 2 + |v|) + |c| := by
        refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by rw [abs_of_nonneg hx]))
          (sq_nonneg _)
    _ ≤ e₀⁻¹ ^ 2 * ((1 + |v|) * (1 + x ^ 2) ^ 2) + |c| * (1 + x ^ 2) ^ 2 := by
        gcongr
        · nlinarith [abs_nonneg v]
        · nlinarith [abs_nonneg c]
    _ = (e₀⁻¹ ^ 2 * (1 + |v|) + |c|) * (1 + x ^ 2) ^ 2 := by ring

/-- **The translated Wick cell observables of order four** ([VT] `eq:transfer-Wick-observable`,
`m = 4`): `O_κ(F) = e⁻⁴ H₄(⟨f_κ, F⟩; v) - c₄` form a scalar cell array. -/
theorem isScalarCellArray_translatedWickFour (f : (∀ ν, Fin (2 * N ν + 2)) → CubicField m)
    (hf : ∀ κ σ, σ ∉ cellPlaquettes hk e κ → f κ σ = 0) (e₀ v c : ℝ) :
    IsScalarCellArray hk e
      (fun κ β ↦ (translatedWickFour e₀ (∑ σ, f κ σ * β σ) v c : ℂ)) := by
  refine isScalarCellArray_of_smeared hk e f hf (fun _ x ↦ (translatedWickFour e₀ x v c : ℂ))
    (fun _ ↦ Complex.continuous_ofReal.comp (by unfold translatedWickFour hermiteFour; fun_prop))
    (A := e₀⁻¹ ^ 4 * (1 + 6 * |v| + 3 * v ^ 2) + |c|) (by positivity) fun _ x ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, translatedWickFour, hermiteFour]
  have hx : 0 ≤ x ^ 2 := sq_nonneg x
  have hb : x ^ 4 + 6 * |v| * x ^ 2 + 3 * v ^ 2 ≤ (1 + 6 * |v| + 3 * v ^ 2) * (1 + x ^ 2) ^ 2 := by
    nlinarith [abs_nonneg v, sq_nonneg v, sq_nonneg (x ^ 2)]
  have h1 : 1 ≤ (1 + x ^ 2) ^ 2 := one_le_pow₀ (by linarith)
  calc |e₀⁻¹ ^ 4 * (x ^ 4 - 6 * v * x ^ 2 + 3 * v ^ 2) - c|
      ≤ e₀⁻¹ ^ 4 * (x ^ 4 + 6 * |v| * x ^ 2 + 3 * v ^ 2) + |c| := by
        refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
        rw [abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (show (0 : ℝ) ≤ 3 * v ^ 2 by positivity)]
        have : |x ^ 4 - 6 * v * x ^ 2| ≤ x ^ 4 + 6 * |v| * x ^ 2 := by
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (by positivity), abs_mul, abs_mul, abs_of_nonneg hx]
          norm_num
        linarith
    _ ≤ e₀⁻¹ ^ 4 * ((1 + 6 * |v| + 3 * v ^ 2) * (1 + x ^ 2) ^ 2) + |c| * (1 + x ^ 2) ^ 2 := by
        gcongr
        nlinarith [abs_nonneg c]
    _ = (e₀⁻¹ ^ 4 * (1 + 6 * |v| + 3 * v ^ 2) + |c|) * (1 + x ^ 2) ^ 2 := by ring

end Wick

end AbelianGauge
