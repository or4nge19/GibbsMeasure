/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AmplifiedTilt
public import GibbsMeasure.Model.AbelianGauge.DiagonalMinusSource
public import GibbsMeasure.Model.AbelianGauge.DiagonalTorusWallSourceClass

/-!
# The amplified power at the source's class

The proof of thm:diag-amplification (QED3.tex 31a47c5:3331–3348) applies the adapted chessboard
estimate of `D_i` to the integrands `P G` in one coarse cell and `P` in the others,
`P = exp(t ∑_{Q_κ ⊂ Q'₀} O^{[κ]})` the coarse content of the tilt, whose fold is `e^{tV_i}`:
eq:diag-amplified-power `|μ_i^t(G)|^{N'_i} ≤ Z_{D_i}[e^{tV_i} ∏_a G^{g_a}] / Z_{D_i}[e^{tV_i}]`
(:3339–3343), the right side nonnegative by the reflected fold form (:3344–3345). This file
proves it at the source's class `G ∈ 𝒜(Q'_{κ₀})` with the source's copies `G^{g_a}`
(`diagTorusCellCopy`, words in the wall reflections `Θ` and translations, :2025–2030):

* `AffineSignedPerm.IsGrowthIns.bosonIns_mul`: a bounded bosonic factor keeps the growth class.
* `AbelianGauge.shiftAut_diagArrayCell`, `AbelianGauge.diagTorusFrameReflectOne_diagArrayCell`,
  `AbelianGauge.diagArrayCell_wallCopy`, `AbelianGauge.cellMove_wallCopy_diagArrayCell`: the
  translations by whole coarse cells, the wall reflections of the frame and their copies carry the
  coarse contents into each other ("their walls are original walls, so each reflection carries
  the original array to the same array", :3335–3336); the fold of a coarse content is `e^{tV}`.
* `AbelianGauge.chamberFunctional_arrayTilt_exp_pos`: `Z[e^{tV}] > 0` (eq:diag-tilt-denominator).
* `AbelianGauge.chamberFunctional_diagTorus_update_chessboard`: the chessboard estimate of
  `D(a, b, 2m)` (root form, nonnegative folds) for a bounded bosonic cell array with one insertion
  `ι F`, `F ∈ 𝒜(Q'_{κ₀})`, in the cell `κ₀` (:3335–3338).
* `AbelianGauge.ofReal_norm_div_pow_le_div_of_chessboard`: the root form for an array whose cells
  fold to the array gives the amplified power after dividing the powers out.
* `AbelianGauge.norm_chamberFunctional_arrayTilt_quotRead_div_pow_le`
  (**[QED3, eq:diag-amplified-power] at the source's class**, :3331–3345): for `F ∈ 𝒜(Q'_{κ₀})`,
  `(‖Z[e^{tV} ι F] / Z[e^{tV}]‖^{N'} : ℂ) ≤ Z[e^{tV} ∏_{κ} ι(F^{[κ]})] / Z[e^{tV}]` in the order
  of `ℂ`: the right side is a nonnegative real.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix CubicalCochain CubicalCell ExteriorAlgebra AffineSignedPerm RandomField
open scoped ComplexOrder

namespace AbelianGauge

/-! ### A bounded bosonic factor keeps the growth class -/

section Growth

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  {p : (Fin (n + 1) → ℤ) →+ X} {r : ℝ}

omit [DecidableEq X] [DecidableEq s] in
/-- **A bounded bosonic factor keeps the growth**: if `Y` has coefficient growth
`C e^{k ∑_W F²}` and `‖f‖ ≤ K`, then `f(F) · Y` has growth `K C e^{k ∑_W F²}`. -/
theorem _root_.AffineSignedPerm.IsGrowthIns.bosonIns_mul
    {W : Set (CubicalCell X (Fin (n + 1)) (1 + 1))} {k : ℝ} {Y : ConfigEven s p r}
    (hY : IsGrowthIns p W k Y) {f : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ} {K : ℝ}
    (hK : ∀ F, ‖f F‖ ≤ K) : IsGrowthIns p W k (bosonIns s p r f * Y) := by
  obtain ⟨C, hC, hYc⟩ := hY
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  refine ⟨K * C, mul_nonneg hK0 hC, fun c ↦ ?_⟩
  rw [Pi.mul_apply, Subalgebra.coe_mul, bosonIns_apply, ← Algebra.smul_def,
    weightedCoeffNorm_smul, mul_assoc]
  exact mul_le_mul (hK _) (hYc c) (weightedCoeffNorm_nonneg (fun _ ↦ zero_le_one) _) hK0

end Growth

/-! ### The coarse contents under the wall copies of the frame -/

section WallCopy

open MeasureTheory.GibbsMeasure (cellMove)

variable {a b m : ℕ} {N : Fin 3 → ℕ} {h k : ℕ} {A : Fin 3 → ℤ} {oddMinus : Bool} {s : Type*}
  [Fintype s]
  [DecidableEq s] {r : ℝ}
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [Fintype (torusWallGroup diagFrame A (2 * h) ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)])]
  (hW : 2 * (h : ℤ) ≠ 0)
  (hp : ∀ i, (![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)] : Fin 3 → ℤ) i =
    2 * (h : ℤ) * ((k * N i : ℕ) : ℤ))
  (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)) (t : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)

/-- **The step vectors of the wall copies of the frame** at the coarse width `H`: `H e₀` for the
two diagonal directions and `H e₂` for the third (the `v` of
`norm_chamberFunctional_diagTorus_translate_le_prod_cellMove_wallCopy_of_admissible`). -/
abbrev coarseStep (H : ℕ) : Fin 3 → Fin 3 → ℤ :=
  ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]]

/-- The coarse cell indices moved by the step vectors `coarseStep`. -/
abbrev coarseStepIndex : Fin 3 → Fin 3 → ℤ :=
  ![![1, 1, 0], ![1, 1, 0], ![0, 0, 1]]

omit [Fintype s] [DecidableEq s]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [Fintype (torusWallGroup diagFrame A (2 * h) ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)])] in
/-- **The step of `Θ₁ = T_w Θ₀` is two whole coarse cells** of the direction `c` (width
`H = kh`): `ℓ_i(w_c) = 2h · k δ_{ci}` for the translation `w_c` of
`diagTorusFrameReflectOne_eq_shiftAut_mul` at the steps `coarseStep H`. -/
theorem dotInt_diagFrame_reflectOneStep {H : ℕ} (hH : H = k * h) (c i : Fin 3) :
    dotInt (diagFrame i) ((![![coarseStep H c 0 - coarseStep H c 1,
      coarseStep H c 1 - coarseStep H c 0, 0], ![coarseStep H c 0 + coarseStep H c 1,
        coarseStep H c 0 + coarseStep H c 1, 0], ![0, 0, 2 * coarseStep H c 2]] :
          Fin 3 → Fin 3 → ℤ) c) = 2 * (h : ℤ) * ((k : ℤ) * if i = c then 1 else 0) := by
  subst hH
  fin_cases c <;> fin_cases i <;>
    simp [dotInt_diagFrame_zero, dotInt_diagFrame_one, dotInt_diagFrame_two] <;> ring

include hW in
open Classical in
/-- **A translation by whole coarse cells moves the coarse contents**: if the heights of `v` in
the frame are `2h j_i` with `2 j_i = k μ_i` (`μ_i` coarse cells of ratio `k`; a translation of the
fine structure moves an even number `2 j_i` of fine cells), `T_v P_κ = P_{κ + μ}`. -/
theorem shiftAut_diagArrayCell [∀ i, NeZero (N i)] (hk : 0 < k) {v j μ : Fin 3 → ℤ}
    (hv : ∀ i, dotInt (diagFrame i) v = 2 * (h : ℤ) * j i) (hj : ∀ i, 2 * j i = (k : ℤ) * μ i)
    (κ : ∀ i, ZMod (2 * N i)) :
    shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) v)
        (diagArrayCell a b m N h k A oddMinus s r hW hp cO t κ) =
      diagArrayCell a b m N h k A oddMinus s r hW hp cO t
        (fun i ↦ κ i + ((μ i : ℤ) : ZMod (2 * N i))) := by
  rw [diagArrayCell, diagArrayCell]
  refine (shiftAut_bosonIns_eq_torusPull _ _).trans ?_
  congr 1
  funext F
  have hτ : IsWallElement diagFrame A (2 * h) (dirs (translation v)) (signs (translation v))
      (translationPart (translation v)) 1 (fun i ↦ 2 * j i) := by
    rw [dirs_translation, signs_translation, translationPart_translation]
    exact isWallElement_translate hv
  refine (coarseTilt_torusPull exists_ne_zero_diagFrame hW hp _ (by omega) 2 cO t _ hτ
    (lam_translate k hj _) _ κ F).trans ?_
  congr 1
  funext i
  simp [layerImage_one]

include hW in
open Classical in
/-- **The reflection of the frame in the wall `1` of the direction `c` moves the coarse contents**
of the cell `κ_c` to `1 - κ_c` (`Θ₁ = T_w Θ₀`, `w` two coarse cells of the direction `c`,
`diagTorusFrameReflectOne_eq_shiftAut_mul`; any ratio `k`). -/
theorem diagTorusFrameReflectOne_diagArrayCell [NeZero a] [NeZero b] [NeZero m]
    [∀ i, NeZero (N i)] (hk : 0 < k) {H : ℕ} (hH : H = k * h)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i - A i)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) (c : Fin 3)
    (κ : ∀ i, ZMod (2 * N i)) :
    diagTorusFrameReflectOne a b m s r hγ hγγ false oddMinus (coarseStep H) c
        (diagArrayCell a b m N h k A oddMinus s r hW hp cO t κ) =
      diagArrayCell a b m N h k A oddMinus s r hW hp cO t (Function.update κ c (1 - κ c)) := by
  rw [diagTorusFrameReflectOne_eq_shiftAut_mul, MulAut.mul_apply,
    diagTorusFrameReflect_diagArrayCell hW hp cO t hγ hγγ hk hA hO c,
    shiftAut_diagArrayCell hW hp cO t hk (dotInt_diagFrame_reflectOneStep hH c)
      (μ := fun i ↦ 2 * if i = c then 1 else 0) (fun i ↦ by ring)]
  congr 1
  funext i
  fin_cases c <;> fin_cases i <;> simp [Function.update] <;> ring

include hW in
open Classical in
/-- **The wall copies of the frame carry the coarse contents into each other**: the copy from the
slab `j` to the slab `i` of the direction `c` (QED3.tex 31a47c5:2025–2030) carries `P_{κ[c := j]}`
to `P_{κ[c := i]}` ("their walls are original walls, so each reflection carries the original
array to the same array", :3335–3336). -/
theorem diagArrayCell_wallCopy [NeZero a] [NeZero b] [NeZero m] [∀ i, NeZero (N i)] (hk : 0 < k)
    {H : ℕ} (hH : H = k * h)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i - A i)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) (c : Fin 3)
    (κ : ∀ i, ZMod (2 * N i)) (j i : ℤ) :
    MeasureTheory.GibbsMeasure.wallCopy (diagTorusFrameReflectOf a b m s r hγ hγγ false oddMinus c)
        (diagTorusFrameReflectOne a b m s r hγ hγγ false oddMinus (coarseStep H) c) j i
        (diagArrayCell a b m N h k A oddMinus s r hW hp cO t
          (Function.update κ c (j : ZMod (2 * N c)))) =
      diagArrayCell a b m N h k A oddMinus s r hW hp cO t
        (Function.update κ c (i : ZMod (2 * N c))) := by
  refine MeasureTheory.GibbsMeasure.wallCopy_mapsTo (Q := fun j y ↦ y =
      diagArrayCell a b m N h k A oddMinus s r hW hp cO t
        (Function.update κ c (j : ZMod (2 * N c))))
    (diagTorusFrameReflectOf_mul_self a b m r hγ hγγ (site := false) (oddMinus := oddMinus) c)
    (MeasureTheory.GibbsMeasure.conj_mul_conj_eq_one
      (diagTorusFrameReflectOf_mul_self a b m r hγ hγγ (site := false) (oddMinus := oddMinus) c))
    (fun j y hy ↦ ?_) (fun j y hy ↦ ?_) j i rfl
  · rw [hy,
      diagTorusFrameReflect_diagArrayCell hW hp cO t hγ hγγ hk hA hO c, Function.update_self,
      Function.update_idem]
    simp only [Int.cast_sub, Int.cast_neg, Int.cast_one]
  · rw [hy, diagTorusFrameReflectOne_diagArrayCell hW hp cO t hγ hγγ hk hH hA hO c,
      Function.update_self, Function.update_idem]
    simp only [Int.cast_sub, Int.cast_one]

include hW in
open Classical in
/-- **The fold of a coarse content through the wall copies is the array of coarse contents**:
`cellMove κ P_κ κ' = P_{κ'}` (`cellMove_eq_of_layer`). -/
theorem cellMove_wallCopy_diagArrayCell [NeZero a] [NeZero b] [NeZero m] [∀ i, NeZero (N i)]
    (hk : 0 < k) {H : ℕ} (hH : H = k * h)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i - A i)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (κ κ' : ∀ i, Fin (2 * N i)) :
    cellMove (fun c j i x ↦ MeasureTheory.GibbsMeasure.wallCopy
        (diagTorusFrameReflectOf a b m s r hγ hγγ false oddMinus c)
        (diagTorusFrameReflectOne a b m s r hγ hγγ false oddMinus (coarseStep H) c)
        ((j : ℕ) : ℤ) ((i : ℕ) : ℤ) x) κ
      (diagArrayCell a b m N h k A oddMinus s r hW hp cO t (fun i ↦ ZMod.finEquiv _ (κ i))) κ' =
      diagArrayCell a b m N h k A oddMinus s r hW hp cO t (fun i ↦ ZMod.finEquiv _ (κ' i)) := by
  refine MeasureTheory.GibbsMeasure.cellMove_eq_of_layer
    (fun κ ↦ diagArrayCell a b m N h k A oddMinus s r hW hp cO t (fun i ↦ ZMod.finEquiv _ (κ i)))
    (fun c κ j i ↦ ?_) κ κ'
  have hu : ∀ l : Fin (2 * N c), (fun l' ↦ ZMod.finEquiv _ (Function.update κ c l l')) =
      Function.update (fun l' ↦ ZMod.finEquiv _ (κ l')) c (((l : ℕ) : ℤ) : ZMod (2 * N c)) := by
    intro l
    funext l'
    rcases eq_or_ne l' c with rfl | hl
    · rw [Function.update_self, Function.update_self, finEquiv_eq_natCast, Int.cast_natCast]
    · rw [Function.update_of_ne hl, Function.update_of_ne hl]
  rw [hu j, hu i]
  exact diagArrayCell_wallCopy hW hp cO t hγ hγγ hk hH hA hO c _ _ _

include hW in
open Classical in
/-- **The coarse content of the cell `κ` is local in the open cell `κ` of the frame**
`(0, 0, -½)` (or `(-1, 0, -½)`, `oddMinus`) of width `H = kh`, for `O` living in the base cell of
the fine structure (`torusCell_mem_diagTorusCellCellsOfWidth`). -/
theorem diagTorusCellLocalOfWidth_diagArrayCell [∀ i, NeZero (N i)] (hk : 0 < k) {H : ℕ}
    (hH : H = k * h) (ha : a = N 0 * H) (hb : b = N 1 * H) (hm : m = N 2 * H)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i - A i)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2)
    (κ : ∀ i, Fin (2 * N i)) :
    DiagTorusCellLocalOfWidth a b m ![H, H, H] false oddMinus s r (κ 0) (κ 1) (κ 2)
      (diagArrayCell a b m N h k A oddMinus s r hW hp cO t (fun i ↦ ZMod.finEquiv _ (κ i))) := by
  have hW0 : 0 < 2 * (h : ℤ) := lt_of_le_of_ne (by positivity) (Ne.symm hW)
  have hK0 : (0 : ℤ) < ((k : ℕ) : ℤ) := by exact_mod_cast hk
  have hloc := isLocalIns_bosonIns (s := s)
    (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) (r := r)
    (R₂ := diagTorusCellCellsOfWidth a b m ![H, H, H] false oddMinus (κ 0) (κ 1) (κ 2))
    (f := coarseTilt A exists_ne_zero_diagFrame hW hp
      (fun i ↦ ((![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i - A i) / (2 * h)) 2 cO t
        (fun i ↦ ZMod.finEquiv _ (κ i)))
    (Continuous.measurable (α := CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))
      (Fin 3) 2 → ℝ) (continuous_coarseTilt (A := A) exists_ne_zero_diagFrame hW hp _ 2 cO t _))
    (norm_coarseTilt_le (A := A) exists_ne_zero_diagFrame hW hp _ 2 cO t _)
    (fun F F' hFF ↦ coarseTilt_congr (A := A) exists_ne_zero_diagFrame hW hp _ 2 cO t _
      fun g' hg' β hβ c hc ↦ hFF _ ?_)
  · exact hloc.mono (fun _ hc ↦ (Set.notMem_empty _ hc).elim) le_rfl
      (fun _ hx ↦ (Set.notMem_empty _ hx).elim)
  · have hc' := mem_frameCell_coarse exists_ne_zero_diagFrame hW0 hK0 hA g' (hsupp β hβ c hc)
    rw [show ((k : ℕ) : ℤ) * (2 * (h : ℤ)) = 2 * (H : ℤ) by rw [hH]; push_cast; ring] at hc'
    refine torusCell_mem_diagTorusCellCellsOfWidth (site := false) (oddMinus := oddMinus) ha hb hm
      (j := fun i ↦ (κ i : ℕ)) (fun i ↦ ?_) hc'
    have e := congrFun ((torusCoarseIndex_mk exists_ne_zero_diagFrame hW hp _
      hk g').symm.trans hg') i
    rw [finEquiv_eq_natCast] at e
    exact e

end WallCopy

/-! ### The amplified power at the source's class -/

section Power

open MeasureTheory.GibbsMeasure (cellMove)

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  {p : (Fin (n + 1) → ℤ) →+ X} {r : ℝ}

omit [DecidableEq X] [DecidableEq s] in
/-- **A bounded bosonic insertion has every growth** `k ≥ 0`. -/
theorem isGrowthIns_bosonIns {W : Set (CubicalCell X (Fin (n + 1)) (1 + 1))} {k : ℝ}
    (hk : 0 ≤ k) {f : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ} {K : ℝ}
    (hK : ∀ F, ‖f F‖ ≤ K) : IsGrowthIns p W k (bosonIns s p r f) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  refine ⟨K, hK0, fun c ↦ ?_⟩
  rw [bosonIns_apply, weightedCoeffNorm_algebraMap]
  exact (hK _).trans (le_mul_of_one_le_right hK0 (Real.one_le_exp (mul_nonneg hk
    (Finset.sum_nonneg fun σ _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) σ))))

/-- **From the root form of the chessboard to the amplified power**: if
`‖x‖ ≤ ∏_κ y_κ^{1/N}` in `ℂ` with `y_{κ₀} = Y ≥ 0` and `y_κ = D > 0` otherwise
(`N` the number of cells), then `(‖x / D‖^N : ℂ) ≤ Y / D`, a nonnegative real. -/
theorem ofReal_norm_div_pow_le_div_of_le_prod_cpow {ι : Type*} [Fintype ι]
    {x Y D : ℂ} (hD : 0 < D) (hY : 0 ≤ Y) (κ₀ : ι) {y : ι → ℂ} (hy₀ : y κ₀ = Y)
    (hy : ∀ κ, κ ≠ κ₀ → y κ = D)
    (h : ((‖x‖ : ℝ) : ℂ) ≤ ∏ κ, y κ ^ (1 / (Fintype.card ι : ℂ))) :
    ((‖x / D‖ ^ Fintype.card ι : ℝ) : ℂ) ≤ Y / D := by
  classical
  obtain ⟨hD0, hDim⟩ := Complex.nonneg_iff.1 hD.le
  obtain ⟨hY0, hYim⟩ := Complex.nonneg_iff.1 hY
  have hDre : 0 < D.re := by
    rcases hD0.lt_or_eq with h0 | h0
    · exact h0
    · exact absurd (Complex.ext h0.symm hDim.symm) hD.ne'
  have hDeq : D = (D.re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact hDim.symm)
  have hYeq : Y = (Y.re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact hYim.symm)
  have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨κ₀⟩
  set N := Fintype.card ι with hN
  -- the real values of the folds
  have hyre : ∀ κ, 0 ≤ (y κ).re := fun κ ↦ by
    rcases eq_or_ne κ κ₀ with rfl | hκ
    · rw [hy₀]; exact hY0
    · rw [hy κ hκ]; exact hD0
  have hyeq : ∀ κ, y κ = ((y κ).re : ℂ) := fun κ ↦ by
    rcases eq_or_ne κ κ₀ with rfl | hκ
    · rw [hy₀]; exact hYeq
    · rw [hy κ hκ]; exact hDeq
  have hprod : ∏ κ, y κ ^ (1 / (N : ℂ)) = ((∏ κ, (y κ).re ^ (1 / (N : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun κ _ ↦ ?_
    rw [Complex.ofReal_cpow (hyre κ), Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast, ← hyeq κ]
  rw [hprod] at h
  have h1 : ‖x‖ ≤ ∏ κ, (y κ).re ^ (1 / (N : ℝ)) := Complex.real_le_real.1 h
  have h2 : ‖x‖ ^ N ≤ ∏ κ, (y κ).re := by
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 N).trans (le_of_eq ?_)
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun κ _ ↦ ?_
    rw [one_div, Real.rpow_inv_natCast_pow (hyre κ) hcard.ne']
  have h3 : ∏ κ, (y κ).re = Y.re * D.re ^ (N - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ κ₀), hy₀]
    congr 1
    rw [Finset.prod_congr rfl fun κ hκ ↦ by
      rw [hy κ (Finset.ne_of_mem_erase hκ)], Finset.prod_const, Finset.card_erase_of_mem
        (Finset.mem_univ κ₀), Finset.card_univ]
  have hDpow : D.re ^ N = D.re ^ (N - 1) * D.re := by
    rw [← pow_succ, Nat.sub_add_cancel hcard]
  have hDn : ‖D‖ = D.re := (Complex.re_eq_norm.2 hD.le).symm
  have h4 : ‖x / D‖ ^ N ≤ Y.re / D.re := by
    rw [norm_div, div_pow, hDn, div_le_div_iff₀ (pow_pos hDre _) hDre, hDpow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h2.trans h3.le) hDre.le
  have hYD : Y / D = ((Y.re / D.re : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, ← hYeq, ← hDeq]
  rw [hYD]
  exact Complex.real_le_real.2 h4

/-- **The amplified power from the root form of a chessboard estimate**: for a cell array `V`
invariant under the folds (`cellMove θ κ (V κ) κ' = V κ'`), the array `G = V[κ₀ := V κ₀ x]`
and a functional `Z` with `Z(∏ V) > 0`, the root-form chessboard estimate
`‖Z(∏ G)‖ ≤ ∏_κ Z(Fold_κ G)^{1/N}` with nonnegative folds gives
`(‖Z(V x) / Z(V)‖^N : ℂ) ≤ Z(V ∏_κ Fold_κ₀ x) / Z(V)`: all the cells but `κ₀` fold to `V`, and
the fold of `V κ₀ x` is `V` times the copies of `x`. -/
theorem ofReal_norm_div_pow_le_div_of_chessboard {𝒜 : Type*} [CommMonoid 𝒜] {d : ℕ}
    {L : Fin d → ℕ} (θ : (a : Fin d) → Fin (2 * L a) → Fin (2 * L a) → 𝒜 → 𝒜)
    (hθ : ∀ a j i x y, θ a j i (x * y) = θ a j i x * θ a j i y) (Z : 𝒜 → ℂ)
    (V : (∀ a, Fin (2 * L a)) → 𝒜)
    (hV : ∀ κ κ', MeasureTheory.GibbsMeasure.cellMove θ κ (V κ) κ' = V κ')
    (κ₀ : ∀ a, Fin (2 * L a)) (x : 𝒜) (hD : 0 < Z (∏ κ, V κ))
    (hY : ∀ κ, 0 ≤ Z (∏ κ', MeasureTheory.GibbsMeasure.cellMove θ κ
      (Function.update V κ₀ (V κ₀ * x) κ) κ'))
    (h : ((‖Z (∏ κ, Function.update V κ₀ (V κ₀ * x) κ)‖ : ℝ) : ℂ) ≤
      ∏ κ, Z (∏ κ', MeasureTheory.GibbsMeasure.cellMove θ κ
        (Function.update V κ₀ (V κ₀ * x) κ) κ') ^ (1 / ((∏ a, (2 * L a) : ℕ) : ℂ))) :
    ((‖Z ((∏ κ, V κ) * x) / Z (∏ κ, V κ)‖ ^ ∏ a, (2 * L a) : ℝ) : ℂ) ≤
      Z ((∏ κ, V κ) * ∏ κ, MeasureTheory.GibbsMeasure.cellMove θ κ₀ x κ) / Z (∏ κ, V κ) := by
  classical
  have hcard : Fintype.card (∀ a, Fin (2 * L a)) = ∏ a, (2 * L a) := by simp [Fintype.card_pi]
  rw [← hcard] at h ⊢
  have hprod : ∏ κ, Function.update V κ₀ (V κ₀ * x) κ = (∏ κ, V κ) * x := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ κ₀), Function.update_self,
      Finset.prod_congr rfl (fun κ hκ ↦ Function.update_of_ne (Finset.ne_of_mem_erase hκ) _ _),
      ← Finset.mul_prod_erase Finset.univ V (Finset.mem_univ κ₀), mul_right_comm]
  have hfold : ∀ κ, κ ≠ κ₀ → ∏ κ', MeasureTheory.GibbsMeasure.cellMove θ κ
      (Function.update V κ₀ (V κ₀ * x) κ) κ' = ∏ κ, V κ := fun κ hκ ↦ by
    rw [Function.update_of_ne hκ]
    exact Finset.prod_congr rfl fun κ' _ ↦ hV κ κ'
  have hfold₀ : ∏ κ', MeasureTheory.GibbsMeasure.cellMove θ κ₀
      (Function.update V κ₀ (V κ₀ * x) κ₀) κ' =
        (∏ κ, V κ) * ∏ κ, MeasureTheory.GibbsMeasure.cellMove θ κ₀ x κ := by
    rw [Function.update_self, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun κ' _ ↦ by
      rw [MeasureTheory.GibbsMeasure.cellMove_mul hθ, hV]
  rw [hprod] at h
  exact ofReal_norm_div_pow_le_div_of_le_prod_cpow hD (hfold₀ ▸ hY κ₀) κ₀
    (congrArg Z hfold₀) (fun κ hκ ↦ congrArg Z (hfold κ hκ)) h

end Power

section Amplified

open MeasureTheory.GibbsMeasure (cellMove)

variable {a b m : ℕ} {N : Fin 3 → ℕ} {h k : ℕ} {A : Fin 3 → ℤ} {oddMinus : Bool} {r : ℝ}
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) ×
    (Fin 2 ⊕ Fin 2))]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [Fintype (torusWallGroup diagFrame A (2 * h) ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)])]

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) ×
  (Fin 2 ⊕ Fin 2))] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [Fintype (torusWallGroup diagFrame A (2 * h) ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)])] in
/-- The source's copies of a cell observable of the frame (offsets `(0, 0, -1)`, or `(-2, 0, -1)`
for `oddMinus`) are admissible in the target cell (`diagTorusCellCopy_mem_admissible` at `u = 0`).
-/ theorem diagTorusCellCopy_frame_mem_admissible {H : ℕ} {κ : Fin 3 → ℤ}
    {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : F ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame ![bif oddMinus then -2 else 0, 0, -1] (2 * (H : ℤ)) κ))
    (κ' : Fin 3 → ℤ) :
    diagTorusCellCopy H false oddMinus 0 κ κ' F ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame ![bif oddMinus then -2 else 0, 0, -1] (2 * (H : ℤ)) κ') :=
  diagTorusCellCopy_mem_admissible (site := false) (oddMinus := oddMinus) r 0
    (fun i ↦ by simp [dotInt]) κ κ' hF

omit [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] in
open Classical in
/-- **The array-tilted partition function of `D(a, b, 2m)` is positive**
(eq:diag-tilt-denominator, QED3.tex 31a47c5:2739–2741, `Z_{D_i}[e^{tV_i}] > 0`): for the
whole-torus array tilt `V` of a real character expression `O`, `t ≥ 0`, the Pauli doubling,
`r > 0`, `w > 0`, `|ρ| < 1` (`chamberFunctional_exp_pos` with `|V| ≤ N |O|₁`,
`norm_lift_arrayTilt_le`). -/
theorem chamberFunctional_arrayTilt_exp_pos (hr : 0 < r) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i)
    {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ)
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) {t : ℝ} (ht : 0 ≤ t) :
    0 < chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
      (diagTorusBackground a b (2 * m) 1 1 1) r (fun c ↦ NormedSpace.exp ((t : ℂ) •
        AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
          ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)] 2 cO)) (fieldStrength _ r 1 c) • 1) :=
  chamberFunctional_exp_pos (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) w ρ M
    (diagTorusBackground a b (2 * m) 1 1 1) isHermitian_pauli hr pauli_mul_add_pauli_mul
    (fun i ↦ (hw i).ne') ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne
    (arrayTilt diagFrame A (2 * h) ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)] 2 cO)
    (lift_arrayTilt_eq_torusFold 2 cO hO) (K := Fintype.card (torusWallGroup diagFrame A (2 * h)
      ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)]) * AddMonoidAlgebra.l1Norm cO)
    (fun F ↦ by
      have hF := norm_lift_arrayTilt_le (nf := diagFrame) (A := A) (W := 2 * h)
        (p := ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)]) 2 cO F
      have e := lift_arrayTilt_eq_torusFold (nf := diagFrame) (A := A) (W := 2 * h)
        (p := ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)]) 2 cO hO F
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      exact (congrArg (‖·‖) e).symm.trans_le hF) ht

omit [Fintype (torusWallGroup diagFrame A (2 * h) ![2 * (a : ℤ), 2 * (b : ℤ),
  ((2 * m : ℕ) : ℤ)])] in
open Classical in
/-- **The chessboard estimate of `D(a, b, 2m)` for a bounded bosonic cell array with one
insertion of the source's class** (the first step of the proof of thm:diag-amplification,
QED3.tex 31a47c5:3335–3338: "apply the adapted chessboard estimate to the integrands `PG` in one
coarse cell and `P` in the others"): for bounded bosonic integrands `V κ` local in the cells of
width `H` of the frame (offsets `(0, 0, -1)`, or `(-2, 0, -1)`) and the evaluation `ι F = quotRead
F` of `F ∈ 𝒜(Q_{κ₀})`, the array `G = V[κ₀ := V κ₀ · ιF]` satisfies the root form

  `|Z[∏_κ G_κ]| ≤ ∏_κ Z[Fold_κ G_κ]^{1/N}`, `N = ∏ᵢ 2Nᵢ`, all folds `Z[Fold_κ G_κ] ≥ 0`,

the folds through the wall copies of the frame
(`chamberFunctional_diagTorus_translate_chessboard_of_growth` at `u = 0`; the insertion through
its truncations `curvatureTrunc`, as in `…_of_admissible`). -/
theorem chamberFunctional_diagTorus_update_chessboard [NeZero a] [NeZero b] [NeZero m]
    [∀ i, NeZero (N i)] {H : ℕ} (hH0 : 0 < H) (ha : a = N 0 * H) (hb : b = N 1 * H)
    (hm : m = N 2 * H) {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    (hr : 0 < r)
    (V : (∀ i, Fin (2 * N i)) →
      ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hVloc : ∀ κ, DiagTorusCellLocalOfWidth a b m ![H, H, H] false oddMinus (Fin 2 ⊕ Fin 2) r
      (κ 0) (κ 1) (κ 2) (V κ))
    (hVb : ∀ κ, ∃ (f : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) (Fin 3) 2 →
      ℝ) → ℂ) (Kf : ℝ), (∀ F, ‖f F‖ ≤ Kf) ∧ V κ = bosonIns (Fin 2 ⊕ Fin 2) _ r f)
    (κ₀ : ∀ i, Fin (2 * N i))
    {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : F ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame ![bif oddMinus then -2 else 0, 0, -1] (2 * (H : ℤ))
        fun i ↦ ((κ₀ i : ℕ) : ℤ)))
    (Xi : ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hXic : ∀ c, (Xi c : ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r F c) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r
        (fun q ↦ ((∏ κ, Function.update V κ₀ (V κ₀ * Xi) κ) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r
        (fun q ↦ ((∏ κ', cellMove (fun c j i x ↦
          MeasureTheory.GibbsMeasure.wallCopy
            (diagTorusFrameReflectOf a b m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
              (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) false oddMinus c)
            (diagTorusFrameReflectOne a b m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
              (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) false oddMinus (coarseStep H) c)
            ((j : ℕ) : ℤ) ((i : ℕ) : ℤ) x) κ
          (Function.update V κ₀ (V κ₀ * Xi) κ) κ') q : _)) ^ (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)) ∧
    ∀ κ, 0 ≤ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r
        (fun q ↦ ((∏ κ', cellMove (fun c j i x ↦
          MeasureTheory.GibbsMeasure.wallCopy
            (diagTorusFrameReflectOf a b m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
              (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) false oddMinus c)
            (diagTorusFrameReflectOne a b m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
              (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) false oddMinus (coarseStep H) c)
            ((j : ℕ) : ℤ) ((i : ℕ) : ℤ) x) κ
          (Function.update V κ₀ (V κ₀ * Xi) κ) κ') q : _)) := by
  -- the offsets at `u = 0`
  have hO' : ∀ i, (![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i +
      2 * dotInt (diagFrame i) 0 =
      ![bif oddMinus then -2 else 0, 0, bif false then 0 else -1] i := fun i ↦ by
    simp [dotInt]
  have hs : shiftAut (s := Fin 2 ⊕ Fin 2) (r := r)
      (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-(0 : Fin 3 → ℤ))) = 1 := by
    rw [neg_zero, map_zero, shiftAut_zero]
  have hs0 : shiftAut (s := Fin 2 ⊕ Fin 2) (r := r)
      (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (0 : Fin 3 → ℤ)) = 1 := by
    rw [map_zero, shiftAut_zero]
  -- the truncations of the insertion
  have hfin : (cellsIn (realCell diagFrame ![bif oddMinus then -2 else 0, 0, -1] (2 * (H : ℤ))
      fun i ↦ ((κ₀ i : ℕ) : ℤ)) (1 + 1)).Finite :=
    (finite_boxCells diagFrame_separates _ _ _).subset
      (cellsIn_realCell_subset_boxCells diagFrame _ _ _ _)
  obtain ⟨GR, hGR⟩ : ∃ GR : ℕ → ConfigEven (Fin 2 ⊕ Fin 2)
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r,
      ∀ R c, (GR R c : ExteriorAlgebra ℂ _) =
        quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r
          (curvatureTrunc (cellsIn (realCell diagFrame ![bif oddMinus then -2 else 0, 0, -1]
            (2 * (H : ℤ))
            fun i ↦ ((κ₀ i : ℕ) : ℤ)) (1 + 1)) (R : ℝ) F) c :=
    ⟨fun R c ↦ ⟨_, quotRead_mem_even (curvatureTrunc_mem_admissible hfin hF R) _ c⟩,
      fun _ _ ↦ rfl⟩
  have hGRloc : ∀ R, DiagTorusCellLocalOfWidth a b m ![H, H, H] false oddMinus (Fin 2 ⊕ Fin 2) r
      (κ₀ 0) (κ₀ 1) (κ₀ 2) (GR R) := fun R ↦ by
    have := diagTorusCellLocalOfWidth_shiftAut_quotRead_curvatureTrunc hr ha hb hm hO'
      (j := fun i ↦ (κ₀ i : ℕ)) (fun _ ↦ Int.cast_natCast _) hF R (hGR R)
    rwa [hs0, MulAut.one_apply] at this
  refine (exists_isGrowthIns_diagTorusCellCellsOfWidth_shiftAut_quotRead hH0 ha hb hm hO' κ₀
    hF).elim fun ε hεall ↦ ?_
  have hε : 0 < ε := hεall.1
  have hε' : ε ≤ 1 / 2 := hεall.2.1
  have hXgr := hεall.2.2 Xi hXic
  rw [hs0, MulAut.one_apply] at hXgr
  refine (exists_quotRead_curvatureTrunc_eq_smul_quotient
    (Γ := diagTorus a b ((2 * m : ℕ) : ℤ)) (r := r) hfin F).elim fun tF htFall ↦ ?_
  have htF := htFall.1
  have htF1 := htFall.2.1
  have htFl := htFall.2.2
  -- the chessboard with the integrands `P_κ`, `P_{κ₀} ι F`
  have key := chamberFunctional_diagTorus_translate_chessboard_of_growth a b m ![H, H, H] N r
    isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) ha hb hm
    (site := false) (oddMinus := oddMinus) (v := coarseStep H) (k := coarseStepIndex)
    (fun i ↦ by fin_cases i <;> simp [coarseStep, coarseStepIndex])
    (fun i ↦ by fin_cases i <;> rfl) hw hρ M hr 0
    (Function.update V κ₀ (V κ₀ * Xi))
    (X := fun R κ ↦ Function.update V κ₀ (V κ₀ * GR R) κ) (fun R κ ↦ ?_) hε hε' (fun κ ↦ ?_)
    (t := fun R κ c ↦ if κ = κ₀ then tF R c else 1) (fun R κ c ↦ ?_) (fun R κ c ↦ ?_)
    (fun κ c ↦ ?_)
  rotate_left
  · beta_reduce
    rw [hs, MulAut.one_apply]
    rcases eq_or_ne κ κ₀ with rfl | hκ
    · rw [Function.update_self]
      refine ((hVloc κ).mul (hGRloc R)).mono (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun y hc ↦ ?_) <;>
        rcases hc with h | h <;> exact h
    · rw [Function.update_of_ne hκ]
      exact hVloc κ
  · rw [hs, MulAut.one_apply]
    rcases eq_or_ne κ κ₀ with rfl | hκ
    · obtain ⟨f, Kf, hfK, hf⟩ := hVb κ
      rw [Function.update_self, hf]
      exact hXgr.bosonIns_mul hfK
    · obtain ⟨f, Kf, hfK, hf⟩ := hVb κ
      rw [Function.update_of_ne hκ, hf]
      exact isGrowthIns_bosonIns (by linarith) hfK
  · beta_reduce
    rcases eq_or_ne κ κ₀ with rfl | hκ
    · rw [ite_eq_left rfl]
      simp only [Function.update_self, Pi.mul_apply, Subalgebra.coe_mul, hGR, hXic, htF R c,
        mul_smul_comm]
    · rw [ite_eq_right hκ]
      simp only [Function.update_of_ne hκ, Complex.ofReal_one, one_smul]
  · rcases eq_or_ne κ κ₀ with rfl | hκ
    · rw [ite_eq_left rfl]; exact htF1 R c
    · rw [ite_eq_right hκ, abs_one]
  · rcases eq_or_ne κ κ₀ with rfl | hκ
    · simp only; exact htFl c
    · exact Filter.Eventually.of_forall fun _ ↦ ite_eq_right hκ
  -- the translation by `0` and the wall copies at `u = 0`
  simp only [neg_zero, map_zero, pullbackLinkField_translate_zero, shiftAut_zero, MulAut.one_def,
    MulEquiv.refl_symm, MulEquiv.refl_apply] at key
  exact key

open Classical in
/-- **[QED3, eq:diag-amplified-power] at the source's class** (QED3.tex 31a47c5:3331–3345: "Apply
the adapted chessboard estimate to the integrands `PG` in one coarse cell and `P` in the others.
The fold of `P` is `e^{tV_i}`. After dividing its powers out, this gives
`|μ_i^t(G)|^{N'_i} ≤ Z_{D_i}[e^{tV_i} ∏_{a=1}^{N'_i} G^{g_a}] / Z_{D_i}[e^{tV_i}]`. The right side
is nonnegative by the reflected fold form"): on `D(a, b, 2m)` with the fine diagonal cells of
`(diagFrame, A, 2h)`, `A ≡ (0, 0, -1)` (or `(-2, 0, -1)`) `mod 2h`, carrying the coarse cells of
width `H = kh` of the frame `(0, 0, -½)` (or `(-1, 0, -½)`, `oddMinus`)
(`a = N₀ H`, `b = N₁ H`, `m = N₂ H`, `N' = ∏ᵢ 2Nᵢ` coarse cells), the whole-torus
array tilt `V` of a real trigonometric polynomial `O` living in the base fine cell, `t ≥ 0`, the
Pauli frame `γ_μ = diag(σ_μ, -σ_μ)`, `w > 0`, `|ρ| < 1`, and a cell integrand `F ∈ 𝒜(Q'_{κ₀})` of
the source's class (`eq:slab-admissible-product`) in the coarse cell `κ₀`,

  `(‖Z[e^{tV} ι F] / Z[e^{tV}]‖^{N'} : ℂ) ≤ Z[e^{tV} ∏_κ ι(F^{[κ]})] / Z[e^{tV}]`

in the order of `ℂ` (the right side is a nonnegative real), `F^{[κ]} = diagTorusCellCopy … κ₀ κ F`
the source's copies (words in the wall reflections `Θ` and translations, :2025–2030) and `ι` the
evaluation `quotRead`. Proof: the chessboard estimate of `D(a, b, 2m)` at the source's class with
the wall copies (`chamberFunctional_diagTorus_translate_chessboard_of_growth` through the
truncations, as `…_of_admissible`) for the cell array `P_κ` (`κ ≠ κ₀`), `P_{κ₀} ι F`; the copies
carry the coarse contents into each other (`cellMove_wallCopy_diagArrayCell`) and `ι F` to
`ι(F^{[κ]})` (`cellMove_diagTorusFrame_spec`), the product of the coarse contents is `e^{tV}`
(`prod_diagArrayCell`), and `Z[e^{tV}] > 0` (`chamberFunctional_exp_pos`,
eq:diag-tilt-denominator); `ofReal_norm_div_pow_le_div_of_chessboard`. The coarse offsets are
those of the frame, `(0, 0, -1)` (or `(-2, 0, -1)`, `oddMinus`); an insertion anywhere is moved to
them by a lattice translation (the source's choice of `c'`, eq:diag-coarse-center :3247–3254, made
by moving the insertion) in `norm_chamberFunctional_arrayTilt_coverTwist_div_le_of_numerator`
(DiagonalAmplification) and `diag_amplification` (DiagonalNumerator). -/
theorem norm_chamberFunctional_arrayTilt_quotRead_div_pow_le [NeZero a] [NeZero b] [NeZero m]
    [∀ i, NeZero (N i)] (hh : h ≠ 0) (hk : 0 < k) {H : ℕ} (hH : H = k * h)
    (ha : a = N 0 * H) (hb : b = N 1 * H) (hm : m = N 2 * H)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i - A i)
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2)
    {t : ℝ} (ht : 0 ≤ t) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ)
    (hr : 0 < r) (κ₀ : ∀ i, Fin (2 * N i))
    {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : F ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame ![bif oddMinus then -2 else 0, 0, -1] (2 * (H : ℤ))
        fun i ↦ ((κ₀ i : ℕ) : ℤ))) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r (fun c ↦ NormedSpace.exp ((t : ℂ) •
          AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
            ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)] 2 cO)) (fieldStrength _ r 1 c) •
              quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r F c) /
      chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r (fun c ↦ NormedSpace.exp ((t : ℂ) •
          AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
            ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)] 2 cO)) (fieldStrength _ r 1 c) • 1)‖ ^
          ∏ i, (2 * N i) : ℝ) : ℂ) ≤
      chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r (fun c ↦ NormedSpace.exp ((t : ℂ) •
          AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
            ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)] 2 cO)) (fieldStrength _ r 1 c) •
              ((∏ κ : ∀ i, Fin (2 * N i),
                ⟨quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r
                  (diagTorusCellCopy H false oddMinus 0 (fun i ↦ ((κ₀ i : ℕ) : ℤ))
                    (fun i ↦ ((κ i : ℕ) : ℤ)) F) c,
                  quotRead_mem_even (diagTorusCellCopy_frame_mem_admissible hF _) _ c⟩ :
                    CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) /
      chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r (fun c ↦ NormedSpace.exp ((t : ℂ) •
          AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
            ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)] 2 cO)) (fieldStrength _ r 1 c) • 1) := by
  -- the data of the frame
  have hW : 2 * (h : ℤ) ≠ 0 := by exact_mod_cast (by omega : 2 * h ≠ 0)
  have hH0 : 0 < H := by rw [hH]; positivity
  have hp := diagTorus_periods hH ha hb hm
  -- the coarse contents and the insertion
  obtain ⟨V, hV⟩ : ∃ V : (∀ i, Fin (2 * N i)) →
      ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r,
      V = fun κ ↦ diagArrayCell a b m N h k A oddMinus (Fin 2 ⊕ Fin 2) r hW hp cO t
        (fun i ↦ ZMod.finEquiv _ (κ i)) := ⟨_, rfl⟩
  obtain ⟨Xi, hXi⟩ : ∃ Xi : ConfigEven (Fin 2 ⊕ Fin 2)
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r,
      Xi = fun c ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r F c,
        quotRead_mem_even hF _ c⟩ := ⟨_, rfl⟩
  have hXic : ∀ c, (Xi c : ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r F c := fun c ↦ by
    rw [hXi]
  -- locality of the coarse contents in the cells of width `H`
  have hVloc : ∀ κ : ∀ i, Fin (2 * N i), DiagTorusCellLocalOfWidth a b m ![H, H, H] false oddMinus
      (Fin 2 ⊕ Fin 2) r (κ 0) (κ 1) (κ 2) (V κ) := fun κ ↦ by
    rw [hV]
    exact diagTorusCellLocalOfWidth_diagArrayCell hW hp cO t hk hH ha hb hm hA hsupp κ
  have hO'' : ∀ i, (![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i =
      ![bif oddMinus then -2 else 0, 0, bif false then 0 else -1] i + 2 * dotInt (diagFrame i) 0 :=
    fun i ↦ by simp [dotInt]
  -- the chessboard with the integrands `P_κ`, `P_{κ₀} ι F`
  have key := chamberFunctional_diagTorus_update_chessboard hH0 ha hb hm (fun i ↦ (hw i).le)
    hρ.le M hr V hVloc (fun κ ↦ ⟨_, _, norm_coarseTilt_le (A := A) exists_ne_zero_diagFrame hW hp
      (fun i ↦ ((![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i - A i) / (2 * h)) 2 cO t
        (fun i ↦ ZMod.finEquiv _ (κ i)), by rw [hV]; rfl⟩) κ₀ hF Xi hXic
  -- the folds of the coarse contents and the amplified power
  have hfoldV : ∀ κ κ' : ∀ i, Fin (2 * N i), cellMove (fun c j i x ↦
      MeasureTheory.GibbsMeasure.wallCopy
        (diagTorusFrameReflectOf a b m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
          (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) false oddMinus c)
        (diagTorusFrameReflectOne a b m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
          (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) false oddMinus (coarseStep H) c)
        ((j : ℕ) : ℤ) ((i : ℕ) : ℤ) x) κ (V κ) κ' = V κ' := fun κ κ' ↦ by
    rw [hV]
    exact cellMove_wallCopy_diagArrayCell hW hp cO t isHermitian_fromBlocks_pauli
      (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) hk hH hA hO κ κ'
  -- the product of the coarse contents is the tilt
  have hprodV : ∏ κ, V κ = bosonIns (Fin 2 ⊕ Fin 2)
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r
      (fun F ↦ NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ charMonoidHom
        (arrayTilt diagFrame A (2 * h) ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)] 2 cO))
          F) := by
    rw [hV]
    exact prod_diagArrayCell (s := Fin 2 ⊕ Fin 2) (r := r) (A := A) (oddMinus := oddMinus) hW hp
      cO t
  -- the three functionals in the printed form
  have e0 : chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
      (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ ((∏ κ, V κ) q : _)) =
      chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r (fun c ↦ NormedSpace.exp ((t : ℂ) •
          AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
            ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)] 2 cO)) (fieldStrength _ r 1 c) • 1) :=
    congrArg (chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
      (diagTorusBackground a b (2 * m) 1 1 1) r) (funext fun c ↦ by
        rw [hprodV, bosonIns_apply, Algebra.algebraMap_eq_smul_one]
        rfl)
  have e1 : chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
      (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ (((∏ κ, V κ) * Xi) q : _)) =
      chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r (fun c ↦ NormedSpace.exp ((t : ℂ) •
          AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
            ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)] 2 cO)) (fieldStrength _ r 1 c) •
              quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r F c) :=
    congrArg (chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
      (diagTorusBackground a b (2 * m) 1 1 1) r) (funext fun c ↦ by
        rw [hprodV, Pi.mul_apply, Subalgebra.coe_mul, bosonIns_apply, ← Algebra.smul_def, hXic]
        rfl)
  have hcopy : ∀ (κ' : ∀ i, Fin (2 * N i)) q, (cellMove (fun c j i x ↦
      MeasureTheory.GibbsMeasure.wallCopy
        (diagTorusFrameReflectOf a b m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
          (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) false oddMinus c)
        (diagTorusFrameReflectOne a b m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
          (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) false oddMinus (coarseStep H) c)
        ((j : ℕ) : ℤ) ((i : ℕ) : ℤ) x) κ₀ Xi κ' q : ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r
        (diagTorusCellCopy H false oddMinus 0 (fun i ↦ ((κ₀ i : ℕ) : ℤ))
          (fun i ↦ ((κ' i : ℕ) : ℤ)) F) q := fun κ' q ↦ by
    have := (cellMove_diagTorusFrame_spec (a := a) (b := b) (m := m) (H := H) (site := false)
      (oddMinus := oddMinus) r hr.ne' 0 hO'' κ₀ κ' hF hXic).2 q
    simpa only [neg_zero, map_zero, shiftAut_zero, MulAut.one_def, MulEquiv.refl_symm,
      MulEquiv.refl_apply] using this
  have e2 : chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
      (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ (((∏ κ, V κ) * ∏ κ, cellMove
        (fun c j i x ↦ MeasureTheory.GibbsMeasure.wallCopy
          (diagTorusFrameReflectOf a b m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
          (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) false oddMinus c)
          (diagTorusFrameReflectOne a b m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
          (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) false oddMinus (coarseStep H) c)
          ((j : ℕ) : ℤ) ((i : ℕ) : ℤ) x) κ₀ Xi κ) q : _)) =
      chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r (fun c ↦ NormedSpace.exp ((t : ℂ) •
          AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
            ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)] 2 cO)) (fieldStrength _ r 1 c) •
              ((∏ κ : ∀ i, Fin (2 * N i),
                ⟨quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r
                  (diagTorusCellCopy H false oddMinus 0 (fun i ↦ ((κ₀ i : ℕ) : ℤ))
                    (fun i ↦ ((κ i : ℕ) : ℤ)) F) c,
                  quotRead_mem_even (diagTorusCellCopy_frame_mem_admissible hF _) _ c⟩ :
                    CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) :=
    congrArg (chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
      (diagTorusBackground a b (2 * m) 1 1 1) r) (funext fun c ↦ by
        rw [hprodV, Pi.mul_apply, Subalgebra.coe_mul, bosonIns_apply, ← Algebra.smul_def]
        refine congrArg (_ • ·) (congrArg Subtype.val ?_)
        rw [Finset.prod_apply]
        exact Finset.prod_congr rfl fun κ' _ ↦ Subtype.ext (hcopy κ' c))
  have hDpos : 0 < chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
      (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ ((∏ κ, V κ) q : _)) := by
    rw [e0]
    exact chamberFunctional_arrayTilt_exp_pos hr hw hρ M cO hO ht
  have hmain := ofReal_norm_div_pow_le_div_of_chessboard (fun c j i x ↦
      MeasureTheory.GibbsMeasure.wallCopy
        (diagTorusFrameReflectOf a b m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
          (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) false oddMinus c)
        (diagTorusFrameReflectOne a b m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
          (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) false oddMinus (coarseStep H) c)
        ((j : ℕ) : ℤ) ((i : ℕ) : ℤ) x) (fun c j i x y ↦ map_mul _ _ _)
    (fun G ↦ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
      (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ (G q : _)))
    V hfoldV κ₀ Xi hDpos key.2 key.1
  beta_reduce at hmain
  rw [e0, e1, e2] at hmain
  exact hmain

end Amplified

end AbelianGauge
