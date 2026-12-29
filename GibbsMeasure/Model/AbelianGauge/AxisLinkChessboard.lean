/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AxisLinkDictionary
public import GibbsMeasure.Model.AbelianGauge.CoordinateFoldCovariance

/-!
# The chessboard estimate of `C(a, 4a, c)` for the folds between link planes of `x₁`

The proof of [QED3, eq:slab-chessboard-coordinate] (QED3.tex 31a47c5 L2074, proof L2080–2154)
straightens `D(a, 2a, c)` along `x₁` and applies the chessboard estimate of `C(a, 4a, c)` to each
retained array (L2081–2094). At the half-integer offsets of `x₁` (walls `x₁ = j h + ½`), the
straightening is `exists_norm_chamberFunctional_diagTorus_axisLink_pow_le_pauli` and its arrays
are read on `C(a, 4a, c)` by `chamberFunctional_axisLinkFold_eq_translate_coordTorus`. This file
identifies each array with the source's cell array of `C(a, 4a, c)` and bounds it by the source's
folds of the cells of the layer:

* `coordCellMove_obsTranslate_of_even`, `coordCellMove_obsTranslate_of_odd`: the factor `m` of the
  array of the layer `l` is the source's move from the cell `κ₀ = 0` to the cell `κ₀ = m` of the
  translate `τ_{-l h e₁}` of the layer (QED3.tex 31a47c5 L2025–2030);
* `cellMove_wallCopy_comp`: a wall copy of the direction `x₁` followed by the fold is the fold of
  the original cell (`wallCopy_mul_wallCopy`);
* `axisCoordSeam_congr`, `prod_axisCoordSeam_coordTorus`: the background of `C(a, 4a, c)` as the
  coordinate seams of the moduli `2m_μ`, `m_μ = (N_μ + 1) h`;
* `norm_pow_le_prod_norm_of_ofReal_le_prod_cpow`: the power form of a chessboard estimate in root
  form;
* `norm_chamberFunctional_axisLinkFold_pow_le_prod_coordFold`: `‖Z_C[Ψ_l]‖^N ≤ ∏ ‖Z_C[Fold G]‖`
  over the cells, the fold of the cell of the layer `l` with the same `(κ₂, κ₃)`, in ANY covering
  presentation of `C(a, 4a, c)` with the source's characters
  (`chamberFunctional_coordTorus_translate_chessboard_of_admissible`,
  `chamberFunctional_coordTorusQuot_coverTwist_fold_eq`,
  `chamberFunctional_coordTorusQuot_fold_translate`).

These are steps of the proof of [QED3, eq:slab-chessboard-coordinate] at the half-integer offsets
of `x₁`.

## References

* [QED3] the QED₃ manuscript of the paper host (`QED3/QED3.tex`, 31a47c5), L2015–2154.
-/

@[expose] public section

open Module CubicalCochain CubicalCell Set ExteriorAlgebra

open MeasureTheory.GibbsMeasure (cellMove)

namespace AbelianGauge

/-! ### The moves of the formal fold are the source's moves -/

section FoldMoves

open AffineSignedPerm

variable {s : Type*} [Fintype s]

theorem axisNormal_eq_single : axisNormal = Pi.single 0 1 := by
  funext i
  fin_cases i <;> rfl

/-- **An even slab of the formal fold of the layer `l` is the source's move of the translated
layer** (QED3.tex 31a47c5 L2025–2030): `τ_{(m - l) h e₁} F = move^{1}_{0 → m} (τ_{-l h e₁} F)`. -/
theorem coordCellMove_obsTranslate_of_even (γ : Fin 3 → Matrix s s ℂ) (t : ℤ) (l m : ℕ)
    (hm : Even m)
    (F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)) :
    obsTranslate (Pi.single 0 (((m : ℤ) - l) * t)) F =
      coordCellMove γ 0 1 t 0 m (obsTranslate (Pi.single 0 (-(l : ℤ) * t)) F) := by
  unfold coordCellMove
  rw [ite_eq_left (by rwa [zero_add]), obsTranslate_obsTranslate, ← Pi.single_add]
  congr 2
  push_cast
  ring_nf

/-- **An odd slab of the formal fold of the layer `l` is the source's move of the translated
layer** (QED3.tex 31a47c5 L2025–2030): the reflection `Θ` in `x₁ = (h + 1 + l h + m h)/2` is
`move^{1}_{0 → m} (τ_{-l h e₁} F)`, the reflection in the wall `x₁ = (1 + h(m + 1))/2`
(`obsReflect_obsTranslate`, `mirrorReflection_single_mul_translation`,
`translation_single_mul_mirrorReflection_single`). -/
theorem coordCellMove_obsTranslate_of_odd (γ : Fin 3 → Matrix s s ℂ) (t : ℤ) (l m : ℕ)
    (hm : ¬Even m)
    (F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)) :
    obsReflect (mirrorReflection (Pi.single 0 1)
        (dotProduct_single_self_dvd_two 0) (t + 1 + (l : ℤ) * t + (m : ℤ) * t))
        (spinMatrix γ (unitNormal axisNormal)) F =
      coordCellMove γ 0 1 t 0 m (obsTranslate (Pi.single 0 (-(l : ℤ) * t)) F) := by
  unfold coordCellMove
  rw [ite_eq_right (by rwa [zero_add]), obsReflect_obsTranslate,
    mirrorReflection_single_mul_translation, translation_single_mul_mirrorReflection_single,
    Pi.single_eq_same, axisNormal_eq_single]
  congr 3
  push_cast
  ring

end FoldMoves

/-! ### The wall copies of one direction compose in the fold -/

section WallCopyFold

/-- **The conjugated wall copies compose**: `V⁻¹ W_{k → i} V V⁻¹ W_{j → k} V = V⁻¹ W_{j → i} V`
(`wallCopy_mul_wallCopy`). -/
theorem symm_wallCopy_comp {A : Type*} [Mul A] {Θ₀ Θ₁ : MulAut A} (V : MulAut A)
    (h₀ : Θ₀ * Θ₀ = 1) (h₁ : Θ₁ * Θ₁ = 1) (j k i : ℤ) (x : A) :
    V.symm (MeasureTheory.GibbsMeasure.wallCopy Θ₀ Θ₁ k i
        (V (V.symm (MeasureTheory.GibbsMeasure.wallCopy Θ₀ Θ₁ j k (V x))))) =
      V.symm (MeasureTheory.GibbsMeasure.wallCopy Θ₀ Θ₁ j i (V x)) := by
  rw [MulEquiv.apply_symm_apply]
  congr 1
  exact DFunLike.congr_fun (MeasureTheory.GibbsMeasure.wallCopy_mul_wallCopy h₀ h₁ j k i) (V x)

/-- **A move of the direction `x₁` before the fold is absorbed by the fold**: if the moves of the
first direction compose, the fold of `θ₀^{(j → κ₀)} g` from the cell `κ` is the fold of `g` from
the cell `κ` with `κ₀` replaced by `j` (QED3.tex 31a47c5 L2036–2041; a copy of a copy is a copy). -/
theorem cellMove_comp_zero {A : Type*} {N : Fin 3 → ℕ}
    (θ : (a : Fin 3) → Fin (N a) → Fin (N a) → A → A)
    (hθ : ∀ j k i x, θ 0 k i (θ 0 j k x) = θ 0 j i x) (κ κ' : ∀ a, Fin (N a)) (j : Fin (N 0))
    (g : A) :
    cellMove θ κ (θ 0 j (κ 0) g) κ' = cellMove θ (Function.update κ 0 j) g κ' := by
  simp only [cellMove, Fin.foldl_succ, Fin.foldl_zero]
  rw [hθ]
  rfl

end WallCopyFold

/-! ### The background of `C(a, 4a, c)` at the moduli of the cells -/

section CoordTorusModuli

open LatticeGauge

/-- **The coordinate seams depend on the modulus only through its value.** -/
theorem axisCoordSeam_congr {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} (μ : Fin d) {m m' : ℕ}
    (h : m = m') (hΓ : ∀ γ ∈ Γ, (m : ℤ) ∣ γ μ) (hΓ' : ∀ γ ∈ Γ, (m' : ℤ) ∣ γ μ) :
    axisCoordSeam μ hΓ = axisCoordSeam μ hΓ' := by
  subst h
  rfl

variable {a c : ℕ} {H : ℕ} {N : Fin 3 → ℕ}

/-- **The sides of `C(a, 4a, c)` are `2m_μ`**, `m_μ = (N_μ + 1) H`, for `a = (2N₀ + 2) H`,
`4a = (2N₁ + 2) H`, `c = (2N₂ + 2) H`. -/
theorem two_mul_cellCount_eq (ha : (a : ℤ) = (2 * N 0 + 2) * H)
    (ha' : 4 * (a : ℤ) = (2 * N 1 + 2) * H) (hc : (c : ℤ) = (2 * N 2 + 2) * H) (μ : Fin 3) :
    ((2 * ((N μ + 1) * H) : ℕ) : ℤ) = ![(a : ℤ), 4 * a, c] μ := by
  fin_cases μ <;> simp <;> linarith

/-- The periods of `C(a, 4a, c)` are divisible by `2m_μ` in the direction `μ`. -/
theorem dvd_of_mem_coordTorus_cellCount (ha : (a : ℤ) = (2 * N 0 + 2) * H)
    (ha' : 4 * (a : ℤ) = (2 * N 1 + 2) * H) (hc : (c : ℤ) = (2 * N 2 + 2) * H) (μ : Fin 3)
    {γ : Fin 3 → ℤ} (hγ : γ ∈ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) :
    ((2 * ((N μ + 1) * H) : ℕ) : ℤ) ∣ γ μ := by
  rw [two_mul_cellCount_eq ha ha' hc μ]
  have h' := mem_frameLattice.1 hγ μ
  rwa [dotInt_coordFrame] at h'

/-- `C(a, 4a, c)` contains the periods `2m_μ e_μ`. -/
theorem smul_single_mem_coordTorus_cellCount (ha : (a : ℤ) = (2 * N 0 + 2) * H)
    (ha' : 4 * (a : ℤ) = (2 * N 1 + 2) * H) (hc : (c : ℤ) = (2 * N 2 + 2) * H) (μ : Fin 3) :
    ((2 * ((N μ + 1) * H) : ℕ) : ℤ) • (Pi.single μ 1 : Fin 3 → ℤ) ∈
      frameLattice coordFrame ![(a : ℤ), 4 * a, c] := by
  rw [two_mul_cellCount_eq ha ha' hc μ]
  refine mem_frameLattice.2 fun ν ↦ ?_
  rw [dotInt_coordFrame, Pi.smul_apply, smul_eq_mul]
  by_cases h' : ν = μ
  · subst h'
    simp
  · simp [Pi.single_eq_of_ne h']

/-- **The antiperiodic background of `C(a, 4a, c)` as the seams of the moduli `2m_μ`**. -/
theorem prod_axisCoordSeam_coordTorus (ha : (a : ℤ) = (2 * N 0 + 2) * H)
    (ha' : 4 * (a : ℤ) = (2 * N 1 + 2) * H) (hc : (c : ℤ) = (2 * N 2 + 2) * H) :
    ∏ ν, axisCoordSeam ν (fun _ hγ ↦ dvd_of_mem_coordTorus_cellCount ha ha' hc ν hγ) =
      axisCoordSeam 1 (coordTorus_dvd_one a c) * axisCoordSeam 2 (coordTorus_dvd_two a c) *
        axisCoordSeam 0 (coordTorus_dvd_zero a c) := by
  have e0 : 2 * ((N 0 + 1) * H) = a := by zify; linarith
  have e1 : 2 * ((N 1 + 1) * H) = 2 * (2 * a) := by zify; linarith
  have e2 : 2 * ((N 2 + 1) * H) = c := by zify; linarith
  rw [Fin.prod_univ_three, axisCoordSeam_congr 0 e0 _ (coordTorus_dvd_zero a c),
    axisCoordSeam_congr 1 e1 _ (coordTorus_dvd_one a c),
    axisCoordSeam_congr 2 e2 _ (coordTorus_dvd_two a c)]
  ac_rfl

end CoordTorusModuli

/-! ### The power form of a chessboard estimate -/

open scoped ComplexOrder in
/-- **The power form of a chessboard estimate in root form**: if `‖x‖ ≤ ∏ᵢ yᵢ^{1/N}` in `ℂ` with
`0 ≤ yᵢ`, then `‖x‖^N ≤ ∏ᵢ ‖yᵢ‖` (the converse of `ofReal_norm_le_prod_cpow_of_pow_le_prod`). -/
theorem norm_pow_le_prod_norm_of_ofReal_le_prod_cpow {ι : Type*} [Fintype ι] {N : ℕ}
    (hN0 : 0 < N) {x : ℂ} {y : ι → ℂ} (hy : ∀ i, 0 ≤ y i)
    (h : ((‖x‖ : ℝ) : ℂ) ≤ ∏ i, y i ^ (1 / (N : ℂ))) : ‖x‖ ^ N ≤ ∏ i, ‖y i‖ := by
  have hre : ∀ i, y i ^ (1 / (N : ℂ)) = (((y i).re ^ (1 / (N : ℝ)) : ℝ) : ℂ) := by
    intro i
    obtain ⟨h0, him⟩ := Complex.nonneg_iff.1 (hy i)
    rw [Complex.ofReal_cpow h0]
    congr 1
    · exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact him.symm)
    · rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  rw [Finset.prod_congr rfl fun i _ ↦ hre i, ← Complex.ofReal_prod] at h
  have h' := pow_le_pow_left₀ (norm_nonneg x) (Complex.real_le_real.1 h) N
  refine h'.trans_eq ?_
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  obtain ⟨h0, -⟩ := Complex.nonneg_iff.1 (hy i)
  rw [one_div, Real.rpow_inv_natCast_pow h0 hN0.ne']
  exact Complex.re_eq_norm.2 (hy i)

/-! ### The chessboard estimate of each retained array -/

section LinkLayerChessboard

open AffineSignedPerm LatticeGauge

variable {a c : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ) ∧ axisNormal ⬝ᵥ v = 0)
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)

include hSec in
open Classical in
open scoped ComplexOrder in
/-- **The chessboard estimate of `C(a, 4a, c)` of the array retained from a layer between link
planes** (the step "apply the same inequality to each such array in direction two, and then in
direction three" of the proof of [QED3, eq:slab-chessboard-coordinate], QED3.tex 31a47c5
L2084–2094, at the walls `x₁ = j h + ½`, width `h = H ≥ 2`, `a = (2N₀ + 2)h`, `4a = (2N₁ + 2)h`,
`c = (2N₂ + 2)h`): for the open cells `Q_κ` at the doubled offsets `O_μ = c_μ + 2δ_{μ0}`
(`O₀ = 1`, `c_μ ∈ {0, -1}` the kinds of the walls of `x₂, x₃`), `F_κ ∈ 𝒜(Q_κ)`, a layer insertion
`f` reading `∏_j ι F_{(l, j)}` at the slab `l` of `C(a, 4a, c)`, and the fold `Ψ` of `f` placed on
the slabs (the arrays of `exists_norm_chamberFunctional_diagTorus_axisLink_pow_le_pauli`),

  `‖Z_{τ_C}[Ψ]‖^N ≤ ∏_κ ‖Z_C[Fold_C G_{κ[κ₀ ↦ l]}]‖`,  `N = ∏_μ (2N_μ + 2)`,

the right side the source's folds of the cells of the layer `l` (QED3.tex 31a47c5 L2036–2041) in
ANY covering presentation `(τ_C, b_C)` of `C(a, 4a, c)` with the source's characters `-1`; and
these folds have nonnegative partition functions (L2042–2044). Proof:
the array is the source's cell array of the translate `τ_{-l h e₁}` of the layer
(`chamberFunctional_axisLinkFold_eq_translate_coordTorus`, `coordCellMove_obsTranslate_of_even`,
`coordCellMove_obsTranslate_of_odd`); its chessboard estimate
(`chamberFunctional_coordTorus_translate_chessboard_of_admissible`, translation `u = e₁`); a wall
copy of `x₁` is absorbed by the fold (`cellMove_comp_zero`); the folds are the source's
(`chamberFunctional_coordTorusQuot_coverTwist_fold_eq`) and the fold of the translate of a cell is
the fold of the cell (`chamberFunctional_coordTorusQuot_fold_translate`). -/
theorem norm_chamberFunctional_axisLinkFold_pow_le_prod_coordFold [NeZero a] [NeZero c]
    [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
    [DecidableEq (PlaneCylinder S)]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {H : ℕ}
    [Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
      (planeHeight hS (axisStep (S := S) (H : ℤ)) + 1))]
    {r : ℝ} (hr : 0 < r) (hH : 2 ≤ H) {N : Fin 3 → ℕ} (ha : (a : ℤ) = (2 * N 0 + 2) * H)
    (ha' : 4 * (a : ℤ) = (2 * N 1 + 2) * H) (hc : (c : ℤ) = (2 * N 2 + 2) * H)
    {γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    (site : Fin 3 → Bool) (hsite : site 0 = false) {O : Fin 3 → ℤ}
    (hO : ∀ μ, O μ = (bif site μ then 0 else -1) + 2 * (Pi.single 0 1 : Fin 3 → ℤ) μ)
    {F : (∀ μ, Fin (2 * N μ + 2)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell coordFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)))
    {τC : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) (Fin 3) 1 →
      Circle} {bC : (Fin 3 → ℤ) → Circle}
    (hτC : ∀ y ν, τC (linkEquiv (QuotientAddGroup.mk'
      (frameLattice coordFrame ![(a : ℤ), 4 * a, c]) y, ν)) = (bC y)⁻¹ * bC (y + Pi.single ν 1))
    (hbC : ∀ y μ, bC (y + ((![a, 4 * a, c] μ : ℕ) : ℤ) • Pi.single μ 1) = -bC y)
    (l : Fin (2 * N 0 + 2))
    {f : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
        (planeHeight hS (axisStep (S := S) (H : ℤ)) + 1) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) (H : ℤ)) + 1) ×ₗ Fin 2 → ℂ)}
    (hf : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
        (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) (1 + 1)),
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y :
        chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) (H : ℤ)) + 1) ↦
          (chamberProj (planeProj (le_of_isSection
            (isSection_coordTorus_of_isSection_diagTorus hSec))) ((l : ℕ) • axisStep (H : ℤ))
              y.1.1, y.1.2)))
        (f (readSlab (planeProj (le_of_isSection
          (isSection_coordTorus_of_isSection_diagTorus hSec)))
          (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ((l : ℕ) • axisStep (H : ℤ)) 1
          (planeHeight hS (axisStep (S := S) (H : ℤ)) + 1)
          (A, (z : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
            (Fin 3) (1 + 1) → ℤ)))) =
        (List.ofFn fun j ↦ quotRead (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r
          (F (Fin.cons l ((Fintype.equivFin (∀ i : Fin 2, Fin (2 * N i.succ + 2))).symm j)))
          ((A, z) : Configuration (fun i ↦ (QuotientAddGroup.mk'
            (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) r 1)).prod)
    {Ψ : Configuration (fun μ ↦ (QuotientAddGroup.mk'
      (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) ×
        SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)}
    (hΨ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
        (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single μ 1)) (1 + 1)),
      Ψ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single μ 1)) r 1) =
        (List.ofFn fun m : Fin (2 * N 0 + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y : chainBlockSite (planeHeight hS)
            axisNormal (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) (H : ℤ)) + 1) ↦
              (chamberProj (planeProj (le_of_isSection
                (isSection_coordTorus_of_isSection_diagTorus hSec)))
                  ((m : ℕ) • axisStep (H : ℤ)) y.1.1, y.1.2)))
          ((if m = Fin.last (2 * N 0 + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (Matrix.diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
                (planeHeight hS (axisStep (S := S) (H : ℤ)) + 1) ↦
                  (planeSeamGauge hS (2 * (H : ℤ)) z.1.1.1 : ℂ))
              (Matrix.diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
                (planeHeight hS (axisStep (S := S) (H : ℤ)) + 1) ↦
                  (planeSeamGauge hS (2 * (H : ℤ)) z.1.1.1 : ℂ)))
              (axisLinkFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
                (signedPerm_axisSlabRefl hS ((H : ℤ) + 1)) (planeHeight_axisSlabRefl hS)
                (Fin 2 ⊕ Fin 2) (spinMatrix γ (unitNormal axisNormal)) (axisLinkHeight_oH hS)
                (axisLinkHeight_oH hS)) f m D)
            else axisLinkFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
                (signedPerm_axisSlabRefl hS ((H : ℤ) + 1)) (planeHeight_axisSlabRefl hS)
                (Fin 2 ⊕ Fin 2) (spinMatrix γ (unitNormal axisNormal)) (axisLinkHeight_oH hS)
                (axisLinkHeight_oH hS)) f m)
            (readSlab (planeProj (le_of_isSection
              (isSection_coordTorus_of_isSection_diagTorus hSec)))
              (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ((m : ℕ) • axisStep (H : ℤ)) 1
                (planeHeight hS (axisStep (S := S) (H : ℤ)) + 1) (A, z)))).prod) :
    ‖chamberFunctional (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) γ
        w ρ M (axisCoordSeam 1 (coordTorus_dvd_one a c) * axisCoordSeam 2 (coordTorus_dvd_two a c) *
          axisCoordSeam 0 (coordTorus_dvd_zero a c)) r Ψ‖ ^ (∏ μ, 2 * (N μ + 1)) ≤
      ∏ κ : ∀ μ, Fin (2 * (N μ + 1)), ‖chamberFunctional
        (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) γ w ρ M τC r
        (fun q ↦ ((∏ κ' : ∀ μ, Fin (2 * (N μ + 1)), ⟨coverTwist (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) bC (liftRead (QuotientAddGroup.mk'
            (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (coordCellCopy γ O
              (fun _ ↦ (H : ℤ)) (Function.update κ 0 l) κ' (F (Function.update κ 0 l))) q),
          coverTwist_mem_even _ bC (apply_mem_even_of_mem_admissible
            (coordCellCopy_mem_admissible O H (Function.update κ 0 l) κ'
              (hF (Function.update κ 0 l))) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _))‖ ∧
      ∀ κ : ∀ μ, Fin (2 * (N μ + 1)), 0 ≤ chamberFunctional
        (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) γ w ρ M τC r
        (fun q ↦ ((∏ κ' : ∀ μ, Fin (2 * (N μ + 1)), ⟨coverTwist (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) bC (liftRead (QuotientAddGroup.mk'
            (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (coordCellCopy γ O
              (fun _ ↦ (H : ℤ)) (Function.update κ 0 l) κ' (F (Function.update κ 0 l))) q),
          coverTwist_mem_even _ bC (apply_mem_even_of_mem_admissible
            (coordCellCopy_mem_admissible O H (Function.update κ 0 l) κ'
              (hF (Function.update κ 0 l))) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) := by
  -- the coordinate data of `C(a, 4a, c)` at the moduli `2m_μ`, `m_μ = (N_μ + 1) H`
  have hdvd : ∀ μ, ∀ g ∈ frameLattice coordFrame ![(a : ℤ), 4 * a, c],
      ((2 * ((N μ + 1) * H) : ℕ) : ℤ) ∣ g μ := fun μ _ hg ↦
    dvd_of_mem_coordTorus_cellCount ha ha' hc μ hg
  have hmem := smul_single_mem_coordTorus_cellCount ha ha' hc
  have hneg : ∀ μ, (frameLattice coordFrame ![(a : ℤ), 4 * a, c]).map
      (axisNeg μ).toAddMonoidHom = frameLattice coordFrame ![(a : ℤ), 4 * a, c] :=
    fun μ ↦ map_axisNeg_frameLattice_coordFrame μ _
  have hH0 : 0 < H := by omega
  have _ : ∀ μ, NeZero ((N μ + 1) * H) := fun μ ↦ ⟨by positivity⟩
  have hm : ∀ μ, (N μ + 1) * H = (N μ + 1) * H := fun _ ↦ rfl
  have hβ : ∀ y μ, bC (y + ((2 * ((N μ + 1) * H) : ℕ) : ℤ) • Pi.single μ 1) = -bC y := by
    intro y μ
    have e : ((2 * ((N μ + 1) * H) : ℕ) : ℤ) = ((![a, 4 * a, c] μ : ℕ) : ℤ) := by
      rw [two_mul_cellCount_eq ha ha' hc μ]
      fin_cases μ <;> simp
    rw [e]
    exact hbC y μ
  have hsite0 : (1 : ℤ) = (bif site 0 then 0 else -1) + 2 * (Pi.single 0 1 : Fin 3 → ℤ) 0 := by
    rw [hsite]
    simp
  have hO0 : O 0 = 1 := by rw [hO 0, ← hsite0]
  have ht1 : (1 : ℤ) < H := by exact_mod_cast hH
  have hseam := prod_axisCoordSeam_coordTorus ha ha' hc
  -- the retained array read on `C(a, 4a, c)`
  have hB := chamberFunctional_axisLinkFold_eq_translate_coordTorus hSec hS hfin hr.ne' ht1 ha hγ
    hγγ w ρ M l (F := fun j ↦ F (Fin.cons l
      ((Fintype.equivFin (∀ i : Fin 2, Fin (2 * N i.succ + 2))).symm j))) (fun j ↦ hF _) hf hΨ
  rw [← hseam] at hB
  -- the source's cell array of the translate of the layer
  have hFl : ∀ κ : ∀ μ, Fin (2 * (N μ + 1)), obsTranslate (Pi.single 0 (-(l : ℤ) * (H : ℤ)))
      (F (Function.update κ 0 l)) ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥ (realCell coordFrame O
        (2 * (H : ℤ)) fun μ ↦ ((Function.update κ 0 (0 : Fin (2 * (N 0 + 1))) μ : ℕ) : ℤ)) :=
    fun κ ↦ obsTranslate_single_mem_admissible_realCell (by simp) (by simp) (by simp) (by simp)
      (hF _)
  have hF'' : ∀ κ : ∀ μ, Fin (2 * (N μ + 1)), coordCellMove γ 0 1 (H : ℤ) 0 (κ 0)
      (obsTranslate (Pi.single 0 (-(l : ℤ) * (H : ℤ))) (F (Function.update κ 0 l))) ∈
        admissible (Fin 2 ⊕ Fin 2) r ⊥
          (realCell coordFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)) := by
    intro κ
    have h := coordCellMove_mem_admissible γ 0 O (H : ℤ) _ (κ := 0) (by simp) (κ 0) (hFl κ)
    rw [hO0] at h
    convert h using 3
    funext μ
    fin_cases μ <;> simp
  let G : (∀ μ, Fin (2 * (N μ + 1))) → ConfigEven (Fin 2 ⊕ Fin 2)
      (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r := fun κ u ↦
    ⟨quotRead _ r (coordCellMove γ 0 1 (H : ℤ) 0 (κ 0)
      (obsTranslate (Pi.single 0 (-(l : ℤ) * (H : ℤ))) (F (Function.update κ 0 l)))) u,
      quotRead_mem_even (hF'' κ) _ u⟩
  have hreg : ∀ X : (∀ μ, Fin (2 * (N μ + 1))) → ConfigEven (Fin 2 ⊕ Fin 2)
      (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r,
      ∏ κ', X κ' = ∏ m, ∏ j, X (Fin.cons m
        ((Fintype.equivFin (∀ i : Fin 2, Fin (2 * N i.succ + 2))).symm j)) := fun X ↦
    ((Fintype.prod_equiv ((Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin _).symm).trans
      (Fin.consEquiv fun μ : Fin 3 ↦ Fin (2 * (N μ + 1)))) (fun p ↦ X (Fin.cons p.1
        ((Fintype.equivFin (∀ i : Fin 2, Fin (2 * N i.succ + 2))).symm p.2))) X
          fun p ↦ rfl).symm).trans (Fintype.prod_prod_type' fun m j ↦ X (Fin.cons m
            ((Fintype.equivFin (∀ i : Fin 2, Fin (2 * N i.succ + 2))).symm j)))
  have hprod : (∏ m : Fin (2 * N 0 + 2), (if Even (m : ℕ) then ∏ j, (fun u ↦ ⟨quotRead
      (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r
      (obsTranslate (Pi.single 0 (((m : ℤ) - l) * (H : ℤ))) (F (Fin.cons l
        ((Fintype.equivFin (∀ i : Fin 2, Fin (2 * N i.succ + 2))).symm j)))) u,
      quotRead_mem_even (obsTranslate_mem_admissible (hF _) _) _ u⟩ :
        ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r)
    else ∏ j, (fun u ↦ ⟨quotRead (QuotientAddGroup.mk'
      (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r
      (obsReflect (mirrorReflection (Pi.single 0 1)
          (dotProduct_single_self_dvd_two 0)
          ((H : ℤ) + 1 + (l : ℤ) * (H : ℤ) + (m : ℤ) * (H : ℤ)))
        (spinMatrix γ (unitNormal axisNormal)) (F (Fin.cons l
          ((Fintype.equivFin (∀ i : Fin 2, Fin (2 * N i.succ + 2))).symm j)))) u,
      quotRead_mem_even (obsReflect_mem_admissible (hF _) _ _) _ u⟩ :
        ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r))) = ∏ κ, G κ := by
    rw [hreg G]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    split_ifs with hm
    · refine Finset.prod_congr rfl fun j _ ↦ funext fun u ↦ Subtype.ext ?_
      change quotRead _ r _ u = quotRead _ r (coordCellMove γ 0 1 (H : ℤ) 0 (m : ℕ)
        (obsTranslate (Pi.single 0 (-(l : ℤ) * (H : ℤ))) (F (Function.update (Fin.cons m
          ((Fintype.equivFin (∀ i : Fin 2, Fin (2 * N i.succ + 2))).symm j)) 0 l)))) u
      rw [Fin.update_cons_zero, ← coordCellMove_obsTranslate_of_even γ (H : ℤ) l m hm]
    · refine Finset.prod_congr rfl fun j _ ↦ funext fun u ↦ Subtype.ext ?_
      change quotRead _ r _ u = quotRead _ r (coordCellMove γ 0 1 (H : ℤ) 0 (m : ℕ)
        (obsTranslate (Pi.single 0 (-(l : ℤ) * (H : ℤ))) (F (Function.update (Fin.cons m
          ((Fintype.equivFin (∀ i : Fin 2, Fin (2 * N i.succ + 2))).symm j)) 0 l)))) u
      rw [Fin.update_cons_zero, ← coordCellMove_obsTranslate_of_odd γ (H : ℤ) l m hm]
  -- the chessboard estimate of the cell array, in power form
  have key := chamberFunctional_coordTorus_translate_chessboard_of_admissible hneg hdvd hmem site
    (fun μ ↦ N μ + 1) r hγ hγγ hm hw hρ M hr (Pi.single 0 1) hO (Λ := fun _ ↦ ⊥) hF'' G
    (fun _ _ ↦ rfl)
  have hpow := norm_pow_le_prod_norm_of_ofReal_le_prod_cpow
    (Finset.prod_pos fun i _ ↦ by positivity) key.2 key.1
  -- the wall copies of `x₁` and the source's folds
  let θ : (μ : Fin 3) → Fin (2 * (N μ + 1)) → Fin (2 * (N μ + 1)) →
      ConfigEven (Fin 2 ⊕ Fin 2)
        (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r →
      ConfigEven (Fin 2 ⊕ Fin 2)
        (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r :=
    fun μ j i x ↦ (shiftAut (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])
      (-Pi.single 0 1))).symm (MeasureTheory.GibbsMeasure.wallCopy
        (coordFrameReflect hneg hdvd hmem site (Fin 2 ⊕ Fin 2) r hγ hγγ μ)
        (coordFrameReflectOne hneg hdvd hmem (fun _ ↦ H) site (Fin 2 ⊕ Fin 2) r hγ hγγ μ)
        ((j : ℕ) : ℤ) ((i : ℕ) : ℤ) (shiftAut (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c]) (-Pi.single 0 1)) x))
  have hθ : ∀ j k i x, θ 0 k i (θ 0 j k x) = θ 0 j i x := fun j k i x ↦ by
    exact symm_wallCopy_comp _ (coordFrameReflect_mul_self hneg hdvd hmem site r hγ hγγ 0)
      (MeasureTheory.GibbsMeasure.conj_mul_conj_eq_one
        (coordFrameReflect_mul_self hneg hdvd hmem site r hγ hγγ 0)) _ _ _ x
  let G₀ : (∀ μ, Fin (2 * (N μ + 1))) → ConfigEven (Fin 2 ⊕ Fin 2)
      (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r := fun κ u ↦
    ⟨quotRead _ r (obsTranslate (Pi.single 0 (-(l : ℤ) * (H : ℤ)))
      (F (Function.update κ 0 l))) u, quotRead_mem_even (hFl κ) _ u⟩
  have hGκ : ∀ κ, G κ = θ 0 0 (κ 0) (G₀ κ) := fun κ ↦ funext fun u ↦ Subtype.ext <|
    (congrArg (fun j : ℕ ↦ quotRead (QuotientAddGroup.mk'
      (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r (coordCellMove γ 0 1 (H : ℤ) j (κ 0)
        (obsTranslate (Pi.single 0 (-(l : ℤ) * (H : ℤ))) (F (Function.update κ 0 l)))) u)
      (by simp : ((0 : Fin (2 * (N 0 + 1))) : ℕ) = 0).symm).trans
    (coordFrame_wallCopy_translate_apply_eq_quotRead hneg hdvd hmem site r hγ hγγ hr.ne'
      (Pi.single 0 1) H 0 hsite0 ((0 : Fin (2 * (N 0 + 1))) : ℕ) (κ 0) (hFl κ)
      (G := G₀ κ) (fun _ ↦ rfl) u).symm
  have hfold : ∀ κ : ∀ μ, Fin (2 * (N μ + 1)), chamberFunctional
      (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) γ w ρ M
      (pullbackLinkField (LatticeIsometry.translate (fun μ ↦ QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c]) (Pi.single μ 1))
        (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c]) (-Pi.single 0 1)))
        (∏ ν, axisCoordSeam ν (hdvd ν))) r
      (fun q ↦ ((∏ κ', cellMove θ κ (G κ) κ') q).1) = chamberFunctional
        (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) γ w ρ M τC r
        (fun q ↦ ((∏ κ' : ∀ μ, Fin (2 * (N μ + 1)), ⟨coverTwist (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) bC (liftRead (QuotientAddGroup.mk'
            (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (coordCellCopy γ O
              (fun _ ↦ (H : ℤ)) (Function.update κ 0 l) κ' (F (Function.update κ 0 l))) q),
          coverTwist_mem_even _ bC (apply_mem_even_of_mem_admissible
            (coordCellCopy_mem_admissible O H (Function.update κ 0 l) κ'
              (hF (Function.update κ 0 l))) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) := by
    intro κ
    refine Eq.trans ?_ ((chamberFunctional_coordTorusQuot_coverTwist_fold_eq hneg hdvd hmem site
      hγ hγγ hr hm w ρ M (u := Pi.single 0 1) hO hτC hβ
      (Function.update κ 0 (0 : Fin (2 * (N 0 + 1)))) (hFl κ)).symm.trans
      (chamberFunctional_coordTorusQuot_fold_translate hdvd hmem site hr hm w ρ M hO hτC hβ
        (κ₀ := Function.update κ 0 (0 : Fin (2 * (N 0 + 1)))) (κ := Function.update κ 0 l)
        (by simp) (by simp) (by simp) (j := (l : ℕ)) (by simp) (hF _)))
    refine congrArg (chamberFunctional _ γ w ρ M _ r) (funext fun q ↦ congrArg
      (fun X : ConfigEven (Fin 2 ⊕ Fin 2)
        (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r ↦ (X q).1)
      (Finset.prod_congr rfl fun κ' _ ↦ ?_))
    rw [hGκ κ]
    exact cellMove_comp_zero θ hθ κ κ' 0 (G₀ κ)
  refine ⟨?_, fun κ ↦ (key.2 κ).trans_eq (hfold κ)⟩
  rw [← hseam, hB, hprod]
  exact hpow.trans_eq (Finset.prod_congr rfl fun κ _ ↦ congrArg norm (hfold κ))

end LinkLayerChessboard

/-! ### The reference presentation of `D(a, 2a, c)` on the layers between link planes -/

section DiagLinkGauge

open AffineSignedPerm LatticeGauge

variable {a c : ℕ} [NeZero a] [NeZero c] {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ) ∧ axisNormal ⬝ᵥ v = 0)
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)

omit [NeZero a] [NeZero c] in
/-- **The trivialization of the translated axis-gauged background is the untranslated one at
the translated point**: `b_{-w}(v) = b_0(v - w)` (`diagTorusAxisTrivialization`). -/
theorem diagTorusAxisTrivialization_neg (w v : Fin 3 → ℤ) :
    diagTorusAxisTrivialization a c (-w) v = diagTorusAxisTrivialization a c 0 (v - w) := by
  unfold diagTorusAxisTrivialization
  rw [add_zero, sub_eq_add_neg]

omit [NeZero c] in
/-- **The axis trivialization is constant along `e₁` inside one period of `x₁`**: for
`1 ≤ v₁ ≤ a - 1` (first coordinate), `b_0(v - e₁) = b_0(v)`. -/
theorem diagTorusAxisTrivialization_sub_single_zero {v : Fin 3 → ℤ} (h1 : 1 ≤ v 0)
    (h2 : v 0 ≤ (a : ℤ) - 1) :
    diagTorusAxisTrivialization a c 0 (v - Pi.single 0 1) =
      diagTorusAxisTrivialization a c 0 v := by
  have hA : (0 : ℤ) < a := by exact_mod_cast NeZero.pos a
  unfold diagTorusAxisTrivialization axisTwistExp
  simp only [add_zero]
  have e0 : (v - Pi.single 0 1 : Fin 3 → ℤ) 0 = v 0 - 1 := by simp
  have e1 : (v - Pi.single 0 1 : Fin 3 → ℤ) 1 = v 1 := by simp
  have e2 : (v - Pi.single 0 1 : Fin 3 → ℤ) 2 = v 2 := by simp
  have q0 : (v 0 - 1) / (a : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have q1 : v 0 / (a : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [e0, e1, e2, q0, q1]

include hSec in
/-- **The gauge between the reference presentation `b_{-e₁}` and the axis presentation of
`D(a, 2a, c)` on the placed link blocks** (the hypothesis of the gauged clause of
`exists_slabLayers_diagTorus_axisLink`): if `b_{-e₁} = b_0 · (g ∘ p)` and `G` is the seam gauge of
`exists_norm_chamberFunctional_diagTorus_axisLink_pow_le_pauli` (`G = 1` below `2t`, reading the
background on the window of the last link slab), then `g⁻¹` is `G` on the placed last link block
and `1` on the other placed link blocks (`diagTorusAxisTrivialization_neg`,
`diagTorusAxisTrivialization_sub_single_zero`, `diagTorusAxisGauged_linkEquiv`). -/
theorem inv_gauge_chamberProj_diagTorus_axisLink {t : ℤ} (ht1 : 1 < t) {k : ℕ}
    (ha : (a : ℤ) = (2 * k + 2) * t)
    {g : (Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ) → Circle}
    (hg : ∀ v, diagTorusAxisTrivialization a c (-Pi.single 0 1) v =
      diagTorusAxisTrivialization a c 0 v *
        g (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) v))
    {G : PlaneCylinder S → Circle} (hGlow : ∀ x, planeHeight hS x < 2 * t → G x = 1)
    (hlast : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1
        (planeHeight hS (axisStep (S := S) t) + 1) 1,
      readLinkField (planeProj (le_of_isSection hSec)) ((2 * k + 1) • axisStep (S := S) t)
          (diagTorusBackground a (2 * a) c 1 1 1 * gaugeLinkField (QuotientAddGroup.mk'
            (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))) (diagTorusAxisGauge a c)) b =
        (readLinkField (planeProj (le_of_isSection
          (isSection_coordTorus_of_isSection_diagTorus hSec))) 0
            (axisCoordSeam 1 (coordTorus_dvd_one a c) *
              axisCoordSeam 2 (coordTorus_dvd_two a c)) *
          gaugeLinkField (planeCylinderHom S) G) b)
    (l : Fin (2 * k + 2)) (y : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
      (planeHeight hS (axisStep (S := S) t) + 1)) :
    (g (chamberProj (planeProj (le_of_isSection hSec)) ((l : ℕ) • axisStep t) y.1.1).1)⁻¹ =
      if l = Fin.last (2 * k + 1) then G y.1.1.1 else 1 := by
  obtain ⟨y', hy'⟩ := QuotientAddGroup.mk_surjective y.1.1.1
  have hh : planeHeight hS y.1.1.1 = 2 * y' 0 := by
    rw [← hy', ← planeCylinderHom_apply, planeHeight_axis_mk]
  have hb : 2 * 1 < 2 * planeHeight hS y.1.1.1 + leadSign (y.1.1.2⁻¹ • axisNormal) ∧
      2 * planeHeight hS y.1.1.1 + leadSign (y.1.1.2⁻¹ • axisNormal) <
        2 * (planeHeight hS (axisStep (S := S) t) + 1) := y.2
  have hk := leadSign_inv_smul_eq_one_or axisNormal_dvd_two y.1.1.2
  have hH2 := planeHeight_axisStep hS t
  have hr : 1 ≤ y' 0 ∧ y' 0 ≤ t := by
    rcases hk with hk | hk <;> rw [hk] at hb <;> constructor <;> omega
  have hl := l.isLt
  set v : Fin 3 → ℤ := y' + ((l : ℕ) * t : ℤ) • Pi.single 0 1 with hv
  have hv0 : v 0 = y' 0 + (l : ℕ) * t := by simp [hv]
  have hplace : (chamberProj (planeProj (le_of_isSection hSec)) ((l : ℕ) • axisStep t)
      y.1.1).1 = QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) v := by
    have e : (l : ℕ) • axisStep (S := S) t =
        planeCylinderHom S ((((l : ℕ) : ℤ) * t) • Pi.single 0 1) := by
      rw [nsmul_axisStep]
    rw [chamberProj, e, ← hy', ← planeCylinderHom_apply, ← map_add, planeProj_planeCylinderHom]
    rfl
  have hinv : (g (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) v))⁻¹ =
      (diagTorusAxisTrivialization a c 0 (v - Pi.single 0 1))⁻¹ *
        diagTorusAxisTrivialization a c 0 v := by
    rw [← diagTorusAxisTrivialization_neg, hg v, mul_inv_rev, inv_mul_cancel_right]
  rw [hplace, hinv]
  by_cases htop : l = Fin.last (2 * k + 1) ∧ y' 0 = t
  · obtain ⟨hlt, hyt⟩ := htop
    rw [ite_eq_left hlt]
    -- the link `x - e₁ → x` of the last link slab, read by the seam gauge
    set x' : PlaneCylinder S := planeCylinderHom S (y' - Pi.single 0 1) with hx'
    have hwin : linkEquiv (x', (0 : Fin 3)) ∈ slabWindowCells
        (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1
          (planeHeight hS (axisStep (S := S) t) + 1) 1 := by
      have hmin := heightMin_planeCylinderHom_axis hS
        (linkEquiv (y' - Pi.single 0 1, (0 : Fin 3))) 0
      have hmax := heightMax_planeCylinderHom_axis hS
        (linkEquiv (y' - Pi.single 0 1, (0 : Fin 3))) 0
      simp only [linkEquiv_apply, sub_zero, map_zero] at hmin hmax
      refine mem_slabWindowCells_of_mem_heightWindow le_rfl ⟨?_, ?_⟩
      · rw [linkEquiv_apply, hmin]
        simp
        omega
      · rw [linkEquiv_apply, hmax, planeHeight_axisStep]
        simp
        omega
    have key := hlast _ hwin
    have hx'G : G x' = 1 := hGlow x' (by rw [hx', planeHeight_axis_mk]; simp; omega)
    have hx'e : x' + planeCylinderHom S (Pi.single 0 1) = y.1.1.1 := by
      rw [hx', ← map_add, sub_add_cancel, planeCylinderHom_apply, hy']
    have hproj : planeProj (le_of_isSection hSec) (x' + (2 * k + 1) • axisStep (S := S) t) =
        QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))
          (v - Pi.single 0 1) := by
      have e : (2 * k + 1) • axisStep (S := S) t =
          planeCylinderHom S ((((2 * k + 1 : ℕ) : ℤ) * t) • Pi.single 0 1) := by
        rw [nsmul_axisStep]
      rw [hx', e, ← map_add, planeProj_planeCylinderHom,
        QuotientAddGroup.mk'_apply, hv, hlt, Fin.val_last]
      congr 1
      push_cast
      abel
    rw [readLinkField_linkEquiv, hproj, diagTorusAxisGauged_linkEquiv, sub_add_cancel,
      Pi.mul_apply, readLinkField_linkEquiv, gaugeLinkField_linkEquiv, Pi.mul_apply,
      axisCoordSeam_linkEquiv, axisCoordSeam_linkEquiv, hx'G, hx'e] at key
    simpa using key
  · have hlv : (l : ℕ) ≤ 2 * k + 1 := by omega
    have hlt0 : 0 ≤ ((l : ℕ) : ℤ) * t := mul_nonneg (by positivity) (by omega)
    rw [diagTorusAxisTrivialization_sub_single_zero (by rw [hv0]; omega) ?_, inv_mul_cancel]
    · split_ifs with hlt
      · rw [hGlow _ (by
          rw [hh]
          have : y' 0 < t := lt_of_le_of_ne hr.2 fun h ↦ htop ⟨hlt, h⟩
          omega)]
      · rfl
    · rw [hv0]
      by_cases hlt : l = Fin.last (2 * k + 1)
      · have hyt : y' 0 < t := lt_of_le_of_ne hr.2 fun h ↦ htop ⟨hlt, h⟩
        rw [hlt, Fin.val_last, ha]
        push_cast
        nlinarith
      · have hl' : (l : ℕ) ≤ 2 * k := by
          have := Fin.val_lt_last hlt
          omega
        have : ((l : ℕ) : ℤ) ≤ 2 * k := by exact_mod_cast hl'
        rw [ha]
        nlinarith

end DiagLinkGauge

/-! ### The source statement at the half-integer offsets of `x₁` -/

/-- **The products over the layers of the products over the cells with the layer replaced**:
`∏_l ∏_κ f(κ[κ₀ ↦ l]) = (∏_κ f κ)^{K₀}` (`Fin.consEquiv`, `Fin.update_cons_zero`). -/
theorem prod_prod_update_zero_eq_pow {M : Type*} [CommMonoid M] {K : Fin 3 → ℕ}
    (f : (∀ μ, Fin (K μ)) → M) :
    ∏ l : Fin (K 0), ∏ κ : ∀ μ, Fin (K μ), f (Function.update κ 0 l) = (∏ κ, f κ) ^ K 0 := by
  have he : ∀ g : (∀ μ, Fin (K μ)) → M, ∏ κ, g κ =
      ∏ m : Fin (K 0), ∏ x : (∀ i : Fin 2, Fin (K i.succ)), g (Fin.cons m x) := fun g ↦
    ((Fintype.prod_equiv (Fin.consEquiv fun μ ↦ Fin (K μ)) (fun p ↦ g (Fin.cons p.1 p.2)) g
      fun p ↦ rfl).symm).trans (Fintype.prod_prod_type' fun m x ↦ g (Fin.cons m x))
  rw [he f, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [he]
  simp only [Fin.update_cons_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Combining the straightening and the chessboard estimates of the retained layers**: if
`X^{K₀} ≤ ∏_l Y_l` and `Y_l^{N} ≤ ∏_κ R(κ[κ₀ ↦ l])` (nonnegative reals), then `X^N ≤ ∏_κ R κ`
(`prod_prod_update_zero_eq_pow`). -/
theorem pow_le_prod_of_pow_le_prod_layers {K : Fin 3 → ℕ} (hK : K 0 ≠ 0) {Nt : ℕ} {X : ℝ}
    (hX : 0 ≤ X) {Y : Fin (K 0) → ℝ} (hY : ∀ l, 0 ≤ Y l) {R : (∀ μ, Fin (K μ)) → ℝ}
    (hR : ∀ κ, 0 ≤ R κ) (h1 : X ^ K 0 ≤ ∏ l, Y l)
    (h2 : ∀ l, Y l ^ Nt ≤ ∏ κ, R (Function.update κ 0 l)) : X ^ Nt ≤ ∏ κ, R κ := by
  refine le_of_pow_le_pow_left₀ hK (Finset.prod_nonneg fun κ _ ↦ hR κ) ?_
  calc (X ^ Nt) ^ K 0 = (X ^ K 0) ^ Nt := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (∏ l, Y l) ^ Nt := pow_le_pow_left₀ (pow_nonneg hX _) h1 _
    _ = ∏ l, Y l ^ Nt := (Finset.prod_pow _ _ _).symm
    _ ≤ ∏ l, ∏ κ, R (Function.update κ 0 l) :=
      Finset.prod_le_prod₀ (fun l _ ↦ pow_nonneg (hY l) _) fun l _ ↦ h2 l
    _ = (∏ κ, R κ) ^ K 0 := prod_prod_update_zero_eq_pow R

/-- **A translated open cell of the coordinate frame at doubled offsets** is the open cell at the
translated doubled offsets: `Q_κ(O) + w = Q_κ(O + 2w)`. -/
theorem image_add_intVec_realCell_coordFrame (O w : Fin 3 → ℤ) (W : ℤ) (κ : Fin 3 → ℤ) :
    (· + intVec w) '' realCell coordFrame O W κ =
      realCell coordFrame (fun μ ↦ O μ + 2 * w μ) W κ := by
  ext x
  rw [Set.image_add_right, Set.mem_preimage]
  refine forall_congr' fun a ↦ ?_
  rw [realDot_coordFrame, realDot_coordFrame]
  simp only [Pi.add_apply, Pi.neg_apply, intVec]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **The source's copies of a translated cell insertion are the translates of the copies at the
translated offsets** (QED3.tex 31a47c5 L2025–2030; `coordCellMove_obsTranslate`). -/
theorem coordCellCopy_obsTranslate {s : Type*} [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
    (O : Fin 3 → ℤ) (h : ℤ) {K : Fin 3 → ℕ} (κ κ' : ∀ μ, Fin (K μ)) (v : Fin 3 → ℤ)
    (F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)) :
    coordCellCopy γ O (fun _ ↦ h) κ κ' (obsTranslate v F) =
      obsTranslate v (coordCellCopy γ (fun μ ↦ O μ - 2 * v μ) (fun _ ↦ h) κ κ' F) := by
  rw [coordCellCopy_eq, coordCellCopy_eq, coordCellMove_obsTranslate, coordCellMove_obsTranslate,
    coordCellMove_obsTranslate]

/-- **The sites of a cell moved by `-v` lie in the cell at the offsets `O - 2v`.** -/
theorem cube_intVec_sub_subset_realCell {O v : Fin 3 → ℤ} {W : ℤ} {κ : Fin 3 → ℤ}
    {y : Fin 3 → ℤ} (hy : cube (intVec y) (1 / 2) ⊆ realCell coordFrame O W κ) :
    cube (intVec (y - v)) (1 / 2) ⊆ realCell coordFrame (fun μ ↦ O μ - 2 * v μ) W κ := by
  have h := Set.image_mono (f := (· + intVec (-v))) hy
  rw [image_add_intVec_realCell_coordFrame] at h
  rw [sub_eq_add_neg, intVec_add, cube_add]
  convert h using 2
  funext μ
  simp only [Pi.neg_apply]
  ring

section FoldObsTranslate

open LatticeGauge AffineSignedPerm

variable {Γ : AddSubgroup (Fin 3 → ℤ)} {m : Fin 3 → ℕ} [∀ μ, NeZero (m μ)]
  (hdvd : ∀ μ, ∀ γ ∈ Γ, ((2 * m μ : ℕ) : ℤ) ∣ γ μ)
  (site : Fin 3 → Bool) {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}
  {γ : Fin 3 → Matrix s s ℂ}
  [Fintype ((Fin 3 → ℤ) ⧸ Γ)] [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × s)]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)]

include hdvd in
open Classical in
/-- **The source's fold of a translated cell insertion is the fold at the translated offsets**
([QED3] `eq:slab-chessboard-norm`, QED3.tex 31a47c5 L2036–2044): on the coordinate torus
`ℤ³ ⧸ Γ`, for any covering presentation with the source's characters, if `F₀ = τ_v F` with
`F ∈ 𝒜(Q_κ(O - 2v))`, then `Z_𝕋[Fold^{O}_κ F₀] = Z_𝕋[Fold^{O - 2v}_κ F]`
(`chamberFunctional_coordTorusQuot_coverTwist_eq` at `u` and `u - v`, `coordCellCopy_obsTranslate`,
`chamberFunctional_prod_quotRead_obsTranslate`). -/
theorem chamberFunctional_coordTorusQuot_fold_obsTranslate (hr : 0 < r) {H : ℕ}
    {N : Fin 3 → ℕ} (hm : ∀ μ, m μ = N μ * H) (w : Fin 4 → ℝ) (ρ M : ℝ) {u O : Fin 3 → ℤ}
    (hO : ∀ μ, O μ = (bif site μ then 0 else -1) + 2 * u μ)
    {τ : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → Circle} {β : (Fin 3 → ℤ) → Circle}
    (hτ : ∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' Γ y, ν)) = (β y)⁻¹ * β (y + Pi.single ν 1))
    (hβ : ∀ y μ, β (y + ((2 * m μ : ℕ) : ℤ) • Pi.single μ 1) = -β y) (κ : ∀ i, Fin (2 * N i))
    (v : Fin 3 → ℤ)
    {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : F ∈ admissible s r ⊥ (realCell coordFrame (fun μ ↦ O μ - 2 * v μ) (2 * (H : ℤ))
      fun i ↦ ((κ i : ℕ) : ℤ)))
    {F₀ : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF₀ : F₀ ∈ admissible s r ⊥ (realCell coordFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)))
    (heq : F₀ = obsTranslate v F) :
    chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M τ r
        (fun q ↦ ((∏ κ' : ∀ i, Fin (2 * N i), ⟨coverTwist (QuotientAddGroup.mk' Γ) β
          (liftRead (QuotientAddGroup.mk' Γ) (coordCellCopy γ O (fun _ ↦ (H : ℤ)) κ κ' F₀) q),
          coverTwist_mem_even _ β (apply_mem_even_of_mem_admissible
            (coordCellCopy_mem_admissible O H κ κ' hF₀) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) =
      chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M τ r
        (fun q ↦ ((∏ κ' : ∀ i, Fin (2 * N i), ⟨coverTwist (QuotientAddGroup.mk' Γ) β
          (liftRead (QuotientAddGroup.mk' Γ) (coordCellCopy γ (fun μ ↦ O μ - 2 * v μ)
            (fun _ ↦ (H : ℤ)) κ κ' F) q),
          coverTwist_mem_even _ β (apply_mem_even_of_mem_admissible
            (coordCellCopy_mem_admissible _ H κ κ' hF) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) := by
  subst heq
  have hO' : ∀ μ, O μ - 2 * v μ = (bif site μ then 0 else -1) + 2 * (u - v) μ := fun μ ↦ by
    rw [hO μ, Pi.sub_apply]
    ring
  have hY : ∀ κ' : ∀ i, Fin (2 * N i), obsTranslate v
      (coordCellCopy γ (fun μ ↦ O μ - 2 * v μ) (fun _ ↦ (H : ℤ)) κ κ' F) ∈
        admissible s r ⊥ (realCell coordFrame O (2 * (H : ℤ)) fun i ↦ ((κ' i : ℕ) : ℤ)) := by
    intro κ'
    have h := obsTranslate_mem_admissible (coordCellCopy_mem_admissible (γ := γ) _ H κ κ' hF) v
    rw [image_add_intVec_realCell_coordFrame] at h
    convert h using 3
    funext μ
    ring
  have hL := chamberFunctional_coordTorusQuot_coverTwist_eq hdvd site (γ := γ) hm w ρ M hO
    (F := fun κ' ↦ obsTranslate v (coordCellCopy γ (fun μ ↦ O μ - 2 * v μ) (fun _ ↦ (H : ℤ)) κ κ'
      F)) hY hτ hβ
  have hR := chamberFunctional_coordTorusQuot_coverTwist_eq hdvd site (γ := γ) hm w ρ M hO'
    (F := fun κ' ↦ coordCellCopy γ (fun μ ↦ O μ - 2 * v μ) (fun _ ↦ (H : ℤ)) κ κ' F)
    (fun κ' ↦ coordCellCopy_mem_admissible _ H κ κ' hF) hτ hβ
  have hT := chamberFunctional_prod_quotRead_obsTranslate (QuotientAddGroup.mk' Γ) γ w ρ M
    (pullbackLinkField (LatticeIsometry.translate (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1))
      (QuotientAddGroup.mk' Γ (-u))) (∏ ν, axisCoordSeam ν (hdvd ν))) hr
    (fun κ' ↦ coordCellCopy_mem_admissible (γ := γ) _ H κ κ' hF) v
  have ha : QuotientAddGroup.mk' Γ v + QuotientAddGroup.mk' Γ (-u) =
      QuotientAddGroup.mk' Γ (-(u - v)) := by
    rw [← map_add]
    congr 1
    abel
  rw [← pullbackLinkField_translate_add, ha] at hT
  refine Eq.trans ?_ (hL.trans (hT.trans hR.symm))
  congr 1
  funext q
  congr 1
  refine Finset.prod_congr rfl fun κ' _ ↦ Subtype.ext ?_
  exact congrArg (coverTwist (QuotientAddGroup.mk' Γ) β)
    (congrArg (fun G ↦ liftRead (QuotientAddGroup.mk' Γ) G q) (coordCellCopy_obsTranslate γ O
      (H : ℤ) κ κ' v F))

end FoldObsTranslate

/-- **The reference trivialization `b_{-e₁}` of `D(a, 2a, c)` is `1` on the cells between link
planes of the brick**: for the open cells `0 ≤ κ_μ < K_μ` of width `H` at the doubled offsets
`O₀ = 1`, `O_μ ∈ {0, -1}` (`μ = 1, 2`), `a = H K₀`, `4a = H K₁`, `c = H K₂`,
`diagTorusAxisTrivialization a c (-e₁) = 1` on the fermion sites of every cell. -/
theorem diagTorusAxisTrivialization_neg_single_eq_one_of_cell {a c : ℕ} {H : ℕ} {K : Fin 3 → ℕ}
    (hK0 : (a : ℤ) = H * K 0) (hK1 : 4 * (a : ℤ) = H * K 1) (hK2 : (c : ℤ) = H * K 2)
    {site : Fin 3 → Bool} {O : Fin 3 → ℤ}
    (hO : ∀ μ, O μ = (bif site μ then 0 else -1) + 2 * (Pi.single 0 1 : Fin 3 → ℤ) μ)
    (hsite : site 0 = false) (κ : ∀ μ, Fin (K μ)) {y : Fin 3 → ℤ}
    (hy : cube (intVec y) (1 / 2) ⊆ realCell coordFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)) :
    diagTorusAxisTrivialization a c (-Pi.single 0 1) y = 1 := by
  have hc : intVec y ∈ realCell coordFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ) :=
    hy fun i ↦ by simp
  have hb : ∀ μ, O μ + 2 * ((H : ℤ) * ((κ μ : ℕ) : ℤ)) < 2 * y μ ∧
      2 * y μ < O μ + 2 * ((H : ℤ) * ((κ μ : ℕ) : ℤ)) + 2 * H := by
    intro μ
    have h0 := hc μ
    rw [realDot_coordFrame] at h0
    simp only [intVec] at h0
    have h1 : O μ + 2 * (H : ℤ) * ((κ μ : ℕ) : ℤ) < 2 * y μ := by exact_mod_cast h0.1
    have h2 : 2 * y μ < O μ + 2 * (H : ℤ) * (((κ μ : ℕ) : ℤ) + 1) := by exact_mod_cast h0.2
    constructor <;> linarith
  have hk : ∀ μ, ((κ μ : ℕ) : ℤ) + 1 ≤ K μ := fun μ ↦ by have := (κ μ).isLt; omega
  have hH : (0 : ℤ) ≤ H := by positivity
  have hs : ∀ μ, (bif site μ then (0 : ℤ) else -1) = 0 ∨ (bif site μ then (0 : ℤ) else -1) = -1 :=
    fun μ ↦ by cases site μ <;> simp
  have hO0 : O 0 = 1 := by rw [hO 0, hsite]; simp
  have hO1 : O 1 = 0 ∨ O 1 = -1 := by
    have e : (Pi.single 0 1 : Fin 3 → ℤ) 1 = 0 := Pi.single_eq_of_ne (by decide) _
    rw [hO 1, e, mul_zero, add_zero]
    exact hs 1
  have hO2 : O 2 = 0 ∨ O 2 = -1 := by
    have e : (Pi.single 0 1 : Fin 3 → ℤ) 2 = 0 := Pi.single_eq_of_ne (by decide) _
    rw [hO 2, e, mul_zero, add_zero]
    exact hs 2
  obtain ⟨b0, b0'⟩ := hb 0
  obtain ⟨b1, b1'⟩ := hb 1
  obtain ⟨b2, b2'⟩ := hb 2
  have m0 : 0 ≤ (H : ℤ) * ((κ 0 : ℕ) : ℤ) := by positivity
  have m1 : 0 ≤ (H : ℤ) * ((κ 1 : ℕ) : ℤ) := by positivity
  have m2 : 0 ≤ (H : ℤ) * ((κ 2 : ℕ) : ℤ) := by positivity
  have n0 : (H : ℤ) * (((κ 0 : ℕ) : ℤ) + 1) ≤ a := by
    rw [hK0]; exact mul_le_mul_of_nonneg_left (hk 0) hH
  have n1 : (H : ℤ) * (((κ 1 : ℕ) : ℤ) + 1) ≤ 4 * a := by
    rw [hK1]; exact mul_le_mul_of_nonneg_left (hk 1) hH
  have n2 : (H : ℤ) * (((κ 2 : ℕ) : ℤ) + 1) ≤ c := by
    rw [hK2]; exact mul_le_mul_of_nonneg_left (hk 2) hH
  rw [mul_add, mul_one] at n0 n1 n2
  unfold diagTorusAxisTrivialization axisTwistExp
  have e0 : (y + -Pi.single 0 1 : Fin 3 → ℤ) 0 = y 0 - 1 := by simp [sub_eq_add_neg]
  have e1 : (y + -Pi.single 0 1 : Fin 3 → ℤ) 1 = y 1 := by simp
  have e2 : (y + -Pi.single 0 1 : Fin 3 → ℤ) 2 = y 2 := by simp
  have q0 : (y 0 - 1) / (a : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have q1 : y 1 / ((2 * (2 * a) : ℕ) : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega)
    (by push_cast; omega)
  have q2 : y 2 / (c : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [e0, e1, e2, q0, mul_zero, add_zero, q1, q2, add_zero, add_zero, _root_.zpow_zero]

open Classical Matrix AffineSignedPerm LatticeGauge in
open scoped ComplexOrder in
/-- **[QED3, eq:slab-chessboard-coordinate] at the source's objects, width `h ≥ 2`, walls of `x₁` at
the link planes `x₁ = j h + ½`, walls of `x₂, x₃` at the offsets `0` or `-½`** (QED3.tex 31a47c5
L2073–2077, proof L2080–2154; cells `eq:slab-cells` L2020–2023 at the doubled offsets `O₀ = 1`,
`O_μ ∈ {0, -1}`; copies and `Fold_𝕋` L2025–2041; the functional `eq:reg-functional` L776–797):
`a = (2N₀ + 2)h`, `4a = (2N₁ + 2)h`, `c = (2N₂ + 2)h`, `F κ ∈ 𝒜(Q_κ)`, and

  `|Z_{D(a,2a,c)}[∏_κ G_κ]| ≤ ∏_κ Z_{C(a,4a,c)}[Fold_C G_κ]^{1/N}`,  `N = ∏_μ (2N_μ + 2)`,

for ANY covering presentations `(τD, bD)` of `D(a, 2a, c)` and `(τC, bC)` of
`C(a, 4a, c) = ℤ³ ⧸ frameLattice coordFrame (a, 4a, c)` with the source's characters `-1`, `G_κ`
the source's evaluation of `F κ`, `Fold_C G_κ` the product of the source's evaluations of the
source's copies `coordCellCopy`; `γ_μ = diag(σ_μ, -σ_μ)` (L744), `r > 0`, `w ≥ 0`, `|ρ| ≤ 1`.
Proof (L2081–2094): the source's functional of `D(a, 2a, c)` is the axis-gauged one of the gauge
transform of the product (`chamberFunctional_prod_coverTwist_eq_quotRead` at the reference
trivialization `b_{-e₁}`, `diagTorusAxisTrivialization_neg_single_eq_one_of_cell`,
`exists_eq_mul_comp_of_ker`, `chamberFunctional_gaugeAut`), which is the layered product of
`exists_slabLayers_diagTorus_axisLink` (`inv_gauge_chamberProj_diagTorus_axisLink`); the fold
Hölder inequality between link planes along `x₁`
(`exists_norm_chamberFunctional_diagTorus_axisLink_pow_le_pauli`) and the chessboard estimate of
`C(a, 4a, c)` of each retained array (`norm_chamberFunctional_axisLinkFold_pow_le_prod_coordFold`)
give `‖Z_D‖^{(2N₀ + 2) N} ≤ (∏_κ ‖Z_C[Fold_C G_κ]‖)^{2N₀ + 2}` (`prod_prod_update_zero_eq_pow`). -/
theorem norm_chamberFunctional_diagTorus_source_le_prod_coordFold_linkWalls {a c : ℕ} [NeZero a]
    [NeZero c] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {r : ℝ} [Fact (0 < r)] {H : ℕ} (hH : 2 ≤ H) {N : Fin 3 → ℕ}
    (ha : (a : ℤ) = (2 * N 0 + 2) * H) (ha' : 4 * (a : ℤ) = (2 * N 1 + 2) * H)
    (hc : (c : ℤ) = (2 * N 2 + 2) * H) (site : Fin 3 → Bool) (hsite : site 0 = false)
    {O : Fin 3 → ℤ}
    (hO : ∀ μ, O μ = (bif site μ then 0 else -1) + 2 * (Pi.single 0 1 : Fin 3 → ℤ) μ)
    {F : (∀ μ, Fin (2 * N μ + 2)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell coordFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)))
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    {τD : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) (Fin 3) 1 →
      Circle} {bD : (Fin 3 → ℤ) → Circle}
    (hτD : ∀ y ν, τD (linkEquiv (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
      (c : ℤ)) y, ν)) = (bD y)⁻¹ * bD (y + Pi.single ν 1))
    (hbD : ∀ y, bD (y + (a : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD y ∧
      bD (y + ((2 * a : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD y ∧
      bD (y + (c : ℤ) • Pi.single 2 1) = -bD y)
    {τC : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) (Fin 3) 1 →
      Circle} {bC : (Fin 3 → ℤ) → Circle}
    (hτC : ∀ y ν, τC (linkEquiv (QuotientAddGroup.mk'
      (frameLattice coordFrame ![(a : ℤ), 4 * a, c]) y, ν)) = (bC y)⁻¹ * bC (y + Pi.single ν 1))
    (hbC : ∀ y μ, bC (y + ((![a, 4 * a, c] μ : ℕ) : ℤ) • Pi.single μ 1) = -bC y) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τD r
        (fun q ↦ ((∏ κ, ⟨coverTwist (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          ((2 * a : ℕ) : ℤ) (c : ℤ))) bD (liftRead (QuotientAddGroup.mk' (diagTorus (a : ℤ)
            ((2 * a : ℕ) : ℤ) (c : ℤ))) (F κ) q),
          coverTwist_mem_even _ bD (apply_mem_even_of_mem_admissible (hF κ) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c]))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τC r
        (fun q ↦ ((∏ κ' : ∀ μ, Fin (2 * N μ + 2),
          ⟨coverTwist (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) bC
            (liftRead (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c]))
            (coordCellCopy (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) O
              (fun _ ↦ (H : ℤ)) κ κ' (F κ)) q),
          coverTwist_mem_even _ bC (apply_mem_even_of_mem_admissible
            (coordCellCopy_mem_admissible O H κ κ' (hF κ)) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) ^
          (1 / ((∏ μ, (2 * N μ + 2) : ℕ) : ℂ)) := by
  have hr : 0 < r := Fact.out
  have hH0 : 0 < H := by omega
  have ht1 : (1 : ℤ) < H := by exact_mod_cast hH
  have hO0 : O 0 = 1 := by rw [hO 0, hsite]; simp
  let S := planeSection (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) axisNormal
  have hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ) ∧
      axisNormal ⬝ᵥ v = 0 := fun _ ↦ mem_planeSection
  have hS := dotProduct_eq_zero_of_isSection hSec
  have hfin := finite_planeHeight_preimage axisNormal_dvd_two hSec
  have hSΛ := le_of_isSection (isSection_coordTorus_of_isSection_diagTorus hSec)
  let _ : LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    IsWellOrder.linearOrder WellOrderingRel
  let _ (o H' : ℤ) : Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H') :=
    have := finite_chainBlockSite (Sp := Fin 2 ⊕ Fin 2) axisNormal_dvd_two hfin o H'
    Fintype.ofFinite _
  have hL : (H : ℤ) = ((H - 1 : ℕ) : ℤ) + 1 := by omega
  have hF1 : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥ (realCell coordFrame O
      (2 * (((H - 1 : ℕ) : ℤ) + 1)) fun μ ↦ ((κ μ : ℕ) : ℤ)) := fun κ ↦ by
    rw [← hL]
    exact hF κ
  -- the layer insertions of the cells between link planes (A1)
  obtain ⟨Fl, -, hFm, ⟨κg, CF, hκg, hCF, hFg⟩, hFT, hFgauge⟩ :=
    exists_slabLayers_diagTorus_axisLink hSec hS hfin ht1 hL ha ha' hc hO0 hF1
  have hfC := fun l : Fin (2 * N 0 + 2) ↦ hFT l (planeProj hSΛ)
    (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c]))
    (fun _ ↦ rfl) (injective_chamberProj_coordTorus_axisLink hSec hS ht1 ha l)
  -- the folds on `C(a, 4a, c)` and the fold Hölder inequality between link planes (A2)
  choose Ψ hΨ using fun l : Fin (2 * N 0 + 2) ↦ exists_axisLinkFold_coordTorus hSec hS hfin
    hr.ne' ht1 ha isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) l
    (F := fun j ↦ F (Fin.cons l
      ((Fintype.equivFin (∀ i : Fin 2, Fin (2 * N i.succ + 2))).symm j))) (fun j ↦ hF _) (hfC l)
  obtain ⟨G, hG, hGlow, hlast, hmain⟩ :=
    exists_norm_chamberFunctional_diagTorus_axisLink_pow_le_pauli
    hSec hS hfin r w ρ M ht1 (N 0) ha hr hw hρ hFm hκg hCF hFg hΨ
  -- the reference presentation `b_{-e₁}` of `D(a, 2a, c)` and its gauge to the axis presentation
  obtain ⟨g, hg⟩ := exists_eq_mul_comp_of_ker
    (QuotientAddGroup.mk'_surjective (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
    (diagTorusAxisTrivialization a c 0) (diagTorusAxisTrivialization a c (-Pi.single 0 1))
    (fun v g' hg' ↦ inv_mul_add_diagTorus (diagTorusAxisTrivialization_add a c 0)
      (diagTorusAxisTrivialization_add a c _) v g' ((QuotientAddGroup.eq_zero_iff g').1 hg'))
  have hgG := inv_gauge_chamberProj_diagTorus_axisLink hSec hS hfin ht1 ha hg hGlow hlast
  have hτg : pullbackLinkField (LatticeIsometry.translate
      (fun μ ↦ QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) (Pi.single μ 1))
      (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) (-Pi.single 0 1)))
      (diagTorusBackground a (2 * a) c 1 1 1 * gaugeLinkField
        (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
        (diagTorusAxisGauge a c)) =
      diagTorusBackground a (2 * a) c 1 1 1 * gaugeLinkField
        (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
        (diagTorusAxisGauge a c) * gaugeLinkField
          (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))) g := by
    funext l
    obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective
      (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) x
    rw [pullbackLinkField_translate_diagTorusAxis_linkEquiv, Pi.mul_apply,
      diagTorusAxisGauged_linkEquiv, gaugeLinkField_linkEquiv, ← map_add, hg y,
      hg (y + Pi.single ν 1), mul_inv]
    ac_rfl
  have hLHS := chamberFunctional_prod_coverTwist_eq_quotRead (QuotientAddGroup.mk'_surjective _)
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M hτD
    (pullbackLinkField_translate_diagTorusAxis_linkEquiv (-Pi.single 0 1))
    (fun v g' hg' ↦ inv_mul_add_diagTorus hbD (diagTorusAxisTrivialization_add a c _) v g'
      ((QuotientAddGroup.eq_zero_iff g').1 hg')) hF
    (fun κ v hv ↦ diagTorusAxisTrivialization_neg_single_eq_one_of_cell
      (K := fun μ ↦ 2 * N μ + 2) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) hO hsite κ hv)
  rw [hτg] at hLHS
  have hgA := chamberFunctional_gaugeAut (γ := fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
    (diagTorusBackground a (2 * a) c 1 1 1 * gaugeLinkField
      (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
      (diagTorusAxisGauge a c)) g
    (∏ κ, (fun u ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
      r (F κ) u, quotRead_mem_even (hF κ) _ u⟩ : ConfigEven (Fin 2 ⊕ Fin 2)
        (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))) r))
  simp only [Finset.prod_apply] at hgA
  have hEq := hLHS.trans hgA
  have h1 := hmain (fun q ↦ (gaugeAut (Fin 2 ⊕ Fin 2)
    (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))) r g
    (∏ κ, (fun u ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
      r (F κ) u, quotRead_mem_even (hF κ) _ u⟩ : ConfigEven (Fin 2 ⊕ Fin 2)
        (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))) r)) q :
          ExteriorAlgebra ℂ _))
    (by convert hFgauge g G (fun x ↦ by rcases hG x with h | h <;> rw [h] <;> simp) hgG)
  rw [← hEq] at h1
  -- the chessboard estimates of the retained arrays (B′, C)
  have hC := fun l : Fin (2 * N 0 + 2) ↦ norm_chamberFunctional_axisLinkFold_pow_le_prod_coordFold
    hSec hS hfin hr hH ha ha' hc isHermitian_fromBlocks_pauli
    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) hw hρ M site hsite hO hF hτC hbC l (hfC l)
    (hΨ l)
  have hNt : (∏ μ, 2 * (N μ + 1)) = ∏ μ, (2 * N μ + 2) :=
    Finset.prod_congr rfl fun _ _ ↦ by ring
  let Rs : (∀ μ, Fin (2 * N μ + 2)) → ℂ := fun κ ↦ chamberFunctional
      (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c]))
      (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τC r
      (fun q ↦ ((∏ κ' : ∀ μ, Fin (2 * N μ + 2),
        ⟨coverTwist (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) bC
          (liftRead (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c]))
          (coordCellCopy (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) O
            (fun _ ↦ (H : ℤ)) κ κ' (F κ)) q),
        coverTwist_mem_even _ bC (apply_mem_even_of_mem_admissible
          (coordCellCopy_mem_admissible O H κ κ' (hF κ)) _)⟩ :
          CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _))
  have hy : ∀ κ, 0 ≤ Rs κ := fun κ ↦ by
    have h := (hC (κ 0)).2 κ
    rw [Function.update_eq_self] at h
    exact h
  have hXN := pow_le_prod_of_pow_le_prod_layers (K := fun μ ↦ 2 * N μ + 2) (by omega)
    (norm_nonneg _) (fun _ ↦ norm_nonneg _) (R := fun κ ↦ ‖Rs κ‖) (fun κ ↦ norm_nonneg _) h1
    (fun l ↦ by have h := (hC l).1; rw [hNt] at h; exact h)
  exact ofReal_norm_le_prod_cpow_of_pow_le_prod (by simp [Fintype.card_pi])
    (Finset.prod_pos fun _ _ ↦ by omega) hy hXN

open Classical Matrix AffineSignedPerm LatticeGauge in
open scoped ComplexOrder in
/-- **[QED3, eq:slab-chessboard-coordinate] at the source's objects, width `h ≥ 2`, the
half-integer offsets of `x₁`** (QED3.tex 31a47c5 L2073–2077, proof L2080–2154; cells
`eq:slab-cells` L2020–2023 at EVERY doubled offset `O` with `O₀` odd — the walls of `x₁` at the
link planes `x₁ ∈ ½ + ℤ`, `Adm(x₁) = ½ℤ` L612–613 — and `O₁, O₂` arbitrary; copies and `Fold_𝕋`
L2025–2041; the functional `eq:reg-functional` L776–797): `a = (2N₀ + 2)h`, `4a = (2N₁ + 2)h`,
`c = (2N₂ + 2)h`, `F κ ∈ 𝒜(Q_κ)`, and

  `|Z_{D(a,2a,c)}[∏_κ G_κ]| ≤ ∏_κ Z_{C(a,4a,c)}[Fold_C G_κ]^{1/N}`,  `N = ∏_μ (2N_μ + 2)`,

for ANY covering presentations of `D(a, 2a, c)` and of `C(a, 4a, c) = ℤ³ ⧸ frameLattice coordFrame
(a, 4a, c)` with the source's characters `-1`, `G_κ` the source's evaluations, `Fold_C` through
the source's copies `coordCellCopy`; `γ_μ = diag(σ_μ, -σ_μ)` (L744), `r > 0`, `w ≥ 0`, `|ρ| ≤ 1`.
Proof: translation by `v = u - e₁` (`O = c + 2u`, `coordFrame_offset_eq`) carries the cells to the
offsets of `norm_chamberFunctional_diagTorus_source_le_prod_coordFold_linkWalls`; both sides are
invariant (reference presentations `b_{-e₁ - v}` and `b_{-e₁}` of `D(a, 2a, c)`,
`chamberFunctional_prod_quotRead_obsTranslate`; `chamberFunctional_coordTorusQuot_fold_obsTranslate`
on `C(a, 4a, c)`). The integer offsets of `x₁` (`O₀` even) are
`norm_chamberFunctional_diagTorus_source_le_prod_coordFold_of_even` and every doubled offset is
`norm_chamberFunctional_diagTorus_source_le_prod_coordFold_of_two_le` (AxisSiteChessboard). -/
theorem norm_chamberFunctional_diagTorus_source_le_prod_coordFold_of_odd {a c : ℕ} [NeZero a]
    [NeZero c] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {r : ℝ} [Fact (0 < r)] {H : ℕ} (hH : 2 ≤ H) {N : Fin 3 → ℕ}
    (ha : (a : ℤ) = (2 * N 0 + 2) * H) (ha' : 4 * (a : ℤ) = (2 * N 1 + 2) * H)
    (hc : (c : ℤ) = (2 * N 2 + 2) * H) {O : Fin 3 → ℤ} (hO : Odd (O 0))
    {F : (∀ μ, Fin (2 * N μ + 2)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell coordFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)))
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    {τD : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) (Fin 3) 1 →
      Circle} {bD : (Fin 3 → ℤ) → Circle}
    (hτD : ∀ y ν, τD (linkEquiv (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
      (c : ℤ)) y, ν)) = (bD y)⁻¹ * bD (y + Pi.single ν 1))
    (hbD : ∀ y, bD (y + (a : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD y ∧
      bD (y + ((2 * a : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD y ∧
      bD (y + (c : ℤ) • Pi.single 2 1) = -bD y)
    {τC : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) (Fin 3) 1 →
      Circle} {bC : (Fin 3 → ℤ) → Circle}
    (hτC : ∀ y ν, τC (linkEquiv (QuotientAddGroup.mk'
      (frameLattice coordFrame ![(a : ℤ), 4 * a, c]) y, ν)) = (bC y)⁻¹ * bC (y + Pi.single ν 1))
    (hbC : ∀ y μ, bC (y + ((![a, 4 * a, c] μ : ℕ) : ℤ) • Pi.single μ 1) = -bC y) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τD r
        (fun q ↦ ((∏ κ, ⟨coverTwist (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          ((2 * a : ℕ) : ℤ) (c : ℤ))) bD (liftRead (QuotientAddGroup.mk' (diagTorus (a : ℤ)
            ((2 * a : ℕ) : ℤ) (c : ℤ))) (F κ) q),
          coverTwist_mem_even _ bD (apply_mem_even_of_mem_admissible (hF κ) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c]))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τC r
        (fun q ↦ ((∏ κ' : ∀ μ, Fin (2 * N μ + 2),
          ⟨coverTwist (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) bC
            (liftRead (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c]))
            (coordCellCopy (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) O
              (fun _ ↦ (H : ℤ)) κ κ' (F κ)) q),
          coverTwist_mem_even _ bC (apply_mem_even_of_mem_admissible
            (coordCellCopy_mem_admissible O H κ κ' (hF κ)) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) ^
          (1 / ((∏ μ, (2 * N μ + 2) : ℕ) : ℂ)) := by
  have hr : 0 < r := Fact.out
  -- the kinds of the walls and the translation to the base offsets
  have hOu := coordFrame_offset_eq O
  have hsite : decide (Even (O 0)) = false := by simp [Int.not_even_iff_odd.2 hO]
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → ℤ, v = (fun μ ↦ (O μ + 1) / 2) - Pi.single 0 1 := ⟨_, rfl⟩
  have hO' : ∀ μ, O μ - 2 * v μ =
      (bif decide (Even (O μ)) then 0 else -1) + 2 * (Pi.single 0 1 : Fin 3 → ℤ) μ := fun μ ↦ by
    have h := hOu μ
    rw [hv, Pi.sub_apply]
    generalize (bif decide (Even (O μ)) then (0 : ℤ) else -1) = e at h ⊢
    generalize (Pi.single 0 1 : Fin 3 → ℤ) μ = s
    omega
  have hF' : ∀ κ, obsTranslate (-v) (F κ) ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥ (realCell coordFrame
      (fun μ ↦ O μ - 2 * v μ) (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)) := fun κ ↦ by
    have h := obsTranslate_mem_admissible (hF κ) (-v)
    rw [image_add_intVec_realCell_coordFrame] at h
    convert h using 3
    funext μ
    simp only [Pi.neg_apply]
    ring
  have hFF : ∀ κ, F κ = obsTranslate v (obsTranslate (-v) (F κ)) := fun κ ↦ by
    rw [obsTranslate_obsTranslate, neg_add_cancel, obsTranslate_zero]
  have base := norm_chamberFunctional_diagTorus_source_le_prod_coordFold_linkWalls hH ha ha' hc
    (fun μ ↦ decide (Even (O μ))) hsite hO' hF' hw hρ M hτD hbD hτC hbC
  -- the right side: the folds of the translated cells (`eq:slab-chessboard-norm`, L2044)
  have hdvdC : ∀ μ, ∀ g ∈ frameLattice coordFrame ![(a : ℤ), 4 * a, c],
      ((2 * ((N μ + 1) * H) : ℕ) : ℤ) ∣ g μ := fun μ _ hg ↦
    dvd_of_mem_coordTorus_cellCount ha ha' hc μ hg
  have _ : ∀ μ, NeZero ((N μ + 1) * H) := fun μ ↦ ⟨by positivity⟩
  have hβC : ∀ y μ, bC (y + ((2 * ((N μ + 1) * H) : ℕ) : ℤ) • Pi.single μ 1) = -bC y := by
    intro y μ
    have e : ((2 * ((N μ + 1) * H) : ℕ) : ℤ) = ((![a, 4 * a, c] μ : ℕ) : ℤ) := by
      rw [two_mul_cellCount_eq ha ha' hc μ]
      fin_cases μ <;> simp
    rw [e]
    exact hbC y μ
  have hRHS := fun κ : ∀ μ, Fin (2 * N μ + 2) ↦
    chamberFunctional_coordTorusQuot_fold_obsTranslate hdvdC (fun μ ↦ decide (Even (O μ)))
      (γ := fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) hr (N := fun μ ↦ N μ + 1) (fun _ ↦ rfl)
      w ρ M (u := fun μ ↦ (O μ + 1) / 2) hOu hτC hβC κ v
      (hF' κ) (hF κ) (hFF κ)
  -- the left side: the reference presentations `b_{-(e₁ + v)}` and `b_{-e₁}` of `D(a, 2a, c)`
  have hbref : ∀ (κ : ∀ μ, Fin (2 * N μ + 2)) (y : Fin 3 → ℤ), cube (intVec y) (1 / 2) ⊆
      realCell coordFrame O (2 * (H : ℤ)) (fun μ ↦ ((κ μ : ℕ) : ℤ)) →
      diagTorusAxisTrivialization a c (-(Pi.single 0 1 + v)) y = 1 := by
    intro κ y hy
    rw [diagTorusAxisTrivialization_neg,
      show y - (Pi.single 0 1 + v) = (y - v) - Pi.single 0 1 by abel,
      ← diagTorusAxisTrivialization_neg]
    exact diagTorusAxisTrivialization_neg_single_eq_one_of_cell (K := fun μ ↦ 2 * N μ + 2)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) hO' hsite κ
      (cube_intVec_sub_subset_realCell hy)
  have hL1 := chamberFunctional_prod_coverTwist_eq_quotRead (QuotientAddGroup.mk'_surjective _)
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M hτD
    (pullbackLinkField_translate_diagTorusAxis_linkEquiv (-(Pi.single 0 1 + v)))
    (fun y g hg ↦ inv_mul_add_diagTorus hbD (diagTorusAxisTrivialization_add a c _) y g
      ((QuotientAddGroup.eq_zero_iff g).1 hg)) hF hbref
  have hL2 := chamberFunctional_prod_coverTwist_eq_quotRead (QuotientAddGroup.mk'_surjective _)
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M hτD
    (pullbackLinkField_translate_diagTorusAxis_linkEquiv (-Pi.single 0 1))
    (fun y g hg ↦ inv_mul_add_diagTorus hbD (diagTorusAxisTrivialization_add a c _) y g
      ((QuotientAddGroup.eq_zero_iff g).1 hg)) hF'
    (fun κ y hy ↦ diagTorusAxisTrivialization_neg_single_eq_one_of_cell
      (K := fun μ ↦ 2 * N μ + 2) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) hO' hsite κ hy)
  have hT := chamberFunctional_prod_quotRead_obsTranslate
    (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
    (pullbackLinkField (LatticeIsometry.translate
      (fun μ ↦ QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) (Pi.single μ 1))
      (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) (-Pi.single 0 1)))
      (diagTorusBackground a (2 * a) c 1 1 1 * gaugeLinkField
        (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
        (diagTorusAxisGauge a c))) hr hF (-v)
  have hadd : QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) (-v) +
      QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) (-Pi.single 0 1) =
      QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))
        (-(Pi.single 0 1 + v)) := by
    rw [← map_add]
    congr 1
    abel
  rw [← pullbackLinkField_translate_add, hadd] at hT
  refine (Eq.trans_le (congrArg (fun z : ℂ ↦ ((‖z‖ : ℝ) : ℂ))
    (hL1.trans (hT.symm.trans hL2.symm))) base).trans_eq ?_
  exact Finset.prod_congr rfl fun κ _ ↦
    congrArg (· ^ (1 / ((∏ μ, (2 * N μ + 2) : ℕ) : ℂ))) (hRHS κ).symm

end AbelianGauge
