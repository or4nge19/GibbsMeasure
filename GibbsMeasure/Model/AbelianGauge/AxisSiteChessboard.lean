/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AxisSiteDictionary
public import GibbsMeasure.Model.AbelianGauge.AxisLinkChessboard

/-!
# The chessboard estimate of `C(a, 4a, c)` for the folds between site planes of `x₁`, and
[QED3, eq:slab-chessboard-coordinate] at every doubled offset

The proof of [QED3, eq:slab-chessboard-coordinate] (QED3.tex 31a47c5 L2074, proof L2080–2154)
straightens `D(a, 2a, c)` along `x₁` and applies the chessboard estimate of `C(a, 4a, c)` to each
retained array (L2081–2094). At the integer offsets of `x₁` (walls `x₁ = j h`), the straightening
is `exists_norm_chamberFunctional_diagTorus_axis_pow_le_pauli` and its arrays are read on
`C(a, 4a, c)` by `chamberFunctional_axisFold_eq_coordTorus` (`AxisSiteDictionary`). This file
identifies each array with the source's cell array of `C(a, 4a, c)`, bounds it by the source's
folds of the cells of the layer, and assembles the source statement:

* `coordCellMove_zero_obsTranslate_of_even`, `coordCellMove_zero_obsTranslate_of_odd`: the factor
  `m` of the array of the layer `l` is the source's move from the cell `κ₀ = 0` to the cell
  `κ₀ = m` of the translate `τ_{-l h e₁}` of the layer, at the offset `O₀ = 0` (QED3.tex 31a47c5
  L2025–2030);
* `norm_chamberFunctional_axisFold_pow_le_prod_coordFold`: `‖Z_C[Ψ_l]‖^N ≤ ∏ ‖Z_C[Fold G]‖` over
  the cells, the fold of the cell of the layer `l` with the same `(κ₂, κ₃)`, in ANY covering
  presentation of `C(a, 4a, c)` with the source's characters, at the site walls of `x₁` and any
  kinds of the walls of `x₂, x₃` (`chamberFunctional_coordTorus_translate_chessboard_of_admissible`
  at `u = 0`, `chamberFunctional_coordTorusQuot_coverTwist_fold_eq`,
  `chamberFunctional_coordTorusQuot_fold_translate`);
* `diagTorusAxisTrivialization_zero_eq_one_of_cell`: the reference trivialization `b_0` of
  `D(a, 2a, c)` is `1` on the cells at the doubled offsets `O₀ = 0`, `O₁, O₂ ∈ {0, -1}`;
* `norm_chamberFunctional_diagTorus_source_le_prod_coordFold_siteWalls`: the source statement at
  the doubled offsets `O = (0, c₁, c₂)`, `c_i ∈ {0, -1}`;
* `norm_chamberFunctional_diagTorus_source_le_prod_coordFold_of_even`: the source statement at
  every doubled offset with `O₀` even (translation covariance of both sides);
* `norm_chamberFunctional_diagTorus_source_le_prod_coordFold_of_two_le`: the widths `h ≥ 2` at
  every doubled offset (`Int.even_or_odd`; the odd case is
  `norm_chamberFunctional_diagTorus_source_le_prod_coordFold_of_odd`, `AxisLinkChessboard`);
* `norm_chamberFunctional_diagTorus_source_le_prod_coordFold`: **[QED3,
  eq:slab-chessboard-coordinate] at the source's objects, every width `h ≥ 1`, every doubled
  offset**, `C(a, 4a, c)` in the one presentation `ℤ³ ⧸ frameLattice coordFrame (a, 4a, c)` (the
  width `h = 1` through `chamberFunctional_coordTorusQuot_coverTwist_fold_eq_chamberFold` and
  `norm_chamberFunctional_diagTorus_width_one_le_prod_chamberFold`).

## References

* [QED3] the QED₃ manuscript of the paper host (`QED3/QED3.tex`, 31a47c5), L2015–2154.
-/

@[expose] public section

open Module CubicalCochain CubicalCell Set ExteriorAlgebra

open MeasureTheory.GibbsMeasure (cellMove)

namespace AbelianGauge

/-! ### The moves of the formal fold are the source's moves at the offset `O₀ = 0` -/

section FoldMoves

open AffineSignedPerm

variable {s : Type*} [Fintype s]

/-- **An even slab of the formal fold of the layer `l` is the source's move of the translated
layer** (QED3.tex 31a47c5 L2025–2030, site walls of `x₁`):
`τ_{(m - l) h e₁} F = move^{0}_{0 → m} (τ_{-l h e₁} F)`. -/
theorem coordCellMove_zero_obsTranslate_of_even (γ : Fin 3 → Matrix s s ℂ) (t : ℤ) (l m : ℕ)
    (hm : Even m)
    (F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)) :
    obsTranslate (Pi.single 0 (((m : ℤ) - l) * t)) F =
      coordCellMove γ 0 0 t 0 m (obsTranslate (Pi.single 0 (-(l : ℤ) * t)) F) := by
  unfold coordCellMove
  rw [ite_eq_left (by rwa [zero_add]), obsTranslate_obsTranslate, ← Pi.single_add]
  congr 2
  push_cast
  ring_nf

/-- **An odd slab of the formal fold of the layer `l` is the source's move of the translated
layer** (QED3.tex 31a47c5 L2025–2030, site walls of `x₁`): the reflection `Θ` in
`x₁ = (h + l h + m h)/2` is `move^{0}_{0 → m} (τ_{-l h e₁} F)`, the reflection in the wall
`x₁ = h(m + 1)/2` (`obsReflect_obsTranslate`, `mirrorReflection_single_mul_translation`,
`translation_single_mul_mirrorReflection_single`). -/
theorem coordCellMove_zero_obsTranslate_of_odd (γ : Fin 3 → Matrix s s ℂ) (t : ℤ) (l m : ℕ)
    (hm : ¬Even m)
    (F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)) :
    obsReflect (mirrorReflection (Pi.single 0 1)
        (dotProduct_single_self_dvd_two 0) (t + (l : ℤ) * t + (m : ℤ) * t))
        (spinMatrix γ (unitNormal axisNormal)) F =
      coordCellMove γ 0 0 t 0 m (obsTranslate (Pi.single 0 (-(l : ℤ) * t)) F) := by
  unfold coordCellMove
  rw [ite_eq_right (by rwa [zero_add]), obsReflect_obsTranslate,
    mirrorReflection_single_mul_translation, translation_single_mul_mirrorReflection_single,
    Pi.single_eq_same, axisNormal_eq_single]
  congr 3
  push_cast
  ring

end FoldMoves

/-! ### The chessboard estimate of the retained arrays between site planes -/

section SiteLayerChessboard

open AffineSignedPerm LatticeGauge

variable {a c : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ) ∧ axisNormal ⬝ᵥ v = 0)
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)

include hSec in
open Classical in
open scoped ComplexOrder in
/-- **The chessboard estimate of `C(a, 4a, c)` of the array retained from a layer between site
planes** (the step "apply the same inequality to each such array in direction two, and then in
direction three" of the proof of [QED3, eq:slab-chessboard-coordinate], QED3.tex 31a47c5
L2084–2094, at the walls `x₁ = j h`, width `h = H ≥ 2`, `a = (2N₀ + 2)h`, `4a = (2N₁ + 2)h`,
`c = (2N₂ + 2)h`): for the open cells `Q_κ` at the doubled offsets `O_μ = c_μ` (`O₀ = 0`,
`c_μ ∈ {0, -1}` the kinds of the walls of `x₂, x₃`), `F_κ ∈ 𝒜(Q_κ)`, a layer insertion `f` with
fields in the open slab reading `∏_j ι F_{(l, g j)}` at the slab `l` of `C(a, 4a, c)` (`g` any
enumeration of the cells of a layer), and the fold `Ψ` of `f` placed on the slabs (the arrays of
`exists_norm_chamberFunctional_diagTorus_axis_pow_le_pauli`),

  `‖Z_{τ_C}[Ψ]‖^N ≤ ∏_κ ‖Z_C[Fold_C G_{κ[κ₀ ↦ l]}]‖`,  `N = ∏_μ (2N_μ + 2)`,

the right side the source's folds of the cells of the layer `l` (QED3.tex 31a47c5 L2036–2041) in
ANY covering presentation `(τ_C, b_C)` of `C(a, 4a, c)` with the source's characters `-1`; and
these folds have nonnegative partition functions (L2042–2044). Proof: the array is the source's
cell array of the translate `τ_{-l h e₁}` of the layer (`chamberFunctional_axisFold_eq_coordTorus`,
`coordCellMove_zero_obsTranslate_of_even`, `coordCellMove_zero_obsTranslate_of_odd`); its
chessboard estimate (`chamberFunctional_coordTorus_translate_chessboard_of_admissible`, no
translation: the site walls of `x₁` are the planes of the seams); a wall copy of `x₁` is absorbed
by the fold (`cellMove_comp_zero`); the folds are the source's
(`chamberFunctional_coordTorusQuot_coverTwist_fold_eq`) and the fold of the translate of a cell is
the fold of the cell (`chamberFunctional_coordTorusQuot_fold_translate`). -/
theorem norm_chamberFunctional_axisFold_pow_le_prod_coordFold [NeZero a] [NeZero c]
    [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
    [DecidableEq (PlaneCylinder S)]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {H : ℕ}
    [Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) (H : ℤ)) + 0))]
    {r : ℝ} (hr : 0 < r) (hH : 2 ≤ H) {N : Fin 3 → ℕ} (ha : (a : ℤ) = (2 * N 0 + 2) * H)
    (ha' : 4 * (a : ℤ) = (2 * N 1 + 2) * H) (hc : (c : ℤ) = (2 * N 2 + 2) * H)
    {γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    (site : Fin 3 → Bool) (hsite : site 0 = true) {O : Fin 3 → ℤ}
    (hO : ∀ μ, O μ = bif site μ then 0 else -1)
    {F : (∀ μ, Fin (2 * N μ + 2)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell coordFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)))
    {τC : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) (Fin 3) 1 →
      Circle} {bC : (Fin 3 → ℤ) → Circle}
    (hτC : ∀ y ν, τC (linkEquiv (QuotientAddGroup.mk'
      (frameLattice coordFrame ![(a : ℤ), 4 * a, c]) y, ν)) = (bC y)⁻¹ * bC (y + Pi.single ν 1))
    (hbC : ∀ y μ, bC (y + ((![a, 4 * a, c] μ : ℕ) : ℤ) • Pi.single μ 1) = -bC y)
    (g : Fin (Fintype.card (∀ i : Fin 2, Fin (2 * N i.succ + 2))) ≃
      (∀ i : Fin 2, Fin (2 * N i.succ + 2)))
    (l : Fin (2 * N 0 + 2))
    {f : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
        (planeHeight hS (axisStep (S := S) (H : ℤ)) + 0) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) (H : ℤ)) + 0) ×ₗ Fin 2 → ℂ)}
    (hfS : ∀ D, f D ∈ supportAlg ℂ {y : chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) (H : ℤ)) + 0) |
        0 < planeHeight hS y.1.1.1 ∧ planeHeight hS y.1.1.1 < 2 * (H : ℤ)})
    (hf : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
        (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) (1 + 1)),
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y :
        chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) (H : ℤ)) + 0) ↦
          (chamberProj (planeProj (le_of_isSection
            (isSection_coordTorus_of_isSection_diagTorus hSec))) ((l : ℕ) • axisStep (H : ℤ))
              y.1.1, y.1.2)))
        (f (readSlab (planeProj (le_of_isSection
          (isSection_coordTorus_of_isSection_diagTorus hSec)))
          (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ((l : ℕ) • axisStep (H : ℤ)) 0
          (planeHeight hS (axisStep (S := S) (H : ℤ)) + 0)
          (A, (z : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
            (Fin 3) (1 + 1) → ℤ)))) =
        (List.ofFn fun j ↦ quotRead (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r (F (Fin.cons l (g j)))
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
            axisNormal (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) (H : ℤ)) + 0) ↦
              (chamberProj (planeProj (le_of_isSection
                (isSection_coordTorus_of_isSection_diagTorus hSec)))
                  ((m : ℕ) • axisStep (H : ℤ)) y.1.1, y.1.2)))
          ((if m = Fin.last (2 * N 0 + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (Matrix.diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
                (planeHeight hS (axisStep (S := S) (H : ℤ)) + 0) ↦
                  (planeSeamGauge hS (2 * (H : ℤ)) z.1.1.1 : ℂ))
              (Matrix.diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
                (planeHeight hS (axisStep (S := S) (H : ℤ)) + 0) ↦
                  (planeSeamGauge hS (2 * (H : ℤ)) z.1.1.1 : ℂ)))
              (axisFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
                (signedPerm_axisSlabRefl hS (H : ℤ)) (planeHeight_axisSlabRefl hS)
                (Fin 2 ⊕ Fin 2) (spinMatrix γ (unitNormal axisNormal)) (axisStep_add_eq hS)
                (axisStep_add_eq hS)) f m D)
            else axisFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
                (signedPerm_axisSlabRefl hS (H : ℤ)) (planeHeight_axisSlabRefl hS)
                (Fin 2 ⊕ Fin 2) (spinMatrix γ (unitNormal axisNormal)) (axisStep_add_eq hS)
                (axisStep_add_eq hS)) f m)
            (readSlab (planeProj (le_of_isSection
              (isSection_coordTorus_of_isSection_diagTorus hSec)))
              (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ((m : ℕ) • axisStep (H : ℤ)) 0
                (planeHeight hS (axisStep (S := S) (H : ℤ)) + 0) (A, z)))).prod) :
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
  have hO' : ∀ μ, O μ = (bif site μ then 0 else -1) + 2 * (0 : Fin 3 → ℤ) μ := fun μ ↦ by
    rw [hO μ]
    simp
  have hsite0 : (0 : ℤ) = (bif site 0 then 0 else -1) + 2 * (0 : Fin 3 → ℤ) 0 := by
    rw [hsite]
    simp
  have hO0 : O 0 = 0 := by rw [hO 0, hsite]; rfl
  have ht1 : (1 : ℤ) < H := by exact_mod_cast hH
  have hseam := prod_axisCoordSeam_coordTorus ha ha' hc
  -- the retained array read on `C(a, 4a, c)`
  have hB := chamberFunctional_axisFold_eq_coordTorus hSec hS hfin hr.ne' ht1 ha hγ hγγ w ρ M l
    (F := fun j ↦ F (Fin.cons l (g j))) (fun j ↦ hF _) hfS hf hΨ
  -- the source's cell array of the translate of the layer
  have hFl : ∀ κ : ∀ μ, Fin (2 * (N μ + 1)), obsTranslate (Pi.single 0 (-(l : ℤ) * (H : ℤ)))
      (F (Function.update κ 0 l)) ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥ (realCell coordFrame O
        (2 * (H : ℤ)) fun μ ↦ ((Function.update κ 0 (0 : Fin (2 * (N 0 + 1))) μ : ℕ) : ℤ)) :=
    fun κ ↦ obsTranslate_single_mem_admissible_realCell (by simp) (by simp) (by simp) (by simp)
      (hF _)
  have hF'' : ∀ κ : ∀ μ, Fin (2 * (N μ + 1)), coordCellMove γ 0 0 (H : ℤ) 0 (κ 0)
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
    ⟨quotRead _ r (coordCellMove γ 0 0 (H : ℤ) 0 (κ 0)
      (obsTranslate (Pi.single 0 (-(l : ℤ) * (H : ℤ))) (F (Function.update κ 0 l)))) u,
      quotRead_mem_even (hF'' κ) _ u⟩
  have hreg : ∀ X : (∀ μ, Fin (2 * (N μ + 1))) → ConfigEven (Fin 2 ⊕ Fin 2)
      (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r,
      ∏ κ', X κ' = ∏ m, ∏ j, X (Fin.cons m (g j)) := fun X ↦
    ((Fintype.prod_equiv ((Equiv.prodCongr (Equiv.refl _) g).trans
      (Fin.consEquiv fun μ : Fin 3 ↦ Fin (2 * (N μ + 1)))) (fun p ↦ X (Fin.cons p.1 (g p.2))) X
        fun p ↦ rfl).symm).trans (Fintype.prod_prod_type' fun m j ↦ X (Fin.cons m (g j)))
  have hprod : (∏ m : Fin (2 * N 0 + 2), (if Even (m : ℕ) then ∏ j, (fun u ↦ ⟨quotRead
      (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r
      (obsTranslate (Pi.single 0 (((m : ℤ) - l) * (H : ℤ))) (F (Fin.cons l (g j)))) u,
      quotRead_mem_even (obsTranslate_mem_admissible (hF _) _) _ u⟩ :
        ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r)
    else ∏ j, (fun u ↦ ⟨quotRead (QuotientAddGroup.mk'
      (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r
      (obsReflect (mirrorReflection (Pi.single 0 1)
          (dotProduct_single_self_dvd_two 0) ((H : ℤ) + (l : ℤ) * (H : ℤ) + (m : ℤ) * (H : ℤ)))
        (spinMatrix γ (unitNormal axisNormal)) (F (Fin.cons l (g j)))) u,
      quotRead_mem_even (obsReflect_mem_admissible (hF _) _ _) _ u⟩ :
        ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r))) = ∏ κ, G κ := by
    rw [hreg G]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    split_ifs with hm
    · refine Finset.prod_congr rfl fun j _ ↦ funext fun u ↦ Subtype.ext ?_
      change quotRead _ r _ u = quotRead _ r (coordCellMove γ 0 0 (H : ℤ) 0 (m : ℕ)
        (obsTranslate (Pi.single 0 (-(l : ℤ) * (H : ℤ)))
          (F (Function.update (Fin.cons m (g j)) 0 l)))) u
      rw [Fin.update_cons_zero, ← coordCellMove_zero_obsTranslate_of_even γ (H : ℤ) l m hm]
    · refine Finset.prod_congr rfl fun j _ ↦ funext fun u ↦ Subtype.ext ?_
      change quotRead _ r _ u = quotRead _ r (coordCellMove γ 0 0 (H : ℤ) 0 (m : ℕ)
        (obsTranslate (Pi.single 0 (-(l : ℤ) * (H : ℤ)))
          (F (Function.update (Fin.cons m (g j)) 0 l)))) u
      rw [Fin.update_cons_zero, ← coordCellMove_zero_obsTranslate_of_odd γ (H : ℤ) l m hm]
  -- the chessboard estimate of the cell array, in power form
  have key := chamberFunctional_coordTorus_translate_chessboard_of_admissible hneg hdvd hmem site
    (fun μ ↦ N μ + 1) r hγ hγγ hm hw hρ M hr (0 : Fin 3 → ℤ) hO' (Λ := fun _ ↦ ⊥) hF'' G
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
      (-(0 : Fin 3 → ℤ)))).symm (MeasureTheory.GibbsMeasure.wallCopy
        (coordFrameReflect hneg hdvd hmem site (Fin 2 ⊕ Fin 2) r hγ hγγ μ)
        (coordFrameReflectOne hneg hdvd hmem (fun _ ↦ H) site (Fin 2 ⊕ Fin 2) r hγ hγγ μ)
        ((j : ℕ) : ℤ) ((i : ℕ) : ℤ) (shiftAut (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c]) (-(0 : Fin 3 → ℤ))) x))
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
      (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r (coordCellMove γ 0 0 (H : ℤ) j (κ 0)
        (obsTranslate (Pi.single 0 (-(l : ℤ) * (H : ℤ))) (F (Function.update κ 0 l)))) u)
      (by simp : ((0 : Fin (2 * (N 0 + 1))) : ℕ) = 0).symm).trans
    (coordFrame_wallCopy_translate_apply_eq_quotRead hneg hdvd hmem site r hγ hγγ hr.ne'
      0 H 0 hsite0 ((0 : Fin (2 * (N 0 + 1))) : ℕ) (κ 0) (hFl κ)
      (G := G₀ κ) (fun _ ↦ rfl) u).symm
  have hfold : ∀ κ : ∀ μ, Fin (2 * (N μ + 1)), chamberFunctional
      (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) γ w ρ M
      (pullbackLinkField (LatticeIsometry.translate (fun μ ↦ QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c]) (Pi.single μ 1))
        (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c]) (-(0 : Fin 3 → ℤ))))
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
      hγ hγγ hr hm w ρ M (u := 0) hO' hτC hβ
      (Function.update κ 0 (0 : Fin (2 * (N 0 + 1)))) (hFl κ)).symm.trans
      (chamberFunctional_coordTorusQuot_fold_translate hdvd hmem site hr hm w ρ M hO' hτC hβ
        (κ₀ := Function.update κ 0 (0 : Fin (2 * (N 0 + 1)))) (κ := Function.update κ 0 l)
        (by simp) (by simp) (by simp) (j := (l : ℕ)) (by simp) (hF _)))
    refine congrArg (chamberFunctional _ γ w ρ M _ r) (funext fun q ↦ congrArg
      (fun X : ConfigEven (Fin 2 ⊕ Fin 2)
        (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r ↦ (X q).1)
      (Finset.prod_congr rfl fun κ' _ ↦ ?_))
    rw [hGκ κ]
    exact cellMove_comp_zero θ hθ κ κ' 0 (G₀ κ)
  -- the untranslated background is the seam background
  have hbg : pullbackLinkField (LatticeIsometry.translate (fun μ ↦ QuotientAddGroup.mk'
      (frameLattice coordFrame ![(a : ℤ), 4 * a, c]) (Pi.single μ 1))
      (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c]) (-(0 : Fin 3 → ℤ))))
      (∏ ν, axisCoordSeam ν (hdvd ν)) =
      axisCoordSeam 1 (coordTorus_dvd_one a c) * axisCoordSeam 2 (coordTorus_dvd_two a c) *
        axisCoordSeam 0 (coordTorus_dvd_zero a c) := by
    rw [neg_zero, map_zero, pullbackLinkField_translate_zero]
    exact hseam
  refine ⟨?_, fun κ ↦ (key.2 κ).trans_eq (hfold κ)⟩
  rw [hB, hprod, ← hbg]
  exact hpow.trans_eq (Finset.prod_congr rfl fun κ _ ↦ congrArg norm (hfold κ))

end SiteLayerChessboard

/-! ### The source statement at the integer offsets of `x₁` -/

/-- **The reference trivialization `b_0` of `D(a, 2a, c)` is `1` on the cells between site planes
of `x₁` of the brick**: for the open cells `0 ≤ κ_μ < K_μ` of width `H` at the doubled offsets
`O₀ = 0`, `O_μ ∈ {0, -1}` (`μ = 1, 2`), `a = H K₀`, `4a = H K₁`, `c = H K₂`,
`diagTorusAxisTrivialization a c 0 = 1` on the fermion sites of every cell (the counterpart at
the link planes is `diagTorusAxisTrivialization_neg_single_eq_one_of_cell`). -/
theorem diagTorusAxisTrivialization_zero_eq_one_of_cell {a c : ℕ} {H : ℕ} {K : Fin 3 → ℕ}
    (hK0 : (a : ℤ) = H * K 0) (hK1 : 4 * (a : ℤ) = H * K 1) (hK2 : (c : ℤ) = H * K 2)
    {site : Fin 3 → Bool} {O : Fin 3 → ℤ} (hO : ∀ μ, O μ = bif site μ then 0 else -1)
    (hsite : site 0 = true) (κ : ∀ μ, Fin (K μ)) {y : Fin 3 → ℤ}
    (hy : cube (intVec y) (1 / 2) ⊆ realCell coordFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)) :
    diagTorusAxisTrivialization a c 0 y = 1 := by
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
  have hO0 : O 0 = 0 := by rw [hO 0, hsite]; rfl
  have hO1 : O 1 = 0 ∨ O 1 = -1 := by rw [hO 1]; exact hs 1
  have hO2 : O 2 = 0 ∨ O 2 = -1 := by rw [hO 2]; exact hs 2
  obtain ⟨b0, b0'⟩ := hb 0
  obtain ⟨b1, b1'⟩ := hb 1
  obtain ⟨b2, b2'⟩ := hb 2
  have m0 : 0 ≤ (H : ℤ) * ((κ 0 : ℕ) : ℤ) := by positivity
  have m1 : 0 ≤ (H : ℤ) * ((κ 1 : ℕ) : ℤ) := by positivity
  have m2 : 0 ≤ (H : ℤ) * ((κ 2 : ℕ) : ℤ) := by positivity
  have n0 : (H : ℤ) * ((κ 0 : ℕ) : ℤ) + H ≤ a := by
    have := mul_le_mul_of_nonneg_left (hk 0) hH
    rw [mul_add, mul_one] at this
    rwa [hK0]
  have n1 : (H : ℤ) * ((κ 1 : ℕ) : ℤ) + H ≤ 4 * a := by
    have := mul_le_mul_of_nonneg_left (hk 1) hH
    rw [mul_add, mul_one] at this
    rwa [hK1]
  have n2 : (H : ℤ) * ((κ 2 : ℕ) : ℤ) + H ≤ c := by
    have := mul_le_mul_of_nonneg_left (hk 2) hH
    rw [mul_add, mul_one] at this
    rwa [hK2]
  unfold diagTorusAxisTrivialization
  simp only [add_zero]
  unfold axisTwistExp
  have q0 : y 0 / (a : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have q1 : y 1 / ((2 * (2 * a) : ℕ) : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega)
    (by push_cast; omega)
  have q2 : y 2 / (c : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [q0, mul_zero, add_zero, q1, q2, add_zero, add_zero, _root_.zpow_zero]

open Classical Matrix AffineSignedPerm LatticeGauge in
open scoped ComplexOrder in
/-- **[QED3, eq:slab-chessboard-coordinate] at the source's objects, width `h ≥ 2`, walls of `x₁` at
the site planes `x₁ = j h`, walls of `x₂, x₃` at the offsets `0` or `-½`** (QED3.tex 31a47c5
L2073–2077, proof L2080–2154; cells `eq:slab-cells` L2020–2023 at the doubled offsets `O₀ = 0`,
`O_μ ∈ {0, -1}`; copies and `Fold_𝕋` L2025–2041; the functional `eq:reg-functional` L776–797):
`a = (2N₀ + 2)h`, `4a = (2N₁ + 2)h`, `c = (2N₂ + 2)h`, `F κ ∈ 𝒜(Q_κ)`, and

  `|Z_{D(a,2a,c)}[∏_κ G_κ]| ≤ ∏_κ Z_{C(a,4a,c)}[Fold_C G_κ]^{1/N}`,  `N = ∏_μ (2N_μ + 2)`,

for ANY covering presentations `(τD, bD)` of `D(a, 2a, c)` and `(τC, bC)` of
`C(a, 4a, c) = ℤ³ ⧸ frameLattice coordFrame (a, 4a, c)` with the source's characters `-1`, `G_κ`
the source's evaluation of `F κ`, `Fold_C G_κ` the product of the source's evaluations of the
source's copies `coordCellCopy`; `γ_μ = diag(σ_μ, -σ_μ)` (L744), `r > 0`, `w ≥ 0`, `|ρ| ≤ 1`.
Proof (L2081–2094): the source's functional of `D(a, 2a, c)` is the axis-gauged one of the
product (`chamberFunctional_prod_coverTwist_eq_quotRead` at the reference trivialization `b_0`,
`diagTorusAxisTrivialization_zero_eq_one_of_cell`, `diagTorusAxisGauged_linkEquiv`), which is the
layered product of `exists_slabLayers_diagTorus_axis` (the seam gauge of the last layer is trivial
on the fields of the open slab); the fold Hölder inequality between site planes along `x₁`
(`exists_norm_chamberFunctional_diagTorus_axis_pow_le_pauli`) and the chessboard estimate of
`C(a, 4a, c)` of each retained array (`norm_chamberFunctional_axisFold_pow_le_prod_coordFold`)
give `‖Z_D‖^{(2N₀ + 2) N} ≤ (∏_κ ‖Z_C[Fold_C G_κ]‖)^{2N₀ + 2}` (`prod_prod_update_zero_eq_pow`). -/
theorem norm_chamberFunctional_diagTorus_source_le_prod_coordFold_siteWalls {a c : ℕ} [NeZero a]
    [NeZero c] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {r : ℝ} [Fact (0 < r)] {H : ℕ} (hH : 2 ≤ H) {N : Fin 3 → ℕ}
    (ha : (a : ℤ) = (2 * N 0 + 2) * H) (ha' : 4 * (a : ℤ) = (2 * N 1 + 2) * H)
    (hc : (c : ℤ) = (2 * N 2 + 2) * H) (site : Fin 3 → Bool) (hsite : site 0 = true)
    {O : Fin 3 → ℤ} (hO : ∀ μ, O μ = bif site μ then 0 else -1)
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
  have hO0 : O 0 = 0 := by rw [hO 0, hsite]; rfl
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
  -- the cells indexed by the straightening: `F (e κ) ∈ 𝒜(Q_{κ.rev})`
  let e : (∀ μ, Fin (2 * N μ + 2)) ≃ (∀ μ, Fin (2 * N μ + 2)) :=
    Equiv.piCongrRight fun _ ↦ Fin.revPerm
  have hF1 : ∀ κ, F (e κ) ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥ (realCell coordFrame O
      (2 * (((H - 1 : ℕ) : ℤ) + 1)) fun μ ↦ (((κ μ).rev : ℕ) : ℤ)) := fun κ ↦ by
    rw [← hL]
    exact hF (e κ)
  -- the layer insertions of the cells between site planes
  obtain ⟨Fl, hFlS, hFm, ⟨κg, CF, hκg, hCF, hFg⟩, hFT, hFgauge⟩ :=
    exists_slabLayers_diagTorus_axis hSec hS hfin ht1 hL ha ha' hc hO0 hF1
  let g : Fin (Fintype.card (∀ i : Fin 2, Fin (2 * N i.succ + 2))) ≃
      (∀ i : Fin 2, Fin (2 * N i.succ + 2)) :=
    (Fintype.equivFin _).symm.trans (Equiv.piCongrRight fun _ ↦ Fin.revPerm)
  have heg : ∀ (l : Fin (2 * N 0 + 2)) j, e (Fin.cons l.rev
      ((Fintype.equivFin (∀ i : Fin 2, Fin (2 * N i.succ + 2))).symm j)) = Fin.cons l (g j) :=
    fun l j ↦ by
      funext i
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · simp [e, Fin.rev_rev]
      · simp [e, g]
  have hfC : ∀ (l : Fin (2 * N 0 + 2))
      (A : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
        (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) (1 + 1)),
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y :
        chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) (H : ℤ)) + 0) ↦
          (chamberProj (planeProj hSΛ) ((l : ℕ) • axisStep (H : ℤ)) y.1.1, y.1.2)))
        (Fl l (readSlab (planeProj hSΛ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
          ((l : ℕ) • axisStep (H : ℤ)) 0 (planeHeight hS (axisStep (S := S) (H : ℤ)) + 0)
          (A, (z : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
            (Fin 3) (1 + 1) → ℤ)))) =
        (List.ofFn fun j ↦ quotRead (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r (F (Fin.cons l (g j)))
          ((A, z) : Configuration (fun i ↦ (QuotientAddGroup.mk'
            (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) r 1)).prod :=
    fun l A z ↦ (hFT l (planeProj hSΛ)
      (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (fun _ ↦ rfl)
      (injective_chamberProj_coordTorus_axis hSec hS ht1 ha l) A z).trans
      (congrArg List.prod (congrArg List.ofFn (funext fun j ↦
        congrArg (fun K ↦ quotRead _ r (F K) _) (heg l j))))
  -- the folds on `C(a, 4a, c)` and the fold Hölder inequality between site planes
  choose Ψ hΨ using fun l : Fin (2 * N 0 + 2) ↦ exists_axisFold_coordTorus hSec hS hfin hr.ne'
    ht1 ha isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) l
    (F := fun j ↦ F (Fin.cons l (g j))) (fun j ↦ hF _) (hFlS l) (hfC l)
  obtain ⟨G, -, hGlow, hmain⟩ := exists_norm_chamberFunctional_diagTorus_axis_pow_le_pauli
    hSec hS hfin r w ρ M ht1 (N 0) ha hr hw hρ hFm hκg hCF hFg hΨ
  -- the source's functional is the axis-gauged functional (reference presentation `b_0`)
  have hLHS := chamberFunctional_prod_coverTwist_eq_quotRead (QuotientAddGroup.mk'_surjective _)
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M hτD
    (fun y ν ↦ diagTorusAxisGauged_linkEquiv y ν)
    (fun v g' hg' ↦ inv_mul_add_diagTorus hbD (diagTorusAxisTrivialization_add a c 0) v g'
      ((QuotientAddGroup.eq_zero_iff g').1 hg')) hF
    (fun κ v hv ↦ diagTorusAxisTrivialization_zero_eq_one_of_cell
      (K := fun μ ↦ 2 * N μ + 2) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) hO hsite κ hv)
  have hre : chamberFunctional (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
      (c : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
      (diagTorusBackground a (2 * a) c 1 1 1 * gaugeLinkField (QuotientAddGroup.mk'
        (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))) (diagTorusAxisGauge a c)) r
      (fun q ↦ ((∏ κ, ⟨quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
        (c : ℤ))) r (F κ) q, quotRead_mem_even (hF κ) _ q⟩ :
          CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) =
      chamberFunctional (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
      (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
      (diagTorusBackground a (2 * a) c 1 1 1 * gaugeLinkField (QuotientAddGroup.mk'
        (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))) (diagTorusAxisGauge a c)) r
      (fun q ↦ ((∏ κ, ⟨quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
        (c : ℤ))) r (F (e κ)) q, quotRead_mem_even (hF (e κ)) _ q⟩ :
          CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) :=
    congrArg (chamberFunctional _ _ w ρ M _ r) (funext fun q ↦
      congrArg Subtype.val (Fintype.prod_equiv e _ _ fun κ ↦ rfl).symm)
  have h1 := hmain (fun q ↦ ((∏ κ, ⟨quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ)
      ((2 * a : ℕ) : ℤ) (c : ℤ))) r (F (e κ)) q, quotRead_mem_even (hF (e κ)) _ q⟩ :
        CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _))
    (fun A z ↦ by convert hFgauge G hGlow A z)
  have h1' := (congrArg (fun z : ℂ ↦ ‖z‖ ^ (2 * N 0 + 2)) (hLHS.trans hre)).trans_le h1
  -- the chessboard estimates of the retained arrays
  have hC := fun l : Fin (2 * N 0 + 2) ↦ norm_chamberFunctional_axisFold_pow_le_prod_coordFold
    hSec hS hfin hr hH ha ha' hc isHermitian_fromBlocks_pauli
    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) hw hρ M site hsite hO hF hτC hbC g l
    (hFlS l) (hfC l) (hΨ l)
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
    (norm_nonneg _) (fun _ ↦ norm_nonneg _) (R := fun κ ↦ ‖Rs κ‖) (fun κ ↦ norm_nonneg _) h1'
    (fun l ↦ by have h := (hC l).1; rw [hNt] at h; exact h)
  exact ofReal_norm_le_prod_cpow_of_pow_le_prod (by simp [Fintype.card_pi])
    (Finset.prod_pos fun _ _ ↦ by omega) hy hXN

open Classical Matrix AffineSignedPerm LatticeGauge in
open scoped ComplexOrder in
/-- **[QED3, eq:slab-chessboard-coordinate] at the source's objects, width `h ≥ 2`, the integer
offsets of `x₁`** (QED3.tex 31a47c5 L2073–2077, proof L2080–2154; cells `eq:slab-cells`
L2020–2023 at EVERY doubled offset `O` with `O₀` even — the walls of `x₁` at the site planes
`x₁ ∈ ℤ`, `Adm(x₁) = ½ℤ` L612–613 — and `O₁, O₂` arbitrary; copies and `Fold_𝕋` L2025–2041; the
functional `eq:reg-functional` L776–797): `a = (2N₀ + 2)h`, `4a = (2N₁ + 2)h`, `c = (2N₂ + 2)h`,
`F κ ∈ 𝒜(Q_κ)`, and

  `|Z_{D(a,2a,c)}[∏_κ G_κ]| ≤ ∏_κ Z_{C(a,4a,c)}[Fold_C G_κ]^{1/N}`,  `N = ∏_μ (2N_μ + 2)`,

for ANY covering presentations of `D(a, 2a, c)` and of `C(a, 4a, c) = ℤ³ ⧸ frameLattice coordFrame
(a, 4a, c)` with the source's characters `-1`, `G_κ` the source's evaluations, `Fold_C` through
the source's copies `coordCellCopy`; `γ_μ = diag(σ_μ, -σ_μ)` (L744), `r > 0`, `w ≥ 0`, `|ρ| ≤ 1`.
Proof: translation by `v = u` (`O = c + 2u`, `coordFrame_offset_eq`) carries the cells to the
offsets of `norm_chamberFunctional_diagTorus_source_le_prod_coordFold_siteWalls`; both sides are
invariant (reference presentations `b_{-v}` and `b_0` of `D(a, 2a, c)`,
`chamberFunctional_prod_quotRead_obsTranslate`; `chamberFunctional_coordTorusQuot_fold_obsTranslate`
on `C(a, 4a, c)`). The half-integer offsets of `x₁` are
`norm_chamberFunctional_diagTorus_source_le_prod_coordFold_of_odd`. -/
theorem norm_chamberFunctional_diagTorus_source_le_prod_coordFold_of_even {a c : ℕ} [NeZero a]
    [NeZero c] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {r : ℝ} [Fact (0 < r)] {H : ℕ} (hH : 2 ≤ H) {N : Fin 3 → ℕ}
    (ha : (a : ℤ) = (2 * N 0 + 2) * H) (ha' : 4 * (a : ℤ) = (2 * N 1 + 2) * H)
    (hc : (c : ℤ) = (2 * N 2 + 2) * H) {O : Fin 3 → ℤ} (hO : Even (O 0))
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
  have hsite : decide (Even (O 0)) = true := by simp [hO]
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → ℤ, v = fun μ ↦ (O μ + 1) / 2 := ⟨_, rfl⟩
  have hO' : ∀ μ, O μ - 2 * v μ = bif decide (Even (O μ)) then 0 else -1 := fun μ ↦ by
    have h := hOu μ
    rw [hv]
    dsimp only
    generalize (bif decide (Even (O μ)) then (0 : ℤ) else -1) = e at h ⊢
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
  have base := norm_chamberFunctional_diagTorus_source_le_prod_coordFold_siteWalls hH ha ha' hc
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
  -- the left side: the reference presentations `b_{-v}` and `b_0` of `D(a, 2a, c)`
  have hbref : ∀ (κ : ∀ μ, Fin (2 * N μ + 2)) (y : Fin 3 → ℤ), cube (intVec y) (1 / 2) ⊆
      realCell coordFrame O (2 * (H : ℤ)) (fun μ ↦ ((κ μ : ℕ) : ℤ)) →
      diagTorusAxisTrivialization a c (-v) y = 1 := by
    intro κ y hy
    rw [diagTorusAxisTrivialization_neg]
    exact diagTorusAxisTrivialization_zero_eq_one_of_cell (K := fun μ ↦ 2 * N μ + 2)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) hO' hsite κ
      (cube_intVec_sub_subset_realCell hy)
  have hL1 := chamberFunctional_prod_coverTwist_eq_quotRead (QuotientAddGroup.mk'_surjective _)
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M hτD
    (pullbackLinkField_translate_diagTorusAxis_linkEquiv (-v))
    (fun y g hg ↦ inv_mul_add_diagTorus hbD (diagTorusAxisTrivialization_add a c _) y g
      ((QuotientAddGroup.eq_zero_iff g).1 hg)) hF hbref
  have hL2 := chamberFunctional_prod_coverTwist_eq_quotRead (QuotientAddGroup.mk'_surjective _)
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M hτD
    (fun y ν ↦ diagTorusAxisGauged_linkEquiv y ν)
    (fun y g hg ↦ inv_mul_add_diagTorus hbD (diagTorusAxisTrivialization_add a c 0) y g
      ((QuotientAddGroup.eq_zero_iff g).1 hg)) hF'
    (fun κ y hy ↦ diagTorusAxisTrivialization_zero_eq_one_of_cell
      (K := fun μ ↦ 2 * N μ + 2) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) hO' hsite κ hy)
  have hT := chamberFunctional_prod_quotRead_obsTranslate
    (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
    (diagTorusBackground a (2 * a) c 1 1 1 * gaugeLinkField
      (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
      (diagTorusAxisGauge a c)) hr hF (-v)
  refine (Eq.trans_le (congrArg (fun z : ℂ ↦ ((‖z‖ : ℝ) : ℂ))
    (hL1.trans (hT.symm.trans hL2.symm))) base).trans_eq ?_
  exact Finset.prod_congr rfl fun κ _ ↦
    congrArg (· ^ (1 / ((∏ μ, (2 * N μ + 2) : ℕ) : ℂ))) (hRHS κ).symm

open Classical Matrix AffineSignedPerm LatticeGauge in
open scoped ComplexOrder in
/-- **The widths `h ≥ 2` of [QED3, eq:slab-chessboard-coordinate] at the source's objects, every
admissible offset** (QED3.tex 31a47c5 L2073–2077, proof L2080–2154; the case `h ≥ 2` of
`norm_chamberFunctional_diagTorus_source_le_prod_coordFold`, which has every width `h ≥ 1`): for
`D(a, 2a, c)` and `C(a, 4a, c) = ℤ³ ⧸ frameLattice coordFrame (a, 4a, c)`, `a = (2N₀ + 2)h`,
`4a = (2N₁ + 2)h`, `c = (2N₂ + 2)h`, `h ≥ 2`, the cells `eq:slab-cells` L2020–2023 at every
doubled offset `O`, `F κ ∈ 𝒜(Q_κ)`, ANY covering presentations with the source's characters `-1`,
`|Z_{D(a,2a,c)}[∏_κ G_κ]| ≤ ∏_κ Z_{C(a,4a,c)}[Fold_C G_κ]^{1/N}`, `N = ∏_μ (2N_μ + 2)`. The walls
of `x₁` at the site planes (`O₀` even) are
`norm_chamberFunctional_diagTorus_source_le_prod_coordFold_of_even`, at the link planes (`O₀`
odd) `norm_chamberFunctional_diagTorus_source_le_prod_coordFold_of_odd` (`Int.even_or_odd`). -/
theorem norm_chamberFunctional_diagTorus_source_le_prod_coordFold_of_two_le {a c : ℕ} [NeZero a]
    [NeZero c] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {r : ℝ} [Fact (0 < r)] {H : ℕ} (hH : 2 ≤ H) {N : Fin 3 → ℕ}
    (ha : (a : ℤ) = (2 * N 0 + 2) * H) (ha' : 4 * (a : ℤ) = (2 * N 1 + 2) * H)
    (hc : (c : ℤ) = (2 * N 2 + 2) * H) (O : Fin 3 → ℤ)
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
  rcases Int.even_or_odd (O 0) with hO | hO
  · exact norm_chamberFunctional_diagTorus_source_le_prod_coordFold_of_even hH ha ha' hc hO hF hw
      hρ M hτD hbD hτC hbC
  · exact norm_chamberFunctional_diagTorus_source_le_prod_coordFold_of_odd hH ha ha' hc hO hF hw
      hρ M hτD hbD hτC hbC

open Classical Matrix AffineSignedPerm LatticeGauge in
open scoped ComplexOrder in
/-- **[QED3, eq:slab-chessboard-coordinate] at the source's objects** (QED3.tex 31a47c5
L2073–2077, proof L2080–2154; the cells `eq:slab-cells` L2020–2023 of width `h ≥ 1` at EVERY
doubled offset `O`, `o_μ = O_μ/2 ∈ ½ℤ = Adm(x_μ)` L612–613; copies and `Fold_𝕋` L2025–2041; the
functional `eq:reg-functional` L776–797): for coordinate cells of width `h`, `a, c ∈ 2hℤ`,
`a, c ≥ 4` (`a = (2N₀ + 2)h`, `4a = (2N₁ + 2)h`, `c = (2N₂ + 2)h`,
`exists_coordTorus_cellCounts`), `D(a, 2a, c)` (periods `a e₋`, `2a e₊`, `c e₃`, characters `-1`)
and `C(a, 4a, c) = ℤ³ ⧸ frameLattice coordFrame (a, 4a, c)` (periods `a e₁`, `4a e₂`, `c e₃`,
characters `-1`), `F κ ∈ 𝒜(Q_κ)`, and

  `|Z_{D(a,2a,c)}[∏_κ G_κ]| ≤ ∏_κ Z_{C(a,4a,c)}[Fold_C G_κ]^{1/N}`,  `N = ∏_μ (2N_μ + 2)`,

for ANY covering presentations `(τD, bD)` of `D(a, 2a, c)` and `(τC, bC)` of `C(a, 4a, c)` with
the source's characters `-1` (`exists_diagTorusAxis_presentation`,
`exists_coordTorusQuot_presentation`), `G_κ` the source's character-twisted evaluation of `F κ`,
`Fold_C G_κ` the product of the source's evaluations of the source's copies `coordCellCopy`
(translations and reflections `Θ` in the cell walls); `γ_μ = diag(σ_μ, -σ_μ)` (L744), `r > 0`,
`w ≥ 0`, `|ρ| ≤ 1`, `M` arbitrary. The widths `h ≥ 2` are
`norm_chamberFunctional_diagTorus_source_le_prod_coordFold_of_two_le`. At `h = 1` the cells carry
no fermion site (`not_cube_subset_realCell_coordFrame_two`): both sides are read in reference
presentations (`chamberFunctional_prod_coverTwist_eq_quotRead`), `C(a, 4a, c)` is carried to
`∏ᵢ ℤ/mᵢ` along `cubicQuotientIsometry`
(`chamberFunctional_coordTorusQuot_coverTwist_fold_eq_chamberFold`) and the estimate is
`norm_chamberFunctional_diagTorus_width_one_le_prod_chamberFold` (CoordinateWidthOne). -/
theorem norm_chamberFunctional_diagTorus_source_le_prod_coordFold {a c : ℕ} [NeZero a]
    [NeZero c] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {r : ℝ} [Fact (0 < r)] {H : ℕ} (hH : 0 < H) {N : Fin 3 → ℕ}
    (ha : (a : ℤ) = (2 * N 0 + 2) * H) (ha' : 4 * (a : ℤ) = (2 * N 1 + 2) * H)
    (hc : (c : ℤ) = (2 * N 2 + 2) * H) (ha4 : 4 ≤ a) (hc4 : 4 ≤ c) (O : Fin 3 → ℤ)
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
  rcases Nat.lt_or_ge H 2 with hH2 | hH2
  · obtain rfl : H = 1 := by omega
    have hr : 0 < r := Fact.out
    simp only [Nat.cast_one, mul_one] at ha ha' hc
    have hSides : ∀ μ, ![a, 4 * a, c] μ = 2 * N μ + 2 := fun μ ↦ by
      fin_cases μ <;> simp <;> omega
    have hN : ∀ μ, 2 ≤ ![a, 4 * a, c] μ := fun μ ↦ by rw [hSides μ]; omega
    have _ : ∀ i, NeZero (![a, 4 * a, c] i) := fun i ↦ ⟨by rw [hSides i]; omega⟩
    let _ : LinearOrder (((∀ i, ZMod (![a, 4 * a, c] i)) × SignedPerm (Fin 3)) ×
      (Fin 2 ⊕ Fin 2)) := IsWellOrder.linearOrder WellOrderingRel
    have hSec : ∀ v, v ∈ planeSection (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) axisNormal ↔
        v ∈ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ) ∧ axisNormal ⬝ᵥ v = 0 :=
      fun _ ↦ mem_planeSection
    have hF1 : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
        (realCell coordFrame O 2 fun μ ↦ ((κ μ : ℕ) : ℤ)) := fun κ ↦ by simpa using hF κ
    have key := norm_chamberFunctional_diagTorus_width_one_le_prod_chamberFold ha4 hc4 hSec
      hSides O hF1 hw hρ M
    have hLHS := (chamberFunctional_prod_coverTwist_eq_quotRead
      (QuotientAddGroup.mk'_surjective _) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M hτD
      diagTorusAxisGauged_linkEquiv
      (fun v g hg ↦ inv_mul_add_diagTorus hbD (diagTorusAxisTrivialization_add a c 0) v g
        ((QuotientAddGroup.eq_zero_iff g).1 hg))
      hF1 (fun κ y hy ↦ (not_cube_subset_realCell_coordFrame_two O _ y hy).elim)).trans
      (chamberFunctional_mul_gaugeLinkField_prod_quotRead _ _ w ρ M _ (diagTorusAxisGauge a c)
        hF1 fun κ ↦ ⟨1, mul_one 1, fun x hx ↦ by
          rw [boxSites_realCell_coordFrame_eq_empty O _ (le_refl (2 : ℤ))] at hx
          exact (Set.notMem_empty x hx).elim⟩)
    have hRHS (κ : ∀ μ, Fin (2 * N μ + 2)) :=
      chamberFunctional_coordTorusQuot_coverTwist_fold_eq_chamberFold
        (ker_cubicProjHom_elongated a c) hr
        (fun μ ↦ (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg)
        (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) w ρ M hN O ((1 : ℕ) : ℤ) κ (hF κ) hτC
        hbC (fun κ' y hy ↦ (not_cube_subset_realCell_coordFrame_two O _ y
          (by simpa using hy)).elim)
    rw [hLHS, Finset.prod_congr rfl fun κ _ ↦
      congrArg (· ^ (1 / ((∏ μ, (2 * N μ + 2) : ℕ) : ℂ))) (hRHS κ)]
    exact key
  · exact norm_chamberFunctional_diagTorus_source_le_prod_coordFold_of_two_le hH2 ha ha' hc O hF
      hw hρ M hτD hbD hτC hbC

end AbelianGauge
