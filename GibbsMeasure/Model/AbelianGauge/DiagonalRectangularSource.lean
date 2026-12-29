/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalMinusSource
public import GibbsMeasure.Model.AbelianGauge.CoordinateSource

/-!
# The rectangular chessboard estimate of the diagonal frame at the source's objects

[QED3, eq:slab-chessboard-rectangular] (QED3.tex 31a47c5 L2047–2052): for a rectangular torus of
the diagonal frame, `D(a, b, 2m)` (periods `a e₋`, `b e₊`, `2m e₃`, characters `-1`; the frame
periods `p₁ = 2a`, `p₂ = 2b`, `p₃ = 2m` in `2hℤ` are `a = N₀ h`, `b = N₁ h`, `m = N₂ h`), carrying
the cells `eq:slab-cells` (L2020–2023), `|Z_𝕋[∏_κ G_κ]| ≤ ∏_κ Z_𝕋[Fold_𝕋 G_κ]^{1/N}`. The carrier
proves it for the unsigned `quotRead` evaluations on the translated seam background
`τ_{-u}^* τ_D` and the frame's wall copies
(`norm_chamberFunctional_diagTorus_translate_le_prod_cellMove_wallCopy_of_admissible`). This file
identifies both sides with the source's objects (RV37 F1):

* **The trivialization is `1` on the brick** (`diagTorusTrivialization_eq_one_of_rect`): the
  covering trivialization `diagTorusTrivialization a b m u` of `τ_{-u}^* τ_D`
  (`pullbackLinkField_translate_diagTorusBackground_linkEquiv`, characters
  `diagTorusTrivialization_add_diag`, `…_add_antidiag`, `…_add_axis`) is `1` on the fermion sites of
  every cell `0 ≤ κ_i < 2Nᵢ` at the offsets of the kinds `(site, oddMinus)` translated by `u`.
* **The two sides in any presentation** (`chamberFunctional_diagTorusRect_coverTwist_eq`,
  `chamberFunctional_diagTorusRect_coverTwist_fold_eq`): the source's `Z_𝕋[∏_κ G_κ]` and
  `Z_𝕋[Fold_𝕋 G_κ]` (the source's copies `diagTorusCellCopy`, words in `Θ` and translations) are the
  carrier's functionals (`chamberFunctional_prod_coverTwist_eq_quotRead`,
  `cellMove_diagTorusFrame_spec`).
* **The source statement** (`norm_chamberFunctional_diagTorusRect_source_le_prod_fold`,
  `…_of_offset`): every admissible offset (`O₀, O₁` even, any `O₂`), every width `h ≥ 1`, the full
  admissible class, `γ_μ = diag(σ_μ, -σ_μ)`, any covering presentation with the source's
  characters (`exists_diagTorusRect_presentation`), the printed exponent `1/N`, `N = ∏ᵢ 2Nᵢ`.

The coordinate-frame rectangular tori `C(a, b, c)` are CoordinateRectangularSource.

## References

* [QED3] the QED₃ manuscript of the paper host (`QED3/QED3.tex`, 31a47c5), L744, L776–797,
  L1506–1507, L2015–2052.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
  LatticeGauge

open MeasureTheory.GibbsMeasure (cellMove)

namespace AbelianGauge

/-- **The trivialization of `D(a, b, 2m)` is `1` on the cells of the brick**: on the fermion
sites of every cell `0 ≤ κᵢ < 2Nᵢ` of width `H` (`a = N₀ H`, `b = N₁ H`, `m = N₂ H`) at the
offsets of the kinds `(site, oddMinus)` translated by `u`, `diagTorusTrivialization a b m u = 1`. -/
theorem diagTorusTrivialization_eq_one_of_rect {a b m H : ℕ} {N : Fin 3 → ℕ}
    (ha : a = N 0 * H) (hb : b = N 1 * H) (hm : m = N 2 * H) {site oddMinus : Bool}
    {u O : Fin 3 → ℤ} (hO : ∀ i, O i =
      ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] i +
        2 * dotInt (diagFrame i) u)
    (κ : ∀ i, Fin (2 * N i)) {y : Fin 3 → ℤ}
    (hy : cube (intVec y) (1 / 2) ⊆
      realCell diagFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)) :
    diagTorusTrivialization a b m u y = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lt_of_cube_subset_realCell_diagFrame hy
  have hO0 : O 0 = (bif oddMinus then -2 else 0) + 2 * (u 0 - u 1) := by
    simpa [dotInt_diagFrame_zero] using hO 0
  have hO1 : O 1 = 2 * (u 0 + u 1) := by
    simpa [dotInt_diagFrame_one] using hO 1
  have hO2 : O 2 = (bif site then 0 else -1) + 2 * u 2 := by
    simpa [dotInt_diagFrame_two] using hO 2
  have hk0 : ((κ 0 : ℕ) : ℤ) + 1 ≤ 2 * N 0 := by have := (κ 0).isLt; omega
  have hk1 : ((κ 1 : ℕ) : ℤ) + 1 ≤ 2 * N 1 := by have := (κ 1).isLt; omega
  have hk2 : ((κ 2 : ℕ) : ℤ) + 1 ≤ 2 * N 2 := by have := (κ 2).isLt; omega
  have hH : (0 : ℤ) ≤ H := by positivity
  have hB0 : (2 * (H : ℤ)) * (((κ 0 : ℕ) : ℤ) + 1) ≤ 2 * (2 * a) := by
    rw [ha]; push_cast; nlinarith
  have hB1 : (2 * (H : ℤ)) * (((κ 1 : ℕ) : ℤ) + 1) ≤ 2 * (2 * b) := by
    rw [hb]; push_cast; nlinarith
  have hB2 : (2 * (H : ℤ)) * (((κ 2 : ℕ) : ℤ) + 1) ≤ 2 * (2 * m) := by
    rw [hm]; push_cast; nlinarith
  have hP0 : 0 ≤ (2 * (H : ℤ)) * ((κ 0 : ℕ) : ℤ) := by positivity
  have hP1 : 0 ≤ (2 * (H : ℤ)) * ((κ 1 : ℕ) : ℤ) := by positivity
  have hP2 : 0 ≤ (2 * (H : ℤ)) * ((κ 2 : ℕ) : ℤ) := by positivity
  have hc0 : (bif oddMinus then (-2 : ℤ) else 0) = -2 ∨
      (bif oddMinus then (-2 : ℤ) else 0) = 0 := by
    cases oddMinus <;> simp
  have hc2 : (bif site then (0 : ℤ) else -1) = 0 ∨ (bif site then (0 : ℤ) else -1) = -1 := by
    cases site <;> simp
  have e0 : ((y - u) 0 - (y - u) 1) / ((2 * a : ℕ) : ℤ) = 0 := by
    refine Int.ediv_eq_zero_of_lt ?_ ?_ <;> simp only [Pi.sub_apply] <;> push_cast <;>
      rcases hc0 with h | h <;> linarith
  have e1 : ((y - u) 0 + (y - u) 1) / ((2 * b : ℕ) : ℤ) = 0 := by
    refine Int.ediv_eq_zero_of_lt ?_ ?_ <;> simp only [Pi.sub_apply] <;> push_cast <;> linarith
  have e2 : (y - u) 2 / ((2 * m : ℕ) : ℤ) = 0 := by
    refine Int.ediv_eq_zero_of_lt ?_ ?_ <;> simp only [Pi.sub_apply] <;> push_cast <;>
      rcases hc2 with h | h <;> linarith
  rw [diagTorusTrivialization, e0, e1, e2, add_zero, add_zero, _root_.zpow_zero]

/-- **The covering presentations of `D(a, b, 2m)` exist** (witness of the presentation
hypotheses below): `τ_{-v}^* τ_D` with `diagTorusTrivialization a b m v`. -/
theorem exists_diagTorusRect_presentation {a b m : ℕ} [NeZero a] [NeZero b] [NeZero m]
    (v : Fin 3 → ℤ) :
    ∃ (τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)) (Fin 3) 1 →
        Circle) (β : (Fin 3 → ℤ) → Circle),
      (∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ))
        y, ν)) = (β y)⁻¹ * β (y + Pi.single ν 1)) ∧
      ∀ y, β (y + (a : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -β y ∧
        β (y + (b : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -β y ∧
        β (y + ((2 * m : ℕ) : ℤ) • Pi.single 2 1) = -β y :=
  ⟨_, _, pullbackLinkField_translate_diagTorusBackground_linkEquiv a b m v, fun y ↦
    ⟨diagTorusTrivialization_add_diag a b m v y, diagTorusTrivialization_add_antidiag a b m v y,
      diagTorusTrivialization_add_axis a b m v y⟩⟩

section RectSource

variable {a b m : ℕ} [NeZero a] [NeZero b] [NeZero m]
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)) ×
    SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]

open Classical in
/-- **The source's `Z_𝕋[∏_κ G_κ]` of `D(a, b, 2m)` is the carrier's functional on the translated
background** ([QED3] eq:reg-functional, QED3.tex 31a47c5 L776–797, at `𝕋 = D(a, b, 2m)`): for any
covering presentation `(τ, β)` with the source's characters and `F κ ∈ 𝒜(Q_κ)` (cells of width
`H`, `a = N₀ H`, `b = N₁ H`, `m = N₂ H`, offsets of the kinds `(site, oddMinus)` translated by
`u`), the functional of the source's evaluations is the carrier's `quotRead` functional on
`τ_{-u}^* τ_D` (`diagTorusTrivialization_eq_one_of_rect`,
`chamberFunctional_prod_coverTwist_eq_quotRead`). -/
theorem chamberFunctional_diagTorusRect_coverTwist_eq {H : ℕ} {N : Fin 3 → ℕ}
    (ha : a = N 0 * H) (hb : b = N 1 * H) (hm : m = N 2 * H) {r : ℝ}
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (w : Fin 4 → ℝ) (ρ M : ℝ)
    {site oddMinus : Bool} {u O : Fin 3 → ℤ} (hO : ∀ i, O i =
      ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] i +
        2 * dotInt (diagFrame i) u)
    {F : (∀ i, Fin (2 * N i)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)))
    {τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)) (Fin 3) 1 →
      Circle} {β : (Fin 3 → ℤ) → Circle}
    (hτ : ∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
      ((2 * m : ℕ) : ℤ)) y, ν)) = (β y)⁻¹ * β (y + Pi.single ν 1))
    (hβ : ∀ y, β (y + (a : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -β y ∧
      β (y + (b : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -β y ∧
      β (y + ((2 * m : ℕ) : ℤ) • Pi.single 2 1) = -β y) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ))) γ w ρ M
        τ r (fun q ↦ ((∏ κ, ⟨coverTwist (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
          ((2 * m : ℕ) : ℤ))) β (liftRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
            ((2 * m : ℕ) : ℤ))) (F κ) q),
          coverTwist_mem_even _ β (apply_mem_even_of_mem_admissible (hF κ) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) =
      chamberFunctional (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ))) γ w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ))
            (Pi.single μ 1))
          (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)) (-u)))
          (diagTorusBackground a b (2 * m) 1 1 1)) r
        (fun q ↦ ((∏ κ, ⟨quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
          ((2 * m : ℕ) : ℤ))) r (F κ) q, quotRead_mem_even (hF κ) _ q⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) :=
  chamberFunctional_prod_coverTwist_eq_quotRead (QuotientAddGroup.mk'_surjective _) γ w ρ M hτ
    (pullbackLinkField_translate_diagTorusBackground_linkEquiv a b m u)
    (fun v g hg ↦ inv_mul_add_diagTorus hβ (fun z ↦ ⟨diagTorusTrivialization_add_diag a b m u z,
      diagTorusTrivialization_add_antidiag a b m u z, diagTorusTrivialization_add_axis a b m u z⟩)
      v g ((QuotientAddGroup.eq_zero_iff g).1 hg))
    hF (fun κ _ hy ↦ diagTorusTrivialization_eq_one_of_rect ha hb hm hO κ hy)

open Classical in
/-- **The source's `Z_𝕋[Fold_𝕋 G_κ]` of `D(a, b, 2m)` is the carrier's fold of the frame**
([QED3] `eq:slab-chessboard-norm`, QED3.tex 31a47c5 L2036–2041, at `𝕋 = D(a, b, 2m)`): for any
covering presentation `(τ, β)` with the source's characters, the functional of the product over
the cells `κ'` of the source's evaluations of the source's copies `G^{[κ']}` of `F κ ∈ 𝒜(Q_κ)`
(`diagTorusCellCopy`, the frame translated by `u`) is the carrier's functional of the fold of the
frame's wall copies on `τ_{-u}^* τ_D` (`cellMove_diagTorusFrame_spec`,
`diagTorusTrivialization_eq_one_of_rect`, `chamberFunctional_prod_coverTwist_eq_quotRead`). -/
theorem chamberFunctional_diagTorusRect_coverTwist_fold_eq {H : ℕ} {N : Fin 3 → ℕ}
    (ha : a = N 0 * H) (hb : b = N 1 * H) (hm : m = N 2 * H) {r : ℝ} [Fact (0 < r)]
    (w : Fin 4 → ℝ) (ρ M : ℝ) {site oddMinus : Bool} {u O : Fin 3 → ℤ} (hO : ∀ i, O i =
      ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] i +
        2 * dotInt (diagFrame i) u)
    {F : (∀ i, Fin (2 * N i)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)))
    {τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)) (Fin 3) 1 →
      Circle} {β : (Fin 3 → ℤ) → Circle}
    (hτ : ∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
      ((2 * m : ℕ) : ℤ)) y, ν)) = (β y)⁻¹ * β (y + Pi.single ν 1))
    (hβ : ∀ y, β (y + (a : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -β y ∧
      β (y + (b : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -β y ∧
      β (y + ((2 * m : ℕ) : ℤ) • Pi.single 2 1) = -β y) (κ : ∀ i, Fin (2 * N i)) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
        (fun q ↦ ((∏ κ' : ∀ i, Fin (2 * N i), ⟨coverTwist (QuotientAddGroup.mk'
          (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ))) β
          (liftRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)))
            (diagTorusCellCopy H site oddMinus u (fun i ↦ ((κ i : ℕ) : ℤ))
              (fun i ↦ ((κ' i : ℕ) : ℤ)) (F κ)) q),
          coverTwist_mem_even _ β (apply_mem_even_of_mem_admissible
            (diagTorusCellCopy_mem_admissible r u hO _ _ (hF κ)) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) =
      chamberFunctional (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ))
            (Pi.single μ 1))
          (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)) (-u)))
          (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ))
              (-u))).symm (MeasureTheory.GibbsMeasure.wallCopy
              (diagTorusFrameReflectOf a b m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
                (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus c)
              (diagTorusFrameReflectOne a b m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
                (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus
                ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
              ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
              (shiftAut (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)) (-u))
                x))) κ
            (fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
              ((2 * m : ℕ) : ℤ))) r (F κ) q, quotRead_mem_even (hF κ) _ q⟩) κ') q : _)) := by
  have hr : r ≠ 0 := (Fact.out : 0 < r).ne'
  rw [chamberFunctional_prod_coverTwist_eq_quotRead (QuotientAddGroup.mk'_surjective _) _ w ρ M hτ
    (pullbackLinkField_translate_diagTorusBackground_linkEquiv a b m u)
    (fun v g hg ↦ inv_mul_add_diagTorus hβ (fun z ↦ ⟨diagTorusTrivialization_add_diag a b m u z,
      diagTorusTrivialization_add_antidiag a b m u z, diagTorusTrivialization_add_axis a b m u z⟩)
      v g ((QuotientAddGroup.eq_zero_iff g).1 hg))
    (fun κ' ↦ diagTorusCellCopy_mem_admissible r u hO _ _ (hF κ))
    (fun κ' _ hy ↦ diagTorusTrivialization_eq_one_of_rect ha hb hm hO κ' hy)]
  congr 1
  funext q
  rw [Finset.prod_apply]
  congr 1
  refine Finset.prod_congr rfl fun κ' _ ↦ Subtype.ext ?_
  exact ((cellMove_diagTorusFrame_spec r hr u hO κ κ' (hF κ) (fun _ ↦ rfl)).2 q).symm

open Classical in
open scoped ComplexOrder in
/-- **[QED3, eq:slab-chessboard-rectangular] on the rectangular tori `D(a, b, 2m)` of the
diagonal frame** (QED3.tex 31a47c5 L2047–2052, rectangular tori L2032–2035, cells `eq:slab-cells`
L2020–2023, copies and `Fold_𝕋` L2025–2041, the functional `eq:reg-functional` L776–797), for the
cells of the kinds `(site, oddMinus)` translated by `u` (every admissible offset,
`norm_chamberFunctional_diagTorusRect_source_le_prod_fold_of_offset`): `a = N₀ H`, `b = N₁ H`,
`m = N₂ H` (the frame periods `2a, 2b, 2m ∈ 2Hℤ`), `F κ ∈ 𝒜(Q_κ)`, and

  `|Z_𝕋[∏_κ G_κ]| ≤ ∏_κ Z_𝕋[Fold_𝕋 G_κ]^{1/N}`,  `N = ∏ᵢ 2Nᵢ`,

for ANY covering presentation `(τ, β)` of `𝕋 = D(a, b, 2m)` with the source's characters `-1`
(`exists_diagTorusRect_presentation`), `G_κ` the source's evaluation of `F κ` and `Fold_𝕋 G_κ` the
product of the source's evaluations of the source's copies `diagTorusCellCopy` (words in `Θ` and
translations, L2025–2030); `γ_μ = diag(σ_μ, -σ_μ)` (L744); `r > 0`, `w ≥ 0`, `|ρ| ≤ 1`, `M`
arbitrary. The carrier statement is
`norm_chamberFunctional_diagTorus_translate_le_prod_cellMove_wallCopy_of_admissible`. -/
theorem norm_chamberFunctional_diagTorusRect_source_le_prod_fold
    {H : ℕ} {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (ha : a = N 0 * H) (hb : b = N 1 * H)
    (hm : m = N 2 * H) {r : ℝ} [Fact (0 < r)] {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) (M : ℝ) (site oddMinus : Bool) (u : Fin 3 → ℤ) {O : Fin 3 → ℤ}
    (hO : ∀ i, O i = ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] i +
      2 * dotInt (diagFrame i) u)
    {F : (∀ i, Fin (2 * N i)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)))
    {τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)) (Fin 3) 1 →
      Circle} {β : (Fin 3 → ℤ) → Circle}
    (hτ : ∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
      ((2 * m : ℕ) : ℤ)) y, ν)) = (β y)⁻¹ * β (y + Pi.single ν 1))
    (hβ : ∀ y, β (y + (a : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -β y ∧
      β (y + (b : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -β y ∧
      β (y + ((2 * m : ℕ) : ℤ) • Pi.single 2 1) = -β y) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
        (fun q ↦ ((∏ κ, ⟨coverTwist (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
          ((2 * m : ℕ) : ℤ))) β (liftRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
            ((2 * m : ℕ) : ℤ))) (F κ) q),
          coverTwist_mem_even _ β (apply_mem_even_of_mem_admissible (hF κ) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _))‖ : ℝ) : ℂ) ≤
      ∏ κ : ∀ i, Fin (2 * N i), chamberFunctional (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
        ((2 * m : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
        (fun q ↦ ((∏ κ' : ∀ i, Fin (2 * N i), ⟨coverTwist (QuotientAddGroup.mk'
          (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ))) β
          (liftRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)))
            (diagTorusCellCopy H site oddMinus u (fun i ↦ ((κ i : ℕ) : ℤ))
              (fun i ↦ ((κ' i : ℕ) : ℤ)) (F κ)) q),
          coverTwist_mem_even _ β (apply_mem_even_of_mem_admissible
            (diagTorusCellCopy_mem_admissible r u hO _ _ (hF κ)) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) ^
          (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)) := by
  have hr : 0 < r := Fact.out
  have key := norm_chamberFunctional_diagTorus_translate_le_prod_cellMove_wallCopy_of_admissible
    a b m N r isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) ha hb
    hm hw hρ M hr u hO hF
    (fun κ q ↦ ⟨quotRead _ r (F κ) q, quotRead_mem_even (hF κ) _ q⟩) (fun _ _ ↦ rfl)
  rw [chamberFunctional_diagTorusRect_coverTwist_eq ha hb hm _ w ρ M hO hF hτ hβ,
    Finset.prod_congr rfl fun κ _ ↦ congrArg (· ^ (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)))
      (chamberFunctional_diagTorusRect_coverTwist_fold_eq ha hb hm w ρ M hO hF hτ hβ κ)]
  convert key using 4
  funext q
  simp only [Finset.prod_apply]

open Classical in
open scoped ComplexOrder in
/-- **[QED3, eq:slab-chessboard-rectangular] on `D(a, b, 2m)` at every admissible diagonal
offset** (QED3.tex 31a47c5 L2047–2052): the doubled offsets `O` with `O₀ = 2o₋`, `O₁ = 2o₊` even
and any `O₂ = 2o₃` (`o₋, o₊ ∈ ℤ`, `o₃ ∈ ½ℤ`, L612–613) are those of the kinds `(site, oddMinus)`
translated by `u` (`exists_diagFrame_offset_eq`), and for them
`norm_chamberFunctional_diagTorusRect_source_le_prod_fold` holds. -/
theorem norm_chamberFunctional_diagTorusRect_source_le_prod_fold_of_offset
    {H : ℕ} {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (ha : a = N 0 * H) (hb : b = N 1 * H)
    (hm : m = N 2 * H) {r : ℝ} [Fact (0 < r)] {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) (M : ℝ) {O : Fin 3 → ℤ} (hO₀ : Even (O 0)) (hO₁ : Even (O 1))
    {F : (∀ i, Fin (2 * N i)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)))
    {τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)) (Fin 3) 1 →
      Circle} {β : (Fin 3 → ℤ) → Circle}
    (hτ : ∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
      ((2 * m : ℕ) : ℤ)) y, ν)) = (β y)⁻¹ * β (y + Pi.single ν 1))
    (hβ : ∀ y, β (y + (a : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -β y ∧
      β (y + (b : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -β y ∧
      β (y + ((2 * m : ℕ) : ℤ) • Pi.single 2 1) = -β y) :
    ∃ (site oddMinus : Bool) (u : Fin 3 → ℤ) (hO : ∀ i, O i =
      ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] i +
        2 * dotInt (diagFrame i) u),
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
        (fun q ↦ ((∏ κ, ⟨coverTwist (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
          ((2 * m : ℕ) : ℤ))) β (liftRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
            ((2 * m : ℕ) : ℤ))) (F κ) q),
          coverTwist_mem_even _ β (apply_mem_even_of_mem_admissible (hF κ) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _))‖ : ℝ) : ℂ) ≤
      ∏ κ : ∀ i, Fin (2 * N i), chamberFunctional (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
        ((2 * m : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
        (fun q ↦ ((∏ κ' : ∀ i, Fin (2 * N i), ⟨coverTwist (QuotientAddGroup.mk'
          (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ))) β
          (liftRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)))
            (diagTorusCellCopy H site oddMinus u (fun i ↦ ((κ i : ℕ) : ℤ))
              (fun i ↦ ((κ' i : ℕ) : ℤ)) (F κ)) q),
          coverTwist_mem_even _ β (apply_mem_even_of_mem_admissible
            (diagTorusCellCopy_mem_admissible r u hO _ _ (hF κ)) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) ^
          (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)) := by
  obtain ⟨site, oddMinus, u, hO⟩ := exists_diagFrame_offset_eq hO₀ hO₁
  exact ⟨site, oddMinus, u, hO, norm_chamberFunctional_diagTorusRect_source_le_prod_fold ha hb hm
    hw hρ M site oddMinus u hO hF hτ hβ⟩

end RectSource

end AbelianGauge
