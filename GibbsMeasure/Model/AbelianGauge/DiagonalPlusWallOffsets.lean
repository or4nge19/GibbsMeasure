/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalPlusWallLayers
public import GibbsMeasure.Model.AbelianGauge.DiagonalTorusWallOffsets

/-!
# `eq:slab-chessboard-diagonal` at `D'(n/2, n, n)` at the translated offsets

[QED3] `eq:slab-chessboard-diagonal` at `𝕋 = D'(n/2, n, n)` (QED3.tex 31a47c5 L2068–2072) is
proved in DiagonalPlusWallLayers at the offsets `o = (o₋, 1, o₃)` of the cells (`eq:slab-cells`,
L2018–2023), `o₋ = -1` or (`oddMinus`) `0`, `o₃ = -1/2` or (`site`) `0`. This file moves the
offsets. The translation by `u ∈ ℤ³`
carries the cells of the offsets `o + ℓ(u)` to those of `o` and the source's class to the source's
class (`obsTranslate_mem_admissible`, `image_add_realCell_offset`); the functional is translation
covariant, `Z_τ[T_a Y] = Z_{τ_a^* τ}[Y]` (`chamberFunctional_shiftAut`), so the estimate holds on
the translated backgrounds `τ_{-u}^* τ_{D'}` (left) and `τ_{-u-e}^* τ_D` (right), `e = e₁` or
(`oddMinus`) `e = e₀`, with the copies
conjugated by the translation (`cellMove_conj_map`). These backgrounds have the characters of
`D'` and of `D`. Moving the offset of `ℓ₋` by one width `h` gives the same cells with the indices
moved by one (`realCell_add_single`). The cell leaving the brick is brought back by the period
`(n/2) e₋` of `D'` (`quotRead_obsTranslate_of_eq_zero`). With `oddMinus` (`o₋ + o₊` odd) every
admissible offset is reached (`exists_diagFrame_prime_offset_eq`).

* `MeasureTheory.GibbsMeasure.map_cellMove_conj`, `MeasureTheory.GibbsMeasure.cellMove_conj_map`:
  the moves conjugated by an automorphism.
* `AbelianGauge.image_add_realCell_offset`: a translated open cell is the open cell of the
  translated offsets.
* `AbelianGauge.chamberFunctional_translate_shiftAut_eq`: translation covariance on translated
  backgrounds.
* `norm_chamberFunctional_diagTorusPrime_translate_le_prod_wallCopy`: reduction of [QED3,
  eq:slab-chessboard-diagonal] at `D'(n/2, n, n)` (owed identification F1 below) for the offsets
  `o = (o₋ + u₀ - u₁, 1 + u₀ + u₁, o₃ + u₂)`, `o₋ = -1` or (`oddMinus`) `0`, `o₃ = -1/2` or
  (`site`) `0`.
* `norm_chamberFunctional_diagTorusPrime_translate_le_wallCopy_shift`: the same with `o₋`
  moved by `h`.
* `norm_chamberFunctional_diagTorusPrime_le_prod_wallCopy_of_admissible_offset`: reduction of
  [QED3, eq:slab-chessboard-diagonal] at `D'(n/2, n, n)` at EVERY admissible offset
  (`o₋, o₊ ∈ ℤ`, `o₃ ∈ ½ ℤ`), every `h ≥ 1`, the source's class; NOT the source statement: both
  sides read the cover observables by the unsigned `quotRead` on translated periodic
  backgrounds; the identification with the source's character-twisted evaluation
  (QED3.tex 31a47c5 L776–797, L1506–1507) and copies (L2025–2040) is proved in
  `DiagonalMinusSource` (RV37 F1), whose
  `norm_chamberFunctional_diagTorusPrime_source_le_prod_fold_of_offset` is the source statement.
  The cubic companion is in `DiagonalMinusChessboard`; Divergences LP1-GRASSMANN-SLAB.

## References

* [QED3] QED3.tex 31a47c5, §4.3, admissible positions `eq:reg-mirrors` (L605–614),
  `eq:slab-admissible-product` (L1552–1565), `eq:slab-cells` (L2018–2030), `eq:slab-chessboard-norm`
  (L2036–2044), `thm:slab-chessboard` (L2045–2072).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Finset Matrix CubicalCochain CubicalCell ExteriorAlgebra
  AffineSignedPerm RandomField LatticeGauge

namespace MeasureTheory.GibbsMeasure

/-- **A move conjugated by an automorphism**: `S (cellMove (S⁻¹ θ S) κ₀ g κ) =
cellMove θ κ₀ (S g) κ`. -/
theorem map_cellMove_conj {d : ℕ} {N : Fin d → ℕ} {A : Type*} [Mul A]
    (θ : (a : Fin d) → Fin (N a) → Fin (N a) → A → A) (S : A ≃* A) (κ₀ κ : ∀ a, Fin (N a))
    (g : A) :
    S (cellMove (fun c j i x ↦ S.symm (θ c j i (S x))) κ₀ g κ) = cellMove θ κ₀ (S g) κ := by
  rw [cellMove, cellMove, Fin.foldl_eq_finRange_foldl, Fin.foldl_eq_finRange_foldl]
  exact (List.foldl_hom _ fun _ _ ↦ (MulEquiv.apply_symm_apply _ _).symm).symm

/-- **Moves conjugated by two automorphisms differing by `T`**: if `S' ∘ T = S`, then
`cellMove (S'⁻¹ θ S') κ₀ (T g) κ = T (cellMove (S⁻¹ θ S) κ₀ g κ)`. -/
theorem cellMove_conj_map {d : ℕ} {N : Fin d → ℕ} {A : Type*} [Mul A]
    (θ : (a : Fin d) → Fin (N a) → Fin (N a) → A → A) {S S' T : A ≃* A}
    (hT : ∀ x, S' (T x) = S x) (κ₀ κ : ∀ a, Fin (N a)) (g : A) :
    cellMove (fun c j i x ↦ S'.symm (θ c j i (S' x))) κ₀ (T g) κ =
      T (cellMove (fun c j i x ↦ S.symm (θ c j i (S x))) κ₀ g κ) := by
  refine S'.injective ?_
  rw [map_cellMove_conj, hT, hT, map_cellMove_conj]

end MeasureTheory.GibbsMeasure

namespace AbelianGauge

/-! ### Translated cells and translated backgrounds -/

section Translate

/-- **A translated open cell is the open cell of the translated offsets**:
`Q_κ(A) + v = Q_κ(A')`, `A' = A + 2 n(v)`, for every frame `n` (the doubled offsets move by twice
the heights of `v`). -/
theorem image_add_realCell_offset {α ι : Type*} [Fintype ι] (fr : α → ι → ℤ) {A A' : α → ℤ}
    (W : ℤ) (κ : α → ℤ) {v : ι → ℤ} (hA : ∀ a, A' a = A a + 2 * dotInt (fr a) v) :
    (· + intVec v) '' realCell fr A W κ = realCell fr A' W κ := by
  ext x
  rw [Set.image_add_right, Set.mem_preimage]
  refine forall_congr' fun i ↦ ?_
  have e : realDot (fr i) (x + -intVec v) = realDot (fr i) x - dotInt (fr i) v := by
    rw [realDot_add, ← intVec_neg, realDot_intVec]
    simp only [dotInt, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    push_cast
    ring
  rw [e, hA i]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} [Fintype ((Fin (n + 1) → ℤ) ⧸ Γ)]
  [DecidableEq ((Fin (n + 1) → ℤ) ⧸ Γ)] {s : Type*} [Fintype s] [DecidableEq s]
  [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)] {r : ℝ}

/-- **Translation covariance on translated backgrounds**: for `a + b = c`,
`Z_{τ_b^* τ}[T_a Y] = Z_{τ_c^* τ}[Y]` (`chamberFunctional_shiftAut`,
`pullbackLinkField_translate_add`). -/
theorem chamberFunctional_translate_shiftAut_eq (hr : 0 < r) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (τ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle)
    {a b c : (Fin (n + 1) → ℤ) ⧸ Γ} (habc : a + b = c)
    (Y : ConfigEven s (QuotientAddGroup.mk' Γ) r) :
    chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (pullbackLinkField
        (LatticeIsometry.translate (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) b) τ) r
        (fun q ↦ (shiftAut a Y q : ExteriorAlgebra ℂ _)) =
      chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (pullbackLinkField
        (LatticeIsometry.translate (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) c) τ) r
        (fun q ↦ (Y q : ExteriorAlgebra ℂ _)) := by
  rw [chamberFunctional_shiftAut γ w ρ M _ hr a Y, ← pullbackLinkField_translate_add, habc]

open MeasureTheory.GibbsMeasure (cellMove) in
/-- **The folds of a translate on translated backgrounds**: for `a + b = e` and `S' + a = S`, the
moves `θ` conjugated by `T_{S'}` and by `T_S` give
`Z_{τ_b^* τ}[∏_κ' (T_{S'}⁻¹ θ T_{S'})-move of T_a Y] = Z_{τ_e^* τ}[∏_κ' (T_S⁻¹ θ T_S)-move of Y]`
(`cellMove_conj_map`, `chamberFunctional_translate_shiftAut_eq`). -/
theorem chamberFunctional_translate_prod_cellMove_conj (hr : 0 < r)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (τ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle) {d : ℕ} {N : Fin d → ℕ}
    (θ : (c : Fin d) → Fin (N c) → Fin (N c) → ConfigEven s (QuotientAddGroup.mk' Γ) r →
      ConfigEven s (QuotientAddGroup.mk' Γ) r)
    {a b e S S' : (Fin (n + 1) → ℤ) ⧸ Γ} (habe : a + b = e) (hS : S' + a = S)
    (κ : ∀ i, Fin (N i)) {Y Y' : ConfigEven s (QuotientAddGroup.mk' Γ) r} (hY : shiftAut a Y = Y') :
    chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (pullbackLinkField
        (LatticeIsometry.translate (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) b) τ) r
        (fun q ↦ ((∏ κ', cellMove (fun c j i x ↦ (shiftAut S').symm (θ c j i (shiftAut S' x)))
          κ Y' κ') q : ExteriorAlgebra ℂ _)) =
      chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (pullbackLinkField
        (LatticeIsometry.translate (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) e) τ) r
        (fun q ↦ ((∏ κ', cellMove (fun c j i x ↦ (shiftAut S).symm (θ c j i (shiftAut S x)))
          κ Y κ') q : ExteriorAlgebra ℂ _)) := by
  subst hY
  have hT : shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' Γ) S' * shiftAut a =
      shiftAut S := by
    rw [shiftAut_mul, hS]
  have hprod : ∏ κ', cellMove (fun c j i x ↦ (shiftAut S').symm (θ c j i (shiftAut S' x))) κ
      (shiftAut a Y) κ' = shiftAut a (∏ κ', cellMove (fun c j i x ↦
        (shiftAut S).symm (θ c j i (shiftAut S x))) κ Y κ') := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun κ' _ ↦ MeasureTheory.GibbsMeasure.cellMove_conj_map θ
      (S := shiftAut S) (S' := shiftAut S') (T := shiftAut a)
      (fun x ↦ (MulAut.mul_apply _ _ _ x).symm.trans (DFunLike.congr_fun hT x)) κ κ' Y
  rw [hprod, chamberFunctional_translate_shiftAut_eq hr γ w ρ M τ habe]

end Translate

/-! ### The background of `D'(a, b, c)` under translations -/

section PrimeShiftGauge

variable (a b c : ℕ)

/-- **Every translation moves the background of `D'(a, b, c)` by a gauge**: for the characters
`χ(a e₋) = χ(c e₃) = -1`, `χ(b e₊) = +1` (seam exponents `1, 0, 1`), `τ_u^* τ_{D'} = τ_{D'} · dg`,
`g` the product of the gauges `-1` on the levels of `ℓ₋ (mod 2a)` and of `x₂ (mod c)` that the
translation by `u` carries across the two seams (the `D'` case of
`pullbackLinkField_translate_diagTorusBackground_eq`). The translated background has the characters
of `D'`. -/
theorem pullbackLinkField_translate_diagTorusBackground_prime_eq [NeZero a] [NeZero c]
    (u : Fin 3 → ℤ) :
    pullbackLinkField (p := QuotientAddGroup.mk' (diagTorus a b c))
        (p' := QuotientAddGroup.mk' (diagTorus a b c))
        (LatticeIsometry.translate _ (QuotientAddGroup.mk' (diagTorus a b c) u))
        (diagTorusBackground a b c 1 0 1) =
      diagTorusBackground a b c 1 0 1 * gaugeLinkField (QuotientAddGroup.mk' (diagTorus a b c))
        (diagLevelGauge (dvd_sub_of_mem_diagTorus a b c)
          (fun z ↦ if 2 * a ≤ z.val + ((u 0 - u 1 : ℤ) : ZMod (2 * a)).val then -1 else 1) *
        fun x ↦ if c ≤ (axisCoord 2 (dvd_two_of_mem_diagTorus a b c) x).val +
          ((u 2 : ℤ) : ZMod c).val then -1 else 1) := by
  simp only [diagTorusBackground, zpow_one, zpow_zero, mul_one]
  rw [pullbackLinkField_mul, pullbackLinkField_translate_diagCoordSeam_eq _ (by decide) u,
    pullbackLinkField_translate_axisCoordSeam_eq _ u, gaugeLinkField_mul]
  ac_rfl

/-- **Translation covariance of the functional of `D'(a, b, c)`**: `Z_{D'}[T_u Y] = Z_{D'}[g Y]`
with the gauge `g` of `pullbackLinkField_translate_diagTorusBackground_prime_eq`
(`chamberFunctional_shiftAut_eq_gaugeAut`). -/
theorem chamberFunctional_diagTorusPrime_shiftAut_eq_gaugeAut [NeZero a] [NeZero c]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b c)] [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus a b c)]
    {s : Type*} [Fintype s] [DecidableEq s]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b c) × SignedPerm (Fin 3)) × s)] {r : ℝ}
    (hr : 0 < r) (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ M : ℝ) (u : Fin 3 → ℤ)
    (Y : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b c)) r) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus a b c)) γ w ρ M
        (diagTorusBackground a b c 1 0 1) r
        (fun q ↦ (shiftAut (QuotientAddGroup.mk' (diagTorus a b c) u) Y q : ExteriorAlgebra ℂ _)) =
      chamberFunctional (QuotientAddGroup.mk' (diagTorus a b c)) γ w ρ M
        (diagTorusBackground a b c 1 0 1) r
        (fun q ↦ (gaugeAut s (QuotientAddGroup.mk' (diagTorus a b c)) r
          (diagLevelGauge (dvd_sub_of_mem_diagTorus a b c)
            (fun z ↦ if 2 * a ≤ z.val + ((u 0 - u 1 : ℤ) : ZMod (2 * a)).val then -1 else 1) *
          fun x ↦ if c ≤ (axisCoord 2 (dvd_two_of_mem_diagTorus a b c) x).val +
            ((u 2 : ℤ) : ZMod c).val then -1 else 1) Y q : ExteriorAlgebra ℂ _)) :=
  chamberFunctional_shiftAut_eq_gaugeAut γ w ρ M hr
    (pullbackLinkField_translate_diagTorusBackground_prime_eq a b c u) Y

end PrimeShiftGauge

/-! ### `eq:slab-chessboard-diagonal` at `D'(n/2, n, n)` at the translated offsets -/

section PrimeOffsets

variable {site oddMinus : Bool}

open MeasureTheory.GibbsMeasure (cellMove)
open Matrix (fromBlocks fromBlocks_neg_anticomm pauli pauli_mul_add_pauli_mul)

open Classical in
open scoped ComplexOrder in
/-- **[QED3, eq:slab-chessboard-diagonal] at `𝕋 = D'(n/2, n, n)` for integrands given on the
torus** (QED3.tex 31a47c5 L2068–2072):
`norm_chamberFunctional_diagTorusPrime_le_prod_wallCopy_of_pos` for even insertions `G_κ` with
`G_κ = ι F_κ`, `F_κ ∈ 𝒜(Q_κ)`, the cells of the offsets `o = (o₋, 1, o₃)`, `o₋ = -1` or
(`oddMinus`) `0`, `o₃ = -1/2` or (`site`) `0`; the right side is the product of the seminorms
`Z_D[Fold G_κ]^{1/N}` of the folds of `G_κ` itself. NOT the source statement in the cells (four
offsets; every admissible offset:
`norm_chamberFunctional_diagTorusPrime_le_prod_wallCopy_of_admissible_offset`). The cubic
companion is in `DiagonalMinusChessboard`; Divergences LP1-GRASSMANN-SLAB. -/
theorem norm_chamberFunctional_diagTorusPrime_le_prod_cellMove_wallCopy {m H k : ℕ} (hH : 0 < H)
    (hm : m = (k + 1) * H) (hm1 : 1 < m) [NeZero m]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))] (r : ℝ)
    [Fact (0 < r)]
    [LinearOrder ((PlaneCylinder (planeSection (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) diagPlusNormal) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ)
    {F : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] (2 * (H : ℤ))
          fun μ ↦ ((κ μ : ℕ) : ℤ)))
    (G : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) → ConfigEven (Fin 2 ⊕ Fin 2)
      (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ c, (G κ c : ExteriorAlgebra ℂ _) = quotRead (QuotientAddGroup.mk'
      (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r (F κ) c) :
    ((‖chamberFunctional (QuotientAddGroup.mk'
          (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (diagTorusBackground m (2 * m) (2 * m) 1 0 1) r (fun q ↦ ((∏ κ, G κ) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (QuotientAddGroup.mk'
            (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
              (-(bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))))
            (diagTorusBackground m (2 * m) (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ))
                  (-(bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
              (diagTorusFrameReflectOf m (2 * m) m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
                (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus c)
              (diagTorusFrameReflectOne m (2 * m) m (Fin 2 ⊕ Fin 2) r
                isHermitian_fromBlocks_pauli
                    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus
                ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
              ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
              (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                ((2 * m : ℕ) : ℤ))
                    (-(bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))) x))) κ
                        (G κ) κ') q : _)) ^
          (1 / ((∏ i, (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 2) : ℕ) : ℂ)) := by
  obtain rfl : G = fun κ c ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ)
      ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r (F κ) c, quotRead_mem_even (hF κ) _ _⟩ :=
    funext fun κ ↦ funext fun c ↦ Subtype.ext (hG κ c)
  have key := norm_chamberFunctional_diagTorusPrime_le_prod_wallCopy_of_pos
      (site := site) (oddMinus := oddMinus) hH hm hm1 r hw hρ M hF
  refine Eq.trans_le ?_ key
  simp only [Finset.prod_apply]

open Classical in
open scoped ComplexOrder in
/-- **[QED3, eq:slab-chessboard-diagonal] at `𝕋 = D'(n/2, n, n)` at the offsets moved by a lattice
vector** (QED3.tex 31a47c5 L2068–2072, the cells `eq:slab-cells` L2018–2023 at the admissible
offsets of `eq:reg-mirrors` L605–614): for `n = 2m ∈ 2hℤ`, `m = (k + 1) h ≥ 2`, `u ∈ ℤ³`, the
open cells `Q_κ` of the diagonal frame with the offsets `o = (o₋ + u₀ - u₁, 1 + u₀ + u₁, o₃ + u₂)`,
`o₋ = -1` or (`oddMinus`) `0`, `o₃ = -1/2` or (`site`) `0` (doubled `O = (2o₋, 2, 2o₃) + 2ℓ(u)`)
and width `h`,
the brick `0 ≤ κ₁ < n/h`, `0 ≤ κ₂ < 2n/h`, `0 ≤ κ₃ < n/h` (L2066–2067), and `G_κ = ι F_κ`,
`F_κ ∈ 𝒜(Q_κ)`,

  `|Z_{D'(n/2, n, n)}[∏_κ G_κ]| ≤ ∏_κ ‖G_κ‖_{D(n/2, n, n)}`,

the left side on the background `τ_{-u}^* τ_{D'}` (the characters of `D'`:
`pullbackLinkField_translate_diagTorusBackground_prime_eq`), the seminorms on `τ_{-u-e}^* τ_D`,
`e = e₁` or (`oddMinus`) `e₀`, with the source's copies conjugated by the translation. Proof:
`T_{-u}` carries `𝒜(Q_κ)` to the class of the cells of `(2o₋, 2, 2o₃)`
(`obsTranslate_mem_admissible`,
`image_add_realCell_offset`, `quotRead_obsTranslate`);
`norm_chamberFunctional_diagTorusPrime_le_prod_cellMove_wallCopy` there, translation covariance on
both sides (`chamberFunctional_translate_shiftAut_eq`,
`chamberFunctional_translate_prod_cellMove_conj`). Covered: every admissible offset
(`exists_diagFrame_prime_offset_eq`;
`norm_chamberFunctional_diagTorusPrime_le_prod_wallCopy_of_admissible_offset`). The cubic
companion is in `DiagonalMinusChessboard`; Divergences LP1-GRASSMANN-SLAB. -/
theorem norm_chamberFunctional_diagTorusPrime_translate_le_prod_wallCopy {m H k : ℕ}
    (hH : 0 < H) (hm : m = (k + 1) * H) (hm1 : 1 < m) [NeZero m]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))] (r : ℝ)
    [Fact (0 < r)]
    [LinearOrder ((PlaneCylinder (planeSection (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) diagPlusNormal) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (u : Fin 3 → ℤ)
    {O : Fin 3 → ℤ} (hO : ∀ i, O i =
        ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i + 2 * dotInt (diagFrame i)
        u)
    {F : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)))
    (G : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) → ConfigEven (Fin 2 ⊕ Fin 2)
      (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ c, (G κ c : ExteriorAlgebra ℂ _) = quotRead (QuotientAddGroup.mk'
      (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r (F κ) c) :
    ((‖chamberFunctional (QuotientAddGroup.mk'
          (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
            ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) (-u)))
          (diagTorusBackground m (2 * m) (2 * m) 1 0 1)) r
        (fun q ↦ ((∏ κ, G κ) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (QuotientAddGroup.mk'
            (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
              (-(u + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))))
            (diagTorusBackground m (2 * m) (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ)) (-(u +
                  (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
              (diagTorusFrameReflectOf m (2 * m) m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
                (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus c)
              (diagTorusFrameReflectOne m (2 * m) m (Fin 2 ⊕ Fin 2) r
                isHermitian_fromBlocks_pauli
                    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus
                ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
              ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
              (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                ((2 * m : ℕ) : ℤ)) (-(u +
                    (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))) x))) κ
                        (G κ) κ') q : _)) ^
          (1 / ((∏ i, (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 2) : ℕ) : ℂ)) := by
  have hr : (0 : ℝ) < r := Fact.out
  -- the translates `T_{-u} G_κ`, in the cells of the offsets `(-1, 1, -1/2)` (`site`: `0`)
  have hA (i : Fin 3) :
      (![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] : Fin 3 → ℤ) i = O i + 2 * dotInt
      (diagFrame i) (-u) := by
    rw [hO i]
    simp only [dotInt, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    ring
  have hF' (κ : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) :
      obsTranslate (-u) (F κ) ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
        (realCell diagFrame ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] (2 *
            (H : ℤ)) fun μ ↦ ((κ μ : ℕ) :
            ℤ)) := by
    have h := obsTranslate_mem_admissible (hF κ) (-u)
    rwa [image_add_realCell_offset diagFrame _ _ hA] at h
  have hG' (κ : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) c :
      (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
        (-u)) (G κ) c : ExteriorAlgebra ℂ _) = quotRead (QuotientAddGroup.mk'
          (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r (obsTranslate (-u) (F κ))
          c := by
    rw [quotRead_obsTranslate hr.ne' (hF κ) (QuotientAddGroup.mk' (diagTorus (m : ℤ)
      ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) (-u) c, ← hG κ]
    rfl
  have key := norm_chamberFunctional_diagTorusPrime_le_prod_cellMove_wallCopy
      (site := site) (oddMinus := oddMinus) hH hm hm1 r hw hρ
    M hF' (fun κ ↦ shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) (-u)) (G κ)) hG'
  -- the translations
  have h0 : QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) u +
      QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) (-u) = 0 := by
    rw [← map_add, add_neg_cancel, map_zero]
  have h1 : QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) u +
      QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
        (-(u + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))) =
      QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
        (-(bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)) := by
    rw [← map_add]
    exact congrArg _ (by abel)
  have h1' : QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
        (-(u + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))) +
      QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) u =
      QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
        (-(bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)) := by
    rw [add_comm, h1]
  have hGG (κ : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) :
      shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) u)
        (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
          ((2 * m : ℕ) : ℤ)) (-u)) (G κ)) = G κ := by
    rw [← MulAut.mul_apply, shiftAut_mul, h0, shiftAut_zero, MulAut.one_apply]
  have hL : ∏ κ, G κ = shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) u) (∏ κ, shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ)
        ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) (-u)) (G κ)) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun κ _ ↦ (hGG κ).symm
  rw [hL, chamberFunctional_translate_shiftAut_eq hr _ w ρ M _ h0,
    pullbackLinkField_translate_zero]
  refine key.trans_eq (Finset.prod_congr rfl fun κ _ ↦ congrArg (· ^ _)
    (chamberFunctional_translate_prod_cellMove_conj hr _ w ρ M _
      (fun c j i y ↦ MeasureTheory.GibbsMeasure.wallCopy
        (diagTorusFrameReflectOf m (2 * m) m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
          (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus c)
        (diagTorusFrameReflectOne m (2 * m) m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
          (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus
          ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
        ((j : ℕ) : ℤ) ((i : ℕ) : ℤ) y) h1 h1' κ (hGG κ)).symm)

open Classical in
open scoped ComplexOrder in
/-- **[QED3, eq:slab-chessboard-diagonal] at `𝕋 = D'(n/2, n, n)` with the offset of `ℓ₋` moved by
one width** (QED3.tex 31a47c5 L2068–2072, the cells `eq:slab-cells` L2018–2023): for the open
cells `Q'_κ` of the doubled offsets `O = (2o₋, 2, 2o₃) + 2ℓ(u) + (2h, 0, 0)`, `o₋ = -1` or
(`oddMinus`) `0`, `o₃ = -1/2` or (`site`) `0`, and width `h`, `G_κ = ι F_κ`, `F_κ ∈ 𝒜(Q'_κ)`,

  `|Z[∏_κ G_κ]| ≤ ∏_κ Z_D[Fold_{σκ} G_κ]^{1/N}`,

on the backgrounds of `norm_chamberFunctional_diagTorusPrime_translate_le_prod_wallCopy`:
`Q'_κ = Q_{σκ}` is the cell of the doubled offsets `(2o₋, 2, 2o₃) + 2ℓ(u)` with the index
`σκ = κ + e₀ (mod n/h)` (`realCell_add_single`), so `Fold_{σκ} G_κ` is the fold of `G_κ` from its
own cell, the source's seminorm (L2036–2041). The cell with `κ₀ = n/h - 1` is moved back by the
period `(n/2) e₋` of `D'(n/2, n, n)` (`image_add_realCell_diagFrame`,
`obsTranslate_mem_admissible`, `quotRead_obsTranslate_of_eq_zero`). The cubic companion is in
`DiagonalMinusChessboard`; Divergences LP1-GRASSMANN-SLAB. -/
theorem norm_chamberFunctional_diagTorusPrime_translate_le_wallCopy_shift
    {m H k : ℕ} (hH : 0 < H) (hm : m = (k + 1) * H) (hm1 : 1 < m) [NeZero m]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))] (r : ℝ)
    [Fact (0 < r)]
    [LinearOrder ((PlaneCylinder (planeSection (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) diagPlusNormal) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (u : Fin 3 → ℤ)
    {O : Fin 3 → ℤ} (hO : ∀ i, O i =
        ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i + 2 * dotInt (diagFrame i)
        u +
      (Pi.single 0 (2 * (H : ℤ)) : Fin 3 → ℤ) i)
    {F : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)))
    (G : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) → ConfigEven (Fin 2 ⊕ Fin 2)
      (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ c, (G κ c : ExteriorAlgebra ℂ _) = quotRead (QuotientAddGroup.mk'
      (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r (F κ) c) :
    ((‖chamberFunctional (QuotientAddGroup.mk'
          (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
            ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) (-u)))
          (diagTorusBackground m (2 * m) (2 * m) 1 0 1)) r
        (fun q ↦ ((∏ κ, G κ) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (QuotientAddGroup.mk'
            (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
              (-(u + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))))
            (diagTorusBackground m (2 * m) (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ)) (-(u +
                  (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
              (diagTorusFrameReflectOf m (2 * m) m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
                (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus c)
              (diagTorusFrameReflectOne m (2 * m) m (Fin 2 ⊕ Fin 2) r
                isHermitian_fromBlocks_pauli
                    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus
                ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
              ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
              (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                ((2 * m : ℕ) : ℤ)) (-(u +
                    (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))) x)))
          (Function.update κ 0 (finRotate (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) 0 + 2) (κ 0)))
          (G κ) κ') q : _)) ^
          (1 / ((∏ i, (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 2) : ℕ) : ℂ)) := by
  have hr : (0 : ℝ) < r := Fact.out
  have hk0 : (![k, 2 * k + 1, k] : Fin 3 → ℕ) 0 = k := rfl
  have hOO : O = (fun i ↦
      ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i + 2 * dotInt (diagFrame i) u) +
      Pi.single 0 (2 * (H : ℤ)) := funext fun i ↦ hO i
  -- the relabelling `σ⁻¹ : κ ↦ κ - e₀` of the brick and the cells it carries
  have hσi (κ : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) :
      ((fun i ↦ (((Function.update κ 0 ((finRotate (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) 0 +
        2)).symm (κ 0))) i : ℕ) : ℤ)) + Pi.single 0 1 : Fin 3 → ℤ) =
      (fun i ↦ ((κ i : ℕ) : ℤ)) +
        Pi.single 0 (if (κ 0 : ℕ) = 0 then (2 * (k : ℤ) + 2) else 0) := by
    funext i
    by_cases hi : i = 0
    · subst hi
      have h := val_finRotate_symm_eq_ite (κ 0)
      simp only [Pi.add_apply, Function.update_self, Pi.single_eq_same]
      split_ifs at h ⊢ with h0 <;> omega
    · simp only [Pi.add_apply, Function.update_of_ne hi, Pi.single_eq_of_ne hi]
  -- the period `(n/2) e₋ = m (e₀ - e₁)` moves the cell `n/h` to the cell `0`
  have hper : QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
      (![-(m : ℤ), (m : ℤ), 0] : Fin 3 → ℤ) = 0 := by
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, mem_diagTorus]
    exact ⟨⟨-1, by simp; ring⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  have himg (κ : Fin 3 → ℤ) :
      (· + intVec (![-(m : ℤ), (m : ℤ), 0] : Fin 3 → ℤ)) '' realCell diagFrame
        (fun i ↦ ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i + 2 * dotInt
            (diagFrame i) u) (2 * (H : ℤ))
          (κ + Pi.single 0 (2 * (k : ℤ) + 2)) =
      realCell diagFrame (fun i ↦
          ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i + 2 * dotInt
              (diagFrame i) u)
          (2 * (H : ℤ))
        κ := by
    have hmZ : (m : ℤ) = (k + 1) * H := by exact_mod_cast hm
    have hk (i : Fin 3) : 2 * dotInt (diagFrame i) (![-(m : ℤ), (m : ℤ), 0] : Fin 3 → ℤ) =
        2 * (H : ℤ) * (-Pi.single 0 (2 * (k : ℤ) + 2) : Fin 3 → ℤ) i := by
      fin_cases i
      · simp [dotInt_diagFrame_zero, hmZ]
        ring
      · simp [dotInt_diagFrame_one]
      · simp [dotInt_diagFrame_two]
    rw [image_add_realCell_diagFrame _ _ _ hk, add_neg_cancel_right]
  -- the relabelled family
  obtain ⟨F', hF'⟩ : ∃ F' : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
        ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ), ∀ κ, F' κ =
        if (κ 0 : ℕ) = 0 then obsTranslate (![-(m : ℤ), (m : ℤ), 0] : Fin 3 → ℤ)
          (F (Function.update κ 0 ((finRotate (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) 0 +
            2)).symm (κ 0))))
        else F (Function.update κ 0 ((finRotate (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) 0 +
          2)).symm (κ 0))) := ⟨_, fun _ ↦ rfl⟩
  have hFm (κ : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) :
      F' κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
        (realCell diagFrame (fun i ↦
            ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i + 2 * dotInt (diagFrame i)
            u)
          (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)) := by
    have h := hF (Function.update κ 0 ((finRotate (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) 0 +
      2)).symm (κ 0)))
    rw [hOO, realCell_add_single, hσi] at h
    rw [hF' κ]
    split_ifs with h0
    · rw [ite_eq_left h0] at h
      have h2 := obsTranslate_mem_admissible h (![-(m : ℤ), (m : ℤ), 0] : Fin 3 → ℤ)
      rwa [himg] at h2
    · rw [ite_eq_right h0, Pi.single_zero, add_zero] at h
      exact h
  have hGm (κ : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) c :
      (G (Function.update κ 0 ((finRotate (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) 0 +
        2)).symm (κ 0))) c : ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r
        (F' κ) c := by
    rw [hG, hF' κ]
    split_ifs
    · exact (quotRead_obsTranslate_of_eq_zero hr.ne' (hF _) _ hper c).symm
    · rfl
  have key := norm_chamberFunctional_diagTorusPrime_translate_le_prod_wallCopy
      (site := site) (oddMinus := oddMinus) hH hm hm1
    r hw hρ M u (O := fun i ↦
        ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i + 2 * dotInt (diagFrame i) u)
        (fun _ ↦ rfl) hFm
    (fun κ ↦ G (Function.update κ 0 ((finRotate (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) 0 +
      2)).symm (κ 0)))) hGm
  beta_reduce at key
  -- the reindexing `κ ↦ κ - e₀`
  have hbij : Function.Bijective fun κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) ↦
      Function.update κ 0 ((finRotate (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) 0 + 2)).symm
        (κ 0)) := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun κ ↦ Function.update κ 0
      (finRotate (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) 0 + 2) (κ 0)), fun κ ↦ ?_,
        fun κ ↦ ?_⟩ <;>
      simp only [Function.update_idem, Function.update_self, Equiv.symm_apply_apply,
        Equiv.apply_symm_apply, Function.update_eq_self]
  have hL : ∏ κ, G (Function.update κ 0 ((finRotate (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) 0 +
      2)).symm (κ 0))) = ∏ κ, G κ :=
    Fintype.prod_bijective _ hbij _ _ fun _ ↦ rfl
  rw [hL] at key
  refine key.trans_eq (Fintype.prod_bijective _ hbij _ _ fun κ ↦ ?_)
  simp only [Function.update_idem, Function.update_self, Equiv.apply_symm_apply,
    Function.update_eq_self]

end PrimeOffsets

/-! ### `eq:slab-chessboard-diagonal` at `D'(n/2, n, n)` at every admissible offset -/

section PrimeAdmissible

open MeasureTheory.GibbsMeasure (cellMove)
open Matrix (fromBlocks fromBlocks_neg_anticomm pauli pauli_mul_add_pauli_mul)

/-- **Every admissible offset of the diagonal frame is an offset of the cells of `D'`**: for
doubled offsets `O` with `O₀ = 2o₋`, `O₁ = 2o₊` even (`o₋, o₊ ∈ ℤ`, `Adm(x_μ ± x_ν) = ℤ`) and any
`O₂ = 2o₃` (`o₃ ∈ ½ ℤ`, `Adm(x_μ) = ½ ℤ`; QED3.tex 31a47c5 L612–613), there are `site`,
`oddMinus` and `u ∈ ℤ³` with `O = (bif oddMinus then 0 else -2, 2, bif site then 0 else -1) + 2ℓ(u)`
(`oddMinus` iff `o₋ + o₊` is odd, `site` iff `O₂` is even; the `D` form is
`exists_diagFrame_offset_eq`). -/
theorem exists_diagFrame_prime_offset_eq {O : Fin 3 → ℤ} (h0 : Even (O 0)) (h1 : Even (O 1)) :
    ∃ (site oddMinus : Bool) (u : Fin 3 → ℤ), ∀ i,
      O i = ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i +
        2 * dotInt (diagFrame i) u := by
  obtain ⟨p, hp⟩ := h0
  obtain ⟨q, hq⟩ := h1
  have e (site oddMinus : Bool) (u : Fin 3 → ℤ)
      (e0 : O 0 = (bif oddMinus then 0 else -2) + 2 * (u 0 - u 1))
      (e1 : O 1 = 2 + 2 * (u 0 + u 1)) (e2 : O 2 = (bif site then 0 else -1) + 2 * u 2) :
      ∀ i, O i = ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i +
        2 * dotInt (diagFrame i) u := by
    intro i
    fin_cases i
    · simpa [dotInt_diagFrame_zero] using e0
    · simpa [dotInt_diagFrame_one] using e1
    · simpa [dotInt_diagFrame_two] using e2
  rcases Int.even_or_odd (O 2) with ⟨w2, hw2⟩ | ⟨w2, hw2⟩ <;>
    rcases Int.even_or_odd (p + q) with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨true, false, ![t, q - 1 - t, w2],
      e true false _ (by simp; omega) (by simp; omega) (by simp; omega)⟩
  · exact ⟨true, true, ![t, q - 1 - t, w2],
      e true true _ (by simp; omega) (by simp; omega) (by simp; omega)⟩
  · exact ⟨false, false, ![t, q - 1 - t, w2 + 1],
      e false false _ (by simp; omega) (by simp; omega) (by simp; omega)⟩
  · exact ⟨false, true, ![t, q - 1 - t, w2 + 1],
      e false true _ (by simp; omega) (by simp; omega) (by simp; omega)⟩

open Classical in
open scoped ComplexOrder in
/-- **Reduction of [QED3, eq:slab-chessboard-diagonal] at `𝕋 = D'(n/2, n, n)` at every admissible
offset, every height width `h ≥ 1`, at the source's class** (NOT the source statement: the
evaluation is the unsigned `quotRead` on translated periodic backgrounds and the folds use the
carrier's wall copies; their identification with the source's character-twisted evaluation,
QED3.tex 31a47c5 L776–797, L1506–1507, and copies, L2025–2040, is proved in `DiagonalMinusSource`,
source statement `norm_chamberFunctional_diagTorusPrime_source_le_prod_fold_of_offset`; QED3.tex
31a47c5
L2068–2072, `‖G‖_𝕋 = Z_𝕋[Fold_𝕋 G]^{1/N}` of `eq:slab-chessboard-norm` L2036–2044, the cells
`eq:slab-cells` L2018–2023 at the admissible offsets of `eq:reg-mirrors` L605–614, the copies
L2023–2030; `γ_μ = diag(σ_μ, -σ_μ)`, L744): for `n = 2m ∈ 2hℤ`, `m = (k + 1) h ≥ 2`, the open
cells `Q_κ` of the diagonal frame with doubled offsets `O`, `O₀ = 2o₋` and `O₁ = 2o₊` even, any
`O₂ = 2o₃`, and width `h`, the brick `0 ≤ κ₁ < n/h`, `0 ≤ κ₂ < 2n/h`, `0 ≤ κ₃ < n/h`
(L2066–2067), and `G_κ = ι F_κ`, `F_κ ∈ 𝒜(Q_κ)` (`eq:slab-admissible-product` L1552–1565): the
cells at `O` are those of the kinds `(site, oddMinus)` translated by `u`
(`exists_diagFrame_prime_offset_eq`), and

  `|Z_{D'(n/2, n, n)}[∏_κ G_κ]| ≤ ∏_κ ‖G_κ‖_{D(n/2, n, n)}`,

the left side on `τ_{-u}^* τ_{D'}` (the characters of `D'(n/2, n, n)`), the seminorms on
`τ_{-u-e}^* τ_D`, `e = e₁` or (`oddMinus`) `e₀` (the characters of `D(n/2, n, n)`), with the
folds of the source's copies (`norm_chamberFunctional_diagTorusPrime_translate_le_prod_wallCopy`).
Printed constants unchanged (exponent `1/N`, `N = ∏_i (2Nᵢ + 2)`). The cubic companion is in
`DiagonalMinusChessboard`; Divergences LP1-GRASSMANN-SLAB. -/
theorem norm_chamberFunctional_diagTorusPrime_le_prod_wallCopy_of_admissible_offset
    {m H k : ℕ}
    (hH : 0 < H) (hm : m = (k + 1) * H) (hm1 : 1 < m) [NeZero m]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))] (r : ℝ)
    [Fact (0 < r)]
    [LinearOrder ((PlaneCylinder (planeSection (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) diagPlusNormal) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ)
    {O : Fin 3 → ℤ} (hO₀ : Even (O 0)) (hO₁ : Even (O 1))
    {F : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)))
    (G : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) → ConfigEven (Fin 2 ⊕ Fin 2)
      (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ c, (G κ c : ExteriorAlgebra ℂ _) = quotRead (QuotientAddGroup.mk'
      (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r (F κ) c) :
    ∃ (site oddMinus : Bool) (u : Fin 3 → ℤ),
      (∀ i, O i = ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i +
        2 * dotInt (diagFrame i) u) ∧
      ((‖chamberFunctional (QuotientAddGroup.mk'
            (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) (-u)))
            (diagTorusBackground m (2 * m) (2 * m) 1 0 1)) r
          (fun q ↦ ((∏ κ, G κ) q : _))‖ : ℝ) : ℂ) ≤
        ∏ κ, chamberFunctional (QuotientAddGroup.mk'
              (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
            (pullbackLinkField (LatticeIsometry.translate
              (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
              (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
                (-(u + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))))
              (diagTorusBackground m (2 * m) (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
            (fun c j i x ↦
              (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                ((2 * m : ℕ) : ℤ)) (-(u +
                    (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))))).symm
              (MeasureTheory.GibbsMeasure.wallCopy
                (diagTorusFrameReflectOf m (2 * m) m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
                  (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus c)
                (diagTorusFrameReflectOne m (2 * m) m (Fin 2 ⊕ Fin 2) r
                  isHermitian_fromBlocks_pauli
                      (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus
                  ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
                ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
                (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                  ((2 * m : ℕ) : ℤ)) (-(u +
                      (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))) x))) κ
                          (G κ) κ') q : _)) ^
            (1 / ((∏ i, (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 2) : ℕ) : ℂ)) := by
  obtain ⟨site, oddMinus, u, hO⟩ := exists_diagFrame_prime_offset_eq hO₀ hO₁
  exact ⟨site, oddMinus, u, hO,
    norm_chamberFunctional_diagTorusPrime_translate_le_prod_wallCopy (site := site)
      (oddMinus := oddMinus) hH hm hm1 r hw hρ M u hO hF G hG⟩

end PrimeAdmissible

end AbelianGauge
