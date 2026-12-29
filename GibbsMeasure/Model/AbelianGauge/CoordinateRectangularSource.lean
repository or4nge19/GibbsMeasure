/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CoordinateTorusSourceClass
public import GibbsMeasure.Model.AbelianGauge.CoordinateSource
public import GibbsMeasure.Model.AbelianGauge.DiagonalMinusSource
public import GibbsMeasure.Model.AbelianGauge.CoordinateBound

/-!
# The rectangular chessboard estimate of the coordinate frame at the source's objects

[QED3, eq:slab-chessboard-rectangular] (QED3.tex 31a47c5 L2047–2052) on the rectangular tori
`C(a, b, c)` of the coordinate frame (periods `a e₁`, `b e₂`, `c e₃`, characters `-1`,
L2055–2056), `a, b, c ∈ 2Hℤ`: `|Z_𝕋[∏_κ G_κ]| ≤ ∏_κ Z_𝕋[Fold_𝕋 G_κ]^{1/N}`. The carrier proves it
on `ℤ³ ⧸ Γ` (`Γ = frameLattice coordFrame (2m)`) for the unsigned `quotRead` evaluations on the
translated seam background `τ_{-u}^* τ_C` with the wall copies of the frame
(`chamberFunctional_coordTorus_translate_chessboard_of_admissible`). This file identifies both
sides with the source's objects:

* **The translations and reflections of the cover observables compose** (C10's
  `obsReflect_translation_mul` and `obsReflect_obsTranslate`, through `coverReflect_coverShift`
  and `fieldPull_translation_one`, by `AffineSignedPerm.translation`), and the translates
  of a coordinate cover reflection are the cover reflections in the translated walls
  (`mirrorReflection_single_conj_translation`).
* **The wall copies read the source's copies**: the wall copies in normal form
  (`MeasureTheory.GibbsMeasure.wallCopy_mul_conj_eq`, `coordFrame_wallCopy_eq`), the wall
  reflections read the Grassmann reflections (`coordFrameReflect_apply_eq_quotRead`), and the
  translated copies read the source's moves `coordCellMove` and copies `coordCellCopy`
  (`coordFrame_wallCopy_translate_apply_eq_quotRead`, `cellMove_coordFrame_translate_eq_quotRead`).
* **The covering trivialization of `ℤ³ ⧸ Γ`** (`coordTorusTrivialization (2m) v`): the edge
  identity of `τ_v^* τ_C` (`pullbackLinkField_translate_prod_axisCoordSeam_linkEquiv`), `b = 1` on
  the fermion sites of every cell of the brick at every doubled offset
  (`coordTorusTrivialization_eq_one_of_cell`), the presentations exist
  (`exists_coordTorusQuot_presentation`).
* **The two sides in any presentation** (`chamberFunctional_coordTorusQuot_coverTwist_eq`,
  `chamberFunctional_coordTorusQuot_coverTwist_fold_eq`) and **the source statement**
  (`norm_chamberFunctional_coordTorusRect_source_le_prod_fold`: every width `H ≥ 1`, every doubled
  offset, the full admissible class, `γ_μ = diag(σ_μ, -σ_μ)`, any covering presentation with the
  source's characters, the printed exponent `1/N`, and `Z_𝕋[Fold_𝕋 G_κ] ≥ 0`).

## References

* [QED3] the QED₃ manuscript of the paper host (`QED3/QED3.tex`, 31a47c5), L612–613, L744,
  L776–797, L1136–1141, L2015–2056.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
  LatticeGauge

open MeasureTheory.GibbsMeasure (cellMove)

/-! ### Translations and reflections of the cover observables compose -/

namespace AbelianGauge

section CoverCompose

variable {n : ℕ} {s : Type*} [Fintype s]

/-- **A cover reflection after the translation of the cover** is the reflection by the composed
affine map: `Θ_g ∘ T_v = Θ_{g t_v}` on the Grassmann algebra of the cover. -/
theorem coverReflect_coverShift (v : Fin (n + 1) → ℤ) (g : AffineSignedPerm (Fin (n + 1)))
    (J : Matrix s s ℂ) (x : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    coverReflect g J (coverShift v x) = coverReflect (g * translation v) J x := by
  have hgen : (coverReflection g J).comp (Finsupp.lmapDomain ℂ ℂ (coverGenShift (s := s) v)) =
      coverReflection (g * translation v) J := by
    refine Finsupp.lhom_ext fun q a ↦ ?_
    rw [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      coverReflection_single, coverReflection_single]
    congr 1
    rw [coverReflImage, coverReflImage]
    congr 1
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [ofLex_coverGenShift]
    congr 2
    apply ofLex.injective
    simp only [coverReflGen, ofLex_coverGenShift, ofLex_toLex, mul_smul,
      SemidirectProduct.mul_right, translation_right, mul_one]
    congr 4
    funext i
    simp [AffineSignedPerm.smul_apply, add_comm]
  rw [coverShift, coverReflect_apply, coverReflect_apply, ← hgen, ← mapSemilinear_comp,
    mapSemilinear_eq_map]
  rfl

/-- **The reflection of a translated cover observable** is the reflection by the composed affine
map: `Θ_g τ_v F = Θ_{g t_v} F` (`coverReflect_coverShift`, `fieldPull_mul`,
`fieldPull_translation_one`; the other order is C10's `obsReflect_translation_mul`). -/
theorem obsReflect_obsTranslate (v : Fin (n + 1) → ℤ) (g : AffineSignedPerm (Fin (n + 1)))
    (J : Matrix s s ℂ) (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    obsReflect g J (obsTranslate v F) = obsReflect (g * translation v) J F := by
  funext Â
  rw [obsReflect_apply, obsTranslate_apply, obsReflect_apply, coverReflect_coverShift,
    fieldPull_mul, fieldPull_translation_one]

/-- **The translates of the cover reflection in a coordinate wall** are cover reflections in the
translated walls: `t_u t_{a e_μ} g_{c₀} t_{-u} = g_{c₀ + a + 2 u_μ}`, `g_c` the reflection
`x_μ ↦ c - x_μ` (`mirrorReflection`). -/
theorem mirrorReflection_single_conj_translation (μ : Fin (n + 1)) (c₀ a : ℤ)
    (u : Fin (n + 1) → ℤ) :
    translation u * (translation (Pi.single μ a) *
      (mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) c₀ *
        translation (-u))) =
      mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ)
        (c₀ + a + 2 * u μ) := by
  refine AffineSignedPerm.ext_smul (R := ℤ) fun x ↦ ?_
  rw [mul_smul, mul_smul, mul_smul, translation_smul_int, translation_smul_int,
    translation_smul_int, mirrorReflection_single_eq_ofIsometry,
    mirrorReflection_single_eq_ofIsometry, ofIsometry_smul, ofIsometry_smul]
  funext i
  simp only [isometry_apply, Pi.add_apply, Pi.neg_apply, signedPerm_apply, Equiv.refl_symm,
    Equiv.refl_apply]
  by_cases hi : i = μ
  · subst hi
    simp
    ring
  · simp [hi]

end CoverCompose

end AbelianGauge

/-! ### The wall copies of the coordinate frame in normal form -/

namespace MeasureTheory.GibbsMeasure


/-- **The wall copies of a reflection and its conjugate**: if `Θ₀² = 1` and `Θ₀ T Θ₀ = T⁻¹`, the
copy from the slab `j` to the slab `i` for the walls `Θ₀` and `Θ₁ = T Θ₀ T⁻¹` is the translation
`T^{i - j}` (`j + i` even) or the reflection `T^{j + i + 1} Θ₀` (`j + i` odd). -/
theorem wallCopy_mul_conj_eq {G : Type*} [Group G] {Θ₀ T : G}
    (hc : Θ₀ * T * Θ₀ = T⁻¹) (j i : ℤ) :
    MeasureTheory.GibbsMeasure.wallCopy Θ₀ (T * Θ₀ * T⁻¹) j i =
      if Even (j + i) then T ^ (i - j) else T ^ (j + i + 1) * Θ₀ := by
  have hp : Θ₀ * (T * Θ₀ * T⁻¹) = T ^ (-2 : ℤ) := by
    rw [← mul_assoc, ← mul_assoc, hc, ← _root_.zpow_neg_one, ← _root_.zpow_add]
    norm_num
  unfold MeasureTheory.GibbsMeasure.wallCopy
  rw [hp, ← _root_.zpow_mul, ← _root_.zpow_mul]
  split_ifs with he
  · obtain ⟨t, ht⟩ := he
    congr 1
    omega
  · obtain ⟨t, ht⟩ := Int.not_even_iff_odd.1 he
    congr 2
    omega

end MeasureTheory.GibbsMeasure

namespace AbelianGauge

open LatticeGauge MirrorHeight

section CoordFrameRead

variable {Γ : AddSubgroup (Fin 3 → ℤ)} {m : Fin 3 → ℕ} [∀ μ, NeZero (m μ)]
  (hneg : ∀ μ, Γ.map (axisNeg μ).toAddMonoidHom = Γ)
  (hdvd : ∀ μ, ∀ γ ∈ Γ, ((2 * m μ : ℕ) : ℤ) ∣ γ μ)
  (hmem : ∀ μ, ((2 * m μ : ℕ) : ℤ) • (Pi.single μ 1 : Fin 3 → ℤ) ∈ Γ)
  (site : Fin 3 → Bool) {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ Γ)] [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × s)]

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The wall copies of the coordinate frame of width `H` in normal form**: the copy of the
direction `μ` from the slab `j` to the slab `i` is the translation by `(i - j) H e_μ` (`j + i`
even) or the translation by `(j + i + 1) H e_μ` after the reflection in the wall `0`
(`wallCopy_mul_conj_eq`, `coordFrameReflect_mul_shiftAut_mul_self`). -/
theorem coordFrame_wallCopy_eq (H : ℕ) (μ : Fin 3) (j i : ℤ) :
    MeasureTheory.GibbsMeasure.wallCopy (coordFrameReflect hneg hdvd hmem site s r hγ hγγ μ)
        (coordFrameReflectOne hneg hdvd hmem (fun _ ↦ H) site s r hγ hγγ μ) j i =
      if Even (j + i) then shiftAut (QuotientAddGroup.mk' Γ ((i - j) • LatticeGauge.axisStep μ H))
      else shiftAut (QuotientAddGroup.mk' Γ ((j + i + 1) • LatticeGauge.axisStep μ H)) *
        coordFrameReflect hneg hdvd hmem site s r hγ hγγ μ := by
  have hc := coordFrameReflect_mul_shiftAut_mul_self hneg hdvd hmem site r hγ hγγ μ H
  rw [← shiftAut_quotientMk_inv (s := s) (r := r) (LatticeGauge.axisStep μ H)] at hc
  refine (MeasureTheory.GibbsMeasure.wallCopy_mul_conj_eq hc j i).trans ?_
  simp only [shiftAut_zpow, ← map_zsmul]

variable [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)]

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The reflections of the coordinate frame in the walls `0` are the source's Grassmann
reflections** (`eq:reg-grassmann-reflection`, QED3.tex 31a47c5 L1136–1141, on the cover): if `G`
reads `F ∈ 𝒜(U)` on `ℤ³ ⧸ Γ`, then `Θ₀ G` reads `Θ_g F`, `g` the cover reflection in
`x_μ = c₀/2` (`c₀ = 0` at a site wall, `-1` at a link wall, `mirrorReflection`), `J = γ_{e_μ}`
(`coe_reflectAut_eq_quotRead_obsReflect`). -/
theorem coordFrameReflect_apply_eq_quotRead (hr : r ≠ 0) (μ : Fin 3) {U : Set (Fin 3 → ℝ)}
    {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : F ∈ admissible s r ⊥ U) {G : ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hG : ∀ q, (G q : ExteriorAlgebra ℂ _) = quotRead (QuotientAddGroup.mk' Γ) r F q) (q) :
    (coordFrameReflect hneg hdvd hmem site s r hγ hγγ μ G q : ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' Γ) r (obsReflect (mirrorReflection (Pi.single μ 1)
        (dotProduct_single_self_dvd_two μ) (bif site μ then 0 else -1))
          (spinMatrix γ (unitNormal (Pi.single μ 1))) F) q := by
  unfold coordFrameReflect
  cases site μ
  · have hp : ∀ v, QuotientAddGroup.mk' Γ (mirrorReflection (Pi.single μ 1)
        (dotProduct_single_self_dvd_two μ) (-1) • v) =
        (axisLinkOf μ (hneg μ) (hdvd μ) (hmem μ)).toChamberSplit.refl.toFun
          (QuotientAddGroup.mk' Γ v) := by
      intro v
      change _ = axisLinkRefl μ (hneg μ) (v : (Fin 3 → ℤ) ⧸ Γ)
      rw [QuotientAddGroup.mk'_apply, axisLinkRefl_mk]
      congr 1
      funext t
      by_cases ht : t = μ
      · subst ht
        simp [mirrorReflection_single_eq_ofIsometry, ofIsometry_smul, isometry_apply,
          signedPerm_apply]
        ring
      · simp [mirrorReflection_single_eq_ofIsometry, ofIsometry_smul, isometry_apply,
          signedPerm_apply, ht]
    exact coe_reflectAut_eq_quotRead_obsReflect _ _ hp
      (by rw [mirrorReflection_single_eq_ofIsometry]; rfl) hr hF (ChamberSplit.normal_dvd _) hγ
      hγγ hG q
  · have hp : ∀ v, QuotientAddGroup.mk' Γ (mirrorReflection (Pi.single μ 1)
        (dotProduct_single_self_dvd_two μ) 0 • v) =
        (axisOf μ (hneg μ) (hdvd μ) (hmem μ)).toChamberSplit.refl.toFun
          (QuotientAddGroup.mk' Γ v) := by
      intro v
      change _ = axisRefl μ (hneg μ) (v : (Fin 3 → ℤ) ⧸ Γ)
      rw [QuotientAddGroup.mk'_apply, axisRefl_mk]
      congr 1
      funext t
      by_cases ht : t = μ
      · subst ht
        simp [mirrorReflection_single_eq_ofIsometry, ofIsometry_smul, isometry_apply,
          signedPerm_apply]
      · simp [mirrorReflection_single_eq_ofIsometry, ofIsometry_smul, isometry_apply,
          signedPerm_apply, ht]
    exact coe_reflectAut_eq_quotRead_obsReflect _ _ hp
      (by rw [mirrorReflection_single_eq_ofIsometry]; rfl) hr hF (ChamberSplit.normal_dvd _) hγ
      hγγ hG q

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The translated wall copies of the coordinate frame are the source's moves** (QED3.tex
31a47c5 L2025–2030): in the frame translated by `u` (the walls of `x_μ` at `O_μ/2 + H ℤ`,
`O_μ = c₀ + 2u_μ`, `c₀ = 0` at site walls, `-1` at link walls), if `G` reads `F ∈ 𝒜(U)` on `ℤ³ ⧸ Γ`,
the copy `T_{-u}⁻¹ Θ^{(j → i)} T_{-u} G` of the direction `μ` reads the source's move
`coordCellMove γ μ O_μ H j i F`: the translation by `(i - j) H e_μ` or the reflection in the wall
`x_μ = (O_μ + H (j + i + 1))/2` (`coordFrame_wallCopy_eq`, `coordFrameReflect_apply_eq_quotRead`,
`obsReflect_translation_mul`, `obsReflect_obsTranslate`,
`mirrorReflection_single_conj_translation`). -/
theorem coordFrame_wallCopy_translate_apply_eq_quotRead (hr : r ≠ 0) (u : Fin 3 → ℤ) (H : ℕ)
    (μ : Fin 3) {Oμ : ℤ} (hO : Oμ = (bif site μ then 0 else -1) + 2 * u μ) (j i : ℕ)
    {U : Set (Fin 3 → ℝ)}
    {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : F ∈ admissible s r ⊥ U) {G : ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hG : ∀ q, (G q : ExteriorAlgebra ℂ _) = quotRead (QuotientAddGroup.mk' Γ) r F q) (q) :
    ((shiftAut (QuotientAddGroup.mk' Γ (-u))).symm (MeasureTheory.GibbsMeasure.wallCopy
        (coordFrameReflect hneg hdvd hmem site s r hγ hγγ μ)
        (coordFrameReflectOne hneg hdvd hmem (fun _ ↦ H) site s r hγ hγγ μ) ((j : ℕ) : ℤ)
        ((i : ℕ) : ℤ) (shiftAut (QuotientAddGroup.mk' Γ (-u)) G)) q : ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' Γ) r (coordCellMove γ μ Oμ H j i F) q := by
  have hsymm : ∀ X : ConfigEven s (QuotientAddGroup.mk' Γ) r,
      (shiftAut (QuotientAddGroup.mk' Γ (-u))).symm X = shiftAut (QuotientAddGroup.mk' Γ u) X :=
    fun X ↦ by
      rw [map_neg]
      exact congrArg (fun a ↦ shiftFun a X) (neg_neg _)
  have hF₁ := obsTranslate_mem_admissible hF (-u)
  have hG₁ := shiftAut_apply_eq_quotRead hr (QuotientAddGroup.mk' Γ) hF hG (-u)
  have hpar : Even ((j : ℤ) + (i : ℤ)) ↔ Even (j + i) := by
    rw [← Nat.cast_add, Int.even_coe_nat]
  rw [coordFrame_wallCopy_eq hneg hdvd hmem site r hγ hγγ H μ, hsymm]
  unfold coordCellMove
  by_cases he : Even (j + i)
  · rw [ite_eq_left (hpar.2 he), ite_eq_left he]
    have hF₂ := obsTranslate_mem_admissible hF₁ (((i : ℤ) - j) • LatticeGauge.axisStep μ H)
    refine (shiftAut_apply_eq_quotRead hr _ hF₂
      (shiftAut_apply_eq_quotRead hr _ hF₁ hG₁ _) u q).trans ?_
    rw [obsTranslate_obsTranslate, obsTranslate_obsTranslate]
    have hv : -u + (((i : ℤ) - j) • LatticeGauge.axisStep μ H + u) =
        Pi.single μ (((i : ℤ) - j) * H) := by
      funext t
      by_cases ht : t = μ
      · subst ht
        simp [LatticeGauge.axisStep]
      · simp [LatticeGauge.axisStep, ht]
    rw [hv]
  · rw [ite_eq_right (fun h ↦ he (hpar.1 h)), ite_eq_right he, MulAut.mul_apply]
    have hR₁ := coordFrameReflect_apply_eq_quotRead hneg hdvd hmem site r hγ hγγ hr μ hF₁ hG₁
    have hF₂ := obsReflect_mem_admissible hF₁ (mirrorReflection (Pi.single μ 1)
      (dotProduct_single_self_dvd_two μ) (bif site μ then 0 else -1))
      (spinMatrix γ (unitNormal (Pi.single μ 1)))
    have hF₃ := obsTranslate_mem_admissible hF₂ (((j : ℤ) + i + 1) • LatticeGauge.axisStep μ H)
    refine (shiftAut_apply_eq_quotRead hr _ hF₃
      (shiftAut_apply_eq_quotRead hr _ hF₂ hR₁ _) u q).trans ?_
    rw [obsReflect_obsTranslate, ← obsReflect_translation_mul, ← obsReflect_translation_mul]
    have hv : ((j : ℤ) + i + 1) • LatticeGauge.axisStep μ H =
        Pi.single μ (((j : ℤ) + i + 1) * H) := by
      funext t
      by_cases ht : t = μ
      · subst ht
        simp [LatticeGauge.axisStep]
      · simp [LatticeGauge.axisStep, ht]
    have hc : (bif site μ then (0 : ℤ) else -1) + ((j : ℤ) + i + 1) * H + 2 * u μ =
        (bif site μ then 0 else -1) + 2 * u μ + H * ((j : ℤ) + i + 1) := by ring
    rw [hv, mirrorReflection_single_conj_translation, hO, hc]

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The folds of the translated coordinate frame are the source's copies** (QED3.tex 31a47c5
L2025–2040): if `G` reads `F ∈ 𝒜(Q_κ)` (cells of width `H` at the doubled offsets
`O_μ = c₀ + 2u_μ`), the move `cellMove` of `G` to the cell `κ'` through the translated wall copies
of the three directions reads the source's copy `coordCellCopy γ O H κ κ' F`
(`coordFrame_wallCopy_translate_apply_eq_quotRead`, `coordCellMove_mem_admissible`). -/
theorem cellMove_coordFrame_translate_eq_quotRead (hr : r ≠ 0) (u : Fin 3 → ℤ) (H : ℕ)
    {O : Fin 3 → ℤ} (hO : ∀ μ, O μ = (bif site μ then 0 else -1) + 2 * u μ) {K : Fin 3 → ℕ}
    (κ κ' : ∀ μ, Fin (K μ))
    {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : F ∈ admissible s r ⊥ (realCell coordFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)))
    {G : ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hG : ∀ q, (G q : ExteriorAlgebra ℂ _) = quotRead (QuotientAddGroup.mk' Γ) r F q) (q) :
    (cellMove (fun c j i x ↦ (shiftAut (QuotientAddGroup.mk' Γ (-u))).symm
        (MeasureTheory.GibbsMeasure.wallCopy (coordFrameReflect hneg hdvd hmem site s r hγ hγγ c)
          (coordFrameReflectOne hneg hdvd hmem (fun _ ↦ H) site s r hγ hγγ c) ((j : ℕ) : ℤ)
            ((i : ℕ) : ℤ) (shiftAut (QuotientAddGroup.mk' Γ (-u)) x))) κ G κ' q :
          ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' Γ) r (coordCellCopy γ O (fun _ ↦ (H : ℤ)) κ κ' F) q := by
  have a0 := coordCellMove_mem_admissible γ 0 O H _ rfl (κ' 0) hF
  have a1 := coordCellMove_mem_admissible γ 1 O H _
    (by rw [Function.update_of_ne (by decide)]) (κ' 1) a0
  have r0 := coordFrame_wallCopy_translate_apply_eq_quotRead hneg hdvd hmem site r hγ hγγ hr u H
    0 (hO 0) (κ 0) (κ' 0) hF hG
  have r1 := coordFrame_wallCopy_translate_apply_eq_quotRead hneg hdvd hmem site r hγ hγγ hr u H
    1 (hO 1) (κ 1) (κ' 1) a0 r0
  have r2 := coordFrame_wallCopy_translate_apply_eq_quotRead hneg hdvd hmem site r hγ hγγ hr u H
    2 (hO 2) (κ 2) (κ' 2) a1 r1
  simp only [coordCellCopy, cellMove, Fin.foldl_succ, Fin.foldl_zero]
  exact r2 q

end CoordFrameRead

/-! ### The covering trivialization of the coordinate tori -/

section CoordTorusCover

variable {Γ : AddSubgroup (Fin 3 → ℤ)} {m : Fin 3 → ℕ} [∀ μ, NeZero (m μ)]
  (hdvd : ∀ μ, ∀ γ ∈ Γ, ((2 * m μ : ℕ) : ℤ) ∣ γ μ)

/-- **The edge identity of the coordinate torus `ℤ³ ⧸ Γ`**: on the link `y → y + e_ν`, the
translate `τ_v^* τ_C` of the antiperiodic background `τ_C = ∏_μ` (coordinate seam of `x_μ`) is
`b(y)⁻¹ b(y + e_ν)`, `b = coordTorusTrivialization (2m) v`
(`coordTorusTrivialization_inv_mul_add_single`). -/
theorem pullbackLinkField_translate_prod_axisCoordSeam_linkEquiv (v y : Fin 3 → ℤ) (ν : Fin 3) :
    pullbackLinkField (LatticeIsometry.translate
        (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) (QuotientAddGroup.mk' Γ v))
        (∏ μ, axisCoordSeam μ (hdvd μ)) (linkEquiv (QuotientAddGroup.mk' Γ y, ν)) =
      (coordTorusTrivialization (fun μ ↦ 2 * m μ) v y)⁻¹ *
        coordTorusTrivialization (fun μ ↦ 2 * m μ) v (y + Pi.single ν 1) := by
  rw [pullbackLinkField, AbelianGauge.cellMap_translate, AbelianGauge.orientation_translate,
    _root_.zpow_one, coordTorusTrivialization_inv_mul_add_single]
  change (∏ μ, axisCoordSeam μ (hdvd μ))
    (linkEquiv (QuotientAddGroup.mk' Γ y + QuotientAddGroup.mk' Γ v, ν)) = _
  rw [← map_add, Finset.prod_apply, Finset.prod_eq_single ν
    (fun μ _ hμ ↦ by rw [axisCoordSeam_linkEquiv, ite_eq_right fun h ↦ hμ h.1.symm])
    (fun h ↦ absurd (Finset.mem_univ ν) h), axisCoordSeam_linkEquiv, QuotientAddGroup.mk'_apply,
    axisCoord_mk]
  simp

omit [∀ μ, NeZero (m μ)] in
/-- **The trivialization of the coordinate torus is `1` on the cells of the brick at every doubled
offset**: for the cells `0 ≤ κ_μ < 2N_μ` of width `H` (`m_μ = N_μ H`) at the doubled offsets
`O_μ = c₀ + 2u_μ` (`c₀ = 0` or `-1`), `coordTorusTrivialization (2m) (-u) = 1` on the fermion sites
of every cell. -/
theorem coordTorusTrivialization_eq_one_of_cell {H : ℕ} {N : Fin 3 → ℕ}
    (hm : ∀ μ, m μ = N μ * H) {site : Fin 3 → Bool} {u O : Fin 3 → ℤ}
    (hO : ∀ μ, O μ = (bif site μ then 0 else -1) + 2 * u μ) (κ : ∀ μ, Fin (2 * N μ))
    {y : Fin 3 → ℤ}
    (hy : cube (intVec y) (1 / 2) ⊆ realCell coordFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)) :
    coordTorusTrivialization (fun μ ↦ 2 * m μ) (-u) y = 1 := by
  have hc : intVec y ∈ realCell coordFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ) :=
    hy fun i ↦ by simp
  have key : ∀ μ, (y + -u) μ / ((2 * m μ : ℕ) : ℤ) = 0 := by
    intro μ
    have h0 := hc μ
    rw [realDot_coordFrame] at h0
    simp only [intVec] at h0
    have h1 : O μ + 2 * (H : ℤ) * ((κ μ : ℕ) : ℤ) < 2 * y μ := by exact_mod_cast h0.1
    have h2 : 2 * y μ < O μ + 2 * (H : ℤ) * (((κ μ : ℕ) : ℤ) + 1) := by exact_mod_cast h0.2
    have hk : ((κ μ : ℕ) : ℤ) + 1 ≤ 2 * N μ := by have := (κ μ).isLt; omega
    have hP : 0 ≤ 2 * (H : ℤ) * ((κ μ : ℕ) : ℤ) := by positivity
    have hB : 2 * (H : ℤ) * (((κ μ : ℕ) : ℤ) + 1) ≤ 2 * (2 * (m μ : ℤ)) := by
      rw [hm μ]; push_cast; nlinarith
    generalize 2 * (H : ℤ) * ((κ μ : ℕ) : ℤ) = A at h1 hP
    generalize 2 * (H : ℤ) * (((κ μ : ℕ) : ℤ) + 1) = B at h2 hB
    have hc0 : (bif site μ then (0 : ℤ) else -1) = 0 ∨ (bif site μ then (0 : ℤ) else -1) = -1 := by
      cases site μ <;> simp
    rw [hO μ] at h1 h2
    refine Int.ediv_eq_zero_of_lt ?_ ?_ <;> simp only [Pi.add_apply, Pi.neg_apply] <;>
      push_cast <;> rcases hc0 with h | h <;> rw [h] at h1 h2 <;> omega
  simp only [coordTorusTrivialization, key, Finset.sum_const_zero, _root_.zpow_zero]

include hdvd in
/-- **The covering presentations of the coordinate torus exist** (the witness of the presentation
hypotheses of the source statements below): `τ_v^* τ_C` with `coordTorusTrivialization (2m) v`. -/
theorem exists_coordTorusQuot_presentation (v : Fin 3 → ℤ) :
    ∃ (τ : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → Circle) (β : (Fin 3 → ℤ) → Circle),
      (∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' Γ y, ν)) = (β y)⁻¹ * β (y + Pi.single ν 1)) ∧
      ∀ y μ, β (y + ((2 * m μ : ℕ) : ℤ) • Pi.single μ 1) = -β y :=
  ⟨_, _, pullbackLinkField_translate_prod_axisCoordSeam_linkEquiv hdvd v,
    coordTorusTrivialization_add_smul_single (L := fun μ ↦ 2 * m μ) v⟩

end CoordTorusCover

/-! ### The two sides at the source's objects -/

section CoordTorusSides

variable {Γ : AddSubgroup (Fin 3 → ℤ)} {m : Fin 3 → ℕ} [∀ μ, NeZero (m μ)]
  (hneg : ∀ μ, Γ.map (axisNeg μ).toAddMonoidHom = Γ)
  (hdvd : ∀ μ, ∀ γ ∈ Γ, ((2 * m μ : ℕ) : ℤ) ∣ γ μ)
  (hmem : ∀ μ, ((2 * m μ : ℕ) : ℤ) • (Pi.single μ 1 : Fin 3 → ℤ) ∈ Γ)
  (site : Fin 3 → Bool) {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ Γ)] [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × s)]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)]

open Classical in
/-- **The source's `Z_𝕋[∏_κ G_κ]` of the coordinate torus is the carrier's functional on the
translated background** ([QED3] eq:reg-functional, QED3.tex 31a47c5 L776–797, at `𝕋 = ℤ³ ⧸ Γ`,
`Γ` the coordinate torus `C(2m₀, 2m₁, 2m₂)`): for any covering presentation `(τ, β)` with the
source's characters `-1` and `F κ ∈ 𝒜(Q_κ)` (cells of width `H`, `m_μ = N_μ H`, doubled offsets
`O_μ = c₀ + 2u_μ`), the functional of the source's evaluations is the carrier's `quotRead`
functional on `τ_{-u}^* τ_C` (`coordTorusTrivialization_eq_one_of_cell`,
`chamberFunctional_prod_coverTwist_eq_quotRead`). -/
theorem chamberFunctional_coordTorusQuot_coverTwist_eq {H : ℕ} {N : Fin 3 → ℕ}
    (hm : ∀ μ, m μ = N μ * H) (w : Fin 4 → ℝ) (ρ M : ℝ) {u O : Fin 3 → ℤ}
    (hO : ∀ μ, O μ = (bif site μ then 0 else -1) + 2 * u μ)
    {F : (∀ i, Fin (2 * N i)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible s r ⊥
      (realCell coordFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)))
    {τ : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → Circle} {β : (Fin 3 → ℤ) → Circle}
    (hτ : ∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' Γ y, ν)) = (β y)⁻¹ * β (y + Pi.single ν 1))
    (hβ : ∀ y μ, β (y + ((2 * m μ : ℕ) : ℤ) • Pi.single μ 1) = -β y) :
    chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M τ r
        (fun q ↦ ((∏ κ, ⟨coverTwist (QuotientAddGroup.mk' Γ) β
          (liftRead (QuotientAddGroup.mk' Γ) (F κ) q),
          coverTwist_mem_even _ β (apply_mem_even_of_mem_admissible (hF κ) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) =
      chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) (QuotientAddGroup.mk' Γ (-u)))
          (∏ ν, axisCoordSeam ν (hdvd ν))) r
        (fun q ↦ ((∏ κ, ⟨quotRead (QuotientAddGroup.mk' Γ) r (F κ) q,
          quotRead_mem_even (hF κ) _ q⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) :=
  chamberFunctional_prod_coverTwist_eq_quotRead (QuotientAddGroup.mk'_surjective _) γ w ρ M hτ
    (pullbackLinkField_translate_prod_axisCoordSeam_linkEquiv hdvd (-u))
    (fun v g hg ↦ inv_mul_add_of_forall_dvd (L := fun μ ↦ 2 * m μ) hβ
      (coordTorusTrivialization_add_smul_single (-u)) v g
      fun μ ↦ hdvd μ g ((QuotientAddGroup.eq_zero_iff g).1 hg))
    hF (fun κ _ hy ↦ coordTorusTrivialization_eq_one_of_cell hm hO κ hy)

open Classical in
/-- **The source's `Z_𝕋[Fold_𝕋 G_κ]` of the coordinate torus is the carrier's fold of the
translated frame** ([QED3] `eq:slab-chessboard-norm`, QED3.tex 31a47c5 L2036–2041, at
`𝕋 = ℤ³ ⧸ Γ`): for any covering presentation `(τ, β)` with the source's characters, the functional
of the product over the cells `κ'` of the source's evaluations of the source's copies
`G^{[κ']}` of `F ∈ 𝒜(Q_κ)` (`coordCellCopy`) is the carrier's functional of the fold of the
translated wall copies on `τ_{-u}^* τ_C` (`cellMove_coordFrame_translate_eq_quotRead`,
`coordTorusTrivialization_eq_one_of_cell`, `chamberFunctional_prod_coverTwist_eq_quotRead`), for
every cell `κ` and every `F ∈ 𝒜(Q_κ)`. -/
theorem chamberFunctional_coordTorusQuot_coverTwist_fold_eq (hr : 0 < r) {H : ℕ}
    {N : Fin 3 → ℕ} (hm : ∀ μ, m μ = N μ * H) (w : Fin 4 → ℝ) (ρ M : ℝ) {u O : Fin 3 → ℤ}
    (hO : ∀ μ, O μ = (bif site μ then 0 else -1) + 2 * u μ)
    {τ : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → Circle} {β : (Fin 3 → ℤ) → Circle}
    (hτ : ∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' Γ y, ν)) = (β y)⁻¹ * β (y + Pi.single ν 1))
    (hβ : ∀ y μ, β (y + ((2 * m μ : ℕ) : ℤ) • Pi.single μ 1) = -β y) (κ : ∀ i, Fin (2 * N i))
    {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : F ∈ admissible s r ⊥ (realCell coordFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ))) :
    chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M τ r
        (fun q ↦ ((∏ κ' : ∀ i, Fin (2 * N i), ⟨coverTwist (QuotientAddGroup.mk' Γ) β
          (liftRead (QuotientAddGroup.mk' Γ) (coordCellCopy γ O (fun _ ↦ (H : ℤ)) κ κ' F) q),
          coverTwist_mem_even _ β (apply_mem_even_of_mem_admissible
            (coordCellCopy_mem_admissible O H κ κ' hF) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) =
      chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) (QuotientAddGroup.mk' Γ (-u)))
          (∏ ν, axisCoordSeam ν (hdvd ν))) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦ (shiftAut (QuotientAddGroup.mk' Γ (-u))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
              (coordFrameReflect hneg hdvd hmem site s r hγ hγγ c)
              (coordFrameReflectOne hneg hdvd hmem (fun _ ↦ H) site s r hγ hγγ c) ((j : ℕ) : ℤ)
                ((i : ℕ) : ℤ) (shiftAut (QuotientAddGroup.mk' Γ (-u)) x)))
          κ (fun q ↦ ⟨quotRead (QuotientAddGroup.mk' Γ) r F q, quotRead_mem_even hF _ q⟩)
            κ') q : _)) := by
  rw [chamberFunctional_prod_coverTwist_eq_quotRead (QuotientAddGroup.mk'_surjective _) γ w ρ M hτ
    (pullbackLinkField_translate_prod_axisCoordSeam_linkEquiv hdvd (-u))
    (fun v g hg ↦ inv_mul_add_of_forall_dvd (L := fun μ ↦ 2 * m μ) hβ
      (coordTorusTrivialization_add_smul_single (-u)) v g
      fun μ ↦ hdvd μ g ((QuotientAddGroup.eq_zero_iff g).1 hg))
    (fun κ' ↦ coordCellCopy_mem_admissible O H κ κ' hF)
    (fun κ' _ hy ↦ coordTorusTrivialization_eq_one_of_cell hm hO κ' hy)]
  congr 1
  funext q
  rw [Finset.prod_apply]
  congr 1
  refine Finset.prod_congr rfl fun κ' _ ↦ Subtype.ext ?_
  exact (cellMove_coordFrame_translate_eq_quotRead hneg hdvd hmem site r hγ hγγ hr.ne' u H hO κ
    κ' hF (fun _ ↦ rfl) q).symm

end CoordTorusSides

/-! ### The source statement on `C(a, b, c)` -/

section CoordRectSource

variable {m : Fin 3 → ℕ} [∀ μ, NeZero (m μ)]
  [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame fun ν ↦ ((2 * m ν : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame fun ν ↦ ((2 * m ν : ℕ) : ℤ)) ×
    SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]

open Classical in
open scoped ComplexOrder in
/-- **[QED3, eq:slab-chessboard-rectangular] on the rectangular tori `C(a, b, c)` of the
coordinate frame** (QED3.tex 31a47c5 L2047–2052; rectangular tori L2032–2035, `C(a, b, c)` with
periods `a e₁, b e₂, c e₃` and characters `-1` L2055–2056; cells `eq:slab-cells` L2020–2023;
copies and `Fold_𝕋` L2025–2041; the functional `eq:reg-functional` L776–797): for
`𝕋 = C(2m₀, 2m₁, 2m₂) = ℤ³ ⧸ frameLattice coordFrame (2m)` with `m_μ = N_μ H` (the periods
`2m_μ ∈ 2Hℤ`), the open coordinate cells of width `H` at EVERY doubled offset `O`
(`o_μ = O_μ/2 ∈ ½ℤ`, the admissible offsets of the coordinate frame, L612–613), `F κ ∈ 𝒜(Q_κ)`
(`eq:slab-admissible-product`), and ANY covering presentation `(τ, β)` of `𝕋` with the source's
characters (`exists_coordTorusQuot_presentation`),

  `|Z_𝕋[∏_κ G_κ]| ≤ ∏_κ Z_𝕋[Fold_𝕋 G_κ]^{1/N}`,  `N = ∏_μ 2N_μ`,

`G_κ` the source's evaluation of `F κ` and `Fold_𝕋 G_κ` the product of the source's evaluations of
the source's copies `coordCellCopy` (the translations and the reflections `Θ` in the walls of the
cells, L2025–2030); and the defining partition functions `Z_𝕋[Fold_𝕋 G_κ]` are nonnegative
(L2042–2044). Here `γ_μ = diag(σ_μ, -σ_μ)` (L744), `r > 0`, `w ≥ 0`, `|ρ| ≤ 1`, `M` arbitrary.
The carrier statement is `chamberFunctional_coordTorus_translate_chessboard_of_admissible` (the
offset `O` is the kind `site_μ = [O_μ even]` translated by `u_μ = (O_μ + 1)/2`,
`coordFrame_offset_eq`). -/
theorem norm_chamberFunctional_coordTorusRect_source_le_prod_fold {H : ℕ} {N : Fin 3 → ℕ}
    [∀ i, NeZero (N i)] (hm : ∀ μ, m μ = N μ * H) {r : ℝ} (hr : 0 < r) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ) (O : Fin 3 → ℤ)
    {F : (∀ i, Fin (2 * N i)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell coordFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)))
    {τ : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame fun ν ↦ ((2 * m ν : ℕ) : ℤ))
      (Fin 3) 1 → Circle} {β : (Fin 3 → ℤ) → Circle}
    (hτ : ∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (frameLattice coordFrame
      fun ν ↦ ((2 * m ν : ℕ) : ℤ)) y, ν)) = (β y)⁻¹ * β (y + Pi.single ν 1))
    (hβ : ∀ y μ, β (y + ((2 * m μ : ℕ) : ℤ) • Pi.single μ 1) = -β y) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (frameLattice coordFrame
          fun ν ↦ ((2 * m ν : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
        (fun q ↦ ((∏ κ, ⟨coverTwist (QuotientAddGroup.mk' (frameLattice coordFrame
          fun ν ↦ ((2 * m ν : ℕ) : ℤ))) β (liftRead (QuotientAddGroup.mk' (frameLattice
            coordFrame fun ν ↦ ((2 * m ν : ℕ) : ℤ))) (F κ) q),
          coverTwist_mem_even _ β (apply_mem_even_of_mem_admissible (hF κ) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _))‖ : ℝ) : ℂ) ≤
      ∏ κ : ∀ i, Fin (2 * N i), chamberFunctional (QuotientAddGroup.mk' (frameLattice coordFrame
        fun ν ↦ ((2 * m ν : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
        (fun q ↦ ((∏ κ' : ∀ i, Fin (2 * N i), ⟨coverTwist (QuotientAddGroup.mk' (frameLattice
          coordFrame fun ν ↦ ((2 * m ν : ℕ) : ℤ))) β (liftRead (QuotientAddGroup.mk'
            (frameLattice coordFrame fun ν ↦ ((2 * m ν : ℕ) : ℤ)))
            (coordCellCopy (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) O (fun _ ↦ (H : ℤ)) κ κ'
              (F κ)) q),
          coverTwist_mem_even _ β (apply_mem_even_of_mem_admissible
            (coordCellCopy_mem_admissible O H κ κ' (hF κ)) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) ^
          (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)) ∧
      ∀ κ : ∀ i, Fin (2 * N i), 0 ≤ chamberFunctional (QuotientAddGroup.mk' (frameLattice
        coordFrame fun ν ↦ ((2 * m ν : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
        w ρ M τ r (fun q ↦ ((∏ κ' : ∀ i, Fin (2 * N i), ⟨coverTwist (QuotientAddGroup.mk'
          (frameLattice coordFrame fun ν ↦ ((2 * m ν : ℕ) : ℤ))) β (liftRead
            (QuotientAddGroup.mk' (frameLattice coordFrame fun ν ↦ ((2 * m ν : ℕ) : ℤ)))
            (coordCellCopy (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) O (fun _ ↦ (H : ℤ)) κ κ'
              (F κ)) q),
          coverTwist_mem_even _ β (apply_mem_even_of_mem_admissible
            (coordCellCopy_mem_admissible O H κ κ' (hF κ)) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) := by
  have hdvd : ∀ μ, ∀ g ∈ frameLattice coordFrame (fun ν ↦ ((2 * m ν : ℕ) : ℤ)),
      ((2 * m μ : ℕ) : ℤ) ∣ g μ := fun μ _ hg ↦ dvd_of_mem_frameLattice_coordFrame μ hg
  have hneg : ∀ μ, (frameLattice coordFrame fun ν ↦ ((2 * m ν : ℕ) : ℤ)).map
      (axisNeg μ).toAddMonoidHom = frameLattice coordFrame fun ν ↦ ((2 * m ν : ℕ) : ℤ) :=
    fun μ ↦ map_axisNeg_frameLattice_coordFrame μ _
  have hmem : ∀ μ, ((2 * m μ : ℕ) : ℤ) • (Pi.single μ 1 : Fin 3 → ℤ) ∈
      frameLattice coordFrame fun ν ↦ ((2 * m ν : ℕ) : ℤ) :=
    fun μ ↦ smul_single_mem_frameLattice_coordFrame μ
  have key := chamberFunctional_coordTorus_translate_chessboard_of_admissible hneg hdvd hmem
    (fun μ ↦ decide (Even (O μ))) N r isHermitian_fromBlocks_pauli
    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) hm hw hρ M hr (fun μ ↦ (O μ + 1) / 2)
    (coordFrame_offset_eq O) (Λ := fun _ ↦ ⊥) hF
    (fun κ q ↦ ⟨quotRead _ r (F κ) q, quotRead_mem_even (hF κ) _ q⟩) (fun _ _ ↦ rfl)
  have hL := chamberFunctional_coordTorusQuot_coverTwist_eq hdvd (fun μ ↦ decide (Even (O μ)))
    hm w ρ M (u := fun μ ↦ (O μ + 1) / 2) (coordFrame_offset_eq O) hF hτ hβ
    (γ := fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
  have hR (κ : ∀ i, Fin (2 * N i)) := chamberFunctional_coordTorusQuot_coverTwist_fold_eq hneg
    hdvd hmem (fun μ ↦ decide (Even (O μ))) isHermitian_fromBlocks_pauli
    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) hr hm w ρ M (u := fun μ ↦ (O μ + 1) / 2)
    (coordFrame_offset_eq O) hτ hβ κ (hF κ)
  refine ⟨?_, fun κ ↦ (hR κ).symm ▸ key.2 κ⟩
  rw [hL, Finset.prod_congr rfl fun κ _ ↦ congrArg (· ^ (1 / ((∏ i, (2 * N i) : ℕ) : ℂ))) (hR κ)]
  convert key.1 using 4
  funext q
  simp only [Finset.prod_apply]

end CoordRectSource

end AbelianGauge
