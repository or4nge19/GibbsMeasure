/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalAmplification
public import GibbsMeasure.Model.AbelianGauge.AxisSiteChessboard
public import GibbsMeasure.Model.AbelianGauge.ElongatedTorusChessboard

/-!
# The numerator bound of the amplification

The second chessboard estimate in the proof of thm:diag-amplification (QED3.tex 31a47c5:3348–3371)
bounds every character term of the numerator of eq:diag-amplified-power:
`|Z_{D_i}[φ_β ∏_a G^{g_a}]| ≤ C^{N'_i} Z_{T_i}[1]`, `T_i = C(nᵢ/2, 2nᵢ, nᵢ)`.

* The source's evaluations on the quotient presentation of the rectangular torus
  (`map_isometrySubst_coverQuot_cubicQuotientIsometry`,
  `liftRead_pullbackConfig_cubicQuotientIsometry`,
  `map_isometrySubst_coverTwist_cubicQuotientIsometry`): `C(a, 4a, c) = ℤ³ ⧸ frameLattice` read
  as `∏ᵢ ℤ/mᵢ` (the torus of eq:diag-coordinate-bound), in every covering presentation
  (`seams_linkEquiv_coordTorusTrivialization`, `chamberFunctional_elongated_list_prod_coverTwist`).
* The source's coordinate copies of a cell of the brick (`mapsTo_coordMoveAff_coordCellLetter`,
  `mapsTo_coordWordAff_coordCellLetters`: the copy from the cell `κ` lies in the cell `κ'`) form a
  placement with free columns (`isPlacement_coordCellLetters`, QED3.tex 31a47c5:3307–3311), and
  the fold of a cell integrand `φ_{β'} G` is bounded by `C^{N''} ‖Z_C[1]‖`
  (`norm_chamberFunctional_elongated_coordFold_le`, :3360–3366).
* The geometry of the copies (`mapsTo_diagCellCopyAff`, `eq_of_mem_realCell_diagFrame_add`,
  `exists_diagTorus_coordBrick`, `eq_of_coordCell_diagCellCopyAff`: distinct coarse cells give
  distinct coordinate cells modulo the periods, :3297–3303) and their placement in the coordinate
  brick (`exists_coordBrick_diagCopies`, `exists_coordBrick_lift_closure`, :3351–3358).
* The algebra of a character term (`prod_exp_sum_image_eq_char`, `prod_smul_extend_eq`,
  `smul_extend_mem_admissible`, `coverTwist_liftRead_smul_extend`,
  `coverTwist_liftRead_obsTranslate_eq_quotRead`, `norm_le_prod_mul_of_le_prod_cpow`).
* `AbelianGauge.norm_chamberFunctional_char_diagCopies_le` (**the numerator bound of
  thm:diag-amplification**, :3348–3371): `|Z_{D_i}[φ_β ∏_a G^{g_a}]| ≤ C^{N'_i} Z_{T_i}[1]` for
  every character term, by the chessboard estimate from the adapted to the coordinate frame
  (`norm_chamberFunctional_diagTorus_source_le_prod_coordFold_of_two_le`).
* A box of negative radius: `exists_eq_algebraMap_of_mem_boxObsEven` (its even local integrands are
  scalars), `CoordinateBound.norm_le_of_algebraMap` (the coordinate bound bounds the scalar),
  `chamberFunctional_smul_algebraMap`.
* `AbelianGauge.diag_amplification_of_frame` (the amplification at the frame `(0, 0, -½)` or
  `(-1, 0, -½)`, for the offset class `c₀ + c₊` even or odd, for given widths at a radius `R ≥ 0`)
  and `AbelianGauge.diag_amplification` (**[QED3, thm:diag-amplification] as printed**, :3315–3328,
  with the source's hypotheses only: `Δ_i → 0`; the widths of eq:diag-coarse-widths exist; for
  EVERY choice of them a threshold, chosen before all other data, after which
  `|μ_i^t(G)| ≤ C γ_{t,i}(k)` for every offset vector, every `O` with a real support box
  `y_O + [-r_O, r_O]³`, `h > 8r_O + 8`, every `r, w, ρ, M`, every location, every `G` with the
  coordinate bound `C` in a box of radius `R` (any real `R`), every `t ≥ 0` and every covering
  presentation of `D_i` with the characters `-1`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm LatticeGauge RandomField
open scoped ComplexOrder

namespace AbelianGauge

/-! ### The source's evaluations on the quotient presentation of the rectangular torus -/

section CubicTransport

variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s]

/-- **The quotient presentation of the rectangular torus carries the quotient of the fermion
generators**: `ℓ_φ ∘ coverQuot (ℤⁿ⁺¹ ⧸ Γ) = coverQuot (∏ᵢ ℤ/Nᵢ)`, `φ = cubicQuotientIsometry N`
with the spin matrices `1`. -/
theorem map_isometrySubst_coverQuot_cubicQuotientIsometry (N : Fin (n + 1) → ℕ)
    [∀ i, NeZero (N i)] {Γ : AddSubgroup (Fin (n + 1) → ℤ)} (hΓ : (cubicProjHom N).ker = Γ)
    [Fintype ((Fin (n + 1) → ℤ) ⧸ Γ)] [DecidableEq ((Fin (n + 1) → ℤ) ⧸ Γ)]
    (ξ : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    ExteriorAlgebra.map (isometrySubst (cubicQuotientIsometry N hΓ) 1 1)
        (coverQuot (QuotientAddGroup.mk' Γ) ξ) = coverQuot (cubicProjHom N) ξ := by
  rw [← AlgHom.comp_apply, coverQuot, coverQuot, ExteriorAlgebra.map_comp_map]
  congr 2
  refine Finsupp.lhom_ext fun g a ↦ funext fun q ↦ ?_
  obtain ⟨⟨⟨⟨x, σ⟩, α⟩, i⟩, rfl⟩ := toLex.surjective g
  obtain ⟨⟨y, c'⟩, rfl⟩ := toLex.surjective q
  have he : AffineSignedPerm.chamberEquiv (cubicQuotientIsometry N hΓ).toEquiv
      (cubicQuotientIsometry N hΓ).signedPerm (QuotientAddGroup.mk' Γ x, σ) =
        (cubicProjHom N x, σ) := by
    simp only [AffineSignedPerm.chamberEquiv_apply, AffineSignedPerm.chamberMap,
      signedPerm_cubicQuotientIsometry, one_mul]
    rfl
  simp only [LinearMap.coe_comp, Function.comp_apply, isometrySubst, Matrix.one_kronecker_one,
    Matrix.transpose_one, ExteriorAlgebra.pairMap_one_one, LinearMap.id_apply,
    LinearEquiv.coe_coe, ExteriorAlgebra.relabel_apply]
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Finsupp.linearEquivFunOnFinite_apply, Finsupp.single_apply, ofLex_toLex]
  refine if_congr ?_ rfl rfl
  rw [toLex_inj, toLex_inj]
  refine (Equiv.eq_symm_apply (e := ((AffineSignedPerm.chamberEquiv
    (cubicQuotientIsometry N hΓ).toEquiv (cubicQuotientIsometry N hΓ).signedPerm).prodCongr
      (Equiv.refl s)).prodCongr (Equiv.refl (Fin 2))) (x := (y, c'))).trans ?_
  simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, he]

/-- **The reading of a gauge invariant function on the quotient presentation** of the rectangular
torus is its reading on `∏ᵢ ℤ/Nᵢ`: one lift on `ℤⁿ⁺¹` serves both. -/
theorem liftRead_pullbackConfig_cubicQuotientIsometry (N : Fin (n + 1) → ℕ) [∀ i, NeZero (N i)]
    {Γ : AddSubgroup (Fin (n + 1) → ℤ)} (hΓ : (cubicProjHom N).ker = Γ) {r : ℝ} (hr : r ≠ 0)
    {E : Type*} {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) → E}
    (hF : ∀ Â (l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℤ),
      F (Â + fun b ↦ r * coboundary (fun i ↦ Pi.single i 1) 0 l b) = F Â)
    (c : Configuration (fun μ ↦ cubicProjHom N (Pi.single μ 1)) r 1) :
    liftRead (QuotientAddGroup.mk' Γ) F (pullbackConfig (cubicQuotientIsometry N hΓ) r 1 c) =
      liftRead (cubicProjHom N) F c := by
  obtain ⟨Â, hÂ⟩ := exists_isLiftOn_univ (fun x i ↦ map_add (cubicProjHom N) x (Pi.single i 1)) c
  have hoZ : ∀ {k : ℕ} (I : Set.powersetCard (Fin (n + 1)) k),
      orientation (R := ℤ) (cubicQuotientIsometry N hΓ).dirs (cubicQuotientIsometry N hΓ).sign
        (I : Finset (Fin (n + 1))) = 1 := fun I ↦ orientation_refl_one _
  have hoR : ∀ {k : ℕ} (I : Set.powersetCard (Fin (n + 1)) k),
      orientation (R := ℝ) (cubicQuotientIsometry N hΓ).dirs (cubicQuotientIsometry N hΓ).sign
        (I : Finset (Fin (n + 1))) = 1 := fun I ↦ orientation_refl_one _
  have hÂ' : IsLiftOn (QuotientAddGroup.mk' Γ) (pullbackConfig (cubicQuotientIsometry N hΓ) r 1 c)
      Set.univ Set.univ Â := by
    refine ⟨fun b _ ↦ ?_, fun σ _ ↦ ?_⟩
    · rw [phase_pullbackConfig, hoZ, one_smul, QuotientAddGroup.mk'_apply,
        cellMap_cubicQuotientIsometry_mk]
      exact hÂ.1 b (Set.mem_univ _)
    · rw [fieldStrength_pullbackConfig, LatticeIsometry.pullback_eq, hoR, one_mul,
        QuotientAddGroup.mk'_apply, cellMap_cubicQuotientIsometry_mk]
      exact hÂ.2 σ (Set.mem_univ _)
  rw [liftRead_eq hr hF hÂ', liftRead_eq hr hF hÂ]

/-- **The source's evaluation in a covering presentation on the quotient presentation** of the
rectangular torus: `ℓ_φ (coverTwist (ℤⁿ⁺¹ ⧸ Γ) b ξ) = coverTwist (∏ᵢ ℤ/Nᵢ) b ξ`. -/
theorem map_isometrySubst_coverTwist_cubicQuotientIsometry (N : Fin (n + 1) → ℕ)
    [∀ i, NeZero (N i)] {Γ : AddSubgroup (Fin (n + 1) → ℤ)} (hΓ : (cubicProjHom N).ker = Γ)
    [Fintype ((Fin (n + 1) → ℤ) ⧸ Γ)] [DecidableEq ((Fin (n + 1) → ℤ) ⧸ Γ)]
    (b : (Fin (n + 1) → ℤ) → Circle) (ξ : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    ExteriorAlgebra.map (isometrySubst (cubicQuotientIsometry N hΓ) 1 1)
        (coverTwist (QuotientAddGroup.mk' Γ) b ξ) = coverTwist (cubicProjHom N) b ξ := by
  rw [coverTwist_apply, coverTwist_apply, map_isometrySubst_coverQuot_cubicQuotientIsometry]

end CubicTransport

/-! ### The elongated torus read as a rectangular torus -/

section Elongated

variable (a c : ℕ) [∀ i, NeZero (![a, 4 * a, c] i)]

/-- **The covering presentation of the three coordinate seams of `C(a, 4a, c)`**: on the link
`y → y + e_ν`, the background `∏_μ` (seam of `x_μ`) is `b(y)⁻¹ b(y + e_ν)`,
`b = coordTorusTrivialization (a, 4a, c) 0` (the source's characters `-1`,
`pullbackLinkField_cubicQuotientIsometry_elongated`). -/
theorem seams_linkEquiv_coordTorusTrivialization (y : Fin 3 → ℤ) (ν : Fin 3) :
    (axisCoordSeam 1 (coordTorus_dvd_one a c) * axisCoordSeam 2 (coordTorus_dvd_two a c) *
        axisCoordSeam 0 (coordTorus_dvd_zero a c))
        (linkEquiv (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c]) y, ν)) =
      (coordTorusTrivialization ![a, 4 * a, c] 0 y)⁻¹ *
        coordTorusTrivialization ![a, 4 * a, c] 0 (y + Pi.single ν 1) := by
  rw [← pullbackLinkField_cubicQuotientIsometry_elongated a c]
  have h := pullbackLinkField_linkEquiv_of_presentation
    (cubicQuotientIsometry ![a, 4 * a, c] (ker_cubicProjHom_elongated a c)) (g := 1)
    (fun v ↦ by rw [one_smul]; rfl) rfl rfl
    (fun v ν ↦ cubicBackground_linkEquiv_trivialization (L := ![a, 4 * a, c]) v ν) y ν
  rwa [one_smul, one_smul] at h

variable {s : Type*} [Fintype s] [DecidableEq s]
  [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
  [DecidableEq ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) ×
    SignedPerm (Fin 3)) × s)]
  [LinearOrder (((∀ i, ZMod (![a, 4 * a, c] i)) × SignedPerm (Fin 3)) × s)]

/-- **The functional of `C(a, 4a, c)` of an ordered product of the source's evaluations is that
of `∏ᵢ ℤ/mᵢ`, `m = (a, 4a, c)`**, in the presentation `b` of both backgrounds
(`chamberFunctional_elongated_eq_cubic`, `liftRead_pullbackConfig_cubicQuotientIsometry`,
`map_isometrySubst_coverTwist_cubicQuotientIsometry`). -/
theorem chamberFunctional_elongated_list_prod_coverTwist (γ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ) (ρ M : ℝ) {r : ℝ} (hr : 0 < r) {k : ℕ}
    (X : Fin k → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ))
    (hX : ∀ j Â (l : CubicalCell (Fin 3 → ℤ) (Fin 3) 0 → ℤ),
      X j (Â + fun b ↦ r * coboundary (fun i ↦ Pi.single i 1) 0 l b) = X j Â)
    (b : (Fin 3 → ℤ) → Circle) :
    chamberFunctional (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) γ w
        ρ M (axisCoordSeam 1 (coordTorus_dvd_one a c) * axisCoordSeam 2 (coordTorus_dvd_two a c) *
          axisCoordSeam 0 (coordTorus_dvd_zero a c)) r
        (fun q ↦ (List.ofFn fun j ↦ coverTwist (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) b (liftRead (QuotientAddGroup.mk'
            (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (X j) q)).prod) =
      chamberFunctional (cubicProjHom ![a, 4 * a, c]) γ w ρ M (cubicBackground ![a, 4 * a, c] 1)
        r (fun u ↦ (List.ofFn fun j ↦ coverTwist (cubicProjHom ![a, 4 * a, c]) b
          (liftRead (cubicProjHom ![a, 4 * a, c]) (X j) u)).prod) := by
  rw [chamberFunctional_elongated_eq_cubic a c γ w ρ M hr]
  refine congrArg (chamberFunctional _ γ w ρ M _ r) (funext fun u ↦ ?_)
  rw [map_list_prod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun j ↦ ?_))
  rw [Function.comp_apply, liftRead_pullbackConfig_cubicQuotientIsometry _ _ hr.ne' (hX j),
    map_isometrySubst_coverTwist_cubicQuotientIsometry]

end Elongated

/-! ### The source's coordinate copies of a cell of the brick form a placement -/

section Brick

open scoped Pointwise

/-- **The geometric element of a coordinate move carries the cell to the target cell**:
`coordMoveAff (coordCellLetter μ …)` maps the open coordinate cell `κv` (`κv_μ = κ`) into the open
cell `κv[μ := κ']` (`image_add_realCell_coordFrame_single`, `mapsTo_mirrorReflection_single`). -/
theorem mapsTo_coordMoveAff_coordCellLetter (O : Fin 3 → ℤ) (h : ℤ) (κv : Fin 3 → ℤ) (μ : Fin 3)
    {κ : ℕ} (hκ : κv μ = κ) (κ' : ℕ) :
    Set.MapsTo (coordMoveAff (coordCellLetter μ (O μ) h κ κ') • ·)
      (realCell coordFrame O (2 * h) κv) (realCell coordFrame O (2 * h)
        (Function.update κv μ κ')) := by
  unfold coordCellLetter
  split_ifs with he
  · intro x hx
    have hT := image_add_realCell_coordFrame_single O h κv μ ((κ' : ℤ) - κ)
    rw [hκ, add_sub_cancel] at hT
    rw [← hT]
    refine ⟨x, hx, ?_⟩
    change x + intVec (Pi.single μ (((κ' : ℤ) - κ) * h)) =
      AffineSignedPerm.translation (Pi.single μ (((κ' : ℤ) - κ) * h)) • x
    rw [translation_smul_real]
  · obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.1 he
    have hj : O μ + h * ((κ : ℤ) + κ' + 1) = O μ + 2 * h * ((t : ℤ) + 1) := by
      have : ((κ : ℤ) + κ' + 1) = 2 * ((t : ℤ) + 1) := by
        exact_mod_cast (by omega : κ + κ' + 1 = 2 * (t + 1))
      rw [this]; ring
    have hk : 2 * ((t : ℤ) + 1) - 1 - κv μ = κ' := by
      rw [hκ]
      have : (κ : ℤ) + κ' = 2 * t + 1 := by exact_mod_cast ht
      omega
    have hR := mapsTo_mirrorReflection_single O h κv μ ((t : ℤ) + 1)
    rw [hk, ← hj] at hR
    exact hR

/-- **The source's copy from the cell `κ` to the cell `κ'` carries the open cell `κ` into the open
cell `κ'`**: the geometric element `coordWordAff [ℓ₂, ℓ₁, ℓ₀]` of `coordCellCopy … κ κ'`. -/
theorem mapsTo_coordWordAff_coordCellLetters (O : Fin 3 → ℤ) (h : ℤ) {K : Fin 3 → ℕ}
    (κ κ' : ∀ μ, Fin (K μ)) :
    Set.MapsTo (coordWordAff [coordCellLetter 2 (O 2) h (κ 2) (κ' 2),
        coordCellLetter 1 (O 1) h (κ 1) (κ' 1), coordCellLetter 0 (O 0) h (κ 0) (κ' 0)] • ·)
      (realCell coordFrame O (2 * h) fun μ ↦ ((κ μ : ℕ) : ℤ))
      (realCell coordFrame O (2 * h) fun μ ↦ ((κ' μ : ℕ) : ℤ)) := by
  have a0 := mapsTo_coordMoveAff_coordCellLetter O h (fun μ ↦ ((κ μ : ℕ) : ℤ)) 0 rfl (κ' 0)
  have a1 := mapsTo_coordMoveAff_coordCellLetter O h (μ := 1) (κ := κ 1)
    (by rw [Function.update_of_ne (by decide)]) (κ' 1) (κv := Function.update
      (fun μ ↦ ((κ μ : ℕ) : ℤ)) 0 ((κ' 0 : ℕ) : ℤ))
  have a2 := mapsTo_coordMoveAff_coordCellLetter O h (μ := 2) (κ := κ 2)
    (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]) (κ' 2)
    (κv := Function.update (Function.update (fun μ ↦ ((κ μ : ℕ) : ℤ)) 0 ((κ' 0 : ℕ) : ℤ)) 1
      ((κ' 1 : ℕ) : ℤ))
  have hκ : Function.update (Function.update (Function.update (fun μ ↦ ((κ μ : ℕ) : ℤ)) 0
      ((κ' 0 : ℕ) : ℤ)) 1 ((κ' 1 : ℕ) : ℤ)) 2 ((κ' 2 : ℕ) : ℤ) = fun μ ↦ ((κ' μ : ℕ) : ℤ) := by
    funext μ; fin_cases μ <;> simp
  rw [hκ] at a2
  intro x hx
  simp only [coordWordAff_cons, coordWordAff_nil, mul_one, mul_smul]
  exact a2 (a1 (a0 hx))

/-- **The source's coordinate copies of a box in a cell of the brick form a placement**
(QED3.tex 31a47c5:3307–3311, "Folding one such box in the coordinate structure gives a disjoint
placement with free columns, since every image stays inside its open cell"): for a coordinate cell
structure with half-integer walls (odd doubled origins `o`) and width `h`, carried by the
rectangular torus with periods `L_μ = K_μ h`, whose nonzero periods are longer than the enlarged
cube, and a cube in the open cell `κ` of the brick `∏_μ Fin K_μ`, the images of the cube under the
copies to the cells `σ a` (`σ` an enumeration of the brick) are a placement. -/
theorem isPlacement_coordCellLetters {o : Fin 3 → ℤ} (ho : ∀ μ, Odd (o μ)) {h : ℤ} (hh : 0 < h)
    {K : Fin 3 → ℕ} {L : Fin 3 → ℤ} (hL : ∀ μ, L μ = K μ * h) {z : Fin 3 → ℝ} {ρ : ℝ}
    (hsys : ∀ γ ∈ frameLattice coordFrame L, γ ≠ 0 → ∃ i, 2 * ρ + 2 < |(γ i : ℝ)|)
    (κ : ∀ μ, Fin (K μ))
    (hbox : cube z ρ ⊆ realCell coordFrame o (2 * h) fun μ ↦ ((κ μ : ℕ) : ℤ))
    {k : ℕ} (σ : Fin k ≃ ∀ μ, Fin (K μ)) :
    IsPlacement (frameLattice coordFrame L) (cube z ρ) fun a ↦ coordWordAff
      [coordCellLetter 2 (o 2) h (κ 2) (σ a 2), coordCellLetter 1 (o 1) h (κ 1) (σ a 1),
        coordCellLetter 0 (o 0) h (κ 0) (σ a 0)] := by
  have himg : ∀ a, coordWordAff [coordCellLetter 2 (o 2) h (κ 2) (σ a 2),
      coordCellLetter 1 (o 1) h (κ 1) (σ a 1), coordCellLetter 0 (o 0) h (κ 0) (σ a 0)] •
        cube z ρ ⊆ realCell coordFrame o (2 * h) fun μ ↦ ((σ a μ : ℕ) : ℤ) := by
    rintro a _ ⟨x, hx, rfl⟩
    exact mapsTo_coordWordAff_coordCellLetters o h κ (σ a) (hbox hx)
  have hcut : ∀ γ ∈ frameLattice coordFrame L, ∀ μ, h ∣ γ μ := fun γ hγ μ ↦ by
    have := hγ μ
    rw [dotInt_coordFrame, hL μ] at this
    exact dvd_trans (dvd_mul_left h _) this
  refine ⟨⟨σ.symm κ⟩, inferInstance, fun a ↦ wallGroup_coordFrame_le_coordSubgroup o (2 * h)
    (coordWordAff_coordCellLetters_mem_wallGroup o h κ (σ a)),
    fun a ↦ (embeds_cube hsys).mono (smul_cube_subset _ _ _), fun j j' γ hγ hne ↦ ?_,
    fun μ ↦ exists_freeColumn ho hh hcut (fun a ↦ ⟨_, himg a⟩) μ⟩
  choose s₀ hs₀ using fun μ ↦ hγ μ
  have hs : ∀ μ, 2 * dotInt (coordFrame μ) γ = 2 * h * (K μ * s₀ μ) := fun μ ↦ by
    rw [hs₀ μ, hL μ]; ring
  have hsub : (· + intVec γ) '' (coordWordAff [coordCellLetter 2 (o 2) h (κ 2) (σ j 2),
      coordCellLetter 1 (o 1) h (κ 1) (σ j 1), coordCellLetter 0 (o 0) h (κ 0) (σ j 0)] •
        cube z ρ) ⊆ realCell coordFrame o (2 * h)
          ((fun μ ↦ ((σ j μ : ℕ) : ℤ)) + fun μ ↦ K μ * s₀ μ) := by
    rintro _ ⟨y, hy, rfl⟩
    exact add_mem_realCell (himg j hy) hs
  refine (disjoint_realCell (by linarith) fun hKK ↦ ?_).mono hsub (himg j')
  have hμ : ∀ μ, s₀ μ = 0 ∧ (σ j μ : ℕ) = σ j' μ := fun μ ↦ by
    have e := congrFun hKK μ
    simp only [Pi.add_apply] at e
    have h1 : ((σ j μ : ℕ) : ℤ) < K μ := by exact_mod_cast (σ j μ).isLt
    have h2 : ((σ j' μ : ℕ) : ℤ) < K μ := by exact_mod_cast (σ j' μ).isLt
    have h1' : (0 : ℤ) ≤ ((σ j μ : ℕ) : ℤ) := by positivity
    have h2' : (0 : ℤ) ≤ ((σ j' μ : ℕ) : ℤ) := by positivity
    have hK0 : (0 : ℤ) ≤ K μ := by positivity
    have hs0 : s₀ μ = 0 := by
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have : (K μ : ℤ) * s₀ μ ≤ -K μ := by nlinarith
        linarith
      · have : (K μ : ℤ) ≤ K μ * s₀ μ := by nlinarith
        linarith
    refine ⟨hs0, ?_⟩
    rw [hs0, mul_zero, add_zero] at e
    exact_mod_cast e
  have hjj : j = j' := σ.injective (funext fun μ ↦ Fin.ext (hμ μ).2)
  have hγ0 : γ = 0 := funext fun μ ↦ by
    have := hs₀ μ
    rw [dotInt_coordFrame, (hμ μ).1, mul_zero] at this
    exact this
  exact hne.elim (fun h ↦ h hjj) fun h ↦ h hγ0

end Brick

/-! ### The fold bound of a cell of the brick on the elongated torus -/

section CellFold

/-- **A product of even elements is an ordered product along an enumeration** of the index type
(`ExteriorAlgebra.coe_prod_univ_eq_prod_ofFn`). -/
theorem coe_prod_even_eq_prod_ofFn {M : Type*} [AddCommGroup M] [Module ℂ M] {ι : Type*}
    [Fintype ι] (G : ι → CliffordAlgebra.even (0 : QuadraticForm ℂ M)) :
    ((∏ i, G i : CliffordAlgebra.even (0 : QuadraticForm ℂ M)) : ExteriorAlgebra ℂ M) =
      (List.ofFn fun j ↦ (G ((Fintype.equivFin ι).symm j) : ExteriorAlgebra ℂ M)).prod := by
  rw [← ExteriorAlgebra.coe_prod_univ_eq_prod_ofFn]
  exact congrArg Subtype.val (Fintype.prod_equiv (Fintype.equivFin ι).symm
    (fun j ↦ G ((Fintype.equivFin ι).symm j)) G fun _ ↦ rfl).symm

variable (a c : ℕ) [∀ i, NeZero (![a, 4 * a, c] i)]
  [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
  [DecidableEq ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) ×
    SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]

/-- **The fold bound of a cell of the brick on `C(a, 4a, c)`** (QED3.tex 31a47c5:3360–3366, "A
cell with a copy of `G` has a fold consisting of a character and its coordinate images; the
geometry above supplies the free columns and disjoint embedding, so its fold is bounded by
`C^{N''_i} Z_{T_i}[1]`"): let the coordinate cells of width `H ≥ 2` with half-integer walls (odd
doubled origins `o`) form the brick `∏_μ Fin (2N_μ + 2)` of `C(a, 4a, c)`, and let
`F = φ_{β'} G` be a curvature character times an integrand `G` with the coordinate bound `C`
(eq:diag-coordinate-bound) in a cube of the open cell `κ`, shorter than the periods. Then the
source's fold of `F` (its copies `coordCellCopy` to every cell of the brick, read in the
presentation `coordTorusTrivialization (a, 4a, c) 0` of the seam background) satisfies
`‖Z_C[Fold_C F]‖ ≤ C^{N''} ‖Z_C[1]‖`, `N'' = ∏_μ (2N_μ + 2)`. Proof: the ordered product along an
enumeration of the brick (`coe_prod_even_eq_prod_ofFn`), `C(a, 4a, c)` read as `∏ᵢ ℤ/mᵢ`
(`chamberFunctional_elongated_list_prod_coverTwist`), the copies as words of the coordinate group
(`coordCellCopy_eq_coordWordObs`) forming a placement (`isPlacement_coordCellLetters`), and the
coordinate bound of `φ_{β'} G` (`CoordinateBound.character`) at the character `0` of the torus. -/
theorem norm_chamberFunctional_elongated_coordFold_le {r : ℝ} (hr : 0 < r) {w : Fin 4 → ℝ}
    {ρ M : ℝ} {H : ℕ} (hH : 2 ≤ H) {N : Fin 3 → ℕ}
    (ha : (a : ℤ) = (2 * N 0 + 2) * H) (ha' : 4 * (a : ℤ) = (2 * N 1 + 2) * H)
    (hc : (c : ℤ) = (2 * N 2 + 2) * H) {o : Fin 3 → ℤ} (ho : ∀ μ, Odd (o μ))
    (κ : ∀ μ, Fin (2 * N μ + 2))
    {G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)} {z : Fin 3 → ℝ} {ρ' C : ℝ}
    (hC : CoordinateBound r w ρ M G z ρ' C)
    (hbox : cube z ρ' ⊆ realCell coordFrame o (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ))
    (hsysa : 2 * ρ' + 2 < a) (hsysc : 2 * ρ' + 2 < c)
    (P : Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1)))
    (β' : CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1) → ℝ)
    {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hFG : F = fun Â ↦ Complex.exp ((∑ σ ∈ P,
      β' σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ : ℝ) * Complex.I) • G Â)
    (hF : F ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell coordFrame o (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ))) :
    ‖chamberFunctional (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c]))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (axisCoordSeam 1 (coordTorus_dvd_one a c) * axisCoordSeam 2 (coordTorus_dvd_two a c) *
          axisCoordSeam 0 (coordTorus_dvd_zero a c)) r
        (fun q ↦ ((∏ κ' : ∀ μ, Fin (2 * N μ + 2),
          ⟨coverTwist (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c]))
            (coordTorusTrivialization ![a, 4 * a, c] 0)
            (liftRead (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c]))
            (coordCellCopy (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) o
              (fun _ ↦ (H : ℤ)) κ κ' F) q),
          coverTwist_mem_even _ _ (apply_mem_even_of_mem_admissible
            (coordCellCopy_mem_admissible o H κ κ' hF) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _))‖ ≤
      C ^ (∏ μ, (2 * N μ + 2)) *
        ‖chamberFunctional (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c]))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
          (axisCoordSeam 1 (coordTorus_dvd_one a c) * axisCoordSeam 2 (coordTorus_dvd_two a c) *
            axisCoordSeam 0 (coordTorus_dvd_zero a c)) r 1‖ := by
  classical
  let _ : LinearOrder (((∀ i, ZMod (![a, 4 * a, c] i)) × SignedPerm (Fin 3)) ×
      (Fin 2 ⊕ Fin 2)) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  -- the ordered product along an enumeration of the brick, on `∏ᵢ ℤ/mᵢ`
  simp only [coe_prod_even_eq_prod_ofFn]
  have e1 := chamberFunctional_elongated_list_prod_coverTwist a c
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M hr
    (fun j ↦ coordCellCopy (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) o (fun _ ↦ (H : ℤ)) κ
      ((Fintype.equivFin (∀ μ, Fin (2 * N μ + 2))).symm j) F)
    (fun j Â l ↦ add_mul_coboundary_of_mem_admissible
      (coordCellCopy_mem_admissible o H κ _ hF) Â l) (coordTorusTrivialization ![a, 4 * a, c] 0)
  have e2 := chamberFunctional_elongated_eq_cubic a c (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
    w ρ M hr 1
  simp only [Pi.one_apply, map_one] at e2
  rw [e1, e2]
  -- the coordinate bound of `φ_{β'} G` at the character `0`
  have hL4 : ∀ μ, 4 ≤ (![a, 4 * a, c] : Fin 3 → ℕ) μ := fun μ ↦ by
    have h4 : (4 : ℤ) ≤ 2 * H := by omega
    fin_cases μ <;> simp <;> nlinarith
  have hLK : ∀ μ, ((![a, 4 * a, c] : Fin 3 → ℕ) μ : ℤ) = (2 * N μ + 2 : ℕ) * (H : ℤ) := fun μ ↦ by
    fin_cases μ <;> simp <;> linarith
  have hsys : ∀ γ ∈ frameLattice coordFrame (fun i ↦ ((![a, 4 * a, c] i : ℕ) : ℤ)), γ ≠ 0 →
      ∃ i, 2 * ρ' + 2 < |(γ i : ℝ)| := fun γ hγ h0 ↦ by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
    refine ⟨i, ?_⟩
    have hd := hγ i
    rw [dotInt_coordFrame] at hd
    have hle : ((![a, 4 * a, c] i : ℕ) : ℤ) ≤ |γ i| := Int.le_of_dvd (abs_pos.2 hi)
      ((dvd_abs _ _).2 hd)
    have hle' : (((![a, 4 * a, c] i : ℕ) : ℤ) : ℝ) ≤ |(γ i : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast hle
    have hai : 2 * ρ' + 2 < (((![a, 4 * a, c] i : ℕ) : ℤ) : ℝ) := by
      fin_cases i <;> simp <;> linarith
    linarith
  have hp := isPlacement_coordCellLetters ho (by positivity : (0 : ℤ) < H) hLK hsys κ hbox
    (Fintype.equivFin (∀ μ, Fin (2 * N μ + 2))).symm
  rw [← ker_cubicProjHom] at hp
  have key := (hC.character P β').2 ![a, 4 * a, c] hL4 (cubicBackground ![a, 4 * a, c] 1)
    (coordTorusTrivialization ![a, 4 * a, c] 0)
    (fun v ν ↦ cubicBackground_linkEquiv_trivialization v ν)
    (fun v μ ↦ coordTorusTrivialization_add_smul_single 0 v μ) _ _ hp 0
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Complex.ofReal_zero,
    Complex.exp_zero, one_smul] at key
  rw [← hFG] at key
  simp only [← coordCellCopy_eq_coordWordObs] at key
  have hk : Fintype.card (∀ μ, Fin (2 * N μ + 2)) = ∏ μ, (2 * N μ + 2) := by
    simp [Fintype.card_pi]
  have h1 := (Complex.le_def.1 key).1
  rw [Complex.ofReal_re] at h1
  refine h1.trans ((Complex.re_le_norm _).trans (le_of_eq ?_))
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hC.1, hk]
  rfl

end CellFold

/-! ### The geometry of the copies: diagonal cells, coordinate cells, the brick -/

section Geometry

open scoped Pointwise

/-- **A move of the frame `(0, 0, -½)` (or `(-1, 0, -½)`) carries the open coarse cell to the target
cell**:
`diagCellMoveAff H false oddMinus 0 c j i` maps the open cell `κ` (`κ_c = j`) of
`(diagFrame, (0, 0, -1), 2H)` into the open cell `κ[c := i]` (`image_add_realCell_diagFrameStep`,
`mapsTo_diagFrameCoverReflect`). -/
theorem mapsTo_diagCellMoveAff (H : ℕ) {oddMinus : Bool} (κ : Fin 3 → ℤ) (c : Fin 3) {j : ℤ}
    (hj : κ c = j)
    (i : ℤ) :
    Set.MapsTo (diagCellMoveAff H false oddMinus 0 c j i • ·)
      (realCell diagFrame ![bif oddMinus then -2 else 0, 0, -1] (2 * (H : ℤ)) κ)
      (realCell diagFrame ![bif oddMinus then -2 else 0, 0, -1] (2 * (H : ℤ))
        (Function.update κ c i)) := by
  subst hj
  unfold diagCellMoveAff
  split_ifs with he
  · intro x hx
    have hT := image_add_realCell_diagFrameStep ![bif oddMinus then -2 else 0, 0, -1] H κ c
      (-((κ c - i) / 2))
    have hk : κ c + 2 * (-((κ c - i) / 2)) = i := by obtain ⟨t, ht⟩ := he; omega
    rw [hk] at hT
    rw [← hT]
    exact ⟨x, hx, (translation_smul_real _ x).symm⟩
  · rw [neg_zero, translation_zero, mul_one, one_mul]
    intro x hx
    have hR := mapsTo_diagFrameCoverReflect false oddMinus H κ c
    simp only [Bool.cond_false] at hR
    have hT := image_add_realCell_diagFrameStep ![bif oddMinus then -2 else 0, 0, -1] H
        (Function.update κ c (-1 - κ c)) c
      ((κ c + i + 1) / 2)
    have hk : -1 - κ c + 2 * ((κ c + i + 1) / 2) = i := by
      rcases Int.not_even_iff_odd.1 he with ⟨t, ht⟩
      omega
    rw [Function.update_self, hk, Function.update_idem] at hT
    change (_ * _) • x ∈ _
    rw [mul_smul, ← hT]
    exact ⟨_, hR hx, (translation_smul_real _ _).symm⟩

/-- **The source's copy of the frame `(0, 0, -½)` (or `(-1, 0, -½)`) carries the open coarse cell
`κ` into the open
cell `κ'`** (`diagCellCopyAff`, the geometric element of `diagTorusCellCopy`). -/
theorem mapsTo_diagCellCopyAff (H : ℕ) {oddMinus : Bool} (κ κ' : Fin 3 → ℤ) :
    Set.MapsTo (diagCellCopyAff H false oddMinus 0 κ κ' • ·)
      (realCell diagFrame ![bif oddMinus then -2 else 0, 0, -1] (2 * (H : ℤ)) κ)
      (realCell diagFrame ![bif oddMinus then -2 else 0, 0, -1] (2 * (H : ℤ)) κ') := by
  have a0 := mapsTo_diagCellMoveAff H (oddMinus := oddMinus) κ 0 rfl (κ' 0)
  have a1 := mapsTo_diagCellMoveAff H (oddMinus := oddMinus) (Function.update κ 0 (κ' 0)) 1
    (j := κ 1) (by rw [Function.update_of_ne (by decide)]) (κ' 1)
  have a2 := mapsTo_diagCellMoveAff H (oddMinus := oddMinus)
    (Function.update (Function.update κ 0 (κ' 0)) 1 (κ' 1)) 2
    (j := κ 2) (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)])
    (κ' 2)
  have hκ : Function.update (Function.update (Function.update κ 0 (κ' 0)) 1 (κ' 1)) 2 (κ' 2) =
      κ' := by
    funext c; fin_cases c <;> simp
  rw [hκ] at a2
  intro x hx
  change diagCellCopyAff H false oddMinus 0 κ κ' • x ∈ _
  rw [diagCellCopyAff, mul_smul, mul_smul]
  exact a2 (a1 (a0 hx))

/-- **The coarse cells of the frame are distinct modulo the periods of `D(k', 2k', 2k')`**: if a
point of the open cell `κ₁` (`κ₁ᵢ < 2Nᵢ`) translated by a period lies in the open cell `κ₂`, then
`κ₁ = κ₂` (`k' = N₀ H`, `2k' = N₁ H`, `k' = N₂ H`). -/
theorem eq_of_mem_realCell_diagFrame_add {k' H : ℕ} {N : Fin 3 → ℕ} {B : Fin 3 → ℤ} (hH : 0 < H)
    (ha : k' = N 0 * H) (hb : 2 * k' = N 1 * H) (hm : k' = N 2 * H) (κ₁ κ₂ : ∀ i, Fin (2 * N i))
    {γ : Fin 3 → ℤ} (hγ : γ ∈ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))
    {x : Fin 3 → ℝ}
    (hx₁ : x ∈ realCell diagFrame B (2 * (H : ℤ)) fun i ↦ ((κ₁ i : ℕ) : ℤ))
    (hx₂ : x + intVec γ ∈ realCell diagFrame B (2 * (H : ℤ)) fun i ↦ ((κ₂ i : ℕ) : ℤ)) :
    κ₁ = κ₂ := by
  obtain ⟨⟨s₀, hs₀⟩, ⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩ := mem_diagTorus.1 hγ
  have hH' : (0 : ℤ) < H := by exact_mod_cast hH
  have e0 : (k' : ℤ) = N 0 * H := by exact_mod_cast ha
  have e1 : 2 * (k' : ℤ) = N 1 * H := by exact_mod_cast hb
  have e2 : (k' : ℤ) = N 2 * H := by exact_mod_cast hm
  push_cast at hs₁ hs₂
  let j : Fin 3 → ℤ := ![2 * N 0 * s₀, 2 * N 1 * s₁, 2 * N 2 * s₂]
  have hj : ∀ a, 2 * dotInt (diagFrame a) γ = 2 * (H : ℤ) * j a := fun a ↦ by
    fin_cases a
    · change 2 * dotInt (diagFrame 0) γ = 2 * (H : ℤ) * (2 * N 0 * s₀)
      rw [dotInt_diagFrame_zero]
      linear_combination 2 * hs₀ + 4 * s₀ * e0
    · change 2 * dotInt (diagFrame 1) γ = 2 * (H : ℤ) * (2 * N 1 * s₁)
      rw [dotInt_diagFrame_one]
      linear_combination 2 * hs₁ + 4 * s₁ * e1
    · change 2 * dotInt (diagFrame 2) γ = 2 * (H : ℤ) * (2 * N 2 * s₂)
      rw [dotInt_diagFrame_two]
      linear_combination 2 * hs₂ + 4 * s₂ * e2
  have h₃ := add_mem_realCell hx₁ hj
  by_contra hne
  have hne' : ((fun i ↦ ((κ₁ i : ℕ) : ℤ)) + j) ≠ fun i ↦ ((κ₂ i : ℕ) : ℤ) := by
    intro hKK
    refine hne (funext fun i ↦ Fin.ext ?_)
    have e := congrFun hKK i
    simp only [Pi.add_apply] at e
    have h1 : ((κ₁ i : ℕ) : ℤ) < 2 * N i := by exact_mod_cast (κ₁ i).isLt
    have h2 : ((κ₂ i : ℕ) : ℤ) < 2 * N i := by exact_mod_cast (κ₂ i).isLt
    have h1' : (0 : ℤ) ≤ ((κ₁ i : ℕ) : ℤ) := by positivity
    have h2' : (0 : ℤ) ≤ ((κ₂ i : ℕ) : ℤ) := by positivity
    have hN : (0 : ℤ) ≤ N i := by positivity
    have hji : ∃ s, j i = 2 * N i * s := by
      fin_cases i
      · exact ⟨s₀, rfl⟩
      · exact ⟨s₁, rfl⟩
      · exact ⟨s₂, rfl⟩
    obtain ⟨s, hs⟩ := hji
    rw [hs] at e
    have hs0 : s = 0 := by
      by_contra hs'
      rcases lt_or_gt_of_ne hs' with hlt | hlt
      · have : 2 * (N i : ℤ) * s ≤ -(2 * N i) := by nlinarith
        linarith
      · have : 2 * (N i : ℤ) ≤ 2 * N i * s := by nlinarith
        linarith
    rw [hs0, mul_zero, add_zero] at e
    exact_mod_cast e
  exact Set.disjoint_left.1 (disjoint_realCell (by linarith) hne') h₃ hx₂

/-- **A 0-cell lies in an open coordinate cell when its point does.** -/
theorem mk_mem_frameCell_coordFrame_zero {o κ : Fin 3 → ℤ} {W : ℤ} {x : Fin 3 → ℤ}
    (d : Set.powersetCard (Fin 3) 0) (h : intVec x ∈ realCell coordFrame o W κ) :
    (⟨x, d⟩ : CubicalCell (Fin 3 → ℤ) (Fin 3) 0) ∈ frameCell coordFrame o W κ 0 := by
  have hd : (d : Finset (Fin 3)) = ∅ := Finset.card_eq_zero.1 (Set.powersetCard.card_eq d)
  intro μ
  have h1 := h μ
  rw [realDot_coordFrame] at h1
  simp only [intVec] at h1
  refine ⟨?_, ?_⟩
  · rw [cellMin_coordFrame]
    exact_mod_cast h1.1
  · rw [cellMax_coordFrame, hd]
    simp only [Finset.notMem_empty, ↓reduceIte, add_zero]
    exact_mod_cast h1.2

/-- **The image of a 0-cell is the 0-cell of the image point.** -/
theorem cellEquiv_zero_site (g : AffineSignedPerm (Fin 3)) (c : CubicalCell (Fin 3 → ℤ) (Fin 3) 0) :
    (cellEquiv g 0 c).site = g • c.site := by
  have hd : (c.dirs : Finset (Fin 3)) = ∅ := Finset.card_eq_zero.1 (Set.powersetCard.card_eq _)
  rw [cellEquiv_apply, hd]
  simp [cornerShift]

/-- **The image of a cube under an affine signed permutation**: if `cube z R ⊆ cube y R₁`, then
`cube (g • z) R ⊆ cube (g • y) R₁`. -/
theorem cube_smul_subset_cube_smul (g : AffineSignedPerm (Fin 3)) {z y : Fin 3 → ℝ} {R R₁ : ℝ}
    (h : cube z R ⊆ cube y R₁) : cube (g • z) R ⊆ cube (g • y) R₁ := by
  intro x hx
  have h1 : g⁻¹ • x ∈ cube z R := by
    have := smul_cube_subset g⁻¹ (g • z) R ⟨x, hx, rfl⟩
    rwa [inv_smul_smul] at this
  have h2 : g • (g⁻¹ • x) ∈ cube (g • y) R₁ := smul_cube_subset g y R₁ ⟨_, h h1, rfl⟩
  rwa [smul_inv_smul] at h2

/-- **The brick of the coordinate structure is a fundamental domain of `D(A, 2A, 2A)` on the
coordinate cells**: for coordinate cells of width `h''` with `A = K₀ h''`, `4A = K₁ h''`,
`2A = K₂ h''`, every cell index `λ` is moved by a period `p` of `D(A, 2A, 2A)` to a cell `λ'` of the
brick `∏_μ Fin K_μ` (`p = h'' (λ' - λ)`). -/
theorem exists_diagTorus_coordBrick {A h'' : ℤ} (hh : 0 < h'') {K : Fin 3 → ℕ}
    (hK0 : (K 0 : ℤ) * h'' = A) (hK1 : (K 1 : ℤ) * h'' = 4 * A) (hK2 : (K 2 : ℤ) * h'' = 2 * A)
    (hpos : 0 < K 0) (lam : Fin 3 → ℤ) :
    ∃ p ∈ diagTorus A (2 * A) (2 * A), ∃ lam' : ∀ μ, Fin (K μ),
      ∀ μ, p μ = h'' * (((lam' μ : ℕ) : ℤ) - lam μ) := by
  have hK0' : (0 : ℤ) < K 0 := by exact_mod_cast hpos
  have e1 : (K 1 : ℤ) = 4 * K 0 := by
    have : (K 1 : ℤ) * h'' = 4 * K 0 * h'' := by rw [hK1, ← hK0]; ring
    exact mul_right_cancel₀ hh.ne' this
  have e2 : (K 2 : ℤ) = 2 * K 0 := by
    have : (K 2 : ℤ) * h'' = 2 * K 0 * h'' := by rw [hK2, ← hK0]; ring
    exact mul_right_cancel₀ hh.ne' this
  have hK1' : (0 : ℤ) < K 1 := by rw [e1]; positivity
  have hK2' : (0 : ℤ) < K 2 := by rw [e2]; positivity
  obtain ⟨q₀, r₀, hr₀, hr₀', e₀⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < K 0 ∧ lam 0 = K 0 * q + r :=
    ⟨_, _, Int.emod_nonneg _ hK0'.ne', Int.emod_lt_of_pos _ hK0', (Int.mul_ediv_add_emod _ _).symm⟩
  obtain ⟨q₁, r₁, hr₁, hr₁', e₁⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < K 1 ∧ lam 1 + K 0 * q₀ = K 1 * q + r :=
    ⟨_, _, Int.emod_nonneg _ hK1'.ne', Int.emod_lt_of_pos _ hK1', (Int.mul_ediv_add_emod _ _).symm⟩
  obtain ⟨q₂, r₂, hr₂, hr₂', e₂⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < K 2 ∧ lam 2 = K 2 * q + r :=
    ⟨_, _, Int.emod_nonneg _ hK2'.ne', Int.emod_lt_of_pos _ hK2', (Int.mul_ediv_add_emod _ _).symm⟩
  let lam' : ∀ μ, Fin (K μ) := fun μ ↦ ⟨(![r₀, r₁, r₂] μ).toNat, by fin_cases μ <;> simp <;> omega⟩
  have hl' : ∀ μ, ((lam' μ : ℕ) : ℤ) = ![r₀, r₁, r₂] μ := fun μ ↦ by
    fin_cases μ <;> simp [lam'] <;> omega
  refine ⟨![h'' * (r₀ - lam 0), h'' * (r₁ - lam 1), h'' * (r₂ - lam 2)],
    mem_diagTorus.2 ⟨⟨-q₀ + 2 * q₁, ?_⟩, ⟨-q₁, ?_⟩, ⟨-q₂, ?_⟩⟩, lam', fun μ ↦ ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-h'') * e₀ + h'' * e₁ + h'' * q₁ * e1 + (-2 * q₀ + 4 * q₁) * hK0
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-h'') * e₀ + (-h'') * e₁ + (-h'' * q₁) * e1 + (-4 * q₁) * hK0
  · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linear_combination (-h'') * e₂ + (-h'' * q₂) * e2 + (-2 * q₂) * hK0
  · rw [hl']
    fin_cases μ <;> simp

end Geometry

/-- **A period of `D(a, b, 2m)` multiplies the covering trivialization by a sign**:
`b(y + p) = ε b(y)`, `ε = ±1` (`p` crosses whole fundamental boxes of the heights). -/
theorem exists_sign_diagTorusTrivialization_add (a b m : ℕ) [NeZero a] [NeZero b] [NeZero m]
    (v : Fin 3 → ℤ) {p : Fin 3 → ℤ} (hp : p ∈ diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)) :
    ∃ ε : Circle, ε * ε = 1 ∧
      ∀ y, diagTorusTrivialization a b m v (y + p) = ε * diagTorusTrivialization a b m v y := by
  obtain ⟨⟨s₀, hs₀⟩, ⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩ := mem_diagTorus.1 hp
  have hN0 : ((2 * a : ℕ) : ℤ) ≠ 0 := by have := NeZero.ne a; omega
  have hN1 : ((2 * b : ℕ) : ℤ) ≠ 0 := by have := NeZero.ne b; omega
  have hN2 : ((2 * m : ℕ) : ℤ) ≠ 0 := by have := NeZero.ne m; omega
  refine ⟨(-1) ^ (s₀ + s₁ + s₂), ?_, fun y ↦ ?_⟩
  · rw [← mul_zpow, neg_mul_neg, one_mul, _root_.one_zpow]
  have h0 : (y + p - v) 0 - (y + p - v) 1 = ((y - v) 0 - (y - v) 1) + ((2 * a : ℕ) : ℤ) * s₀ := by
    simp only [Pi.add_apply, Pi.sub_apply]; push_cast; linear_combination hs₀
  have h1 : (y + p - v) 0 + (y + p - v) 1 = ((y - v) 0 + (y - v) 1) + ((2 * b : ℕ) : ℤ) * s₁ := by
    simp only [Pi.add_apply, Pi.sub_apply]; push_cast; linear_combination hs₁
  have h2 : (y + p - v) 2 = (y - v) 2 + ((2 * m : ℕ) : ℤ) * s₂ := by
    simp only [Pi.add_apply, Pi.sub_apply]; linear_combination hs₂
  unfold diagTorusTrivialization
  rw [h0, h1, h2, Int.add_mul_ediv_left _ _ hN0, Int.add_mul_ediv_left _ _ hN1,
    Int.add_mul_ediv_left _ _ hN2, ← _root_.zpow_add]
  congr 1
  ring

/-! ### The copies in distinct coordinate cells -/

section Distinct

variable {oddMinus : Bool}

open scoped Pointwise

/-- **A translate of a cell of a coordinate structure by a multiple of the width** is the cell of
the translated index. -/
theorem mk_add_mem_frameCell_coordFrame {o κ : Fin 3 → ℤ} {W : ℤ} {k : ℕ}
    {c : CubicalCell (Fin 3 → ℤ) (Fin 3) k} (hc : c ∈ frameCell coordFrame o W κ k)
    {p j : Fin 3 → ℤ} (hp : ∀ μ, 2 * p μ = W * j μ) :
    (⟨c.site + p, c.dirs⟩ : CubicalCell (Fin 3 → ℤ) (Fin 3) k) ∈
      frameCell coordFrame o W (κ + j) k := by
  intro μ
  have h1 := (hc μ).1
  have h2 := (hc μ).2
  rw [cellMin_coordFrame] at h1
  rw [cellMax_coordFrame] at h2
  have e := hp μ
  refine ⟨?_, ?_⟩
  · rw [cellMin_coordFrame]
    simp only [Pi.add_apply]
    linarith
  · rw [cellMax_coordFrame]
    simp only [Pi.add_apply]
    linarith

/-- **The closed cube of a cell of an open coordinate cell lies in the real open cell.** -/
theorem cellSet_subset_realCell_coordFrame {o κ : Fin 3 → ℤ} {W : ℤ} {k : ℕ}
    {c : CubicalCell (Fin 3 → ℤ) (Fin 3) k} (hc : c ∈ frameCell coordFrame o W κ k) :
    cellSet c ⊆ realCell coordFrame o W κ := by
  intro x hx μ
  have h1 := (hc μ).1
  have h2 := (hc μ).2
  rw [cellMin_coordFrame] at h1
  rw [cellMax_coordFrame] at h2
  rw [realDot_coordFrame]
  obtain ⟨hin, hout⟩ := hx μ
  have c1 : ((o μ + W * κ μ : ℤ) : ℝ) < 2 * (c.site μ : ℝ) := by exact_mod_cast h1
  by_cases hμ : μ ∈ (c.dirs : Finset (Fin 3))
  · obtain ⟨hl, hu⟩ := hin hμ
    simp only [hμ, ↓reduceIte] at h2
    have c2 : 2 * ((c.site μ : ℝ) + 1) < ((o μ + W * (κ μ + 1) : ℤ) : ℝ) := by exact_mod_cast h2
    constructor <;> linarith
  · simp only [hμ, ↓reduceIte, add_zero] at h2
    have c2 : 2 * (c.site μ : ℝ) < ((o μ + W * (κ μ + 1) : ℤ) : ℝ) := by exact_mod_cast h2
    rw [hout hμ]
    exact ⟨c1, c2⟩

/-- **A cube inside another has the smaller radius** (when it is not empty). -/
theorem le_of_cube_subset_cube {z y : Fin 3 → ℝ} {R R₁ : ℝ} (hR : 0 ≤ R)
    (h : cube z R ⊆ cube y R₁) : R ≤ R₁ := by
  have hp : (fun i ↦ z i + if i = 0 then R else 0) ∈ cube z R := fun i ↦ by
    beta_reduce; split_ifs <;> simp [abs_of_nonneg hR, hR]
  have hm : (fun i ↦ z i - if i = 0 then R else 0) ∈ cube z R := fun i ↦ by
    beta_reduce; split_ifs <;> simp [abs_of_nonneg hR, hR]
  have h1 := abs_le.1 (h hp 0)
  have h2 := abs_le.1 (h hm 0)
  simp only [↓reduceIte] at h1 h2
  linarith [h1.1, h1.2, h2.1, h2.2]

/-- **The centre of an open coordinate cell lies in it**. -/
theorem cube_center_subset_realCell_coordFrame {o κ : Fin 3 → ℤ} {h'' : ℤ} (hh : 0 < h'') :
    cube (fun μ ↦ ((o μ + 2 * h'' * κ μ + h'' : ℤ) : ℝ) / 2) 0 ⊆
      realCell coordFrame o (2 * h'') κ := by
  refine cube_subset_realCell_coordFrame fun μ ↦ ?_
  have hh' : (0 : ℝ) < h'' := by exact_mod_cast hh
  push_cast
  constructor <;> linarith

/-- **Distinct coarse cells give distinct coordinate cells modulo the periods** (QED3.tex
31a47c5:3297–3303, "coarse diagonal cells distinct modulo the periods have their boxes in coordinate
cells distinct modulo those periods"): for the compatible data at the frame `(0, 0, -½)` (or
`(-1, 0, -½)`, `oddMinus`; coarse
width `H = q h''`, `q ≥ 16`) on `D(k', 2k', 2k')`, if the centres of the boxes of the copies to the
coarse cells `κ₁, κ₂` of the brick lie in coordinate cells `λ₁, λ₂` with `λ₁ ≡ λ₂` modulo a period
`γ` (`γ = h'' (λ₂ - λ₁)`), then `κ₁ = κ₂` (`CompatibleData.eq_of_mem_coordCell`: the copies differ
by `τ_γ`; `mapsTo_diagCellCopyAff`, `eq_of_mem_realCell_diagFrame_add`). -/
theorem eq_of_coordCell_diagCellCopyAff {A₁ : Fin 3 → ℤ} {h : ℕ} {h'' R₁ rO : ℤ}
    {y₁ yO₁ t₁ o tO : Fin 3 → ℤ}
    (hD : CompatibleData A₁ h h'' R₁ rO y₁ yO₁ ![bif oddMinus then -2 else 0, 0, -1] t₁ o tO)
    (hh : 0 < h) (hR₁ : 0 ≤ R₁)
    (hL : 2 * R₁ + 6 * h ≤ h'' + 2) {k' H : ℕ} {N : Fin 3 → ℕ} (hH : 0 < H) {q : ℤ}
    (hq : 16 ≤ q) (hHq : (H : ℤ) = q * h'') (ha : k' = N 0 * H) (hb : 2 * k' = N 1 * H)
    (hm : k' = N 2 * H) (κ₁ κ₂ : ∀ i, Fin (2 * N i)) {l₁ l₂ : Fin 3 → ℤ}
    (h₁ : intVec (diagCellCopyAff H false oddMinus 0 0 (fun i ↦ ((κ₁ i : ℕ) : ℤ)) • y₁) ∈
      realCell coordFrame o (2 * h'') l₁)
    (h₂ : intVec (diagCellCopyAff H false oddMinus 0 0 (fun i ↦ ((κ₂ i : ℕ) : ℤ)) • y₁) ∈
      realCell coordFrame o (2 * h'') l₂)
    {γ : Fin 3 → ℤ} (hγ : γ ∈ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))
    (hl : ∀ μ, γ μ = h'' * (l₂ μ - l₁ μ)) : κ₁ = κ₂ := by
  have hh' : (0 : ℤ) < h := by exact_mod_cast hh
  have hh'' : 0 < h'' := by linarith
  have hW : 2 * (H : ℤ) = 2 * q * h'' := by rw [hHq]; ring
  have hg₁ : diagCellCopyAff H false oddMinus 0 0 (fun i ↦ ((κ₁ i : ℕ) : ℤ)) ∈
      wallGroup diagFrame ![bif oddMinus then -2 else 0, 0, -1] (2 * q * h'') := by
    rw [← hW]; exact diagCellCopyAff_mem_wallGroup H 0 _
  have hg₂ : diagCellCopyAff H false oddMinus 0 0 (fun i ↦ ((κ₂ i : ℕ) : ℤ)) ∈
      wallGroup diagFrame ![bif oddMinus then -2 else 0, 0, -1] (2 * q * h'') := by
    rw [← hW]; exact diagCellCopyAff_mem_wallGroup H 0 _
  -- the translated image of the box centre lies in the cell of the second image
  have h₁' : intVec ((translation γ * diagCellCopyAff H false oddMinus 0 0
      (fun i ↦ ((κ₁ i : ℕ) : ℤ))) • y₁) ∈ realCell coordFrame o (2 * h'') l₂ := by
    rw [mul_smul, translation_smul_int, intVec_add]
    have := add_mem_realCell h₁ (γ := γ) (j := l₂ - l₁) fun μ ↦ by
      rw [dotInt_coordFrame, hl μ, Pi.sub_apply]; ring
    rwa [add_sub_cancel] at this
  -- the 0-cell of the box centre
  let c₀ : CubicalCell (Fin 3 → ℤ) (Fin 3) 0 :=
    ⟨y₁, Set.powersetCard.ofCard (s := ∅) Finset.card_empty⟩
  have hd₀ : (c₀.dirs : Finset (Fin 3)) = ∅ :=
    Finset.card_eq_zero.1 (Set.powersetCard.card_eq _)
  have hc₀ : c₀ ∈ coordBox y₁ (2 * R₁ + 1) 0 := fun μ ↦ by
    refine ⟨?_, ?_⟩
    · rw [cellMin_coordFrame]
      change 2 * y₁ μ - (2 * R₁ + 1) < 2 * y₁ μ
      linarith
    · rw [cellMax_coordFrame, hd₀]
      simp only [Finset.notMem_empty, ↓reduceIte, add_zero]
      change 2 * y₁ μ < 2 * y₁ μ + (2 * R₁ + 1)
      linarith
  have hm' : q * h'' ∣ (k' : ℤ) := ⟨N 0, by rw [← hHq, ha]; push_cast; ring⟩
  have hγ' : γ ∈ adaptedTorus (k' : ℤ) := by
    have e : ((2 * k' : ℕ) : ℤ) = 2 * (k' : ℤ) := by push_cast; ring
    rw [e] at hγ
    exact hγ
  have f₁ : cellEquiv (translation γ * diagCellCopyAff H false oddMinus 0 0
      (fun i ↦ ((κ₁ i : ℕ) : ℤ))) 0 c₀ ∈ frameCell coordFrame o (2 * h'') l₂ 0 := by
    have hs := cellEquiv_zero_site (translation γ * diagCellCopyAff H false oddMinus 0 0
      (fun i ↦ ((κ₁ i : ℕ) : ℤ))) c₀
    exact mk_mem_frameCell_coordFrame_zero (W := 2 * h'') (κ := l₂) (o := o)
      (x := (cellEquiv (translation γ * diagCellCopyAff H false oddMinus 0 0
        (fun i ↦ ((κ₁ i : ℕ) : ℤ))) 0 c₀).site) _ (by rw [hs]; exact h₁')
  have f₂ : cellEquiv (diagCellCopyAff H false oddMinus 0 0 (fun i ↦ ((κ₂ i : ℕ) : ℤ))) 0 c₀ ∈
      frameCell coordFrame o (2 * h'') l₂ 0 := by
    have hs := cellEquiv_zero_site (diagCellCopyAff H false oddMinus 0 0
      (fun i ↦ ((κ₂ i : ℕ) : ℤ))) c₀
    exact mk_mem_frameCell_coordFrame_zero (W := 2 * h'') (κ := l₂) (o := o)
      (x := (cellEquiv (diagCellCopyAff H false oddMinus 0 0
        (fun i ↦ ((κ₂ i : ℕ) : ℤ))) 0 c₀).site) _ (by rw [hs]; exact h₂)
  have key := hD.eq_of_mem_coordCell hh hR₁ hL hq hm' hg₁ hg₂ hγ' hc₀ f₁ f₂
  -- the diagonal cells of the two copies differ by the period
  have hx : intVec y₁ ∈
      realCell diagFrame ![bif oddMinus then -2 else 0, 0, -1] (2 * (H : ℤ)) 0 := by
    refine hD.cube_subset_realCell_frame hh hR₁ hL (H := (H : ℤ)) (by rw [hHq]; nlinarith)
      fun i ↦ ?_
    simp only [sub_self, abs_zero]
    exact_mod_cast hR₁
  have m₁ : diagCellCopyAff H false oddMinus 0 0 (fun i ↦ ((κ₁ i : ℕ) : ℤ)) • intVec y₁ ∈
      realCell diagFrame ![bif oddMinus then -2 else 0, 0, -1] (2 * (H : ℤ))
        fun i ↦ ((κ₁ i : ℕ) : ℤ) :=
    mapsTo_diagCellCopyAff H 0 _ hx
  have m₂ : diagCellCopyAff H false oddMinus 0 0 (fun i ↦ ((κ₂ i : ℕ) : ℤ)) • intVec y₁ ∈
      realCell diagFrame ![bif oddMinus then -2 else 0, 0, -1] (2 * (H : ℤ))
        fun i ↦ ((κ₂ i : ℕ) : ℤ) :=
    mapsTo_diagCellCopyAff H 0 _ hx
  rw [key, mul_smul, translation_smul_real] at m₂
  exact eq_of_mem_realCell_diagFrame_add hH ha hb hm κ₁ κ₂ hγ m₁ m₂

end Distinct

/-! ### The algebra of the second chessboard estimate -/

section Algebra

/-- **The character of a torus cochain split over cells** (QED3.tex 31a47c5:3354–3356, "For each
character term, collect its factors by coordinate cells"): if every plaquette `τ` of the support of
`β` has a lift `lift τ` (`proj (lift τ) = τ`) and a cell `cell τ`, the product over the cells of the
characters of the lifts in the cell is `φ_β`. -/
theorem prod_exp_sum_image_eq_char {S T Λ : Type*} [DecidableEq T] [Fintype Λ] [DecidableEq Λ]
    (β : S →₀ ℝ) (F : S → ℝ) (lift : β.support → T) (proj : T → S)
    (hproj : ∀ τ, proj (lift τ) = τ) (cell : β.support → Λ) :
    ∏ l : Λ, Complex.exp ((∑ σ ∈ (Finset.univ.filter fun τ ↦ cell τ = l).image lift,
      β (proj σ) * F (proj σ) : ℝ) * Complex.I) = char β F := by
  have hinj : Function.Injective lift := fun τ τ' h ↦ Subtype.ext (by
    have := congrArg proj h
    rwa [hproj, hproj] at this)
  rw [char_apply, ← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]
  congr 3
  simp only [Finset.sum_image fun τ _ τ' _ h ↦ hinj h, hproj]
  rw [Finset.sum_fiberwise, pairing_apply, ← Finset.sum_coe_sort β.support]

/-- **A product of scalar multiples of the factors placed by an injection** in a commutative
algebra: `∏_l c_l • (extend ι X 1) l = (∏_l c_l) • ∏_k X_k`. -/
theorem prod_smul_extend_eq {E : Type*} [CommRing E] [Algebra ℂ E] {Λ K : Type*} [Fintype Λ]
    [Fintype K] (ι : K → Λ) (hι : Function.Injective ι) (c : Λ → ℂ) (X : K → E) :
    ∏ l, (c l • Function.extend ι X 1 l) = (∏ l, c l) • ∏ k, X k := by
  classical
  simp only [Algebra.smul_def, Finset.prod_mul_distrib, map_prod]
  congr 1
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image ι)) fun l _ hl ↦ ?_,
    Finset.prod_image fun k _ k' _ h ↦ hι h]
  · exact Finset.prod_congr rfl fun k _ ↦ hι.extend_apply X 1 k
  · rw [Function.extend_apply' _ _ _ fun ⟨k, hk⟩ ↦ hl (Finset.mem_image.2 ⟨k,
      Finset.mem_univ _, hk⟩), Pi.one_apply]

/-- **The product of the cell bounds of the second chessboard estimate** (QED3.tex
31a47c5:3366–3367, "Taking the chessboard roots and multiplying the cell contributions"): if
`‖X‖ ≤ ∏_l Z_l^{1/n}` in the order of `ℂ` and `‖Z_l‖ ≤ C_l^n Z₁`, `n` the number of cells, then
`‖X‖ ≤ (∏_l C_l) Z₁`. -/
theorem norm_le_prod_mul_of_le_prod_cpow {Λ : Type*} [Fintype Λ] {n : ℕ}
    (hn : Fintype.card Λ = n) (hn0 : n ≠ 0) {X : ℂ} {Z : Λ → ℂ} {Z₁ : ℝ} {Cf : Λ → ℝ}
    (hC : ∀ l, 0 ≤ Cf l) (hZ₁ : 0 ≤ Z₁)
    (h : ((‖X‖ : ℝ) : ℂ) ≤ ∏ l, Z l ^ (1 / (n : ℂ)))
    (hZ : ∀ l, ‖Z l‖ ≤ Cf l ^ n * Z₁) :
    ‖X‖ ≤ (∏ l, Cf l) * Z₁ := by
  have h1 := (Complex.le_def.1 h).1
  rw [Complex.ofReal_re] at h1
  have he : (1 / (n : ℂ)) = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  refine h1.trans ((Complex.re_le_norm _).trans ?_)
  rw [norm_prod]
  calc ∏ l, ‖Z l ^ (1 / (n : ℂ))‖ = ∏ l, ‖Z l‖ ^ ((n : ℝ)⁻¹) :=
        Finset.prod_congr rfl fun l _ ↦ by rw [he, Complex.norm_cpow_real]
    _ ≤ ∏ l, (Cf l ^ n * Z₁) ^ ((n : ℝ)⁻¹) :=
        Finset.prod_le_prod₀ (fun l _ ↦ by positivity) fun l _ ↦
          Real.rpow_le_rpow (norm_nonneg _) (hZ l) (by positivity)
    _ = ∏ l, (Cf l * Z₁ ^ ((n : ℝ)⁻¹)) := Finset.prod_congr rfl fun l _ ↦ by
        rw [Real.mul_rpow (pow_nonneg (hC l) n) hZ₁, Real.pow_rpow_inv_natCast (hC l) hn0]
    _ = (∏ l, Cf l) * Z₁ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hn,
          Real.rpow_inv_natCast_pow hZ₁ hn0]

/-- **A real bound read in the order of `ℂ`**: `‖X‖ ≤ C^N ‖Z‖` and `Z > 0` give
`(‖X‖ : ℂ) ≤ C^N Z`. -/
theorem ofReal_norm_le_pow_mul_of_le {X Z : ℂ} {C : ℝ} {N : ℕ} (hZ : 0 < Z)
    (h : ‖X‖ ≤ C ^ N * ‖Z‖) : ((‖X‖ : ℝ) : ℂ) ≤ (C : ℂ) ^ N * Z := by
  have hZr : Z = ((‖Z‖ : ℝ) : ℂ) := by
    rw [← Complex.re_eq_norm.2 hZ.le]
    exact Complex.ext rfl (Complex.lt_def.1 hZ).2.symm
  rw [hZr, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  exact Complex.real_le_real.2 h

end Algebra

/-! ### The cell integrands of a character term -/

section CellIntegrand

/-- **The product of the extension by `1` of a family placed by an injection**:
`∏_l (extend ι f 1) l = ∏_k f k`. -/
theorem prod_extend_one {M : Type*} [CommMonoid M] {Λ K : Type*} [Fintype Λ] [Fintype K]
    (ι : K → Λ) (hι : Function.Injective ι) (f : K → M) :
    ∏ l, Function.extend ι f 1 l = ∏ k, f k := by
  classical
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image ι)) fun l _ hl ↦ ?_,
    Finset.prod_image fun k _ k' _ h ↦ hι h]
  · exact Finset.prod_congr rfl fun k _ ↦ hι.extend_apply f 1 k
  · rw [Function.extend_apply' _ _ _ fun ⟨k, hk⟩ ↦ hl (Finset.mem_image.2 ⟨k,
      Finset.mem_univ _, hk⟩), Pi.one_apply]

variable {s : Type*} [Fintype s] {r : ℝ}

omit [Fintype s] in
/-- **The cell integrand of a character term is admissible in its cell** (QED3.tex
31a47c5:3354–3358): the character of the plaquettes `P l` of the cell times the integrand placed
in the cell (`extend ι X 1`, `X k` admissible in the cell `ι k`, `1` in the cells without a copy)
is admissible in the cell (`curvature_smul_mem_admissible`). -/
theorem smul_extend_mem_admissible [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)]
    {K Λ : Type*} (ι : K → Λ) (hι : Function.Injective ι) (U : Λ → Set (Fin 3 → ℝ))
    {X : K → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hX : ∀ k, X k ∈ admissible s r ⊥ (U (ι k)))
    (P : Λ → Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1)))
    (hP : ∀ l, ∀ σ ∈ P l, cellSet σ ⊆ U l) (β' : CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1) → ℝ)
    (l : Λ) :
    (fun Â ↦ Complex.exp ((∑ σ ∈ P l, β' σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ : ℝ) *
      Complex.I) • Function.extend ι X 1 l Â) ∈ admissible s r ⊥ (U l) := by
  refine curvature_smul_mem_admissible
    (Φ' := fun F ↦ Complex.exp ((∑ σ ∈ P l, β' σ * F σ : ℝ) * Complex.I)) ?_ (hP l)
    (fun F F' h ↦ ?_) ?_ ⟨1, fun F ↦ ?_⟩
  · by_cases hl : ∃ k, ι k = l
    · obtain ⟨k, rfl⟩ := hl
      rw [hι.extend_apply]
      exact hX k
    · rw [Function.extend_apply' _ _ _ hl]
      exact one_mem_admissible r ⊥ (U l)
  · exact congrArg (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I))
      (Finset.sum_congr rfl fun σ hσ ↦ by rw [h σ hσ])
  · exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      (Finset.measurable_sum _ fun σ _ ↦ (measurable_pi_apply σ).const_mul _)).mul_const _)
  · exact (Complex.norm_exp_ofReal_mul_I _).le

/-- **The source's evaluation of a cell integrand of a character term**: the character read at
the lift that reads the configuration, times the evaluation of the integrand placed in the cell. -/
theorem coverTwist_liftRead_smul_extend {X' : Type*} [AddCommGroup X'] [Fintype X']
    (p : (Fin 3 → ℤ) →+ X') (b : (Fin 3 → ℤ) → Circle) {K Λ : Type*} (ι : K → Λ)
    (hι : Function.Injective ι)
    (X : K → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ))
    (P : Λ → Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1)))
    (β' : CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1) → ℝ) (l : Λ)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    coverTwist p b (liftRead p (fun Â ↦ Complex.exp ((∑ σ ∈ P l,
      β' σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ : ℝ) * Complex.I) •
        Function.extend ι X 1 l Â) c) =
      Complex.exp ((∑ σ ∈ P l, β' σ * coboundary (fun i ↦ Pi.single i 1) 1
        (Classical.epsilon (IsLiftOn p c Set.univ Set.univ)) σ : ℝ) * Complex.I) •
        Function.extend ι (fun k ↦ coverTwist p b (liftRead p (X k) c)) 1 l := by
  rw [liftRead]
  beta_reduce
  rw [map_smul]
  congr 1
  by_cases hl : ∃ k, ι k = l
  · obtain ⟨k, rfl⟩ := hl
    rw [hι.extend_apply, hι.extend_apply]
    rfl
  · rw [Function.extend_apply' _ _ _ hl, Function.extend_apply' _ _ _ hl]
    simp

/-- **The source's evaluation of the translate of an even local observable by a period** in a
covering presentation `b` equal to `1` on the box and multiplied by a sign `ε` by the period: it is
the carrier's unsigned evaluation of the observable (`coverTwist_liftRead_eq_quotRead_of_sign`,
`quotRead_obsTranslate_of_eq_zero`). -/
theorem coverTwist_liftRead_obsTranslate_eq_quotRead {X' : Type*} [AddCommGroup X'] [Fintype X']
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)]
    [LinearOrder ((X' × SignedPerm (Fin 3)) × s)] (hr : r ≠ 0) (q : (Fin 3 → ℤ) →+ X')
    {b : (Fin 3 → ℤ) → Circle} {G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)} {z : Fin 3 → ℝ} {R : ℝ}
    (hG : G ∈ boxObsEven s r z R) (hb : ∀ v, cube (intVec v) (1 / 2) ⊆ cube z R → b v = 1)
    {p : Fin 3 → ℤ} (hp : q p = 0) {ε : Circle} (hε : ε * ε = 1)
    (hbp : ∀ y, b (y + p) = ε * b y)
    (c : Configuration (fun μ ↦ q (Pi.single μ 1)) r 1) :
    coverTwist q b (liftRead q (obsTranslate p G) c) = quotRead q r G c := by
  have hGad : G ∈ admissible s r ⊥ (cube z R) :=
    mem_admissible_of_mem_boxObsEven hG subset_rfl (embeds_bot _)
  have hTad : obsTranslate p G ∈ admissible s r ⊥ (cube (z + intVec p) R) :=
    mem_admissible_of_mem_boxObsEven (obsTranslate_mem_boxObsEven hG p) subset_rfl
      (embeds_bot _)
  have hb' : ∀ v, cube (intVec v) (1 / 2) ⊆ cube (z + intVec p) R → b v = ε := fun v hv ↦ by
    have h1 : cube (intVec (v - p)) (1 / 2) ⊆ cube z R := by
      intro x hx i
      have hx' : x + intVec p ∈ cube (intVec v) (1 / 2) := fun j ↦ by
        have := hx j
        simp only [intVec, Pi.add_apply, Pi.sub_apply, Int.cast_sub] at this ⊢
        rwa [show x j + (p j : ℝ) - v j = x j - ((v j : ℝ) - p j) by ring]
      have := hv hx' i
      simp only [Pi.add_apply] at this
      rwa [show x i + intVec p i - (z i + intVec p i) = x i - z i by ring] at this
    have h2 := hbp (v - p)
    rw [sub_add_cancel, hb (v - p) h1, mul_one] at h2
    exact h2
  rw [coverTwist_liftRead_eq_quotRead_of_sign q hε hb' hTad c,
    quotRead_obsTranslate_of_eq_zero hr hGad q hp c]

end CellIntegrand

/-! ### The placement in the brick -/

section Placement

variable {oddMinus : Bool}

open scoped Pointwise

/-- **The image of a cube in a set carried by an affine signed permutation**: if `g` maps `S` into
`T` and `cube z R ⊆ S`, then `cube (g • z) R ⊆ T`. -/
theorem cube_smul_subset_of_mapsTo {g : AffineSignedPerm (Fin 3)} {S T : Set (Fin 3 → ℝ)}
    (hg : Set.MapsTo (g • ·) S T) {z : Fin 3 → ℝ} {R : ℝ} (h : cube z R ⊆ S) :
    cube (g • z) R ⊆ T := by
  intro x hx
  have h1 : g⁻¹ • x ∈ cube z R := by
    have := smul_cube_subset g⁻¹ (g • z) R ⟨x, hx, rfl⟩
    rwa [inv_smul_smul] at this
  have h2 : g • (g⁻¹ • x) ∈ T := hg (h h1)
  rwa [smul_inv_smul] at h2

/-- **The copies of the box in the coordinate brick** (QED3.tex 31a47c5:3255–3313, "Period
translations can be used to place the integrands in a chosen coordinate brick without changing their
value on `D_i`"): for the compatible data at the frame `(0, 0, -½)` (or `(-1, 0, -½)`,
`oddMinus`; coarse width `H = q h''`,
`q ≥ 16`) on `D(k', 2k', 2k')` and the coordinate brick `∏_μ Fin K_μ` (`k' = K₀ h''`,
`4k' = K₁ h''`, `2k' = K₂ h''`), there are an injection `ι` of the coarse cells into the brick and
periods `p` such that the box of the copy to `κ`, translated by `p κ`, lies in the open coordinate
cell `ι κ` (`CompatibleData.exists_cube_subset_realCell`, `exists_diagTorus_coordBrick`,
`eq_of_coordCell_diagCellCopyAff`). -/
theorem exists_coordBrick_diagCopies {A₁ : Fin 3 → ℤ} {h : ℕ} {h'' R₁ rO : ℤ}
    {y₁ yO₁ t₁ o tO : Fin 3 → ℤ}
    (hD : CompatibleData A₁ h h'' R₁ rO y₁ yO₁ ![bif oddMinus then -2 else 0, 0, -1] t₁ o tO)
    (hh : 0 < h) (hR₁ : 0 ≤ R₁)
    (hL : 2 * R₁ + 6 * h ≤ h'' + 2) {k' H : ℕ} {N : Fin 3 → ℕ} (hH : 0 < H) {q : ℤ}
    (hq : 16 ≤ q) (hHq : (H : ℤ) = q * h'') (ha : k' = N 0 * H) (hb : 2 * k' = N 1 * H)
    (hm : k' = N 2 * H) {K : Fin 3 → ℕ} (hK0 : (K 0 : ℤ) * h'' = k')
    (hK1 : (K 1 : ℤ) * h'' = 4 * k') (hK2 : (K 2 : ℤ) * h'' = 2 * k') (hKpos : 0 < K 0) :
    ∃ (ι : (∀ i, Fin (2 * N i)) → ∀ μ, Fin (K μ)) (p : (∀ i, Fin (2 * N i)) → Fin 3 → ℤ),
      Function.Injective ι ∧
      (∀ κ, p κ ∈ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)) ∧
      ∀ κ, cube (intVec (diagCellCopyAff H false oddMinus 0 0 (fun i ↦ ((κ i : ℕ) : ℤ)) • y₁) +
        intVec (p κ)) R₁ ⊆ realCell coordFrame o (2 * h'') fun μ ↦ ((ι κ μ : ℕ) : ℤ) := by
  have hh' : (0 : ℤ) < h := by exact_mod_cast hh
  have hh'' : 0 < h'' := by linarith
  have hW : 2 * (H : ℤ) = 2 * q * h'' := by rw [hHq]; ring
  have hg : ∀ κ : ∀ i, Fin (2 * N i), diagCellCopyAff H false oddMinus 0 0
      (fun i ↦ ((κ i : ℕ) : ℤ)) ∈ wallGroup diagFrame ![bif oddMinus then -2 else 0, 0, -1]
        (2 * q * h'') := fun κ ↦ by
    rw [← hW]; exact diagCellCopyAff_mem_wallGroup H 0 _
  choose l hl using fun κ ↦ hD.exists_cube_subset_realCell (hg κ)
  choose p hp ι hι using fun κ ↦ exists_diagTorus_coordBrick hh'' hK0 hK1 hK2 hKpos (l κ)
  have e2 : ((2 * k' : ℕ) : ℤ) = 2 * (k' : ℤ) := by push_cast; ring
  have hpD : ∀ κ, p κ ∈ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ) := fun κ ↦ by
    rw [e2]; exact hp κ
  have hc : ∀ κ : ∀ i, Fin (2 * N i), intVec (diagCellCopyAff H false oddMinus 0 0
      (fun i ↦ ((κ i : ℕ) : ℤ)) • y₁) ∈ realCell coordFrame o (2 * h'') (l κ) := fun κ ↦
    hl κ fun i ↦ by simp only [sub_self, abs_zero]; exact_mod_cast hR₁
  refine ⟨ι, p, fun κ₁ κ₂ he ↦ ?_, hpD, fun κ ↦ ?_⟩
  · refine eq_of_coordCell_diagCellCopyAff hD hh hR₁ hL hH hq hHq ha hb hm κ₁ κ₂ (hc κ₁) (hc κ₂)
      (γ := p κ₁ - p κ₂) (sub_mem (hpD κ₁) (hpD κ₂)) fun μ ↦ ?_
    rw [Pi.sub_apply, hι κ₁ μ, hι κ₂ μ, he]
    ring
  · rw [cube_add]
    rintro _ ⟨x, hx, rfl⟩
    have := add_mem_realCell (hl κ hx) (γ := p κ)
      (j := (fun μ ↦ ((ι κ μ : ℕ) : ℤ)) - l κ) fun μ ↦ by
        rw [dotInt_coordFrame, hι κ μ, Pi.sub_apply]; ring
    rwa [add_sub_cancel] at this

/-- **The plaquettes of a character term in the coordinate brick** (QED3.tex 31a47c5:3351–3356):
every plaquette `τ` of an exponent generated by those of the array tilt has a lift in an open cell
of the coordinate brick (`CompatibleData.exists_mem_frameCell_of_mem_closure_arrayTilt`,
translated into the brick by a period, `exists_diagTorus_coordBrick`). -/
theorem exists_coordBrick_lift_closure {A₁ : Fin 3 → ℤ} {h : ℕ} {h'' R₁ rO : ℤ}
    {y₁ yO₁ t₁ o tO : Fin 3 → ℤ}
    (hD : CompatibleData A₁ h h'' R₁ rO y₁ yO₁ ![bif oddMinus then -2 else 0, 0, -1] t₁ o tO)
        (hh'' : 0 < h'')
    (hhL : (h : ℤ) ∣ h'') {k' : ℕ} {K : Fin 3 → ℕ} (hK0 : (K 0 : ℤ) * h'' = k')
    (hK1 : (K 1 : ℤ) * h'' = 4 * k') (hK2 : (K 2 : ℤ) * h'' = 2 * k') (hKpos : 0 < K 0)
    [Fintype (torusWallGroup diagFrame A₁ (2 * h)
      ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)])]
    (c₁ : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    (hOsupp : ∀ b ∈ c₁.coeff.support, ∀ c ∈ b.support, c ∈ coordBox yO₁ (2 * rO + 1) 2)
    {β : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)]) (Fin 3) 2 →₀ ℝ}
    (hβ : β ∈ AddSubmonoid.closure ((arrayTilt diagFrame A₁ (2 * h)
      ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 c₁).coeff.support : Set _)) :
    ∃ (lift : β.support → CubicalCell (Fin 3 → ℤ) (Fin 3) 2) (cell : β.support → ∀ μ, Fin (K μ)),
      (∀ τ, torusCell QuotientAddGroup.mk 2 (lift τ) = τ.1) ∧
      ∀ τ, lift τ ∈ frameCell coordFrame o (2 * h'') (fun μ ↦ ((cell τ μ : ℕ) : ℤ)) 2 := by
  choose c₀ κc hc₀ hproj using fun τ : β.support ↦
    hD.exists_mem_frameCell_of_mem_closure_arrayTilt hh'' hhL c₁ hOsupp hβ τ.2
  choose p hp lc hlc using fun τ ↦ exists_diagTorus_coordBrick hh'' hK0 hK1 hK2 hKpos (κc τ)
  refine ⟨fun τ ↦ ⟨(c₀ τ).site + p τ, (c₀ τ).dirs⟩, lc, fun τ ↦ ?_, fun τ ↦ ?_⟩
  · have hpm : p τ ∈ frameLattice diagFrame
        ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] := by
      obtain ⟨h0, h1, h2⟩ := mem_diagTorus.1 (hp τ)
      refine mem_diagTorus.2 ⟨h0, ?_, ?_⟩ <;> push_cast <;> assumption
    rw [← hproj τ]
    simp only [torusCell]
    congr 1
    rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).2 hpm, add_zero]
  · have := mk_add_mem_frameCell_coordFrame (hc₀ τ) (p := p τ)
      (j := (fun μ ↦ ((lc τ μ : ℕ) : ℤ)) - κc τ) fun μ ↦ by rw [hlc τ μ, Pi.sub_apply]; ring
    rwa [add_sub_cancel] at this

end Placement

/-! ### The numerator bound -/

section Numerator

variable {oddMinus : Bool}

variable {k' : ℕ} [NeZero k'] {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] {r : ℝ}
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
    ((2 * k' : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(k' : ℤ), 4 * k', ((2 * k' : ℕ) : ℤ)])]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame
    ![(k' : ℤ), 4 * k', ((2 * k' : ℕ) : ℤ)]) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]

omit [∀ i, NeZero (N i)] in
open Classical in
/-- **[QED3, thm:diag-amplification], the numerator bound** (QED3.tex 31a47c5:3348–3371: "for every
character term, `|Z_{D_i}[φ_β ∏_{a=1}^{N'_i} G^{g_a}]| ≤ C^{N'_i} Z_{T_i}[1]`"), at the frame
`(0, 0, -½)` (or `(-1, 0, -½)`, `oddMinus`): on `D_i = D(k', 2k', 2k')` (`nᵢ = 2k'`) with the
coarse cells of width `H`
(`k' = N₀ H`, `2k' = N₁ H`, `k' = N₂ H`, `N'_i = ∏ 2Nᵢ` of them), the coordinate cells of width
`h''` of eq:diag-coarse-widths (`h ∣ h''`, `h'' ∣ H`, `16 h'' ≤ H`, `2R₁ + 6h ≤ h'' + 2`,
`4h'' ∣ nᵢ`), the compatible data of the box `cube y₁ R₁ ⊇ cube z₁ R` (eq:diag-coarse-center,
the coordinate offsets avoiding the copies of the support box of `O`, :3247–3291), an even local
integrand `G` of `cube z₁ R` with the coordinate bound `C` (eq:diag-coordinate-bound), its
source's copies `G^{g_a}` to the coarse cells (`diagTorusCellCopy`), and every exponent `β` of the
character expansion of the array tilt,

  `|Z_{D_i}[φ_β ∏_a G^{g_a}]| ≤ C^{N'_i} Z_{T_i}[1]`,  `T_i = C(nᵢ/2, 2nᵢ, nᵢ)`,

with `γ_μ = diag(σ_μ, -σ_μ)`, `r > 0`, `w > 0`, `|ρ| < 1`. Proof as printed: the factors of
`φ_β ∏_a G^{g_a}` collected by the coordinate cells of the brick and placed in it by periods
(`exists_coordBrick_diagCopies`, `exists_coordBrick_lift_closure`, the distinct cells
`eq_of_coordCell_diagCellCopyAff`); the chessboard estimate from the adapted to the coordinate
frame (eq:slab-chessboard-coordinate,
`norm_chamberFunctional_diagTorus_source_le_prod_coordFold_of_two_le`); the fold bounds of the
cells (`norm_chamberFunctional_elongated_coordFold_le`: `C^{N''}` with a copy, `1` without); the
roots and the product of the cell contributions (`norm_le_prod_mul_of_le_prod_cpow`). -/
theorem norm_chamberFunctional_char_diagCopies_le (hr : 0 < r) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {h : ℕ} (hh : 0 < h) {H h'' : ℕ}
    (ha : k' = N 0 * H) (hb : 2 * k' = N 1 * H) (hm : k' = N 2 * H) (hdvd : h'' ∣ H)
    (h16 : 16 * h'' ≤ H) {R₁ : ℤ} (hL : 2 * R₁ + 6 * h ≤ h'' + 2) (hR₁ : 0 ≤ R₁)
    (h4 : 4 * h'' ∣ 2 * k') (hhdiv : h ∣ h'') {A₁ : Fin 3 → ℤ}
    [Fintype (torusWallGroup diagFrame A₁ (2 * h)
      ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)])]
    {c₁ : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)} {rO : ℤ}
    {yO₁ : Fin 3 → ℤ}
    (hOsupp : ∀ β ∈ c₁.coeff.support, ∀ c ∈ β.support, c ∈ coordBox yO₁ (2 * rO + 1) 2)
    {y₁ t₁ o tO : Fin 3 → ℤ}
    (hD : CompatibleData A₁ h h'' R₁ rO y₁ yO₁ ![bif oddMinus then -2 else 0, 0, -1] t₁ o tO)
    {z₁ : Fin 3 → ℝ} {R : ℝ} {G₁ : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hG₁ : G₁ ∈ boxObsEven (Fin 2 ⊕ Fin 2) r z₁ R) {C : ℝ}
    (hC : CoordinateBound r w ρ M G₁ z₁ R C) (hzy : cube z₁ R ⊆ cube (intVec y₁) R₁)
    (hcube : cube z₁ R ⊆ realCell diagFrame ![bif oddMinus then -2 else 0, 0, -1] (2 * (H : ℤ)) 0)
    {Y : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
      ((2 * k' : ℕ) : ℤ)) (Pi.single μ 1)) r 1 → ExteriorAlgebra ℂ ((((((Fin 3 → ℤ) ⧸
        diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)) × SignedPerm (Fin 3)) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ)}
    (hY : ∀ c, Y c = ((∏ κ : ∀ i, Fin (2 * N i),
      ⟨quotRead (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ))) r (diagTorusCellCopy H false oddMinus 0 0
        (fun i ↦ ((κ i : ℕ) : ℤ)) G₁) c,
        quotRead_mem_even (diagTorusCellCopy_frame_mem_admissible
          (mem_admissible_of_mem_boxObsEven hG₁ hcube (embeds_bot _)) _) _ c⟩ :
          CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _))
    {β : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)]) (Fin 3) 2 →₀ ℝ}
    (hβ : β ∈ AddSubmonoid.closure ((arrayTilt diagFrame A₁ (2 * h)
      ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 c₁).coeff.support : Set _)) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
        ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (diagTorusBackground k' (2 * k') (2 * k') 1 1 1) r (fun c ↦
          char β (fieldStrength _ r 1 c) • Y c)‖ : ℝ) : ℂ) ≤
      (C : ℂ) ^ (∏ i, (2 * N i)) * chamberFunctional (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(k' : ℤ), 4 * k', ((2 * k' : ℕ) : ℤ)]))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (axisCoordSeam 1 (coordTorus_dvd_one k' (2 * k')) *
          axisCoordSeam 2 (coordTorus_dvd_two k' (2 * k')) *
          axisCoordSeam 0 (coordTorus_dvd_zero k' (2 * k'))) r 1 := by
  have : Fact (0 < r) := ⟨hr⟩
  have : NeZero (2 * k') := ⟨by have := NeZero.ne k'; omega⟩
  have : ∀ i, NeZero ((![k', 4 * k', 2 * k'] : Fin 3 → ℕ) i) := fun i ↦
    ⟨by have := NeZero.ne k'; fin_cases i <;> simp <;> omega⟩
  -- the numbers
  have hk'0 : 0 < k' := Nat.pos_of_ne_zero (NeZero.ne k')
  have hh' : (0 : ℤ) < h := by exact_mod_cast hh
  have hh'' : (0 : ℤ) < h'' := by linarith
  have hh''2 : 2 ≤ h'' := by omega
  obtain ⟨qn, hqn⟩ := hdvd
  have hHq : (H : ℤ) = (qn : ℤ) * h'' := by rw [hqn]; push_cast; ring
  have hq16 : (16 : ℤ) ≤ qn := by
    have : (16 : ℤ) * h'' ≤ qn * h'' := by rw [← hHq]; exact_mod_cast h16
    exact le_of_mul_le_mul_right this hh''
  have hH0 : 0 < H := by
    rcases Nat.eq_zero_or_pos H with h0 | h0
    · rw [h0, mul_zero] at ha; omega
    · exact h0
  obtain ⟨mm, hmm⟩ := h4
  have hmm0 : 0 < mm := by
    rcases Nat.eq_zero_or_pos mm with h0 | h0
    · rw [h0, mul_zero] at hmm; omega
    · exact h0
  let N' : Fin 3 → ℕ := ![mm - 1, 4 * mm - 1, 2 * mm - 1]
  have hk'm : (k' : ℤ) = 2 * h'' * mm := by
    have : (2 * k' : ℤ) = 4 * h'' * mm := by exact_mod_cast hmm
    linarith
  have hK0 : ((2 * N' 0 + 2 : ℕ) : ℤ) * h'' = k' := by
    have e : 2 * N' 0 + 2 = 2 * mm := by simp only [N']; simp; omega
    rw [e, hk'm]; push_cast; ring
  have hK1 : ((2 * N' 1 + 2 : ℕ) : ℤ) * h'' = 4 * k' := by
    have e : 2 * N' 1 + 2 = 8 * mm := by simp only [N']; simp; omega
    rw [e, hk'm]; push_cast; ring
  have hK2 : ((2 * N' 2 + 2 : ℕ) : ℤ) * h'' = 2 * k' := by
    have e : 2 * N' 2 + 2 = 4 * mm := by simp only [N']; simp; omega
    rw [e, hk'm]; push_cast; ring
  have hKa : (k' : ℤ) = (2 * N' 0 + 2) * h'' := by rw [← hK0]; push_cast; ring
  have hKa' : 4 * (k' : ℤ) = (2 * N' 1 + 2) * h'' := by rw [← hK1]; push_cast; ring
  have hKc : ((2 * k' : ℕ) : ℤ) = (2 * N' 2 + 2) * h'' := by
    push_cast; rw [← hK2]; push_cast; ring
  -- the copies of the box placed in the coordinate brick
  obtain ⟨ι, p, hι, hpD, hbox⟩ := exists_coordBrick_diagCopies hD hh hR₁ hL hH0 hq16 hHq ha hb
    hm (K := fun μ ↦ 2 * N' μ + 2) hK0 hK1 hK2 (by positivity)
  -- the plaquettes of the character in the coordinate brick
  obtain ⟨lift, cell, hlift, hcell⟩ := exists_coordBrick_lift_closure hD hh''
    (by exact_mod_cast hhdiv) (K := fun μ ↦ 2 * N' μ + 2) hK0 hK1 hK2 (by positivity) c₁ hOsupp hβ
  -- the translated copies
  have hS1 := fun κ : ∀ i, Fin (2 * N i) ↦ diagTorusCellCopy_mem_boxObsEven_and_coordinateBound
    hr hG₁ hC H false oddMinus 0 0 (fun i ↦ ((κ i : ℕ) : ℤ))
  have hzb : ∀ κ : ∀ i, Fin (2 * N i), cube (diagCellCopyAff H false oddMinus 0 0
      (fun i ↦ ((κ i : ℕ) : ℤ)) • z₁ + intVec (p κ)) R ⊆
        realCell coordFrame o (2 * (h'' : ℤ)) fun μ ↦ ((ι κ μ : ℕ) : ℤ) := fun κ ↦ by
    refine subset_trans ?_ (hbox κ)
    rw [cube_add, cube_add]
    refine Set.image_mono ?_
    have e : diagCellCopyAff H false oddMinus 0 0 (fun i ↦ ((κ i : ℕ) : ℤ)) • intVec y₁ =
        intVec (diagCellCopyAff H false oddMinus 0 0 (fun i ↦ ((κ i : ℕ) : ℤ)) • y₁) :=
      smul_intCast _ y₁
    rw [← e]
    exact cube_smul_subset_cube_smul _ hzy
  let X : (∀ i, Fin (2 * N i)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ) := fun κ ↦
    obsTranslate (p κ) (diagTorusCellCopy H false oddMinus 0 0 (fun i ↦ ((κ i : ℕ) : ℤ)) G₁)
  have hXadm : ∀ κ, X κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell coordFrame o (2 * (h'' : ℤ)) fun μ ↦ ((ι κ μ : ℕ) : ℤ)) := fun κ ↦
    mem_admissible_of_mem_boxObsEven (obsTranslate_mem_boxObsEven (hS1 κ).1 (p κ)) (hzb κ)
      (embeds_bot _)
  -- the factors of the character in the cells of the brick
  let P : (∀ μ, Fin (2 * N' μ + 2)) → Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1)) :=
    fun l ↦ (Finset.univ.filter fun τ ↦ cell τ = l).image lift
  let β' : CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1) → ℝ := fun σ ↦
    β (torusCell QuotientAddGroup.mk 2 σ)
  have hP : ∀ l, ∀ σ ∈ P l, cellSet σ ⊆
      realCell coordFrame o (2 * (h'' : ℤ)) fun μ ↦ ((l μ : ℕ) : ℤ) := fun l σ hσ ↦ by
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hσ
    rw [← (Finset.mem_filter.1 hτ).2]
    exact cellSet_subset_realCell_coordFrame (hcell τ)
  let F : (∀ μ, Fin (2 * N' μ + 2)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ) := fun l Â ↦
    Complex.exp ((∑ σ ∈ P l, β' σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ : ℝ) *
      Complex.I) • Function.extend ι X 1 l Â
  have hF : ∀ l, F l ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell coordFrame o (2 * (h'' : ℤ)) fun μ ↦ ((l μ : ℕ) : ℤ)) := fun l ↦
    smul_extend_mem_admissible ι hι (fun l ↦ realCell coordFrame o (2 * (h'' : ℤ))
      fun μ ↦ ((l μ : ℕ) : ℤ)) hXadm P hP β' l
  -- the chessboard estimate from the adapted to the coordinate frame
  have hτD : ∀ y ν, diagTorusBackground k' (2 * k') (2 * k') 1 1 1
      (linkEquiv (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
        ((2 * k' : ℕ) : ℤ)) y, ν)) = (diagTorusTrivialization k' (2 * k') k' 0 y)⁻¹ *
          diagTorusTrivialization k' (2 * k') k' 0 (y + Pi.single ν 1) := fun y ν ↦ by
    have e := pullbackLinkField_translate_diagTorusBackground_linkEquiv k' (2 * k') k' 0 y ν
    rwa [neg_zero, map_zero, pullbackLinkField_translate_zero] at e
  have key := norm_chamberFunctional_diagTorus_source_le_prod_coordFold_of_two_le
    (a := k') (c := 2 * k') (H := h'') (N := N') hh''2 hKa hKa' hKc o hF (fun i ↦ (hw i).le)
    hρ.le M hτD (fun y ↦ ⟨diagTorusTrivialization_add_diag k' (2 * k') k' 0 y,
      diagTorusTrivialization_add_antidiag k' (2 * k') k' 0 y,
      diagTorusTrivialization_add_axis k' (2 * k') k' 0 y⟩)
    (seams_linkEquiv_coordTorusTrivialization k' (2 * k'))
    (fun y μ ↦ coordTorusTrivialization_add_smul_single 0 y μ)
  -- the source's evaluations of the translated copies are the carrier's evaluations
  have hXq : ∀ κ q, coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
      ((2 * k' : ℕ) : ℤ))) (diagTorusTrivialization k' (2 * k') k' 0)
      (liftRead (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
        ((2 * k' : ℕ) : ℤ))) (X κ) q) = quotRead (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
          ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) r (diagTorusCellCopy H false oddMinus 0 0
            (fun i ↦ ((κ i : ℕ) : ℤ)) G₁) q := fun κ q ↦ by
    obtain ⟨ε, hε, hbp⟩ := exists_sign_diagTorusTrivialization_add k' (2 * k') k' 0 (hpD κ)
    have hdc : cube (diagCellCopyAff H false oddMinus 0 0 (fun i ↦ ((κ i : ℕ) : ℤ)) • z₁) R ⊆
        realCell diagFrame ![bif oddMinus then -2 else 0, 0, -1] (2 * (H : ℤ))
          fun i ↦ ((κ i : ℕ) : ℤ) :=
      cube_smul_subset_of_mapsTo (mapsTo_diagCellCopyAff H 0 _) hcube
    refine coverTwist_liftRead_obsTranslate_eq_quotRead hr.ne' _ (hS1 κ).1 (fun v hv ↦ ?_)
      ((QuotientAddGroup.eq_zero_iff _).2 (hpD κ)) hε hbp q
    have h1 := diagTorusTrivialization_neg_eq_one_of_frameCell ha hb hm κ (v := 0) (y := v)
      (by rw [add_zero]; exact hv.trans hdc)
    rwa [neg_zero] at h1
  -- the factors of a character term collected by the cells of the brick
  have hfac : ∀ q l, (⟨coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
      ((2 * k' : ℕ) : ℤ))) (diagTorusTrivialization k' (2 * k') k' 0)
      (liftRead (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
        ((2 * k' : ℕ) : ℤ))) (F l) q), coverTwist_mem_even _ _
          (apply_mem_even_of_mem_admissible (hF l) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) =
      Complex.exp ((∑ σ ∈ P l, β' σ * coboundary (fun i ↦ Pi.single i 1) 1
        (Classical.epsilon (IsLiftOn (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
          ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) q Set.univ Set.univ)) σ : ℝ) * Complex.I) •
        Function.extend ι (fun κ ↦ (⟨quotRead (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
          ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) r (diagTorusCellCopy H false oddMinus 0 0
            (fun i ↦ ((κ i : ℕ) : ℤ)) G₁) q,
          quotRead_mem_even (diagTorusCellCopy_frame_mem_admissible
            (mem_admissible_of_mem_boxObsEven hG₁ hcube (embeds_bot _)) _) _ q⟩ :
              CliffordAlgebra.even (0 : QuadraticForm ℂ _))) 1 l := fun q l ↦ by
    refine Subtype.ext ((coverTwist_liftRead_smul_extend _ _ ι hι X P β' l q).trans ?_)
    simp only [hXq]
    by_cases hl : ∃ κ, ι κ = l
    · obtain ⟨κ, rfl⟩ := hl
      rw [hι.extend_apply, hι.extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ hl, Function.extend_apply' _ _ _ hl]
      rfl
  -- the integrand of the chessboard estimate is the character term
  have hint : (fun c ↦ char β (fieldStrength _ r 1 c) • Y c) = fun q ↦
      ((∏ l, (⟨coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
        ((2 * k' : ℕ) : ℤ))) (diagTorusTrivialization k' (2 * k') k' 0)
        (liftRead (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ))) (F l) q), coverTwist_mem_even _ _
            (apply_mem_even_of_mem_admissible (hF l) _)⟩ :
              CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : CliffordAlgebra.even _) :
        ExteriorAlgebra ℂ _) := by
    funext q
    rw [Finset.prod_congr rfl fun l _ ↦ hfac q l, prod_smul_extend_eq ι hι,
      Subalgebra.coe_smul, hY q]
    congr 1
    have hε : IsLiftOn (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
        ((2 * k' : ℕ) : ℤ))) q Set.univ Set.univ (Classical.epsilon (IsLiftOn
          (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)))
            q Set.univ Set.univ)) :=
      Classical.epsilon_spec (exists_isLiftOn_univ (fun x i ↦ map_add _ x (Pi.single i 1)) q)
    rw [← prod_exp_sum_image_eq_char β (fieldStrength _ r 1 q) lift
      (torusCell QuotientAddGroup.mk 2) hlift cell]
    refine Finset.prod_congr rfl fun l _ ↦ congrArg (fun t : ℝ ↦ Complex.exp ((t : ℂ) *
      Complex.I)) (Finset.sum_congr rfl fun σ _ ↦ ?_)
    exact congrArg (fun t ↦ β (torusCell QuotientAddGroup.mk 2 σ) * t)
      (hε.2 σ (Set.mem_univ _)).symm
  refine (congrArg (fun F ↦ ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
    ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
      (diagTorusBackground k' (2 * k') (2 * k') 1 1 1) r F‖ : ℝ) : ℂ)) hint).trans_le ?_
  -- the cell bounds and the roots
  have hk'2 : (2 * h'' : ℤ) ≤ k' := by
    have : (1 : ℤ) ≤ mm := by exact_mod_cast hmm0
    rw [hk'm]; nlinarith
  have hRk : ∀ ρ' : ℝ, ρ' ≤ R₁ → 2 * ρ' + 2 < (k' : ℝ) := fun ρ' hρ' ↦ by
    have h1 : (2 * R₁ + 2 : ℤ) < k' := by linarith
    have h2 : ((2 * R₁ + 2 : ℤ) : ℝ) < (k' : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hRR : R ≤ R₁ ∨ R < 0 := by
    by_cases h0 : R < 0
    · exact Or.inr h0
    · exact Or.inl (le_of_cube_subset_cube (not_lt.1 h0) hzy)
  have hR : R ≤ (R₁ : ℝ) := by
    rcases hRR with h0 | h0
    · exact h0
    · have : (0 : ℝ) ≤ R₁ := by exact_mod_cast hR₁
      linarith
  have hk'c : (k' : ℝ) ≤ ((2 * k' : ℕ) : ℝ) := by push_cast; linarith
  have hCf : ∀ l, 0 ≤ Function.extend ι (fun _ ↦ C) 1 l := fun l ↦ by
    by_cases hl : ∃ κ, ι κ = l
    · obtain ⟨κ, rfl⟩ := hl
      rw [hι.extend_apply]
      exact hC.1
    · rw [Function.extend_apply' _ _ _ hl, Pi.one_apply]
      exact zero_le_one
  have hn : Fintype.card (∀ μ, Fin (2 * N' μ + 2)) = ∏ μ, (2 * N' μ + 2) := by
    simp [Fintype.card_pi]
  have hZT := chamberFunctional_one_pos (QuotientAddGroup.mk'
    (frameLattice coordFrame ![(k' : ℤ), 4 * k', ((2 * k' : ℕ) : ℤ)])) w ρ M
    (axisCoordSeam 1 (coordTorus_dvd_one k' (2 * k')) *
      axisCoordSeam 2 (coordTorus_dvd_two k' (2 * k')) *
      axisCoordSeam 0 (coordTorus_dvd_zero k' (2 * k'))) isHermitian_pauli hr
    pauli_mul_add_pauli_mul (fun i ↦ (hw i).ne') ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne
  have hZ₁ := norm_nonneg (chamberFunctional (QuotientAddGroup.mk'
    (frameLattice coordFrame ![(k' : ℤ), 4 * k', ((2 * k' : ℕ) : ℤ)]))
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
    (axisCoordSeam 1 (coordTorus_dvd_one k' (2 * k')) *
      axisCoordSeam 2 (coordTorus_dvd_two k' (2 * k')) *
      axisCoordSeam 0 (coordTorus_dvd_zero k' (2 * k'))) r 1)
  refine ofReal_norm_le_pow_mul_of_le hZT ((norm_le_prod_mul_of_le_prod_cpow hn
    (by positivity) hCf hZ₁ key fun l ↦ ?_).trans (le_of_eq ?_))
  · by_cases hl : ∃ κ, ι κ = l
    · obtain ⟨κ, rfl⟩ := hl
      rw [hι.extend_apply]
      have hCk : CoordinateBound r w ρ M (Function.extend ι X 1 (ι κ))
          (diagCellCopyAff H false oddMinus 0 0 (fun i ↦ ((κ i : ℕ) : ℤ)) • z₁ + intVec (p κ)) R
            C := by
        rw [hι.extend_apply]
        exact (hS1 κ).2.obsTranslate (p κ)
      exact norm_chamberFunctional_elongated_coordFold_le k' (2 * k') hr hh''2 hKa hKa' hKc hD.odd
        (ι κ) hCk (hzb κ) (hRk R hR) ((hRk R hR).trans_le hk'c) (P (ι κ)) β' rfl (hF (ι κ))
    · rw [Function.extend_apply' _ _ _ hl, Pi.one_apply]
      have hR0 : (0 : ℝ) ≤ R₁ := by exact_mod_cast hR₁
      have hC1 : CoordinateBound r w ρ M (Function.extend ι X 1 l)
          (fun μ ↦ ((o μ + 2 * (h'' : ℤ) * ((l μ : ℕ) : ℤ) + h'' : ℤ) : ℝ) / 2) 0 1 := by
        rw [Function.extend_apply' _ _ _ hl]
        exact coordinateBound_one hr w ρ M _ 0
      exact norm_chamberFunctional_elongated_coordFold_le k' (2 * k') hr hh''2 hKa hKa' hKc hD.odd
        l hC1 (cube_center_subset_realCell_coordFrame hh'') (by linarith [hRk 0 hR0])
        (by linarith [(hRk 0 hR0).trans_le hk'c]) (P l) β' rfl (hF l)
  · rw [prod_extend_one ι hι, Finset.prod_const, Finset.card_univ]
    congr 2
    simp [Fintype.card_pi]

end Numerator

/-! ### A box of negative radius -/

/-- **A box of negative radius contains no point.** -/
theorem not_mem_cube_of_neg {z x : Fin 3 → ℝ} {R : ℝ} (hR : R < 0) : x ∉ cube z R := fun hx ↦ by
  have h := hx 0
  linarith [abs_nonneg (x 0 - z 0)]

/-- **An even local integrand of a box of negative radius is a scalar**: the box contains no link
and no fermion site, so `G` reads no link and has no fermion monomial, `G = Â ↦ a · 1`. -/
theorem exists_eq_algebraMap_of_mem_boxObsEven
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {r : ℝ}
    {z : Fin 3 → ℝ} {R : ℝ} (hR : R < 0)
    {G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hG : G ∈ boxObsEven (Fin 2 ⊕ Fin 2) r z R) :
    ∃ a : ℂ, G = fun _ ↦ algebraMap ℂ _ a := by
  obtain ⟨⟨hloc, hsites, -, -, -⟩, -⟩ := hG
  refine ⟨coverCoeff ∅ (G 0), funext fun Â ↦ ?_⟩
  have h1 : G Â = G 0 := hloc Â 0 fun b hb ↦ by
    have hp : (fun i ↦ (b.site i : ℝ)) ∈ cellSet b :=
      fun i ↦ ⟨fun _ ↦ ⟨le_rfl, by linarith⟩, fun _ ↦ rfl⟩
    exact (not_mem_cube_of_neg hR (hb hp)).elim
  rw [h1]
  refine ext_coverCoeff fun Ψ ↦ ?_
  rw [Algebra.algebraMap_eq_smul_one, map_smul, coverCoeff_one, smul_eq_mul]
  by_cases hΨ : ∅ = Ψ
  · subst hΨ
    simp
  · obtain ⟨g, hg⟩ := Finset.nonempty_iff_ne_empty.2 (Ne.symm hΨ)
    have hc : intVec (ofLex g).1.1.1 ∈ cube (intVec (ofLex g).1.1.1) (1 / 2) := fun i ↦ by
      norm_num
    rw [hsites 0 Ψ ⟨g, hg, fun hx ↦ not_mem_cube_of_neg hR
      ((show cube (intVec (ofLex g).1.1.1) (1 / 2) ⊆ cube z R from hx) hc)⟩]
    simp [hΨ]

/-- **The functional of a scalar multiple**: `Z[f · (a · 1)] = a Z[f · 1]`. -/
theorem chamberFunctional_smul_algebraMap {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X]
    [Fintype X] {s : Type*} [DecidableEq s] [Fintype s]
    [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (r : ℝ)
    (f : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ) (a : ℂ) :
    chamberFunctional p γ w ρ M τ r (fun c ↦ f c • algebraMap ℂ _ a) =
      a * chamberFunctional p γ w ρ M τ r (fun c ↦ f c • 1) := by
  rw [← chamberFunctional_smul]
  congr 1
  funext c
  rw [Pi.smul_apply, Algebra.algebraMap_eq_smul_one, smul_comm]

open scoped ComplexOrder in
/-- **The coordinate bound of a scalar in a box of negative radius bounds the scalar**: if
`Â ↦ a · 1` satisfies the coordinate bound `C` in `cube z R`, `R < 0`, then `‖a‖ ≤ C` (the empty
box is placed by the empty word on `C(4, 4, 4)`, `isPlacement_coordWordAff_nil`; the functional of
the scalar is `a Z_T[1]`, `Z_T[1] > 0`). -/
theorem CoordinateBound.norm_le_of_algebraMap {r : ℝ} (hr : 0 < r) {w : Fin 4 → ℝ}
    (hw : ∀ i, w i ≠ 0) {ρ : ℝ} (hρ : ρ ^ 2 ≠ 1) {M : ℝ} {a : ℂ} {z : Fin 3 → ℝ} {R C : ℝ}
    (hR : R < 0)
    (h : CoordinateBound r w ρ M (fun _ ↦ algebraMap ℂ _ a) z R C) : ‖a‖ ≤ C := by
  classical
  obtain ⟨-, hb⟩ := h
  let L : Fin 3 → ℕ := fun _ ↦ 4
  have _ : ∀ i, NeZero (L i) := fun _ ↦ ⟨by norm_num [L]⟩
  let _ : LinearOrder (((∀ i, ZMod (L i)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hpl : IsPlacement (cubicProjHom L).ker (cube z R)
      (fun _ : Fin 1 ↦ coordWordAff ([] : List ((Fin 3 → ℤ) ⊕ (Fin 3 × ℤ)))) :=
    (isPlacement_coordWordAff_nil L fun _ ↦ le_rfl).mono fun x hx ↦
      (not_mem_cube_of_neg hR hx).elim
  have key := hb L (fun _ ↦ le_rfl) (cubicBackground L 1) (coordTorusTrivialization L 0)
    (fun v ν ↦ cubicBackground_linkEquiv_trivialization v ν)
    (fun v μ ↦ coordTorusTrivialization_add_smul_single 0 v μ) 1 (fun _ ↦ []) hpl 0
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Complex.ofReal_zero,
    Complex.exp_zero, one_smul, coordWordObs_nil, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, pow_one, liftRead, AlgHom.commutes] at key
  have e : chamberFunctional (cubicProjHom L) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
      (cubicBackground L 1) r (fun _ ↦ algebraMap ℂ _ a) = a * chamberFunctional (cubicProjHom L)
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M (cubicBackground L 1) r 1 := by
    rw [← chamberFunctional_smul]
    congr 1
    funext c
    simp [Algebra.algebraMap_eq_smul_one]
  rw [e] at key
  have hZ := chamberFunctional_one_pos (cubicProjHom L) w ρ M (cubicBackground L 1)
    isHermitian_pauli hr pauli_mul_add_pauli_mul hw hρ
  have h2 := le_pow_mul_norm_of_ofReal_le (N := 1) hZ (by rwa [pow_one])
  rw [norm_mul, pow_one] at h2
  exact le_of_mul_le_mul_right h2 (norm_pos_iff.2 hZ.ne')

/-! ### The amplification at the frame -/

open Classical in
/-- **thm:diag-amplification at a frame, for given widths** (QED3.tex 31a47c5:3229–3378, with the
frame of `D_i` chosen: `(0, 0, -½)` or, `oddMinus`, `(-1, 0, -½)`; a lemma from which the source
statement `diag_amplification` is derived). For widths `h''`, `k` with eq:diag-coarse-widths at a
radius `R ≥ 0` (:3233–3245, any ratio `k`), for all sufficiently large `i` (threshold: `8 ∣ nᵢ`,
`4h'' ∣ nᵢ`, `2kh ∣ nᵢ`, `nᵢ ≥ 8`), for every offset vector `A` whose class `c₀ + c₊ + [oddMinus]`
is even (the parity of `c₀ + c₊` is invariant under every lattice symmetry, `ℓ₋ + ℓ₊ = 2x₀`, so it
selects the frame), every `O` with exponents in the base fine cell and in the integer cell box of
doubled radius `2r_O + 1` about `y_O` with `8r_O < h`, every `G` with the coordinate bound in a box
of radius `R`, every `t ≥ 0` and every covering presentation of `D_i`:
`|μ_i^t(G)| ≤ C exp(2t|O|₁k³ + |Q|k³Δ_i)`. Proof: the integer hull `cube (round z) ⌈R + ½⌉` of the
box (`cube_subset_cube_round`), `exists_compatibleData` there (`2⌈R + ½⌉ + 6h ≤ h'' + 2`),
`exists_frame_translation` and `CompatibleData.translate` move the coarse origins to the frame,
`CompatibleData.cube_subset_realCell_frame` places the translated box in the coarse cell `0`; the
numerator bound (:3348–3371) is `norm_chamberFunctional_char_diagCopies_le`, and
`norm_chamberFunctional_arrayTilt_coverTwist_div_le_of_numerator` concludes. The finite type and the
order of the cover generators of `T_i = C(nᵢ/2, 2nᵢ, nᵢ)` are constructed in the proof. -/
theorem diag_amplification_of_frame {n : ℕ → ℕ} (hn : Filter.Tendsto n Filter.atTop
    Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i) {h : ℕ} (hh : 0 < h) (heven : Even h)
    {h'' k : ℕ} {R : ℝ} (hR : 0 ≤ R) (hdiv : h ∣ h'') (hL : 2 * R + 6 * h ≤ h'')
    (h16 : 16 * h'' ≤ k * h) (hdvd : h'' ∣ k * h) (h4'' : ∀ᶠ i in Filter.atTop, 4 * h'' ∣ n i)
    (h2k : ∀ᶠ i in Filter.atTop, 2 * (k * h) ∣ n i) (oddMinus : Bool) :
    ∀ᶠ i in Filter.atTop, ∀ k' : ℕ, n i = 2 * k' → ∀ A : Fin 3 → ℤ, Even (A 0) → Even (A 1) →
      Odd (A 2) → Even (A 0 / 2 + A 1 / 2 + bif oddMinus then 1 else 0) →
      ∀ (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
        (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ),
      (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2) →
      ∀ (rO : ℤ) (yO : Fin 3 → ℤ), 0 ≤ rO →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ coordBox yO (2 * rO + 1) 2) →
      8 * rO < h →
      ∀ r : ℝ, 0 < r → ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) → ∀ ρ : ℝ, |ρ| < 1 → ∀ M : ℝ,
      ∀ [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))]
        [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
        [Fintype (torusWallGroup diagFrame A (2 * h)
          ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)])]
        [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
        (z : Fin 3 → ℝ) (G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
          ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)) (C : ℝ),
        G ∈ boxObsEven (Fin 2 ⊕ Fin 2) r z R → CoordinateBound r w ρ M G z R C →
        ∀ t : ℝ, 0 ≤ t →
        ∀ (τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) (Fin 3) 1 → Circle) (bD : (Fin 3 → ℤ) → Circle),
        (∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) y, ν)) = (bD y)⁻¹ * bD (y + Pi.single ν 1)) →
        (∀ y, bD (y + (k' : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD y ∧
          bD (y + ((2 * k' : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD y ∧
          bD (y + ((2 * k' : ℕ) : ℤ) • Pi.single 2 1) = -bD y) →
        ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
                  ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
                    (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) G c)) /
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • 1)‖ ≤
          C * Real.exp (2 * t * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 +
            (h : ℝ) ^ 3 / 2 * (k : ℝ) ^ 3 * (cubicPressure pauli w ρ M r ![n i / 2, 2 * n i, n i] -
              cubicPressure pauli w ρ M r ![n i, n i, n i])) := by
  filter_upwards [h8, h4'', h2k, hn.eventually_ge_atTop 8] with i h8i h4i h2ki hni
  intro k' hk' A hA0 hA1 hA2 hpar cO O hO hsupp rO yO hrO hOsupp hrOh r hr w hw ρ hρ M _ _ _ _ z G
    C hG hC t ht τ bD hτ hbD
  rw [hk']
  have hk'4 : 4 ≤ k' := by omega
  have _ : NeZero k' := ⟨by omega⟩
  -- the integer hull of the box: radius `R₁ = ⌈R + ½⌉`, `2R₁ + 6h ≤ h'' + 2`
  have hR₁ : (0 : ℤ) ≤ ⌈R + 1 / 2⌉ := Int.ceil_nonneg (by linarith)
  have hL' : 2 * ⌈R + 1 / 2⌉ + 6 * (h : ℤ) ≤ h'' + 2 := by
    have h1 : ((⌈R + 1 / 2⌉ : ℤ) : ℝ) < R + 1 / 2 + 1 := Int.ceil_lt_add_one _
    have h2 : ((2 * ⌈R + 1 / 2⌉ + 6 * (h : ℤ) : ℤ) : ℝ) < ((h'' + 3 : ℤ) : ℝ) := by
      push_cast
      linarith
    have h3 := Int.cast_lt.1 h2
    omega
  have hh''0 : (0 : ℤ) < h'' := by
    have : (0 : ℤ) < h := by exact_mod_cast hh
    linarith
  have hkh : 0 < k * h := by
    have : 0 < h'' := by exact_mod_cast hh''0
    omega
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hkh
  have hHk : k * h ∣ k' := by
    obtain ⟨j, hj⟩ := h2ki
    exact ⟨j, Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (by rw [← hk', hj]; ring)⟩
  obtain ⟨N₀, hN₀⟩ := hHk
  have hN₀0 : 0 < N₀ := by
    rcases Nat.eq_zero_or_pos N₀ with h0 | h0
    · rw [h0, mul_zero] at hN₀; omega
    · exact h0
  let N : Fin 3 → ℕ := ![N₀, 2 * N₀, N₀]
  have _ : ∀ i, NeZero (N i) := fun i ↦ ⟨by fin_cases i <;> simp [N] <;> omega⟩
  have ha : k' = N 0 * (k * h) := by
    change k' = N₀ * (k * h)
    rw [hN₀]; ring
  have hb : 2 * k' = N 1 * (k * h) := by
    change 2 * k' = 2 * N₀ * (k * h)
    rw [hN₀]; ring
  have hm : k' = N 2 * (k * h) := by
    change k' = N₀ * (k * h)
    rw [hN₀]; ring
  -- the compatible placement at the integer hull, moved to the frame
  obtain ⟨A', t₁, o, tO, hD⟩ := CubicalCochain.exists_compatibleData (even_iff_two_dvd.1 hA0)
    (even_iff_two_dvd.1 hA1) hh hL' hrO (by omega) (fun i ↦ round (z i)) yO
  obtain ⟨v, hv⟩ := exists_frame_translation heven hD.aligned hD.even_zero hD.even_one hA0 hA1
    hA2 hpar
  have hD' := hD.translate v
  have hA' : (fun a ↦ A' a + 2 * dotInt (diagFrame a) v) = ![bif oddMinus then -2 else 0, 0, -1]
      := funext hv
  rw [hA'] at hD'
  have hA : ∀ i, 2 * (h : ℤ) ∣ (![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i -
      (A i + 2 * dotInt (diagFrame i) v) := fun i ↦ by
    rw [← hv i, show A' i + 2 * dotInt (diagFrame i) v - (A i + 2 * dotInt (diagFrame i) v) =
      A' i - A i by ring]
    exact hD.aligned i
  let _ : Fintype (torusWallGroup diagFrame (fun a ↦ A a + 2 * dotInt (diagFrame a) v) (2 * h)
      ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)]) :=
    Fintype.ofBijective _ (bijective_torusConj (n := diagFrame) (A := A) (v := v)
      (W := 2 * (h : ℤ)) (A' := fun a ↦ A a + 2 * dotInt (diagFrame a) v) (fun _ ↦ rfl) _)
  let κ₀ : ∀ i, Fin (2 * N i) := fun i ↦ ⟨0, by have := NeZero.ne (N i); omega⟩
  have hsub : cube (z + intVec v) R ⊆ cube (intVec ((fun i ↦ round (z i)) + v))
      ((⌈R + 1 / 2⌉ : ℤ) : ℝ) := by
    rw [intVec_add, cube_add, cube_add]
    exact Set.image_mono (cube_subset_cube_round z R)
  have hframe := hD'.cube_subset_realCell_frame hh hR₁ hL' (H := ((k * h : ℕ) : ℤ))
    (by exact_mod_cast h16)
  have hκ₀ : (fun i ↦ ((κ₀ i : ℕ) : ℤ)) = 0 := funext fun _ ↦ rfl
  have hcube : cube (z + intVec v) R ⊆ realCell diagFrame ![bif oddMinus then -2 else 0, 0, -1]
      (2 * ((k * h : ℕ) : ℤ)) (fun i ↦ ((κ₀ i : ℕ) : ℤ)) := by
    rw [hκ₀]
    exact hsub.trans hframe
  have hcube0 : cube (z + intVec v) R ⊆ realCell diagFrame ![bif oddMinus then -2 else 0, 0, -1]
      (2 * ((k * h : ℕ) : ℤ)) 0 := hsub.trans hframe
  -- the finite type and the order of the cover generators of `T_i = C(k', 4k', 2k')`
  have _ : ∀ i, NeZero ((![k', 4 * k', 2 * k'] : Fin 3 → ℕ) i) := fun i ↦
    ⟨by fin_cases i <;> simp <;> omega⟩
  have hfin : Finite ((Fin 3 → ℤ) ⧸ frameLattice coordFrame
      ![(k' : ℤ), 4 * k', ((2 * k' : ℕ) : ℤ)]) := by
    rw [← ker_cubicProjHom_elongated]
    exact Finite.of_injective _ (QuotientAddGroup.kerLift_injective _)
  let _ : Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame
      ![(k' : ℤ), 4 * k', ((2 * k' : ℕ) : ℤ)]) := Fintype.ofFinite _
  let _ : LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame
      ![(k' : ℤ), 4 * k', ((2 * k' : ℕ) : ℤ)]) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hnum := fun β hβ ↦ norm_chamberFunctional_char_diagCopies_le (k' := k') (N := N) hr hw
    hρ M hh ha hb hm hdvd h16 hL' hR₁ (by rw [← hk']; exact h4i) hdiv
    (mem_coordBox_of_mem_support_tiltTranslate hOsupp) hD' (obsTranslate_mem_boxObsEven hG v)
    (hC.obsTranslate v) hsub hcube0 (fun _ ↦ rfl) (β := β) hβ
  exact norm_chamberFunctional_arrayTilt_coverTwist_div_le_of_numerator
    (A₁ := fun a ↦ A a + 2 * dotInt (diagFrame a) v) hh.ne' hk0 rfl ha
    hb hm hk'4 v (fun _ ↦ rfl) hA cO hO hsupp ht hw hρ M hr hG κ₀ hcube hC.1 _ (fun _ ↦ rfl)
    hnum hτ hbD

open Classical in
/-- **[QED3, thm:diag-amplification]** (QED3.tex 31a47c5:3315–3328, as printed, with the source's
hypotheses only, :2707–2724, and the widths of eq:diag-coarse-widths, :3233–3245). Standing data:
sides `nᵢ → ∞` with `8 ∣ nᵢ` eventually and `𝒟 = {m | ∀ᶠ i, m ∣ nᵢ}` infinite; fine diagonal
cells of even width `h` with `4h ∈ 𝒟`; the radius `R` (the source's `r`) of the box of `G`.
Conclusion, as printed:

* `Δ_i = Δ(nᵢ) → 0` (eq:slab-pressure-error, `tendsto_cubicPressure_untwisting`), with the charge
  period `r > 0`, the weights `w > 0`, `|ρ| < 1` (containing `0 < ρ < 1`) and the mass `M` fixed;
* the choices of eq:diag-coarse-widths at `R` exist (:3240–3243, `exists_diagCoarseWidths`);
* for EVERY choice `h''`, `k` with eq:diag-coarse-widths at `R` there is a threshold such that for
  all larger `i` — the `∀ᶠ i` stands before every other datum, so the threshold and `k` depend
  only on the side sequence, `h` and `R`, uniformly in the location of `G` (:3326–3327) — for
  every doubled offset vector `A` (`c₀, c₊ ∈ ℤ`, `c₃ ∈ ℤ + ½`, either class of `c₀ + c₊`), every
  real `O = ∑_β a_β e^{i⟨β, F⟩}` with exponents in the base fine cell whose support lies in a real
  box `y_O + [-r_O, r_O]³` with `h > 8r_O + 8`, every `r > 0`, `w > 0`, `|ρ| < 1`, `M`, every
  location `z` and every `G ∈ 𝒢^{ev}(z + [-R, R]³)` with the coordinate bound `C`
  (eq:diag-coordinate-bound), every `t ≥ 0` and every covering presentation `(τ, b)` of
  `D_i = D(nᵢ/2, nᵢ, nᵢ)` with the characters `-1` (the source's `μ_i^t`, eq:reg-functional),
  `|μ_i^t(G)| ≤ C γ_{t,i}(k)`, `γ_{t,i}(k) = exp(2t|O|₁k³ + |Q|k³Δ_i)`, `|Q| = h³/2`
  (eq:diag-amplification, :3320–3324).

`γ_μ = diag(σ_μ, -σ_μ)`. The classes `𝒢^{ev}(B)` are read through the coefficient maps of the
ordered monomials of the cover generators of `ℤ³` for any linear order of them (an instance
argument). The other instance arguments, universally quantified like that order, are the finite
type of `ℤ³ ⧸ D_i` and a linear order of the generators of `D_i` (both needed to state `μ_i^t`), and
the finite type of the wall group of the array tilt (needed to state `V_i`); all are inhabited
(`Fintype.ofFinite` with `finite_quotient_of_cubicTorus_le`, `finite_torusWallGroup_diagTorus`,
and `LinearOrder.lift'`), as in `diagAmplificationWitness_weyl`. Proof: for `R ≥ 0`,
`diag_amplification_of_frame` at the frame `(0, 0, -½)` when `c₀ + c₊` is even and at
`(-1, 0, -½)` when it is odd, with the integer cell box
`coordBox (round y_O) (2 max ⌈r_O⌉ 0 + 1)` of the support of `O`
(`mem_coordBox_round_of_cellSet_subset`). For `R < 0` the box is empty: `G = a · 1`
(`exists_eq_algebraMap_of_mem_boxObsEven`), `‖a‖ ≤ C` (`CoordinateBound.norm_le_of_algebraMap`),
and `Δ_i ≥ 0` for large `i` (the amplification at the radius `0` for `G = 1`, `t = 0`), so
`|μ_i^t(a · 1)| ≤ ‖a‖ ≤ C ≤ C γ_{t,i}(k)`. -/
theorem diag_amplification {n : ℕ → ℕ} (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i) (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite)
    {h : ℕ} (hh : 0 < h) (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) (R : ℝ) :
    (∀ (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ), 0 < r → (∀ i, 0 < w i) → |ρ| < 1 →
      Filter.Tendsto (fun i ↦ cubicPressure pauli w ρ M r ![n i / 2, 2 * n i, n i] -
        cubicPressure pauli w ρ M r ![n i, n i, n i]) Filter.atTop (nhds 0)) ∧
    (∃ h'' k : ℕ, h ∣ h'' ∧ 2 * R + 6 * h ≤ h'' ∧ 16 * h'' ≤ k * h ∧ h'' ∣ k * h ∧
      (∀ᶠ i in Filter.atTop, 4 * h'' ∣ n i) ∧ ∀ᶠ i in Filter.atTop, 2 * (k * h) ∣ n i) ∧
    ∀ h'' k : ℕ, h ∣ h'' → 2 * R + 6 * h ≤ h'' → 16 * h'' ≤ k * h → h'' ∣ k * h →
      (∀ᶠ i in Filter.atTop, 4 * h'' ∣ n i) → (∀ᶠ i in Filter.atTop, 2 * (k * h) ∣ n i) →
      ∀ᶠ i in Filter.atTop, ∀ k' : ℕ, n i = 2 * k' → ∀ A : Fin 3 → ℤ, Even (A 0) → Even (A 1) →
      Odd (A 2) →
      ∀ (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
        (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ),
      (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2) →
      ∀ (rO : ℝ) (yO : Fin 3 → ℝ),
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∀ r : ℝ, 0 < r → ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) → ∀ ρ : ℝ, |ρ| < 1 → ∀ M : ℝ,
      ∀ [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))]
        [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
        [Fintype (torusWallGroup diagFrame A (2 * h)
          ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)])]
        [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
        (z : Fin 3 → ℝ) (G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
          ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)) (C : ℝ),
        G ∈ boxObsEven (Fin 2 ⊕ Fin 2) r z R → CoordinateBound r w ρ M G z R C →
        ∀ t : ℝ, 0 ≤ t →
        ∀ (τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) (Fin 3) 1 → Circle) (bD : (Fin 3 → ℤ) → Circle),
        (∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) y, ν)) = (bD y)⁻¹ * bD (y + Pi.single ν 1)) →
        (∀ y, bD (y + (k' : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD y ∧
          bD (y + ((2 * k' : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD y ∧
          bD (y + ((2 * k' : ℕ) : ℤ) • Pi.single 2 1) = -bD y) →
        ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
                  ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
                    (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) G c)) /
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • 1)‖ ≤
          C * Real.exp (2 * t * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 +
            (h : ℝ) ^ 3 / 2 * (k : ℝ) ^ 3 * (cubicPressure pauli w ρ M r ![n i / 2, 2 * n i, n i] -
              cubicPressure pauli w ρ M r ![n i, n i, n i])) := by
  refine ⟨fun r w ρ M hr hw hρ ↦ ?_, ?_, fun h'' k hdiv hL h16 hdvd h4'' h2k ↦ ?_⟩
  · -- `Δ(nᵢ) → 0`
    have h2 : Filter.Tendsto (fun m : ℕ ↦ m / 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨2 * b, fun a ha ↦ by omega⟩
    have hk : Filter.Tendsto (fun i ↦ n i / 2) Filter.atTop Filter.atTop := h2.comp hn
    refine ((tendsto_cubicPressure_untwisting r w ρ M hr hw hρ).comp hk).congr' ?_
    filter_upwards [h8] with i hi
    have e : 2 * (n i / 2) = n i := by omega
    simp only [Function.comp_apply, e]
  · obtain ⟨h'', k, hdiv, hL, h16, hdvd, h4'', h2k, -⟩ := exists_diagCoarseWidths h𝒟 hh h4 R
    exact ⟨h'', k, hdiv, hL, h16, hdvd, h4'', h2k⟩
  -- the integer cell box of the support of `O`
  have hbox : ∀ (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)) (rO : ℝ)
      (yO : Fin 3 → ℝ), (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) →
      8 * rO + 8 < h → 0 ≤ max ⌈rO⌉ 0 ∧ (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
        c ∈ coordBox (fun i ↦ round (yO i)) (2 * max ⌈rO⌉ 0 + 1) 2) ∧
        8 * max ⌈rO⌉ 0 < (h : ℤ) := fun cO rO yO hOsupp hrOh ↦ by
    refine ⟨le_max_right _ _, fun β hβ c hc ↦
      mem_coordBox_round_of_cellSet_subset (le_max_left _ _) (hOsupp β hβ c hc), ?_⟩
    rcases le_total ⌈rO⌉ 0 with h0 | h0
    · rw [max_eq_right h0]
      have : (0 : ℤ) < h := by exact_mod_cast hh
      linarith
    · rw [max_eq_left h0]
      have h1 : ((⌈rO⌉ : ℤ) : ℝ) < rO + 1 := Int.ceil_lt_add_one rO
      have h2 : ((8 * ⌈rO⌉ : ℤ) : ℝ) < ((h : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h2
  -- the frame of the parity of `c₀ + c₊`
  have hpar : ∀ A : Fin 3 → ℤ, ∃ oddMinus : Bool,
      Even (A 0 / 2 + A 1 / 2 + bif oddMinus then 1 else 0) := fun A ↦ by
    rcases Int.even_or_odd (A 0 / 2 + A 1 / 2) with hp | hp
    · exact ⟨false, by simpa using hp⟩
    · exact ⟨true, by simpa using hp.add_one⟩
  rcases le_or_gt 0 R with hR | hR
  · -- a box of nonnegative radius
    filter_upwards [Filter.eventually_all.2 fun oddMinus ↦
      diag_amplification_of_frame hn h8 hh heven hR hdiv hL h16 hdvd h4'' h2k oddMinus] with i hF
    intro k' hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh r hr w hw ρ hρ M _ _ _ _ z G C hG
      hC t ht τ bD hτ hbD
    obtain ⟨hrO', hOsupp', hrOh'⟩ := hbox cO rO yO hOsupp hrOh
    obtain ⟨oddMinus, hp⟩ := hpar A
    exact hF oddMinus k' hk' A hA0 hA1 hA2 hp cO O hO hsupp _ _ hrO' hOsupp' hrOh' r hr w hw ρ hρ
      M z G C hG hC t ht τ bD hτ hbD
  -- a box of negative radius: `G = a · 1`, `‖a‖ ≤ C`, and `Δ_i ≥ 0` from the radius `0`
  obtain ⟨h₀, k₀, hdiv₀, hL₀, h16₀, hdvd₀, h4₀, h2k₀, -⟩ := exists_diagCoarseWidths h𝒟 hh h4 0
  filter_upwards [Filter.eventually_all.2 fun oddMinus ↦ diag_amplification_of_frame hn h8 hh heven
    le_rfl hdiv₀ hL₀ h16₀ hdvd₀ h4₀ h2k₀ oddMinus] with i hF
  intro k' hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh r hr w hw ρ hρ M _ _ _ _ z G C hG hC
    t ht τ bD hτ hbD
  obtain ⟨hrO', hOsupp', hrOh'⟩ := hbox cO rO yO hOsupp hrOh
  obtain ⟨a, rfl⟩ := exists_eq_algebraMap_of_mem_boxObsEven hR hG
  have ha : ‖a‖ ≤ C := hC.norm_le_of_algebraMap hr (fun i ↦ (hw i).ne')
    ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne hR
  have hZ1 := chamberFunctional_one_pos (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
    ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) w ρ M τ isHermitian_pauli hr pauli_mul_add_pauli_mul
    (fun i ↦ (hw i).ne') ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne
  -- `Δ_i ≥ 0`: the amplification at the radius `0` for `G = 1`, `t = 0`
  obtain ⟨oddMinus, hp⟩ := hpar A
  have hb := hF oddMinus k' hk' A hA0 hA1 hA2 hp cO O hO hsupp _ _ hrO' hOsupp' hrOh' r hr w hw ρ
    hρ M z 1 1 (one_mem_boxObsEven r z 0) (coordinateBound_one hr w ρ M z 0) 0 le_rfl τ bD hτ hbD
  simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero,
    BoundedContinuousFunction.coe_one, Pi.one_apply, one_smul, liftRead, map_one,
    ← Pi.one_def] at hb
  rw [div_self hZ1.ne', norm_one, one_mul, mul_zero, zero_mul, zero_mul, zero_add] at hb
  have hk₀ : 0 < k₀ := by
    have h₀0 : 0 < h₀ := by
      have : (0 : ℝ) < h₀ := by
        have : (0 : ℝ) < h := by exact_mod_cast hh
        linarith
      exact_mod_cast this
    exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at h16₀; omega
  have hpos : 0 < (h : ℝ) ^ 3 / 2 * (k₀ : ℝ) ^ 3 := by positivity
  have hΔ : 0 ≤ cubicPressure pauli w ρ M r ![n i / 2, 2 * n i, n i] -
      cubicPressure pauli w ρ M r ![n i, n i, n i] := by
    have h2 := not_lt.1 fun hx ↦ absurd hb
      (not_le.2 ((Real.exp_lt_exp.2 hx).trans_eq Real.exp_zero))
    exact le_of_mul_le_mul_left (by rw [mul_zero]; exact h2) hpos
  -- the functional of the scalar `a`
  simp only [liftRead, AlgHom.commutes]
  rw [chamberFunctional_smul_algebraMap]
  have hγ : 1 ≤ Real.exp (2 * t * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 +
      (h : ℝ) ^ 3 / 2 * (k : ℝ) ^ 3 * (cubicPressure pauli w ρ M r ![n i / 2, 2 * n i, n i] -
        cubicPressure pauli w ρ M r ![n i, n i, n i])) :=
    Real.one_le_exp (add_nonneg (by have := AddMonoidAlgebra.l1Norm_nonneg cO; positivity)
      (mul_nonneg (by positivity) hΔ))
  refine le_trans ?_ (le_mul_of_one_le_right hC.1 hγ)
  refine le_trans ?_ ha
  have hdiv : ∀ x y : ℂ, ‖x * y / y‖ ≤ ‖x‖ := fun x y ↦ by
    rcases eq_or_ne y 0 with h0 | h0
    · simp [h0]
    · rw [mul_div_assoc, div_self h0, mul_one]
  exact hdiv _ _

end AbelianGauge
