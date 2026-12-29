/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AxisSlabInsertion
public import GibbsMeasure.Mathlib.Algebra.BigOperators.Fin.Parity

/-!
# Cell arrays, copies and folds of the rectangular torus `∏ᵢ ℤ/mᵢ`

The proof of [QED3, eq:slab-chessboard-coordinate] (QED3.tex 31a47c5 L2074, proof L2080–2094)
iterates the fold Hölder inequality in the coordinate directions of a rectangular torus
(`norm_pow_le_prod_cellMove_of_pow_le_prod_layerMove`). This file carries the cell arrays of
`∏ᵢ ℤ/mᵢ` (time-slice presentations, frame `frameGamma` of `e₁`) to the source's copies and folds
(QED3.tex 31a47c5 L2025–2044). The source statement, every width `h ≥ 1` and every doubled
offset, is `norm_chamberFunctional_diagTorus_source_le_prod_coordFold` (AxisSiteChessboard).

* `exists_spinIntertwiner_of_mul_mul_eq_neg`: a Clifford family with an involution `Γ`
  anticommuting with every `γ_μ` has spin intertwiners without sign for every signed permutation;
  `exists_sliceSpin_frameGamma`: the intertwiners of the time-slice presentations for
  `frameGamma`, `Γ = fromBlocks 0 1 1 0`, with `S₀ = S'₀ = 1`.
* `thickCubicEmb_eq_siteRelabel_siteShift_comp`, `thickMove_eq_map_siteRelabel_thickMove`,
  `thickMove_eq_map_siteRelabel_of_odd`: the translation half of the fermionic move dictionary
  in a coordinate direction `μ` (all spin matrices): the generators of the thick slab `J` are those
  of `I` translated by `(t_J - t_I) e_μ`, the moves to targets of one parity differ by that
  translation, and the move to an odd target is the translation on the fields of the interior of
  `I` (for `I` odd the translation copies of QED3.tex 31a47c5 L2025–2030).
* `IsCellArray.layerMove_cellData_eq_shiftAut_of_odd`: with the bosonic dictionary
  (`IsCellArray.layerMove_cellData`), the layer move of a cell array to an odd layer is, as a
  function of the configuration, the translate `shiftAut` of the cell integrand of the layer.
* `chamberEquiv_slabBlockEquiv_thickEquiv_blockRev`: the site part of the reflection half: the
  reversal `blockRev` of the half-slabs of the thick slab `J` is, on the chambers of `∏ᵢ ℤ/mᵢ`,
  the reflection in `x_μ = c₀/2`, `c₀ = t_I + t_J' + 1`, of the chambers of `I`
  (`signedPerm_sliceIsometry_mul_timeFlip`: `R R₀ = R_μ R`).
* `thickCubicEmb_relabel_blockRev_pairConj`, `map_thickCubicEmb_thickReflect_of_mem_even`,
  `thickMove_eq_reflect_of_even`: the reflection half of the fermionic move dictionary (unitary
  `S`, `S' = Sᴴ`, `γ_{e_μ} S = S diag(ev)`): the reversed conjugated generators of the thick slab
  `J` are minus the Grassmann reflection `Θ₀` in `x_μ = c₀/2` of those of `I`; on even elements
  the thick slab reflection is `Θ = S.refl.grassmannReflect S.normal γ`,
  `S = (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit`
  (QED3.tex 31a47c5 L2026–2030), and the move to an even target is `Θ` on the even elements of
  the interior of `I` (`isometrySubst_fieldPsi`, `grassmannReflection_isometrySubst_fieldPsi`).
* `IsCellArray.layerMove_cellData_eq_reflectAut_of_even`: the layer move of a cell array to an
  even layer is, as a function of the configuration, `reflectAut` of the cell integrand of the
  layer; `exists_sliceSpin_frameGamma_spinRefl`: the unitary witnesses at `frameGamma`. The
  fold of these moves has the partition function of the source's `Fold_C` (QED3.tex 31a47c5
  L2036–2041): `IsCellArray.cellFieldFunctional_cellMove_eq_chamberFold` below.
* `berezin_reflect`: the reflection conjugates the Berezin integral of the torus
  (`eq:reg-reflected-berezin`, QED3.tex 31a47c5 L1156–1158, at `Y` all chamber sites), through
  `grassmannReflection_eq_relabel_pairMap_pairConj` (`Θ₀` as a substitution after `pairConj`).
* `ChamberSplit.chamberFunctional_reflect`, `ChamberSplit.chamberFunctional_reflectFun`: the
  reflection conjugates the chamber functional, `Z_{θ* τ}[Θ G] = conj Z_τ[G]`
  (`eq:reg-reflected-functional`, QED3.tex 31a47c5 L1164–1167, at a mirror of the torus onto
  itself, every integrand `G`), through `ChamberSplit.reflect_exp_gaussianForm_chamberDirac`
  (`Θ e^{-S(u)} = e^{-S(θ* u)}`) and the measure-preserving photon reflection.
* `chamberCellCopy`: the source's copies `G ↦ G^{[κ']}` (QED3.tex 31a47c5 L2025–2030) of the
  even insertions of `∏ᵢ ℤ/mᵢ` between the cells of one direction (translation between cells of
  one parity, wall reflection otherwise), a copy family for `cellMove` (`Fold_𝕋`, L2036–2041);
  `IsCellArray.layerMove_cellData_eq_chamberCellCopy_of_odd`: the layer moves of a cell array
  from an odd layer are these copies; `IsCellArray.layerMove_cellData_eq_chamberCellCopy_of_even`:
  from an even layer they are the copies after the mirror of the cell of the layer, through
  `MirrorHeight.cubicCoord_reflectAut_add` (`Θ_{c+d} = T_{d e_μ} Θ_c`, QED3.tex 31a47c5 L2005;
  `reflect_eq_reflect_pullbackConfig_translate`,
  `LatticeReflection.grassmannReflect_eq_map_siteRelabel_grassmannReflect`).
  The folds and `Fold_𝕋` (L2036–2041) have one partition function
  (`IsCellArray.cellFieldFunctional_cellMove_eq_chamberFold`).
* `MirrorHeight.cubicCoord_reflectAut_mul_reflectAut_comm`,
  `MirrorHeight.cubicCoord_reflectAut_mul_shiftAut_comm`: the reflections in coordinate mirrors
  of two directions commute on the even insertions, and a coordinate reflection commutes with the
  translations orthogonal to its normal (the action of the product of three infinite dihedral
  groups on even Grassmann-valued functions, QED3.tex 31a47c5 L2025–2029):
  `LatticeReflection.grassmannReflect_grassmannReflect_comm_of_mem_even` (the spin reflections
  anticommute,
  `grassmannReflection_grassmannReflection_comm`, and the sign cancels on even elements,
  `mapSemilinear_mapSemilinear_comm_of_mem_even`) and `reflect_comm` on the configurations.
* `chamberFold`: the source's fold `Fold_𝕋 g = ∏_{κ'} g^{[κ']}` (QED3.tex 31a47c5 L2036–2041) of
  the even insertions of `∏ᵢ ℤ/mᵢ`, through the copies `chamberCellCopy` composed over the
  directions; `layerMirror`: the mirror of the cell of an even layer;
  `IsCellArray.prod_cellMove_cellData_eq_chamberFold`: the fold of the cell `κ₀` of a cell array
  through `fieldCellMoves` is the source's fold of `M₂ M₁ M₀ g` (`g` the cell integrand of `κ₀`,
  `M_μ` the mirror of the cell `κ₀` in its even coordinates;
  `IsCellArray.cellMove_cellData_eq_cellMove_chamberCellCopy`).
* `reflectAut_mul_chamberCellCopy_mul_reflectAut`, `chamberFold_layerMirror`: the mirror of a cell
  normalises the copies (`M_κ g^{[κ']} M_κ = g^{[2κ - κ']}`), so `Fold_𝕋 (M g) = M Fold_𝕋 g`.
* `MirrorHeight.chamberFunctional_cubicBackground_reflectFun`,
  `chamberFunctional_cubicBackground_reflectFun_prod`: at the antiperiodic background a coordinate
  reflection conjugates the partition function up to the gauge of the moved seam, a constant sign
  on the insertions whose fields lie in one thick interior of its direction
  (`eq:reg-reflected-functional`, QED3.tex 31a47c5 L1164–1167; `translateGauge_single`,
  `val_lt_iff_val_lt_of_mem_thickInterior`).
* `IsCellArray.cellFieldFunctional_cellMove_eq_chamberFold`: `Z_𝕋[Fold G_{κ₀}]` of the fold of a
  cell array through `fieldCellMoves` is `Z_𝕋[chamberFold g]`, the source's `Fold_𝕋` of the cell
  integrand (L2036–2044; the two folds differ by the mirrors of the cell, each conjugates the
  partition function, and it is real).
* `chamberFold_shiftAut`: the source's fold of a translate along `e₀` is the translate of the
  fold for the cells moved by the translation; `ne_intCast_of_mem_thickInterior`,
  `layerMirror_mem_supportAlg_ne_neg_one`: the thick interiors and their mirrors avoid the walls.
* `IsCellArray.cellFieldFunctional_cellMove_eq_chamberFold_offset`: for the cell arrays reading
  the insertions through the translation by `-e₀`, `Z_𝕋[Fold G_κ]` is `Z_𝕋[Fold_𝕋 G_κ]` for the
  cells of offsets `(0, -1, -1)`; `chamberFunctional_chamberFold_nonneg`: `Z_C[Fold_C G] ≥ 0`
  for these cells (the source's nonnegativity, QED3.tex 31a47c5 L2042–2044, at the source's
  objects and every offset: the second conjunct of
  `norm_chamberFunctional_coordTorusRect_source_le_prod_fold`, CoordinateRectangularSource).
* `diagTorusBackground_mul_gaugeLinkField_mk_eq_zpow`,
  `pullbackLinkField_translate_diagTorusAxis_mk_eq_zpow`: the covering trivialization
  `(-1)^{E(x) + ⌊x₃/c⌋}` of the axis-gauged realization of the character of `D(a, 2a, c)` and of
  its translates; `chamberFunctional_mul_gaugeLinkField_prod_quotRead`: two realizations of a
  boundary character adapted to the insertions give one functional;
  `chamberFunctional_prod_quotRead_obsTranslate`: translation covariance of the functional of the
  insertions of the cover.
-/

@[expose] public section

open Module CubicalCochain CubicalCell Set ExteriorAlgebra

namespace AbelianGauge

/-! ### Spin intertwiners of the time-slice presentations -/

section SliceSpin

open Matrix AffineSignedPerm

/-- **The block swap is an involution**: `J J = 1`, `J = fromBlocks 0 1 1 0`. -/
theorem fromBlocks_zero_one_one_zero_mul_self {n R : Type*} [Fintype n] [DecidableEq n]
    [Ring R] : (fromBlocks 0 1 1 0 : Matrix (n ⊕ n) (n ⊕ n) R) * fromBlocks 0 1 1 0 = 1 := by
  simp [fromBlocks_multiply, fromBlocks_one]

/-- **The block swap anticommutes with a doubled matrix**:
`J diag(A, -A) J = -diag(A, -A)`, `J = fromBlocks 0 1 1 0`. -/
theorem fromBlocks_zero_one_one_zero_mul_fromBlocks_neg_mul {n R : Type*} [Fintype n]
    [DecidableEq n] [Ring R] (A : Matrix n n R) :
    fromBlocks 0 1 1 0 * fromBlocks A 0 0 (-A) * fromBlocks 0 1 1 0 =
      -fromBlocks A 0 0 (-A) := by
  simp [fromBlocks_multiply, fromBlocks_neg]

/-- **Spin intertwiners without sign**: for a Clifford family `γ` with an involution `Γ`
anticommuting with every `γ_μ`, every signed permutation `R` has `S S'` with `S S' = 1` and
`S γ_v S' = γ_{R v}` (`exists_spinIntertwiner`; the sign `ε = -1` is absorbed by `S Γ, Γ S'`). -/
theorem _root_.AffineSignedPerm.exists_spinIntertwiner_of_mul_mul_eq_neg {n : ℕ} {s : Type*}
    [Fintype s] [DecidableEq s] {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {Γ : Matrix s s ℂ}
    (hΓ : Γ * Γ = 1) (hΓγ : ∀ μ, Γ * γ μ * Γ = -γ μ) (R : SignedPerm (Fin (n + 1))) :
    ∃ S S' : Matrix s s ℂ, S * S' = 1 ∧ ∀ v : Fin (n + 1) → ℝ,
      S * spinMatrix γ v * S' = spinMatrix γ (R • v) := by
  obtain ⟨S, S', h, ε, hε⟩ := exists_spinIntertwiner hγγ R
  have hΓv : ∀ v, Γ * spinMatrix γ v * Γ = -spinMatrix γ v := fun v ↦ by
    simp only [spinMatrix, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      hΓγ, smul_neg, Finset.sum_neg_distrib]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨S, S', h, fun v ↦ by simpa using hε v⟩
  · refine ⟨S * Γ, Γ * S', ?_, fun v ↦ ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Γ, hΓ, Matrix.one_mul, h]
    · rw [show S * Γ * spinMatrix γ v * (Γ * S') = S * (Γ * spinMatrix γ v * Γ) * S' by
          simp only [Matrix.mul_assoc], hΓv, Matrix.mul_neg, Matrix.neg_mul, hε v]
      simp

/-- **Unitary spin intertwiners** (`exists_spinIntertwiner` with `S' = Sᴴ`): for a Hermitian
Clifford family `γ`, every signed permutation `R` has `S` with `S Sᴴ = 1` and a sign `ε` with
`S γ_v Sᴴ = ε γ_{R v}` for all `v` (products of the Hermitian reflections `γ_{n̂}`). -/
theorem _root_.AffineSignedPerm.exists_spinIntertwiner_unitary {n : ℕ} {s : Type*} [Fintype s]
    [DecidableEq s] {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (R : SignedPerm (Fin (n + 1))) :
    ∃ S : Matrix s s ℂ, S * Sᴴ = 1 ∧ ∃ ε : ℤˣ, ∀ v : Fin (n + 1) → ℝ,
      S * spinMatrix γ v * Sᴴ = ((ε : ℤ) : ℂ) • spinMatrix γ (R • v) := by
  have hrefl : ∀ (m : Fin (n + 1) → ℤ) (hm : m ⬝ᵥ m ∣ 2), ∃ S : Matrix s s ℂ, S * Sᴴ = 1 ∧
      ∃ ε : ℤˣ, ∀ v : Fin (n + 1) → ℝ,
        S * spinMatrix γ v * Sᴴ =
          ((ε : ℤ) : ℂ) • spinMatrix γ (SignedPerm.reflection m hm • v) := by
    intro m hm
    have hH := (spinMatrix_isHermitian hγ (unitNormal m)).eq
    refine ⟨spinMatrix γ (unitNormal m), ?_, -1, fun v ↦ ?_⟩
    · rw [hH]
      exact spinMatrix_mul_self_of_dotProduct hγγ (unitNormal_dotProduct_self hm)
    · rw [hH, spinMatrix_mul_spinMatrix_mul hγγ (unitNormal_dotProduct_self hm),
        reflection_smul_eq hm]
      simp
  have hR : R ∈ Subgroup.closure (insert (SemidirectProduct.inl (Pi.mulSingle 0 (-1)))
      (SemidirectProduct.inr '' {σ : Equiv.Perm (Fin (n + 1)) | σ.IsSwap}) :
        Set (SignedPerm (Fin (n + 1)))) := by
    rw [SignedPerm.closure_insert_inl_mulSingle_image_inr Equiv.Perm.closure_isSwap 0]
    exact Subgroup.mem_top R
  induction hR using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨σ, ⟨i, j, hij, rfl⟩, rfl⟩
    · have h1 : Pi.single (0 : Fin (n + 1)) (1 : ℤ) ⬝ᵥ Pi.single 0 1 ∣ 2 := by
        rw [dotProduct_single_one_self]
        exact one_dvd _
      rw [← SignedPerm.reflection_single 0 h1]
      exact hrefl _ h1
    · have h2 : (Pi.single i 1 + Pi.single j (-1) : Fin (n + 1) → ℤ) ⬝ᵥ
          (Pi.single i 1 + Pi.single j (-1)) ∣ 2 := by
        have := dotProduct_single_one_add_single_self hij (-1)
        simp only [Units.val_neg, Units.val_one] at this
        rw [this]
      rw [← SignedPerm.reflection_single_add_single_neg_one hij h2]
      exact hrefl _ h2
  | one => exact ⟨1, by simp, 1, fun v ↦ by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨S₁, h₁, ε₁, hε₁⟩ := hx
    obtain ⟨S₂, h₂, ε₂, hε₂⟩ := hy
    refine ⟨S₁ * S₂, ?_, ε₁ * ε₂, fun v ↦ ?_⟩
    · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc S₂, h₂, Matrix.one_mul, h₁]
    · rw [conjTranspose_mul, show S₁ * S₂ * spinMatrix γ v * (S₂ᴴ * S₁ᴴ) =
          S₁ * (S₂ * spinMatrix γ v * S₂ᴴ) * S₁ᴴ by simp only [Matrix.mul_assoc],
        hε₂, Matrix.mul_smul, Matrix.smul_mul, hε₁, smul_smul, ← mul_smul x y v,
        Units.val_mul, Int.cast_mul, mul_comm ((ε₂ : ℤ) : ℂ)]
  | inv x _ hx =>
    obtain ⟨S, h, ε, hε⟩ := hx
    have h' : Sᴴ * S = 1 := mul_eq_one_comm.1 h
    have hεε : ((ε : ℤ) : ℂ) * ((ε : ℤ) : ℂ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    refine ⟨Sᴴ, by rw [conjTranspose_conjTranspose]; exact h', ε, fun v ↦ ?_⟩
    rw [conjTranspose_conjTranspose]
    have hv := hε (x⁻¹ • v)
    rw [smul_inv_smul] at hv
    calc Sᴴ * spinMatrix γ v * S
        = ((ε : ℤ) : ℂ) • (Sᴴ * (((ε : ℤ) : ℂ) • spinMatrix γ v) * S) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hεε, one_smul]
      _ = ((ε : ℤ) : ℂ) • ((Sᴴ * S) * spinMatrix γ (x⁻¹ • v) * (Sᴴ * S)) := by
          rw [← hv]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h', Matrix.one_mul, Matrix.mul_one]

/-- **Unitary spin intertwiners without sign** (`exists_spinIntertwiner_of_mul_mul_eq_neg` with
`S' = Sᴴ`): for a Hermitian Clifford family `γ` with a Hermitian involution `Γ` anticommuting with
every `γ_μ`, every signed permutation `R` has `S` with `S Sᴴ = 1` and `S γ_v Sᴴ = γ_{R v}`. -/
theorem _root_.AffineSignedPerm.exists_spinIntertwiner_unitary_of_mul_mul_eq_neg {n : ℕ}
    {s : Type*} [Fintype s] [DecidableEq s] {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {Γ : Matrix s s ℂ}
    (hΓH : Γ.IsHermitian) (hΓ : Γ * Γ = 1) (hΓγ : ∀ μ, Γ * γ μ * Γ = -γ μ)
    (R : SignedPerm (Fin (n + 1))) :
    ∃ S : Matrix s s ℂ, S * Sᴴ = 1 ∧ ∀ v : Fin (n + 1) → ℝ,
      S * spinMatrix γ v * Sᴴ = spinMatrix γ (R • v) := by
  obtain ⟨S, h, ε, hε⟩ := exists_spinIntertwiner_unitary hγ hγγ R
  have hΓv : ∀ v, Γ * spinMatrix γ v * Γ = -spinMatrix γ v := fun v ↦ by
    simp only [spinMatrix, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      hΓγ, smul_neg, Finset.sum_neg_distrib]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨S, h, fun v ↦ by simpa using hε v⟩
  · refine ⟨S * Γ, ?_, fun v ↦ ?_⟩
    · rw [conjTranspose_mul, hΓH.eq, Matrix.mul_assoc, ← Matrix.mul_assoc Γ, hΓ, Matrix.one_mul,
        h]
    · rw [conjTranspose_mul, hΓH.eq, show S * Γ * spinMatrix γ v * (Γ * Sᴴ) =
          S * (Γ * spinMatrix γ v * Γ) * Sᴴ by simp only [Matrix.mul_assoc], hΓv, Matrix.mul_neg,
        Matrix.neg_mul, hε v]
      simp

/-- **The unitary spin intertwiners of the time-slice presentations for `frameGamma`** (witness
of the hypotheses `hSS'`, `hS` of `norm_pow_le_prod_cellMove_of_pow_le_prod_layerMove` at
`γ = frameGamma`, with `S₀ = S'₀ = 1` as in `chamberFunctional_elongated_eq_cellFieldFunctional_
layerMove`): `S_μ S'_μ = 1`, `S'_μ = S_μᴴ` and `S_μ γ'_v S'_μ = γ'_{R_μ v}` for the linear part
`R_μ` of `sliceIsometry m μ` (`exists_spinIntertwiner_unitary_of_mul_mul_eq_neg`,
`Γ = fromBlocks 0 1 1 0`; `signedPerm_sliceIsometry_zero`). The unitary choice is the one fixed
for the identification of the moves `fieldCellMoves` with the reflections `Θ` of [QED3]
(QED3.tex 31a47c5 L2026–2030; `IsCellArray.layerMove_cellData_eq_reflectAut_of_even`, witness
`exists_sliceSpin_frameGamma_spinRefl`); the folds have the partition functions of `Fold_𝕋`
(`IsCellArray.cellFieldFunctional_cellMove_eq_chamberFold`); independence of the moves from `P`
is not claimed. -/
theorem exists_sliceSpin_frameGamma (m : Fin 3 → ℕ) :
    ∃ P P' : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, P 0 = 1 ∧ P' 0 = 1 ∧
      (∀ μ, P μ * P' μ = 1) ∧ (∀ μ, P' μ = (P μ)ᴴ) ∧ ∀ μ v,
        P μ * spinMatrix frameGamma v * P' μ =
          spinMatrix frameGamma ((sliceIsometry m μ).signedPerm • v) := by
  have hΓ : (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).IsHermitian :=
    IsHermitian.fromBlocks isHermitian_zero (by simp) isHermitian_zero
  choose P hPP' hP using fun μ ↦ exists_spinIntertwiner_unitary_of_mul_mul_eq_neg
    isHermitian_frameGamma frameGamma_mul_add hΓ fromBlocks_zero_one_one_zero_mul_self
    (fun ν ↦ fromBlocks_zero_one_one_zero_mul_fromBlocks_neg_mul (pauliFrame ν))
    (sliceIsometry m μ).signedPerm
  refine ⟨Function.update P 0 1, fun μ ↦ (Function.update P 0 1 μ)ᴴ, by simp, by simp,
    fun μ ↦ ?_, fun μ ↦ rfl, fun μ v ↦ ?_⟩
  · rcases eq_or_ne μ 0 with rfl | hμ
    · simp
    · simp only [Function.update_of_ne hμ, hPP']
  · rcases eq_or_ne μ 0 with rfl | hμ
    · simp [signedPerm_sliceIsometry_zero]
    · simp only [Function.update_of_ne hμ, hP]

end SliceSpin

/-! ### Time labels and cell arrays at the offsets `(0, -1, -1)` -/

section Witness

/-- **Time labels of the thick slabs** (witness of the hypotheses `he`, `he'` of the chessboard
iteration): for `k + 2 = m` the bijection `i ↦ -(i + 2)` of `Fin (k + 2)` onto `ℤ/m` steps down by
one along `finRotate` and sends the last label to `-1`. -/
theorem exists_equiv_zmod_finRotate {k m : ℕ} (hk : k + 2 = m) :
    ∃ e : Fin (k + 2) ≃ ZMod m, (∀ i, e (finRotate (k + 2) i) + 1 = e i) ∧
      e (Fin.last (k + 1)) = -1 := by
  subst hk
  refine ⟨(ZMod.finEquiv (k + 2)).toEquiv.trans ((Equiv.neg _).trans (Equiv.subRight 2)),
    fun i ↦ ?_, ?_⟩
  · simp only [Equiv.trans_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv,
      Equiv.neg_apply, Equiv.subRight_apply, finRotate_apply, map_add, map_one]
    ring
  · have h : ZMod.finEquiv (k + 2) (Fin.last (k + 1)) + 1 = 0 := by
      rw [← map_one (ZMod.finEquiv (k + 2)), ← map_add, Fin.last_add_one, map_zero]
    simp only [Equiv.trans_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv,
      Equiv.neg_apply, Equiv.subRight_apply]
    linear_combination -h

/-- **The admissible products of the open cells at the offsets `o' = (0, -1, -1)` are cell arrays
along the translation by `-e₁`** (the cell arrays of `chamberFunctional_chamberFold_nonneg`;
`exists_isCellArray_of_mem_admissible_translate` at `w = -e₁`, `o' + w ≡ -1 ≡ e 0 + 1` by `he`,
`he'`). -/
theorem exists_isCellArray_offset_axis {m : Fin 3 → ℕ} [∀ i, NeZero (m i)] {s : Type*}
    [Fintype s] [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)]
    [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin 3)) × s)] {k N : Fin 3 → ℕ} {L : ℕ}
    (hk : ∀ μ, k μ + 2 = (2 * N μ + 2) * (L + 1)) {e : ∀ μ, Fin (k μ + 2) ≃ ZMod (m μ)}
    (he : ∀ μ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (he' : ∀ μ, e μ (Fin.last (k μ + 1)) = -1) {r : ℝ} (hr : 0 < r)
    {F : (∀ μ, Fin (2 * N μ + 2)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible s r ⊥ (realCell coordFrame (fun μ ↦ 2 * ![0, -1, -1] μ)
      (2 * ((L : ℤ) + 1)) fun μ ↦ (((κ μ).rev : ℕ) : ℤ))) :
    ∃ G : (∀ ν, Fin (2 * N ν + 2)) → CubicData m r → CubicEven m s, IsCellArray s hk e G ∧
      ∀ κ (u : Configuration (fun μ ↦ cubicProjHom m (Pi.single μ 1)) r 1),
        (G κ (phase _ r 1 u, fieldStrength _ r 1 u) : ExteriorAlgebra ℂ (CubicGen m s → ℂ)) =
          ExteriorAlgebra.map (AffineSignedPerm.siteRelabel (AffineSignedPerm.siteShift
            (cubicProjHom m (-Pi.single 0 1))))
            (quotRead (cubicProjHom m) r (F κ) (pullbackConfig (LatticeIsometry.translate
              (fun μ ↦ cubicProjHom m (Pi.single μ 1)) (cubicProjHom m (-Pi.single 0 1)))
                r 1 u)) := by
  have he0 : ∀ μ, e μ 0 = -2 := fun μ ↦ by
    have h := he μ (Fin.last (k μ + 1))
    rw [finRotate_last, he' μ] at h
    linear_combination h
  exact exists_isCellArray_of_mem_admissible_translate hk he (o' := ![0, -1, -1])
    (w := -Pi.single 0 1) (fun μ ↦ by fin_cases μ <;> simp [he0] <;> norm_num) hr hF

end Witness

/-! ### The folded partition functions are nonnegative -/

section FoldNonneg

open Matrix MeasureTheory AffineSignedPerm
open scoped ComplexOrder

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y]
  [Fintype T] [Fintype Y] {n : ℕ} (τ : T) (e' : Fin n → Y) {r : ℝ} {s : Type*} [Fintype s]
  [DecidableEq s] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] {L : ℕ}

/-- **The fold of a thick slab insertion has a nonnegative partition function** ([QED3,
prop:slab-fold-holder] in the time direction; QED3.tex 31a47c5 L1950–1959: the first identity of
eq:slab-fold-holder, `Z_{𝕋⁰}[fold_ℓ G_j] = ‖𝔖[G_j]‖_{2k}^{2k}`, and "every folded factor on the
right is nonnegative"): for even insertions `X J (D)` of the `2N + 2` thick slabs, in the
growth class of `norm_chamberFunctional_thick_pow_le_prod_fold_of_growth`,
`Z_𝕋[fold_i X] = Tr (𝔖⋆ 𝔖)^{N+1} ≥ 0`, `𝔖` the slab operator of the symmetric integrand of `X i`
(`chamberFunctional_thick_eq_integral_trace_sym`, `integral_trace_fold_eq`). -/
theorem chamberFunctional_thick_fold_nonneg (hr : 0 < r) {k N : ℕ}
    (hk : k + 2 = (2 * N + 2) * (L + 1)) (e : Fin (k + 2) ≃ T)
    (he : ∀ i, e (finRotate (k + 2) i) + τ = e i) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (X : Fin (2 * N + 2) → SlabData e' r L →
      ExteriorAlgebra ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ))
    (hX : ∀ J D, X J D ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ)))
    (hXs : ∀ J D, ExteriorAlgebra.map (pairMap (lastSign ℂ (SlabIndex s n Y) (2 * L))
      (lastSign ℂ (SlabIndex s n Y) (2 * L))) (X J D) = X J D)
    (hXm : ∀ J S, Measurable fun D ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (X J D) S)
    (hXg : ∀ J, ∃ C ε : ℝ, 0 < ε ∧ ∀ D S, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (X J D) S‖ ≤
      C * Real.exp ((1 / 2 - ε) * slabInteriorFieldSq D))
    [MeasurableSpace (Finset (SlabIndex s n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex s n Y ×ₗ Fin 2))] (i : Fin (2 * N + 2)) :
    0 ≤ chamberFunctional (timeHom τ e') γ w ρ M (slabBackground bgs (e (Fin.last (k + 1)))) r
      (fun c ↦ (List.ofFn fun J ↦ ExteriorAlgebra.map
        (thickSlabEmb τ e ev (two_mul_add_eq_of_eq hk) J)
          (foldInsertion e' s X i J (restrictSlab τ e' r (thickTimes hk e) J (sliceData τ e' r
            (configurationCongr r 1 (fun_timeHom_single τ e') c))))).prod) := by
  have hodd : ((Fin.last (2 * N + 1) : Fin (2 * N + 2)) : ℕ) % 2 ≠ 0 := by
    rw [Fin.val_last]
    omega
  have hfe (J : Fin (2 * N + 2)) (D : SlabData e' r L) :
      foldInsertion e' s X i J D ∈ CliffordAlgebra.even
        (0 : QuadraticForm ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ)) := by
    unfold foldInsertion
    split_ifs
    exacts [thickReflect_mem_even (hX i _), hX i D]
  have hfs (D : SlabData e' r L) :
      ExteriorAlgebra.map (pairMap (lastSign ℂ (SlabIndex s n Y) (2 * L))
        (lastSign ℂ (SlabIndex s n Y) (2 * L))) (foldInsertion e' s X i (Fin.last (2 * N + 1)) D) =
        foldInsertion e' s X i (Fin.last (2 * N + 1)) D := by
    unfold foldInsertion
    rw [ite_eq_right hodd]
    exact hXs i D
  have := sigmaFinite_sliceMeasure (e := e') (k := 1)
    (I := Finset (SlabIndex s n Y ×ₗ Fin 2)) hr
  obtain ⟨v, hv, ⟨b⟩⟩ := exists_countable_hilbertBasis_slice (e := e') (k := 1)
    (I := Finset (SlabIndex s n Y ×ₗ Fin 2)) hr
  have hfold := integral_trace_fold_eq hr (thickTimes_castSucc_add τ hk he)
    (thickTimes_last_add τ hk he)
    (measurable_thickSymIntegrand_of_repr τ e' γ w ρ M ev bgs (hXm i))
    (lintegral_slabAbsKernel_thickSymIntegrand_sq_ne_top_of_growth τ e' hr γ w ρ M ev bgs
      (hXg i).choose_spec.choose_spec.1 (hXg i).choose_spec.choose_spec.2) b
  have hint (x : Configuration (timeSteps τ e') r 1) :
      trace (List.ofFn fun J ↦ foldIntegrand (thickSymIntegrand τ e' s γ w ρ M ev bgs (X i)) J
        (restrictSlab τ e' r (thickTimes hk e) J (sliceData τ e' r x))).prod =
      trace (List.ofFn fun J ↦ thickSymIntegrand τ e' s γ w ρ M ev bgs (foldInsertion e' s X i J)
        (restrictSlab τ e' r (thickTimes hk e) J (sliceData τ e' r x))).prod := by
    refine congrArg trace (congrArg List.prod (List.ofFn_inj.2 (funext fun J ↦ ?_)))
    by_cases hJ : (J : ℕ) % 2 = 0
    · have h : foldInsertion e' s X i J = fun D ↦ thickReflect (X i (reflectSlabData D)) :=
        funext fun D ↦ by simp [foldInsertion, hJ]
      simp only [foldIntegrand, hJ, ↓reduceIte, h]
      rw [reflectIntegrand_thickSymIntegrand]
    · have h : foldInsertion e' s X i J = X i := funext fun D ↦ by simp [foldInsertion, hJ]
      simp only [foldIntegrand, hJ, ↓reduceIte, h]
  rw [chamberFunctional_thick_eq_integral_trace_sym τ e' (K := 2 * N) hk e he hγ hγγ hγ0 hev hw0
    hρ M bgs (foldInsertion e' s X i) hfe hfs, ← integral_congr_ae (ae_of_all _ hint), hfold]
  have hA : 0 ≤ (ContinuousLinearMap.adjoint (slabOp (thickSymIntegrand τ e' s γ w ρ M ev bgs
      (X i))) * slabOp (thickSymIntegrand τ e' s γ w ρ M ev bgs (X i))) ^ (N + 1) := by
    refine CStarAlgebra.pow_nonneg _ _ ?_
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact star_mul_self_nonneg _
  exact le_of_le_of_eq (ContinuousLinearMap.trace_nonneg hA)
    (ContinuousLinearMap.trace_eq_traceOfBasis hA.of_nonneg b)

end FoldNonneg

/-! ### The folds of the coordinate directions and of the cell arrays -/

section CubicFoldNonneg

open Matrix AffineSignedPerm
open scoped ComplexOrder

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s]

/-- **The fold in a coordinate direction of `∏ᵢ ℤ/mᵢ` has a nonnegative partition function**
([QED3, prop:slab-fold-holder], QED3.tex 31a47c5 L1950–1959, in the direction `μ`):
`Z_𝕋[fold_i X] ≥ 0` for the insertions of `norm_chamberFunctional_cubic_thick_pow_le_prod_fold_
of_growth`, read through the time-slice presentation of the direction `μ`
(`chamberFunctional_pullbackConfig`, `chamberFunctional_thick_fold_nonneg`). -/
theorem chamberFunctional_cubic_thick_fold_nonneg (μ : Fin (n + 1))
    [LinearOrder (((ZMod (m μ) × SliceSpace m μ) × SignedPerm (Fin (n + 1))) × s)]
    [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s)] {r : ℝ} (hr : 0 < r)
    {k N L : ℕ} (hk : k + 2 = (2 * N + 2) * (L + 1)) (e : Fin (k + 2) ≃ ZMod (m μ))
    (he : ∀ i, e (finRotate (k + 2) i) + 1 = e i) (he' : e (Fin.last (k + 1)) = -1)
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    (X : Fin (2 * N + 2) → SlabData (sliceSteps m μ) r L →
      ExteriorAlgebra ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n (SliceSpace m μ)) ×ₗ Fin 2 → ℂ))
    (hX : ∀ J D, X J D ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
      ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n (SliceSpace m μ)) ×ₗ Fin 2 → ℂ)))
    (hXs : ∀ J D, ExteriorAlgebra.map (pairMap
      (lastSign ℂ (SlabIndex s n (SliceSpace m μ)) (2 * L))
      (lastSign ℂ (SlabIndex s n (SliceSpace m μ)) (2 * L))) (X J D) = X J D)
    (hXm : ∀ J S, Measurable fun D ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (X J D) S)
    (hXg : ∀ J, ∃ C ε : ℝ, 0 < ε ∧ ∀ D S, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (X J D) S‖ ≤
      C * Real.exp ((1 / 2 - ε) * slabInteriorFieldSq D))
    {S S' : Matrix s s ℂ} (hSS' : S * S' = 1)
    (hS : ∀ v, S * spinMatrix γ v * S' = spinMatrix γ ((sliceIsometry m μ).signedPerm • v))
    [MeasurableSpace (Finset (SlabIndex s n (SliceSpace m μ) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex s n (SliceSpace m μ) ×ₗ Fin 2))]
    (i : Fin (2 * N + 2)) :
    0 ≤ chamberFunctional (cubicProjHom m) γ w ρ M (cubicBackground m 1) r (fun c ↦
      (List.ofFn fun J ↦ ExteriorAlgebra.map (thickCubicEmb μ hk e ev S S' J)
        (foldInsertion (sliceSteps m μ) s X i J (cubicSlabData μ hk e J c))).prod) := by
  have hZ (G : Configuration (fun i ↦ timeHom (1 : ZMod (m μ)) (sliceSteps m μ) (Pi.single i 1))
      r 1 → ExteriorAlgebra ℂ ((((ZMod (m μ) × SliceSpace m μ) × SignedPerm (Fin (n + 1))) × s)
        ×ₗ Fin 2 → ℂ)) :
      chamberFunctional (cubicProjHom m) γ w ρ M (cubicBackground m 1) r (fun c ↦
        ExteriorAlgebra.map (isometrySubst (sliceIsometry m μ) S S')
          (G (pullbackConfig (sliceIsometry m μ) r 1 c))) =
      chamberFunctional (timeHom (1 : ZMod (m μ)) (sliceSteps m μ)) γ w ρ M
        (slabBackground (sliceBackground m μ) (e (Fin.last (k + 1)))) r G := by
    rw [he', ← pullbackLinkField_sliceIsometry_cubicBackground]
    exact (chamberFunctional_pullbackConfig (sliceIsometry m μ) w ρ M (cubicBackground m 1) hr
      hSS' hS G).symm
  refine le_of_le_of_eq (chamberFunctional_thick_fold_nonneg 1 (sliceSteps m μ) hr hk e he hγ hγγ
    hγ0 hev hw0 hρ M (sliceBackground m μ) X hX hXs hXm hXg i) ?_
  rw [← hZ]
  exact congrArg _ (funext fun c ↦ (prod_ofFn_map_thickCubicEmb ev μ hk e S S' _).symm)

end CubicFoldNonneg

section CellFoldNonneg

open Matrix MeasureTheory AffineSignedPerm
open scoped ComplexOrder

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s] {k N L : Fin (n + 1) → ℕ} (hk : ∀ μ, k μ + 2 = (2 * N μ + 2) * (L μ + 1))
  (e : ∀ μ, Fin (k μ + 2) ≃ ZMod (m μ)) (ev : s → ℝ) (S S' : Fin (n + 1) → Matrix s s ℂ)
  [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s)]

/-- **The thick slab insertions of a cell array in the direction `μ`** (the proof of
`norm_cellFieldFunctional_pow_le_prod_layerMove`): the products `Y_J = ∏_{κ_μ = J} G_κ` of the
layers, read in the thick slabs `J` of the direction `μ` (`thickCubicProj`) as functions `X J` of
their slab data, are even, do not involve the lowest half-slabs, have measurable coefficients of
growth `C e^{(1/2 - ε) ∑ F²}`, and give `∏_κ G_κ` and the layer arrays `∏_κ (R_μ^I G)_κ` as the
thick slab products of `X` and of its folds `fold_I X` (`foldInsertion`). -/
theorem exists_thickInsertion_layerMove (μ : Fin (n + 1))
    [LinearOrder (((ZMod (m μ) × SliceSpace m μ) × SignedPerm (Fin (n + 1))) × s)] {r : ℝ}
    (he : ∀ μ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    (hSS' : ∀ μ, S μ * S' μ = 1)
    {G : (∀ ν, Fin (2 * N ν + 2)) → CubicData m r → CubicEven m s}
    (hG : IsCellArray s hk e G) :
    ∃ X : Fin (2 * N μ + 2) → SlabData (sliceSteps m μ) r (L μ) → ExteriorAlgebra ℂ
        ((Fin (2 * L μ + 1 + 1) ×ₗ SlabIndex s n (SliceSpace m μ)) ×ₗ Fin 2 → ℂ),
      (∀ J D, X J D ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
        ((Fin (2 * L μ + 1 + 1) ×ₗ SlabIndex s n (SliceSpace m μ)) ×ₗ Fin 2 → ℂ))) ∧
      (∀ J D, ExteriorAlgebra.map (pairMap (lastSign ℂ (SlabIndex s n (SliceSpace m μ)) (2 * L μ))
        (lastSign ℂ (SlabIndex s n (SliceSpace m μ)) (2 * L μ))) (X J D) = X J D) ∧
      (∀ J T, Measurable fun D ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (X J D) T) ∧
      (∀ J, ∃ C ε : ℝ, 0 < ε ∧ ∀ D T, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (X J D) T‖ ≤
        C * Real.exp ((1 / 2 - ε) * slabInteriorFieldSq D)) ∧
      (fun c : Configuration (fun i ↦ cubicProjHom m (Pi.single i 1)) r 1 ↦
        ((∏ κ, G κ (phase _ r 1 c, fieldStrength _ r 1 c) : CliffordAlgebra.even _) :
          ExteriorAlgebra ℂ (CubicGen m s → ℂ))) = (fun c ↦
        (List.ofFn fun J ↦ ExteriorAlgebra.map (thickCubicEmb μ (hk μ) (e μ) ev (S μ) (S' μ) J)
          (X J (cubicSlabData μ (hk μ) (e μ) J c))).prod) ∧
      ∀ I : Fin (2 * N μ + 2), (fun c : Configuration (fun i ↦ cubicProjHom m
        (Pi.single i 1)) r 1 ↦ ((∏ κ, GibbsMeasure.layerMove (fieldCellMoves hk e ev S S') μ I G κ
          (phase _ r 1 c, fieldStrength _ r 1 c) : CliffordAlgebra.even _) :
          ExteriorAlgebra ℂ (CubicGen m s → ℂ))) = fun c ↦
        (List.ofFn fun J ↦ ExteriorAlgebra.map (thickCubicEmb μ (hk μ) (e μ) ev (S μ) (S' μ) J)
          (foldInsertion (sliceSteps m μ) s X I J (cubicSlabData μ (hk μ) (e μ) J c))).prod := by
  classical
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
  exact ⟨X, hXev, hXs, hXm, hXg, hL, hR⟩

/-- **The layer arrays of a cell array have nonnegative partition functions** ([QED3,
prop:slab-fold-holder], QED3.tex 31a47c5 L1950–1959, first identity, on the cell arrays of the
open cells eq:slab-cells L2020–2023): for a cell array `G` on `∏ᵢ ℤ/mᵢ` and every layer `I` of
the direction `μ`, `0 ≤ Z_𝕋[∏_κ (R_μ^I G)_κ]` (`exists_thickInsertion_layerMove`,
`chamberFunctional_cubic_thick_fold_nonneg`). -/
theorem cellFieldFunctional_layerMove_nonneg (μ : Fin (n + 1)) {r : ℝ} (hr : 0 < r)
    (he : ∀ μ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (he' : ∀ μ, e μ (Fin.last (k μ + 1)) = -1) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    (hSS' : ∀ μ, S μ * S' μ = 1)
    (hS : ∀ μ v, S μ * spinMatrix γ v * S' μ = spinMatrix γ ((sliceIsometry m μ).signedPerm • v))
    {G : (∀ ν, Fin (2 * N ν + 2)) → CubicData m r → CubicEven m s}
    (hG : IsCellArray s hk e G) (I : Fin (2 * N μ + 2)) :
    0 ≤ cellFieldFunctional s γ w ρ M r
      (GibbsMeasure.layerMove (fieldCellMoves hk e ev S S') μ I G) := by
  let _ : LinearOrder (((ZMod (m μ) × SliceSpace m μ) × SignedPerm (Fin (n + 1))) × s) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let _ : MeasurableSpace (Finset (SlabIndex s n (SliceSpace m μ) ×ₗ Fin 2)) := ⊤
  have _ : MeasurableSingletonClass (Finset (SlabIndex s n (SliceSpace m μ) ×ₗ Fin 2)) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  refine (exists_thickInsertion_layerMove hk e ev S S' μ (r := r) he hev hSS' hG).elim
    fun X hX ↦ ?_
  unfold cellFieldFunctional
  rw [hX.2.2.2.2.2 I]
  exact chamberFunctional_cubic_thick_fold_nonneg μ hr (hk μ) (e μ) (he μ) (he' μ) hγ hγγ hγ0 hev
    hw0 hρ M X hX.1 hX.2.1 hX.2.2.1 hX.2.2.2.1 (hSS' μ) (hS μ) I

end CellFoldNonneg

open MeasureTheory in
/-- **The fold of a cell content through three directions is three layer moves**:
`cellMove θ κ₀ (G κ₀) = R₂^{κ₀ 2} R₁^{κ₀ 1} R₀^{κ₀ 0} G` (`layerMove`), the array after the three
steps of the chessboard iteration retaining the layers of `κ₀`. -/
theorem _root_.MeasureTheory.GibbsMeasure.cellMove_eq_layerMove_three {N : Fin 3 → ℕ} {A : Type*}
    (θ : (a : Fin 3) → Fin (N a) → Fin (N a) → A → A) (G : (∀ a, Fin (N a)) → A)
    (κ₀ : ∀ a, Fin (N a)) :
    GibbsMeasure.cellMove θ κ₀ (G κ₀) = GibbsMeasure.layerMove θ 2 (κ₀ 2)
      (GibbsMeasure.layerMove θ 1 (κ₀ 1) (GibbsMeasure.layerMove θ 0 (κ₀ 0) G)) := by
  funext κ
  have h : Function.update (Function.update (Function.update κ 2 (κ₀ 2)) 1 (κ₀ 1)) 0 (κ₀ 0) =
      κ₀ := by
    funext a
    fin_cases a <;> simp [Function.update_of_ne]
  simp only [GibbsMeasure.cellMove, GibbsMeasure.layerMove, Fin.foldl_succ, Fin.foldl_zero, h]
  simp [Function.update_of_ne]

section CellFoldNonnegThree

open Matrix MeasureTheory AffineSignedPerm
open scoped ComplexOrder

variable {m : Fin 3 → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s] [DecidableEq s]
  {k N L : Fin 3 → ℕ} (hk : ∀ μ, k μ + 2 = (2 * N μ + 2) * (L μ + 1))
  (e : ∀ μ, Fin (k μ + 2) ≃ ZMod (m μ)) (ev : s → ℝ) (S S' : Fin 3 → Matrix s s ℂ)
  [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin 3)) × s)]

/-- **The fold of a cell has a nonnegative partition function** ([QED3,
eq:slab-chessboard-norm], QED3.tex 31a47c5 L2042–2044: "Its defining partition function is
nonnegative, by the first identity of eq:slab-fold-holder applied to one layer of the folded
array", for the fold `cellMove` of `fieldCellMoves` on `∏ᵢ ℤ/mᵢ`, whose partition function is
that of `Fold_𝕋` of L2036–2041, `IsCellArray.cellFieldFunctional_cellMove_eq_chamberFold`):
for a cell array `G` and
every cell `κ₀`, `0 ≤ Z_𝕋[Fold G_{κ₀}]` (`cellMove_eq_layerMove_three`: the fold is the layer
move in the direction `2` of the cell array `R₁^{κ₀ 1} R₀^{κ₀ 0} G`;
`cellFieldFunctional_layerMove_nonneg`). -/
theorem cellFieldFunctional_cellMove_nonneg {r : ℝ} (hr : 0 < r)
    (he : ∀ μ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (he' : ∀ μ, e μ (Fin.last (k μ + 1)) = -1) {γ : Fin 3 → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin 4 → ℝ} (hw0 : 0 ≤ w 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    (hSS' : ∀ μ, S μ * S' μ = 1)
    (hS : ∀ μ v, S μ * spinMatrix γ v * S' μ = spinMatrix γ ((sliceIsometry m μ).signedPerm • v))
    {G : (∀ ν, Fin (2 * N ν + 2)) → CubicData m r → CubicEven m s}
    (hG : IsCellArray s hk e G) (κ₀ : ∀ ν, Fin (2 * N ν + 2)) :
    0 ≤ cellFieldFunctional s γ w ρ M r
      (GibbsMeasure.cellMove (fieldCellMoves hk e ev S S') κ₀ (G κ₀)) := by
  rw [GibbsMeasure.cellMove_eq_layerMove_three]
  exact cellFieldFunctional_layerMove_nonneg hk e ev S S' 2 hr he he' hγ hγγ hγ0 hev hw0 hρ M
    hSS' hS ((hG.layerMove hk e ev S S' he 0 (κ₀ 0)).layerMove hk e ev S S' he 1 (κ₀ 1)) (κ₀ 2)

end CellFoldNonnegThree

/-! ### The moves of the thick slabs to the layers of one parity are translations -/

section MoveTranslation

open Matrix AffineSignedPerm
open scoped Kronecker

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s] (μ : Fin (n + 1)) {k N L : ℕ} (hk : k + 2 = (2 * N + 2) * (L + 1))
  (e : Fin (k + 2) ≃ ZMod (m μ)) (ev : s → ℝ) (S S' : Matrix s s ℂ)

omit [∀ i, NeZero (m i)] in
/-- **The half-slab chambers of the thick slab `J` are those of `I` translated** by the
difference `t_J - t_I` of the lowest times of the two thick slabs. -/
theorem slabChamber_thickSlab_eq_siteShift (he : ∀ i, e (finRotate (k + 2) i) + 1 = e i)
    (I J : Fin (2 * N + 2)) (p : Fin (L + 1)) (h : Fin 2) (c : SlabLabel n (SliceSpace m μ)) :
    slabChamber (1 : ZMod (m μ)) e (thickSlab hk J p, h) c =
      siteShift ((thickTimes hk e (J, 0) - thickTimes hk e (I, 0), 0) :
        ZMod (m μ) × SliceSpace m μ) (slabChamber (1 : ZMod (m μ)) e (thickSlab hk I p, h) c) := by
  have hJ := thickTimes_eq_add_of_finRotate hk he J p.rev
  have hI := thickTimes_eq_add_of_finRotate hk he I p.rev
  rw [thickTimes_apply, Fin.rev_rev] at hJ hI
  have hc : h = 0 ∨ h = 1 := by fin_cases h <;> simp
  rcases hc with rfl | rfl
  · simp only [slabChamber_zero, upperChamber, siteShift_apply, hJ, hI, Prod.mk_add_mk, add_zero]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    abel_nf
  · simp only [slabChamber_one, lowerChamber, siteShift_apply, hJ, hI, Prod.mk_add_mk, add_zero]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    abel_nf

/-- **The generators of the thick slab `J` of the time-slice presentation are those of `I`
translated** in time by `t_J - t_I`. -/
theorem thickSlabEmb_eq_siteRelabel_siteShift_comp (he : ∀ i, e (finRotate (k + 2) i) + 1 = e i)
    (I J : Fin (2 * N + 2)) :
    thickSlabEmb (n := n) (1 : ZMod (m μ)) e ev (two_mul_add_eq_of_eq hk) J =
      siteRelabel (siteShift ((thickTimes hk e (J, 0) - thickTimes hk e (I, 0), 0) :
          ZMod (m μ) × SliceSpace m μ)) ∘ₗ
        thickSlabEmb (n := n) (1 : ZMod (m μ)) e ev (two_mul_add_eq_of_eq hk) I := by
  let _ : LinearOrder (((ZMod (m μ) × SliceSpace m μ) × SignedPerm (Fin (n + 1))) × s) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  refine LinearMap.pi_ext' fun q ↦ LinearMap.ext_ring ?_
  obtain ⟨⟨z, i⟩, rfl⟩ := toLex.surjective q
  obtain ⟨⟨b, a⟩, rfl⟩ := toLex.surjective z
  obtain ⟨⟨p, h⟩, rfl⟩ := (thickHalf L).surjective b
  simp only [LinearMap.comp_apply, LinearMap.coe_single, thickSlabEmb, siteRelabel,
    LinearEquiv.coe_coe, blockEmb_single, relabel_single, ofLex_toLex, pairMap_slabTwist_single,
    map_smul]
  rw [slabBlockEquiv_thickEquiv_thickHalf μ hk, slabBlockEquiv_thickEquiv_thickHalf μ hk,
    slabChamber_thickSlab_eq_siteShift μ hk e he I J]
  simp [slabTwist]

/-- **The generators of the thick slab `J` of the direction `μ` on `∏ᵢ ℤ/mᵢ` are those of `I`
translated** by `(t_J - t_I) e_μ`, for all spin matrices `S, S'`. -/
theorem thickCubicEmb_eq_siteRelabel_siteShift_comp
    (he : ∀ i, e (finRotate (k + 2) i) + 1 = e i) (I J : Fin (2 * N + 2)) :
    thickCubicEmb μ hk e ev S S' J =
      siteRelabel (siteShift (Pi.single (M := fun i ↦ ZMod (m i)) μ
        (thickTimes hk e (J, 0) - thickTimes hk e (I, 0)))) ∘ₗ
        thickCubicEmb μ hk e ev S S' I := by
  have hφ : ∀ x : ZMod (m μ) × SliceSpace m μ, (sliceIsometry m μ).toEquiv
      (x + (thickTimes hk e (J, 0) - thickTimes hk e (I, 0), 0)) =
        (sliceIsometry m μ).toEquiv x + Pi.single (M := fun i ↦ ZMod (m i)) μ
          (thickTimes hk e (J, 0) - thickTimes hk e (I, 0)) := fun x ↦ by
    change Fin.insertNth (α := fun i ↦ ZMod (m i)) μ (x.1 + _) (x.2 + 0) =
      Fin.insertNth (α := fun i ↦ ZMod (m i)) μ x.1 x.2 + _
    funext i
    induction i using Fin.succAboveCases μ with
    | x => simp
    | p j => simp [Fin.succAbove_ne]
  refine LinearMap.ext fun v ↦ ?_
  have h1 := LinearMap.congr_fun (thickSlabEmb_eq_siteRelabel_siteShift_comp μ hk e ev he I J) v
  have h2 := LinearMap.congr_fun (isometrySubst_comp_siteRelabel_siteShift (s := s)
    (sliceIsometry m μ) hφ S S')
    (thickSlabEmb (n := n) (1 : ZMod (m μ)) e ev (two_mul_add_eq_of_eq hk) I v)
  simp only [LinearMap.comp_apply] at h1 h2 ⊢
  simp only [thickCubicEmb, LinearMap.comp_apply, h1]
  exact h2

/-- **The moves of a thick slab to two targets of one parity differ by a translation**:
`thickMove I J = τ_{(t_J - t_{J'}) e_μ} ∘ thickMove I J'` for `J ≡ J' mod 2`. -/
theorem thickMove_eq_map_siteRelabel_thickMove (he : ∀ i, e (finRotate (k + 2) i) + 1 = e i)
    (I : Fin (2 * N + 2)) {J J' : Fin (2 * N + 2)} (hJ : (J : ℕ) % 2 = (J' : ℕ) % 2)
    (x : ExteriorAlgebra ℂ ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    thickMove μ hk e ev S S' I J x =
      map (siteRelabel (siteShift (Pi.single (M := fun i ↦ ZMod (m i)) μ
        (thickTimes hk e (J, 0) - thickTimes hk e (J', 0)))))
        (thickMove μ hk e ev S S' I J' x) := by
  simp only [thickMove]
  rw [hJ, thickCubicEmb_eq_siteRelabel_siteShift_comp μ hk e ev S S' he J' J, ← map_comp_map,
    AlgHom.comp_apply]

/-- **The move of a thick slab to a thick slab of odd index is a translation**: on the fields of
the interior of `I`, `thickMove I J` is the translation by `(t_J - t_I) e_μ` (`J` odd; the
coordinates in `I` are embedded in `J` without reflection, `thickCubicEmb_thickCubicProj`). -/
theorem thickMove_eq_map_siteRelabel_of_odd (he : ∀ i, e (finRotate (k + 2) i) + 1 = e i)
    (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1) (hSS' : S * S' = 1) {I J : Fin (2 * N + 2)}
    (hJ : (J : ℕ) % 2 = 1)
    {x : ExteriorAlgebra ℂ ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ supportAlg ℂ {c : ((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s |
      c.1.1 μ ∈ thickInterior hk e I}) :
    thickMove μ hk e ev S S' I J x =
      map (siteRelabel (siteShift (Pi.single (M := fun i ↦ ZMod (m i)) μ
        (thickTimes hk e (J, 0) - thickTimes hk e (I, 0))))) x := by
  let _ : LinearOrder (((ZMod (m μ) × SliceSpace m μ) × SignedPerm (Fin (n + 1))) × s) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let _ : LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have h := map_eq_self_of_mem_supportAlg
    (thickCubicEmb μ hk e ev S S' I ∘ₗ thickCubicProj μ hk e ev S S' I)
    (fun v hv ↦ thickCubicEmb_thickCubicProj μ hk e ev S S' he hev hSS' I hv) hx
  rw [← map_comp_map, AlgHom.comp_apply] at h
  rw [thickMove, ite_eq_right (by omega),
    thickCubicEmb_eq_siteRelabel_siteShift_comp μ hk e ev S S' he I J, ← map_comp_map,
    AlgHom.comp_apply, h]

end MoveTranslation

/-! ### The layer moves of a cell array to odd layers are the translation copies -/

section CellArrayTranslation

open AffineSignedPerm

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s] {k N L : Fin (n + 1) → ℕ} {hk : ∀ μ, k μ + 2 = (2 * N μ + 2) * (L μ + 1)}
  {e : ∀ μ, Fin (k μ + 2) ≃ ZMod (m μ)} {ev : s → ℝ} {S S' : Fin (n + 1) → Matrix s s ℂ}
  [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s)] {r : ℝ}
  {G : (∀ ν, Fin (2 * N ν + 2)) → CubicData m r → CubicEven m s}

/-- **The layer move of a cell array to an odd layer is a translation**: for `κ_μ` odd, the
cell integrand of `R_μ^I G` at `κ`, as a function of the configuration, is the translate
`T_{(t_{κ_μ} - t_I) e_μ}` (`shiftAut`) of the cell integrand of the cell of the layer `I` of its
column (`IsCellArray.layerMove_cellData`, `thickMove_eq_map_siteRelabel_of_odd`). For `I` odd
this is the source's copy `G^{[κ']}` (a translation between layers of one parity, QED3.tex
31a47c5 L2025–2030); for `I` even the source's copy is a reflection
(`IsCellArray.layerMove_cellData_eq_chamberCellCopy_layerMirror`). -/
theorem IsCellArray.layerMove_cellData_eq_shiftAut_of_odd (hG : IsCellArray s hk e G)
    {μ : Fin (n + 1)} (he : ∀ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1) (hSS' : S μ * S' μ = 1) (I : Fin (2 * N μ + 2))
    (κ : ∀ ν, Fin (2 * N ν + 2)) (hκ : (κ μ : ℕ) % 2 = 1) :
    (fun c ↦ MeasureTheory.GibbsMeasure.layerMove (fieldCellMoves hk e ev S S') μ I G κ
        (cellData c) : ConfigEven s (cubicProjHom m) r) =
      shiftAut (Pi.single (M := fun i ↦ ZMod (m i)) μ
        (thickTimes (hk μ) (e μ) (κ μ, 0) - thickTimes (hk μ) (e μ) (I, 0)))
        (fun c ↦ G (Function.update κ μ I) (cellData c)) := by
  funext c
  refine Subtype.ext ?_
  rw [(hG.layerMove_cellData he I κ c).1 hκ, coe_thickEvenMove]
  exact thickMove_eq_map_siteRelabel_of_odd μ (hk μ) (e μ) ev (S μ) (S' μ) he hev hSS' hκ
    (supportAlg_mono (fun y hy ↦ by simpa using hy μ) (hG.mem_cellAlg _ _))

end CellArrayTranslation

/-! ### The chambers of the reflected thick slabs -/

section ReflectionSites

open AffineSignedPerm SemidirectProduct

variable {n : ℕ} (m : Fin (n + 1) → ℕ) (μ : Fin (n + 1))

/-- **The time-slice presentation conjugates the time reflection to the reflection of `x_μ`**:
`R R₀ = R_μ R` for the linear part `R` of `sliceIsometry m μ` (`R e₀ = e_μ`). -/
theorem signedPerm_sliceIsometry_mul_timeFlip (c₀ : ℤ) :
    (sliceIsometry m μ).signedPerm * timeFlip =
      (LatticeReflection.cubicCoord m μ c₀).signedPerm * (sliceIsometry m μ).signedPerm := by
  have hc : (LatticeReflection.cubicCoord m μ c₀).signedPerm = inl (Pi.mulSingle μ (-1)) := by
    rw [LatticeReflection.signedPerm_cubicCoord m μ c₀
      (by rw [dotProduct_single_one_self]; exact one_dvd 2), SignedPerm.reflection_single]
  have h := mul_inl_mulSingle_eq_timeFlip_mul (r := (sliceIsometry m μ).signedPerm⁻¹) (j := μ)
    (by rw [inv_right, inv_inv]; exact sliceDirs_zero μ)
  rw [hc]
  calc (sliceIsometry m μ).signedPerm * timeFlip =
        (sliceIsometry m μ).signedPerm * (timeFlip * (sliceIsometry m μ).signedPerm⁻¹) *
          (sliceIsometry m μ).signedPerm := by group
    _ = _ := by rw [← h]; group

variable [∀ i, NeZero (m i)] {s : Type*} [Fintype s] {k N L : ℕ}
  (hk : k + 2 = (2 * N + 2) * (L + 1)) (e : Fin (k + 2) ≃ ZMod (m μ))

/-- **The reversal of the half-slabs of a thick slab is the reflection of `x_μ`** on the chambers
of `∏ᵢ ℤ/mᵢ`: the chamber of the label `blockRev q` of the thick slab `J` is the reflection in
`x_μ = c₀/2`, `c₀ = t_I + t_J' + 1` (`t_J'` the highest step of `J`, as for the bosonic moves
`IsCellArray.layerMove_apply_of_even`), of the chamber of the label `q` of the thick slab `I`. -/
theorem chamberEquiv_slabBlockEquiv_thickEquiv_blockRev
    (he : ∀ i, e (finRotate (k + 2) i) + 1 = e i) (I J : Fin (2 * N + 2)) {c₀ : ℤ}
    (hc₀ : (c₀ : ZMod (m μ)) = thickTimes hk e (I, 0) + thickTimes hk e (J, Fin.last L) + 1)
    (q : Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n (SliceSpace m μ)) :
    chamberEquiv (sliceIsometry m μ).toEquiv (sliceIsometry m μ).signedPerm
        (slabBlockEquiv (1 : ZMod (m μ)) s e (thickEquiv (SlabIndex s n (SliceSpace m μ))
          (two_mul_add_eq_of_eq hk) (toLex (J, blockRev _ (2 * L + 1) q)))).1 =
      chamberReflect ((LatticeReflection.cubicCoord m μ c₀).congrSteps (cubicProjHom_steps m))
        (chamberEquiv (sliceIsometry m μ).toEquiv (sliceIsometry m μ).signedPerm
          (slabBlockEquiv (1 : ZMod (m μ)) s e (thickEquiv (SlabIndex s n (SliceSpace m μ))
            (two_mul_add_eq_of_eq hk) (toLex (I, q)))).1) := by
  obtain ⟨⟨b, a⟩, rfl⟩ := toLex.surjective q
  obtain ⟨⟨p, h⟩, rfl⟩ := (thickHalf L).surjective b
  rw [blockRev_apply, thickHalf_rev, slabBlockEquiv_thickEquiv_thickHalf μ hk,
    slabBlockEquiv_thickEquiv_thickHalf μ hk]
  have hJ := thickTimes_eq_add_of_finRotate hk he J p
  have hI := thickTimes_eq_add_of_finRotate hk he I p.rev
  have hJl := thickTimes_eq_add_of_finRotate hk he J (Fin.last L)
  rw [thickTimes_apply] at hJ hI
  rw [Fin.rev_rev] at hI
  rw [hJl, Fin.val_last] at hc₀
  have hrev : ((p.rev : ℕ) : ZMod (m μ)) = (L : ZMod (m μ)) - (p : ℕ) := by
    rw [Fin.val_rev, show L + 1 - ((p : ℕ) + 1) = L - p by omega,
      Nat.cast_sub (by omega : (p : ℕ) ≤ L)]
  have hR := signedPerm_sliceIsometry_mul_timeFlip m μ c₀
  have hc : h = 0 ∨ h = 1 := by fin_cases h <;> simp
  rcases hc with rfl | rfl
  · rw [show Fin.rev (0 : Fin 2) = 1 from rfl, slabChamber_one, slabChamber_zero]
    refine Prod.ext ?_ ?_
    · simp only [chamberEquiv_apply, chamberMap, chamberReflect_fst,
        LatticeReflection.congrSteps_toFun, LatticeReflection.cubicCoord_toFun]
      change Fin.insertNth (α := fun i ↦ ZMod (m i)) μ (e (thickSlab hk J p.rev))
          (slabLabel a).1.1 = Function.update (Fin.insertNth (α := fun i ↦ ZMod (m i)) μ
            (e (thickSlab hk I p) + 1) (slabLabel a).1.1) μ ((c₀ : ZMod (m μ)) -
              Fin.insertNth (α := fun i ↦ ZMod (m i)) μ (e (thickSlab hk I p) + 1)
                (slabLabel a).1.1 μ)
      rw [Fin.insertNth_apply_same, Fin.update_insertNth, hJ, hI, hc₀, hrev]
      congr 1
      ring
    · simp only [chamberEquiv_apply, chamberMap, chamberReflect,
        LatticeReflection.congrSteps_signedPerm, lowerChamber, upperChamber]
      rw [← mul_assoc _ (sliceIsometry m μ).signedPerm, ← hR, mul_assoc, ← mul_assoc timeFlip,
        timeFlip_mul_self, one_mul]
  · rw [show Fin.rev (1 : Fin 2) = 0 from rfl, slabChamber_one, slabChamber_zero]
    refine Prod.ext ?_ ?_
    · simp only [chamberEquiv_apply, chamberMap, chamberReflect_fst,
        LatticeReflection.congrSteps_toFun, LatticeReflection.cubicCoord_toFun]
      change Fin.insertNth (α := fun i ↦ ZMod (m i)) μ (e (thickSlab hk J p.rev) + 1)
          (slabLabel a).1.1 = Function.update (Fin.insertNth (α := fun i ↦ ZMod (m i)) μ
            (e (thickSlab hk I p)) (slabLabel a).1.1) μ ((c₀ : ZMod (m μ)) -
              Fin.insertNth (α := fun i ↦ ZMod (m i)) μ (e (thickSlab hk I p))
                (slabLabel a).1.1 μ)
      rw [Fin.insertNth_apply_same, Fin.update_insertNth, hJ, hI, hc₀, hrev]
      congr 1
      ring
    · simp only [chamberEquiv_apply, chamberMap, chamberReflect,
        LatticeReflection.congrSteps_signedPerm, lowerChamber, upperChamber]
      rw [← mul_assoc (sliceIsometry m μ).signedPerm timeFlip, hR, mul_assoc]

end ReflectionSites

/-! ### The reflected generators of the thick slabs -/

section SubstReflection

open Matrix AffineSignedPerm
open scoped Kronecker

variable {n : ℕ} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X]
  [DecidableEq Y] [Fintype X] [Fintype Y] {s : Type*} [DecidableEq s] [Fintype s]
  {p : (Fin (n + 1) → ℤ) →+ X} {p' : (Fin (n + 1) → ℤ) →+ Y}
  (φ : LatticeIsometry (fun μ ↦ p (Pi.single μ 1)) (fun μ ↦ p' (Pi.single μ 1)))

section Unitary

variable (θ : Y × SignedPerm (Fin (n + 1)) → Y × SignedPerm (Fin (n + 1)))
  {S Jm : Matrix s s ℂ} {d : s → ℂ} (hSS' : S * Sᴴ = 1) (hJm : Jm * S = S * diagonal d)
  {x x' : (X × SignedPerm (Fin (n + 1))) × s} (hx : x'.2 = x.2)
  (hθ : chamberEquiv φ.toEquiv φ.signedPerm x'.1 = θ (chamberEquiv φ.toEquiv φ.signedPerm x.1))

include hJm hx hθ in
/-- **The Grassmann reflection of a substituted generator `ψ`** (`eq:reg-grassmann-reflection` of
[LP1] on the image of a lattice isometry, spin matrices `S, Sᴴ`): for `J S = S D`, `D = diag d`,
and chamber sites with `Φ x'.1 = θ (Φ x.1)`, `x'.2 = x.2`, the substituted `ψ̄` of `x'` is
minus the Grassmann reflection of the substituted `ψ` of `x`, up to the weight `t̄ d_{x.2}`. -/
theorem grassmannReflection_isometrySubst_fieldPsi (t : ℂ) :
    (star t * d x.2) • isometrySubst φ S Sᴴ (fieldPsiBar x') =
      -grassmannReflection θ Jm (t • isometrySubst φ S Sᴴ (fieldPsi x)) := by
  have h0 (β : s) : ∑ α, star (Sᴴ x.2 α) * Jm β α = S β x.2 * d x.2 := by
    have h := congrFun (congrFun hJm β) x.2
    rw [Matrix.mul_apply, mul_diagonal] at h
    rw [← h]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [conjTranspose_apply, star_star, mul_comm]
  rw [isometrySubst_fieldPsiBar, isometrySubst_fieldPsi, hx, hθ]
  simp only [map_smulₛₗ, map_sum, grassmannReflection_fieldPsi, starRingEnd_apply, smul_neg,
    neg_neg, Finset.sum_neg_distrib, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [star_mul', mul_assoc, ← Finset.mul_sum, h0]
  ring

include hSS' hJm hx hθ in
/-- **The Grassmann reflection of a substituted generator `ψ̄`** (`eq:reg-grassmann-reflection`
of [LP1] on the image of a lattice isometry): for a unitary `S`, `J S = S D`, `D = diag d`, and
chamber sites with `Φ x'.1 = θ (Φ x.1)`, `x'.2 = x.2`, the substituted `ψ` of `x'` is minus the
Grassmann reflection of the substituted `ψ̄` of `x`, up to the weight `t̄ d_{x.2}`. -/
theorem grassmannReflection_isometrySubst_fieldPsiBar (t : ℂ) :
    (star t * d x.2) • isometrySubst φ S Sᴴ (fieldPsi x') =
      -grassmannReflection θ Jm (t • isometrySubst φ S Sᴴ (fieldPsiBar x)) := by
  have hSS : Sᴴ * S = 1 := mul_eq_one_comm.1 hSS'
  have hJ' : Sᴴ * Jm = diagonal d * Sᴴ := by
    calc Sᴴ * Jm = Sᴴ * Jm * (S * Sᴴ) := by rw [hSS', Matrix.mul_one]
      _ = Sᴴ * (Jm * S) * Sᴴ := by simp only [Matrix.mul_assoc]
      _ = Sᴴ * S * diagonal d * Sᴴ := by rw [hJm]; simp only [Matrix.mul_assoc]
      _ = diagonal d * Sᴴ := by rw [hSS, Matrix.one_mul]
  have h1 (α : s) : ∑ β, star (S β x.2) * Jm β α = d x.2 * Sᴴ x.2 α := by
    have h := congrFun (congrFun hJ' x.2) α
    rw [Matrix.mul_apply, diagonal_mul] at h
    rw [← h]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [conjTranspose_apply]
  rw [isometrySubst_fieldPsi, isometrySubst_fieldPsiBar, hx, hθ]
  simp only [map_smulₛₗ, map_sum, grassmannReflection_fieldPsiBar, starRingEnd_apply, smul_neg,
    neg_neg, Finset.sum_neg_distrib, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [star_mul', mul_assoc, ← Finset.mul_sum, h1]

end Unitary

end SubstReflection

section ThickReflection

open Matrix AffineSignedPerm

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s] (μ : Fin (n + 1)) {k N L : ℕ} (hk : k + 2 = (2 * N + 2) * (L + 1))
  (e : Fin (k + 2) ≃ ZMod (m μ)) (ev : s → ℝ) (S S' : Matrix s s ℂ)

/-- **The thick slab embedding on a generator `ψ`**: the generator `ψ` of the label `q` of the
thick slab `J` is, up to the twist, the substitution of the chamber generator `ψ_x` it labels. -/
theorem thickCubicEmb_single_zero {J : Fin (2 * N + 2)}
    {q : Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n (SliceSpace m μ)}
    {x : ((ZMod (m μ) × SliceSpace m μ) × SignedPerm (Fin (n + 1))) × s}
    (hx : slabBlockEquiv (1 : ZMod (m μ)) s e (thickEquiv (SlabIndex s n (SliceSpace m μ))
      (two_mul_add_eq_of_eq hk) (toLex (J, q))) = x) :
    thickCubicEmb μ hk e ev S S' J (Pi.single (toLex (q, 0)) 1) =
      slabTwist ev x x • isometrySubst (sliceIsometry m μ) S S' (fieldPsi x) := by
  let _ : LinearOrder (((ZMod (m μ) × SliceSpace m μ) × SignedPerm (Fin (n + 1))) × s) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  subst hx
  simp only [thickCubicEmb, thickSlabEmb, LinearMap.comp_apply, LinearEquiv.coe_coe,
    blockEmb_single, relabel_single, ofLex_toLex, pairMap_slabTwist_single, map_smul, fieldPsi]
  congr
  exact Subsingleton.elim _ _

/-- **The thick slab embedding on a generator `ψ̄`**: the generator `ψ̄` of the label `q` of the
thick slab `J` is, up to the twist, the substitution of the chamber generator `ψ̄_x` it labels. -/
theorem thickCubicEmb_single_one {J : Fin (2 * N + 2)}
    {q : Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n (SliceSpace m μ)}
    {x : ((ZMod (m μ) × SliceSpace m μ) × SignedPerm (Fin (n + 1))) × s}
    (hx : slabBlockEquiv (1 : ZMod (m μ)) s e (thickEquiv (SlabIndex s n (SliceSpace m μ))
      (two_mul_add_eq_of_eq hk) (toLex (J, q))) = x) :
    thickCubicEmb μ hk e ev S S' J (Pi.single (toLex (q, 1)) 1) =
      slabTwist ev x x • isometrySubst (sliceIsometry m μ) S S' (fieldPsiBar x) := by
  let _ : LinearOrder (((ZMod (m μ) × SliceSpace m μ) × SignedPerm (Fin (n + 1))) × s) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  subst hx
  simp only [thickCubicEmb, thickSlabEmb, LinearMap.comp_apply, LinearEquiv.coe_coe,
    blockEmb_single, relabel_single, ofLex_toLex, pairMap_slabTwist_single, map_smul, fieldPsiBar]
  congr
  exact Subsingleton.elim _ _

/-- **The reflected generators of a thick slab are the Grassmann reflections of the generators**
(the generator identity of the reflections `Θ` of [QED3], QED3.tex 31a47c5 L2026–2030, on the
thick slabs of the direction `μ`): for a unitary spin matrix `S`, `S' = Sᴴ`, with
`J S = S diag(ev)`, `ev = ±1`, the reversed and conjugated coordinates of the thick slab `J`
embed as minus the Grassmann reflection `Θ₀` (spin matrix `J`, chamber reflection in
`x_μ = c₀/2`, `c₀ = t_I + t_J' + 1`) of the embedded coordinates of the thick slab `I`. -/
theorem thickCubicEmb_relabel_blockRev_pairConj (he : ∀ i, e (finRotate (k + 2) i) + 1 = e i)
    (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1) (hS' : S' = Sᴴ) (hSS' : S * S' = 1)
    {Jm : Matrix s s ℂ} (hJm : Jm * S = S * diagonal fun σ ↦ (ev σ : ℂ))
    (I J : Fin (2 * N + 2)) {c₀ : ℤ}
    (hc₀ : (c₀ : ZMod (m μ)) = thickTimes hk e (I, 0) + thickTimes hk e (J, Fin.last L) + 1)
    (w : (Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n (SliceSpace m μ)) ×ₗ Fin 2 → ℂ) :
    thickCubicEmb μ hk e ev S S' J (relabel (blockRev _ (2 * L + 1)) (pairConj w)) =
      -grassmannReflection (chamberReflect ((LatticeReflection.cubicCoord m μ c₀).congrSteps
        (cubicProjHom_steps m))) Jm (thickCubicEmb μ hk e ev S S' I w) := by
  have key (q : (Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n (SliceSpace m μ)) ×ₗ Fin 2) :
      thickCubicEmb μ hk e ev S S' J (relabel (blockRev _ (2 * L + 1)) (pairConj
        (Pi.single q 1))) = -grassmannReflection (chamberReflect
          ((LatticeReflection.cubicCoord m μ c₀).congrSteps (cubicProjHom_steps m))) Jm
          (thickCubicEmb μ hk e ev S S' I (Pi.single q 1)) := by
    obtain ⟨⟨q₁, ε⟩, rfl⟩ := toLex.surjective q
    have hsnd : (slabBlockEquiv (1 : ZMod (m μ)) s e (thickEquiv (SlabIndex s n
        (SliceSpace m μ)) (two_mul_add_eq_of_eq hk) (toLex (J, blockRev _ (2 * L + 1) q₁)))).2 =
        (slabBlockEquiv (1 : ZMod (m μ)) s e (thickEquiv (SlabIndex s n (SliceSpace m μ))
          (two_mul_add_eq_of_eq hk) (toLex (I, q₁)))).2 := by
      obtain ⟨⟨b, a⟩, rfl⟩ := toLex.surjective q₁
      obtain ⟨⟨p, h⟩, rfl⟩ := (thickHalf L).surjective b
      rw [blockRev_apply, thickHalf_rev, slabBlockEquiv_thickEquiv_thickHalf μ hk,
        slabBlockEquiv_thickEquiv_thickHalf μ hk]
    have htw : (slabTwist ev (slabBlockEquiv (1 : ZMod (m μ)) s e (thickEquiv (SlabIndex s n
        (SliceSpace m μ)) (two_mul_add_eq_of_eq hk) (toLex (J, blockRev _ (2 * L + 1) q₁))))
        (slabBlockEquiv (1 : ZMod (m μ)) s e (thickEquiv (SlabIndex s n (SliceSpace m μ))
          (two_mul_add_eq_of_eq hk) (toLex (J, blockRev _ (2 * L + 1) q₁)))) : ℂ) =
        star (slabTwist ev (slabBlockEquiv (1 : ZMod (m μ)) s e (thickEquiv (SlabIndex s n
          (SliceSpace m μ)) (two_mul_add_eq_of_eq hk) (toLex (I, q₁))))
          (slabBlockEquiv (1 : ZMod (m μ)) s e (thickEquiv (SlabIndex s n (SliceSpace m μ))
            (two_mul_add_eq_of_eq hk) (toLex (I, q₁))))) *
          (ev (slabBlockEquiv (1 : ZMod (m μ)) s e (thickEquiv (SlabIndex s n
            (SliceSpace m μ)) (two_mul_add_eq_of_eq hk) (toLex (I, q₁)))).2 : ℂ) := by
      obtain ⟨⟨b, a⟩, rfl⟩ := toLex.surjective q₁
      obtain ⟨⟨p, h⟩, rfl⟩ := (thickHalf L).surjective b
      rw [blockRev_apply, thickHalf_rev, slabBlockEquiv_thickEquiv_thickHalf μ hk,
        slabBlockEquiv_thickEquiv_thickHalf μ hk]
      have hc : h = 0 ∨ h = 1 := by fin_cases h <;> simp
      have hne : (-1 : ℤˣ) ≠ 1 := by decide
      rcases hc with rfl | rfl
      · rw [show Fin.rev (0 : Fin 2) = 1 from rfl, slabChamber_one, slabChamber_zero]
        rcases hev (slabLabel a).2 with h1 | h1 <;> simp [slabTwist, hne, h1]
      · rw [show Fin.rev (1 : Fin 2) = 0 from rfl, slabChamber_one, slabChamber_zero]
        rcases hev (slabLabel a).2 with h1 | h1 <;> simp [slabTwist, hne, h1]
    simp only [pairConj_single, star_one, relabel_single, ofLex_toLex]
    have hcε : ε = 0 ∨ ε = 1 := by fin_cases ε <;> simp
    have hθ := chamberEquiv_slabBlockEquiv_thickEquiv_blockRev m μ hk e he I J hc₀ q₁
    rcases hcε with rfl | rfl
    · rw [show Fin.rev (0 : Fin 2) = 1 from rfl, thickCubicEmb_single_one μ hk e ev S S' rfl,
        thickCubicEmb_single_zero μ hk e ev S S' rfl, htw]
      subst hS'
      exact grassmannReflection_isometrySubst_fieldPsi (sliceIsometry m μ) _ hJm hsnd hθ _
    · rw [show Fin.rev (1 : Fin 2) = 0 from rfl, thickCubicEmb_single_zero μ hk e ev S S' rfl,
        thickCubicEmb_single_one μ hk e ev S S' rfl, htw]
      subst hS'
      exact grassmannReflection_isometrySubst_fieldPsiBar (sliceIsometry m μ) _ hSS' hJm hsnd hθ _
  have hext : ((thickCubicEmb μ hk e ev S S' J ∘ₗ
      (relabel (blockRev _ (2 * L + 1))).toLinearMap).comp pairConj :
        _ →ₛₗ[starRingEnd ℂ] _) = -((grassmannReflection (chamberReflect
          ((LatticeReflection.cubicCoord m μ c₀).congrSteps (cubicProjHom_steps m))) Jm).comp
            (thickCubicEmb μ hk e ev S S' I)) :=
    (Pi.basisFun ℂ _).ext fun q ↦ by
      simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.neg_apply,
        LinearEquiv.coe_coe]
      exact key q
  have h := LinearMap.congr_fun hext w
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearEquiv.coe_coe] at h
  exact h

/-- **A semilinear substitution and its negative agree on even elements**: they differ by the
grade involution. -/
theorem _root_.ExteriorAlgebra.mapSemilinear_neg_of_mem_even {R S M N : Type*} [CommRing R]
    [CommRing S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] {σ : R →+* S}
    (f : M →ₛₗ[σ] N) {x : ExteriorAlgebra R M}
    (hx : x ∈ CliffordAlgebra.even (0 : QuadraticForm R M)) :
    mapSemilinear (-f) x = mapSemilinear f x := by
  have hE : CliffordAlgebra.involute x = x := by
    rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule] at hx
    exact CliffordAlgebra.involute_eq_of_mem_even hx
  have hf : -f = f.comp (-LinearMap.id) := LinearMap.ext fun v ↦ by simp
  conv_rhs => rw [← hE, involute_eq_map_neg]
  rw [hf, ← mapSemilinear_comp, RingHom.comp_apply, mapSemilinear_eq_map]
  rfl

/-- **The reflection of a thick slab is the Grassmann reflection of the mirror `x_μ = c₀/2`** on
even elements (the reflections `Θ` of [QED3], QED3.tex 31a47c5 L2026–2030, on the thick slabs of
the direction `μ`; `Θ = S.refl.grassmannReflect S.normal γ`,
`S = (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit`, the
reflection of `eq:reg-grassmann-reflection` of [LP1]): for a unitary `S`, `S' = Sᴴ`, with
`γ_{e_μ} S = S diag(ev)` and `c₀ = t_I + t_J' + 1`, the reflected coordinates of an even element
`y` of the thick slab, embedded in the thick slab `J`, are `Θ` of `y` embedded in `I`. -/
theorem map_thickCubicEmb_thickReflect_of_mem_even
    (he : ∀ i, e (finRotate (k + 2) i) + 1 = e i) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    (hS' : S' = Sᴴ) (hSS' : S * S' = 1) {γ : Fin (n + 1) → Matrix s s ℂ} (hN : 2 ≤ m μ)
    {c₀ : ℤ} (hγ : (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.spinRefl γ * S =
      S * diagonal fun σ ↦ (ev σ : ℂ)) (I J : Fin (2 * N + 2))
    (hc₀ : (c₀ : ZMod (m μ)) = thickTimes hk e (I, 0) + thickTimes hk e (J, Fin.last L) + 1)
    {y : ExteriorAlgebra ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n (SliceSpace m μ)) ×ₗ Fin 2 → ℂ)}
    (hy : y ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
      ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n (SliceSpace m μ)) ×ₗ Fin 2 → ℂ))) :
    map (thickCubicEmb μ hk e ev S S' J) (thickReflect y) =
      (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.refl.grassmannReflect
        (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.normal γ
        (map (thickCubicEmb μ hk e ev S S' I) y) := by
  have hθ : chamberReflect (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.refl =
      chamberReflect ((LatticeReflection.cubicCoord m μ c₀).congrSteps
        (cubicProjHom_steps m)) := by
    have : NeZero (m μ) := ⟨by omega⟩
    funext x
    refine Prod.ext ?_ ?_
    · change ((SplitReflection.cubicCoord m μ c₀).congrSteps (cubicProjHom_steps m)).toFun x.1 =
        ((LatticeReflection.cubicCoord m μ c₀).congrSteps (cubicProjHom_steps m)).toFun x.1
      rw [SplitReflection.congrSteps_toFun, LatticeReflection.congrSteps_toFun]
      rfl
    · change ((SplitReflection.cubicCoord m μ c₀).congrSteps (cubicProjHom_steps m)).signedPerm *
          x.2 = ((LatticeReflection.cubicCoord m μ c₀).congrSteps
            (cubicProjHom_steps m)).signedPerm * x.2
      rw [SplitReflection.congrSteps_signedPerm, LatticeReflection.congrSteps_signedPerm]
      rfl
  have hext : ((thickCubicEmb μ hk e ev S S' J ∘ₗ
      (relabel (blockRev _ (2 * L + 1))).toLinearMap).comp pairConj :
        _ →ₛₗ[starRingEnd ℂ] _) = -((grassmannReflection (chamberReflect
          (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.refl)
            (spinMatrix γ (unitNormal
              (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.normal))).comp
            (thickCubicEmb μ hk e ev S S' I)) := LinearMap.ext fun w ↦ by
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearEquiv.coe_coe, hθ]
    exact thickCubicEmb_relabel_blockRev_pairConj μ hk e ev S S' he hev hS' hSS' hγ I J hc₀ w
  rw [LatticeReflection.grassmannReflect, thickReflect, ← AlgHom.comp_apply, map_comp_map,
    map_reverse]
  congr 1
  have h1 : map (thickCubicEmb μ hk e ev S S' J ∘ₗ (relabel (blockRev _ (2 * L + 1))).toLinearMap)
      (mapSemilinear pairConj y) = mapSemilinear ((thickCubicEmb μ hk e ev S S' J ∘ₗ
        (relabel (blockRev _ (2 * L + 1))).toLinearMap).comp pairConj) y := by
    rw [← mapSemilinear_comp, RingHom.comp_apply, mapSemilinear_eq_map]
    rfl
  have h2 : mapSemilinear (grassmannReflection (chamberReflect
      (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.refl)
        (spinMatrix γ (unitNormal (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.normal)))
          (map (thickCubicEmb μ hk e ev S S' I) y) = mapSemilinear ((grassmannReflection
            (chamberReflect (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.refl)
              (spinMatrix γ (unitNormal
                (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.normal))).comp
                (thickCubicEmb μ hk e ev S S' I)) y := by
    rw [← mapSemilinear_comp, RingHom.comp_apply, mapSemilinear_eq_map]
    rfl
  rw [h1, h2, hext, mapSemilinear_neg_of_mem_even _ hy]

/-- **The move of a thick slab to a thick slab of even index is the reflection `Θ`** of the mirror
`x_μ = c₀/2`, `c₀ = t_I + t_J' + 1` (`Θ = (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit
.reflect γ`, QED3.tex 31a47c5 L2026–2030): on the even elements supported in the interior of
`I`, for a unitary `S`, `S' = Sᴴ`, with `γ_{e_μ} S = S diag(ev)`. -/
theorem thickMove_eq_reflect_of_even (he : ∀ i, e (finRotate (k + 2) i) + 1 = e i)
    (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1) (hS' : S' = Sᴴ) (hSS' : S * S' = 1)
    {γ : Fin (n + 1) → Matrix s s ℂ} (hN : 2 ≤ m μ) {c₀ : ℤ}
    (hγ : (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.spinRefl γ * S =
      S * diagonal fun σ ↦ (ev σ : ℂ)) {I J : Fin (2 * N + 2)} (hJ : (J : ℕ) % 2 = 0)
    (hc₀ : (c₀ : ZMod (m μ)) = thickTimes hk e (I, 0) + thickTimes hk e (J, Fin.last L) + 1)
    {x : ExteriorAlgebra ℂ ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ supportAlg ℂ {c : ((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s |
      c.1.1 μ ∈ thickInterior hk e I})
    (hxe : x ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
      ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) :
    thickMove μ hk e ev S S' I J x =
      (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.refl.grassmannReflect
        (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.normal γ x := by
  let _ : LinearOrder (((ZMod (m μ) × SliceSpace m μ) × SignedPerm (Fin (n + 1))) × s) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let _ : LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have h := map_eq_self_of_mem_supportAlg
    (thickCubicEmb μ hk e ev S S' I ∘ₗ thickCubicProj μ hk e ev S S' I)
    (fun v hv ↦ thickCubicEmb_thickCubicProj μ hk e ev S S' he hev hSS' I hv) hx
  rw [← map_comp_map, AlgHom.comp_apply] at h
  rw [thickMove, ite_eq_left hJ, map_thickCubicEmb_thickReflect_of_mem_even μ hk e ev S S' he hev
    hS' hSS' hN hγ I J hc₀ (map_mem_even _ hxe), h]

end ThickReflection

/-! ### The layer moves of a cell array to even layers are the reflection copies -/

/-- **The lattice reflection of a split reflection along equal steps** is the lattice reflection
along the equal steps. -/
theorem _root_.CubicalCochain.SplitReflection.congrSteps_toLatticeReflection {X ι : Type*}
    [AddCommGroup X] [LinearOrder ι] [Fintype ι] [DecidableEq X] {e e' : ι → X}
    (M : SplitReflection e) (h : e = e') :
    (M.congrSteps h).toLatticeReflection = M.toLatticeReflection.congrSteps h := by
  subst h
  rfl

section CellArrayReflection

open Matrix AffineSignedPerm

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s] {k N L : Fin (n + 1) → ℕ} {hk : ∀ μ, k μ + 2 = (2 * N μ + 2) * (L μ + 1)}
  {e : ∀ μ, Fin (k μ + 2) ≃ ZMod (m μ)} {ev : s → ℝ} {S S' : Fin (n + 1) → Matrix s s ℂ}
  [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s)] {r : ℝ}
  {G : (∀ ν, Fin (2 * N ν + 2)) → CubicData m r → CubicEven m s}

/-- **The layer move of a cell array to an even layer is the reflection copy**: for `κ_μ` even,
the cell integrand of `R_μ^I G` at `κ`, as a function of the configuration, is the reflection
`Θ` (`reflectAut`) in the mirror `x_μ = c₀/2`, `c₀ = t_I + t_{κ_μ}' + 1`, of the cell integrand of
the cell of the layer `I` of its column (`IsCellArray.layerMove_cellData`,
`thickMove_eq_reflect_of_even`), for a unitary `S_μ`, `S'_μ = S_μᴴ`, `γ_{e_μ} S_μ = S_μ diag(ev)`.
The mirror exchanges the layers `I` and `κ_μ` (`chamberEquiv_slabBlockEquiv_thickEquiv_blockRev`):
for `I` odd this is the form of the source's copy `G^{[κ']}` (a reflection between layers of
opposite parity, QED3.tex 31a47c5 L2025–2030); for `I` even the source's copy is a translation
(`IsCellArray.layerMove_cellData_eq_chamberCellCopy_layerMirror`). -/
theorem IsCellArray.layerMove_cellData_eq_reflectAut_of_even (hG : IsCellArray s hk e G)
    {μ : Fin (n + 1)} (he : ∀ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1) (hS' : S' μ = (S μ)ᴴ) (hSS' : S μ * S' μ = 1)
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ρ, γ ν * γ ρ + γ ρ * γ ν = if ν = ρ then 2 else 0) (hN : 2 ≤ m μ)
    (I : Fin (2 * N μ + 2)) (κ : ∀ ν, Fin (2 * N ν + 2)) (hκ : (κ μ : ℕ) % 2 = 0) {c₀ : ℤ}
    (hc₀ : (c₀ : ZMod (m μ)) = thickTimes (hk μ) (e μ) (I, 0) +
      thickTimes (hk μ) (e μ) (κ μ, Fin.last (L μ)) + 1)
    (hJm : (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.spinRefl γ * S μ =
      S μ * diagonal fun σ ↦ (ev σ : ℂ)) :
    (fun c ↦ MeasureTheory.GibbsMeasure.layerMove (fieldCellMoves hk e ev S S') μ I G κ
        (cellData c) : ConfigEven s (cubicProjHom m) r) =
      (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.refl.reflectAut
        (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.normal_dvd hγ hγγ
        (fun c ↦ G (Function.update κ μ I) (cellData c)) := by
  have hrefl : (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.refl =
      (LatticeReflection.cubicCoord m μ c₀).congrSteps (cubicProjHom_steps m) := by
    have : NeZero (m μ) := ⟨by omega⟩
    exact SplitReflection.congrSteps_toLatticeReflection _ _
  funext c
  refine Subtype.ext ?_
  rw [(hG.layerMove_cellData he I κ c).2 c₀ hc₀ hκ, coe_thickEvenMove,
    LatticeReflection.reflectAut_apply]
  change _ = (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.refl.grassmannReflect
    (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.normal γ
    (G (Function.update κ μ I) (cellData (AbelianGauge.reflect
      (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.refl r 1 c)) : ExteriorAlgebra ℂ _)
  have hc : AbelianGauge.reflect (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.refl r 1 c =
      AbelianGauge.reflect ((LatticeReflection.cubicCoord m μ c₀).congrSteps
        (cubicProjHom_steps m)) r 1 c := by
    rw [hrefl]
  rw [hc]
  exact thickMove_eq_reflect_of_even μ (hk μ) (e μ) ev (S μ) (S' μ) he hev hS' hSS' hN hJm hκ hc₀
    (supportAlg_mono (fun y hy ↦ by simpa using hy μ) (hG.mem_cellAlg _ _)) (G _ _).2

end CellArrayReflection

/-! ### Moving a mirror by a translation -/

section MirrorShift

open Matrix AffineSignedPerm

/-- **The oriented pullback by a reflection moved by a translation**: if `θ' = τ_a ∘ θ` with the
same directions and signs, `θ'* u = θ* (τ_a* u)` on cochains. -/
theorem pullback_eq_pullback_pullback_translate {n : ℕ} {X : Type*} [AddCommGroup X]
    {p : (Fin (n + 1) → ℤ) →+ X} {R : Type*} [CommRing R] {k : ℕ}
    {θ θ' : LatticeReflection fun μ ↦ p (Pi.single μ 1)} {a : X}
    (hto : ∀ x, θ'.toFun x = θ.toFun x + a) (hdirs : θ'.dirs = θ.dirs)
    (hsign : θ'.sign = θ.sign) (u : CubicalCell X (Fin (n + 1)) k → R) :
    pullback θ'.toFun θ'.dirs θ'.sign (fun μ ↦ p (Pi.single μ 1)) k u =
      pullback θ.toFun θ.dirs θ.sign (fun μ ↦ p (Pi.single μ 1)) k
        (pullback (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a).toFun
          (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a).dirs
          (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a).sign
          (fun μ ↦ p (Pi.single μ 1)) k u) := by
  ext c
  rw [θ'.pullback_eq, θ.pullback_eq, pullback_translate]
  have hc : θ'.cellMap c = ⟨(θ.cellMap c).site + a, (θ.cellMap c).dirs⟩ := by
    refine CubicalCell.ext ?_ ?_
    · simp only [LatticeReflection.cellMap_site, hto, hdirs, hsign]
      abel
    · change Set.powersetCard.map k θ'.dirs.toEmbedding c.dirs =
        Set.powersetCard.map k θ.dirs.toEmbedding c.dirs
      rw [hdirs]
  rw [hc, hdirs, hsign]

/-- **The reflection of the configurations by a reflection moved by a translation**: if
`θ' = τ_a ∘ θ` with the same directions and signs, `θ'* = θ* τ_a*`. -/
theorem reflect_eq_reflect_pullbackConfig_translate {n : ℕ} {X : Type*} [AddCommGroup X]
    [Finite X] {p : (Fin (n + 1) → ℤ) →+ X} {r : ℝ} {k : ℕ}
    {θ θ' : LatticeReflection fun μ ↦ p (Pi.single μ 1)} {a : X}
    (hto : ∀ x, θ'.toFun x = θ.toFun x + a) (hdirs : θ'.dirs = θ.dirs)
    (hsign : θ'.sign = θ.sign) (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r k) :
    reflect θ' r k c = reflect θ r k
      (pullbackConfig (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a) r k c) := by
  have := Fintype.ofFinite X
  induction c using QuotientAddGroup.induction_on with
  | H q =>
    rw [reflect_mk, pullbackConfig_mk, reflect_mk]
    congr 1
    refine Prod.ext ?_ (Subtype.ext ?_)
    · exact pullback_eq_pullback_pullback_translate hto hdirs hsign q.1
    · exact pullback_eq_pullback_pullback_translate hto hdirs hsign
        (q.2 : CubicalCell X (Fin (n + 1)) (k + 1) → ℤ)

/-- **The Grassmann reflection of a moved mirror is the relabeled reflection**: for involutions
`θ, θ'` of the chamber sites with `θ' = P ∘ θ`, `Θ₀' = P ∘ Θ₀` on the generators. -/
theorem _root_.AffineSignedPerm.grassmannReflection_eq_siteRelabel_comp {n : ℕ} {X : Type*}
    [DecidableEq X] [Fintype X] {s : Type*} [Fintype s] [DecidableEq s]
    {θ θ' : X × SignedPerm (Fin (n + 1)) → X × SignedPerm (Fin (n + 1))}
    (hθ : Function.Involutive θ) (hθ' : Function.Involutive θ')
    (P : X × SignedPerm (Fin (n + 1)) ≃ X × SignedPerm (Fin (n + 1))) (hP : ∀ y, θ' y = P (θ y))
    (J : Matrix s s ℂ) :
    grassmannReflection θ' J = (siteRelabel P).comp (grassmannReflection θ J) := by
  have hP' (y : X × SignedPerm (Fin (n + 1))) : θ' y = θ (P.symm y) := by
    have h1 : θ' (θ (P.symm y)) = y := by rw [hP, hθ, Equiv.apply_symm_apply]
    calc θ' y = θ' (θ' (θ (P.symm y))) := by rw [h1]
      _ = θ (P.symm y) := hθ' _
  refine LinearMap.ext fun w ↦ ?_
  ext q
  obtain ⟨⟨b, c⟩, rfl⟩ := toLex.surjective q
  have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  rcases hc with rfl | rfl
  · rw [LinearMap.comp_apply, siteRelabel_apply, grassmannReflection_apply_zero hθ',
      grassmannReflection_apply_zero hθ, hP']
  · rw [LinearMap.comp_apply, siteRelabel_apply, grassmannReflection_apply_one hθ',
      grassmannReflection_apply_one hθ, hP']

/-- **The Grassmann reflection of a moved mirror is the relabeled reflection**: for lattice
reflections `θ, θ'` with `θ' = P ∘ θ` on the chamber sites and the same normal `m`,
`Θ_{θ'} ξ = P (Θ_θ ξ)`. -/
theorem _root_.CubicalCochain.LatticeReflection.grassmannReflect_eq_map_siteRelabel_grassmannReflect
    {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*} [Fintype s]
    [DecidableEq s] {p : (Fin (n + 1) → ℤ) →+ X}
    {θ θ' : LatticeReflection fun μ ↦ p (Pi.single μ 1)} (m : Fin (n + 1) → ℤ)
    (γ : Fin (n + 1) → Matrix s s ℂ)
    {P : X × SignedPerm (Fin (n + 1)) ≃ X × SignedPerm (Fin (n + 1))}
    (hP : ∀ y, chamberReflect θ' y = P (chamberReflect θ y))
    (ξ : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    θ'.grassmannReflect m γ ξ = map (siteRelabel P) (θ.grassmannReflect m γ ξ) := by
  have h := grassmannReflection_eq_siteRelabel_comp (chamberReflect_involutive θ)
    (chamberReflect_involutive θ') P hP (spinMatrix γ (unitNormal m))
  rw [LatticeReflection.grassmannReflect, LatticeReflection.grassmannReflect, h, map_reverse,
    ← mapSemilinear_comp, RingHom.comp_apply, mapSemilinear_eq_map]
  rfl

/-- **Moving a coordinate mirror by a translation** ([QED3] QED3.tex 31a47c5 L2005: `θ_{c'} =
τ_v θ_c`): the reflection in `x_μ = (c + d)/2` of the even insertions of `∏ᵢ ℤ/mᵢ` is the
reflection in `x_μ = c/2` followed by the translation by `d e_μ`. -/
theorem _root_.AffineSignedPerm.MirrorHeight.cubicCoord_reflectAut_add {n : ℕ}
    {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ρ, γ ν * γ ρ + γ ρ * γ ν = if ν = ρ then 2 else 0) {μ : Fin (n + 1)}
    (hN : 2 ≤ m μ) (c d : ℤ) :
    (MirrorHeight.cubicCoord m μ hN (c + d)).toChamberSplit.refl.reflectAut
      (MirrorHeight.cubicCoord m μ hN (c + d)).toChamberSplit.normal_dvd (r := r) hγ hγγ =
      shiftAut (Pi.single (M := fun i ↦ ZMod (m i)) μ (d : ZMod (m μ))) *
        (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.refl.reflectAut
          (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.normal_dvd hγ hγγ := by
  have hrefl (c' : ℤ) : (MirrorHeight.cubicCoord m μ hN c').toChamberSplit.refl =
      (LatticeReflection.cubicCoord m μ c').congrSteps (cubicProjHom_steps m) :=
    SplitReflection.congrSteps_toLatticeReflection _ _
  have hto (x : ∀ i, ZMod (m i)) :
      (MirrorHeight.cubicCoord m μ hN (c + d)).toChamberSplit.refl.toFun x =
        (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.refl.toFun x +
          Pi.single (M := fun i ↦ ZMod (m i)) μ (d : ZMod (m μ)) := by
    rw [hrefl, hrefl, LatticeReflection.congrSteps_toFun, LatticeReflection.congrSteps_toFun,
      LatticeReflection.cubicCoord_toFun, LatticeReflection.cubicCoord_toFun]
    funext i
    rcases eq_or_ne i μ with rfl | hi
    · simp only [Function.update_self, Pi.add_apply, Pi.single_eq_same]
      push_cast
      ring
    · simp only [Function.update_of_ne hi, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
  have hdirs : (MirrorHeight.cubicCoord m μ hN (c + d)).toChamberSplit.refl.dirs =
      (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.refl.dirs := by
    rw [hrefl, hrefl, LatticeReflection.congrSteps_dirs, LatticeReflection.congrSteps_dirs]
    rfl
  have hsign : (MirrorHeight.cubicCoord m μ hN (c + d)).toChamberSplit.refl.sign =
      (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.refl.sign := by
    rw [hrefl, hrefl, LatticeReflection.congrSteps_sign, LatticeReflection.congrSteps_sign]
    rfl
  have hsp : (MirrorHeight.cubicCoord m μ hN (c + d)).toChamberSplit.refl.signedPerm =
      (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.refl.signedPerm := by
    unfold LatticeReflection.signedPerm
    rw [hdirs, hsign]
  have hP (y : (∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) :
      chamberReflect (MirrorHeight.cubicCoord m μ hN (c + d)).toChamberSplit.refl y =
        siteShift (Pi.single (M := fun i ↦ ZMod (m i)) μ (d : ZMod (m μ)))
          (chamberReflect (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.refl y) := by
    rw [siteShift_apply]
    exact Prod.ext (hto y.1) (congrArg (· * y.2) hsp)
  refine MulEquiv.ext fun G ↦ funext fun x ↦ Subtype.ext ?_
  simp only [MulAut.mul_apply, LatticeReflection.reflectAut_apply, shiftAut_apply,
    LatticeReflection.reflectFun, shiftFun]
  rw [reflect_eq_reflect_pullbackConfig_translate hto hdirs hsign,
    LatticeReflection.grassmannReflect_eq_map_siteRelabel_grassmannReflect _ γ hP]
  rfl

end MirrorShift

/-! ### The source's copies of a cell content -/

section CellCopy

open Matrix AffineSignedPerm

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s] {r : ℝ} {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
  (hγγ : ∀ ν ρ, γ ν * γ ρ + γ ρ * γ ν = if ν = ρ then 2 else 0)

/-- **The source's copy of a cell content between two cells of one direction** (the copies
`G ↦ G^{[κ']}` of [QED3] QED3.tex 31a47c5 L2025–2030, generated by the reflections `Θ` and the
translations, for the cells `O/2 + h κ < x_μ < O/2 + h (κ + 1)` of `eq:slab-cells` L2020–2023):
the element of the group generated by the reflections in the walls `x_μ = O/2 + h j` carrying the
cell `κ` to the cell `κ'`, acting on the even insertions of `∏ᵢ ℤ/mᵢ` — the translation by
`(κ' - κ) h e_μ` (`shiftAut`) if `κ' - κ` is even, the reflection (`reflectAut`) in the wall
`x_μ = (O + h (κ + κ' + 1)) / 2` if it is odd. With `cellMove` of `SlabTransfer` it gives the
source's fold, `Fold_𝕋 G = ∏_{κ'} G^{[κ']}` of `eq:slab-chessboard-norm` (L2036–2041). The
integer `O` is the doubled origin, allowing every admissible half-integer offset. The
copies of scalar gauge-field observables on `(ℤ/2Nℓ)^d` of [Y] are `LatticeGauge.cellCopy`. -/
noncomputable def chamberCellCopy (μ : Fin (n + 1)) (hN : 2 ≤ m μ) (O h : ℤ) (κ κ' : ℕ) :
    MulAut (ConfigEven s (cubicProjHom m) r) :=
  if Even (κ + κ') then
    shiftAut (Pi.single (M := fun i ↦ ZMod (m i)) μ ((((κ' : ℤ) - κ) * h : ℤ) : ZMod (m μ)))
  else (MirrorHeight.cubicCoord m μ hN
    (O + h * ((κ : ℤ) + κ' + 1))).toChamberSplit.refl.reflectAut
      (MirrorHeight.cubicCoord m μ hN (O + h * ((κ : ℤ) + κ' + 1))).toChamberSplit.normal_dvd
    hγ hγγ

/-- A cell copy conjugates scalar constants exactly when it reflects the cell. -/
theorem chamberCellCopy_algebraMap (μ : Fin (n + 1)) (hN : 2 ≤ m μ)
    (O h : ℤ) (κ κ' : ℕ) (z : ℂ) :
    chamberCellCopy (r := r) (s := s) hγ hγγ μ hN O h κ κ'
      (algebraMap ℂ _ z) = algebraMap ℂ _ (if Even (κ + κ') then z else star z) := by
  unfold chamberCellCopy
  split_ifs
  · funext c
    apply Subtype.ext
    change ExteriorAlgebra.map _ (algebraMap ℂ _ z) = algebraMap ℂ _ z
    exact (ExteriorAlgebra.map _).commutes z
  · funext c
    apply Subtype.ext
    change CliffordAlgebra.reverse
      (ExteriorAlgebra.mapSemilinear _ (algebraMap ℂ _ z)) = algebraMap ℂ _ (star z)
    rw [ExteriorAlgebra.mapSemilinear_algebraMap]
    simp [Algebra.algebraMap_eq_smul_one]

/-- Disseminating a scalar constant along a full even row gives a power of its norm. -/
theorem prod_chamberCellCopy_algebraMap (μ : Fin (n + 1)) (hN : 2 ≤ m μ)
    (O h : ℤ) (κ N : ℕ) (z : ℂ) :
    (∏ j : Fin (2 * N + 2), chamberCellCopy (r := r) (s := s) hγ hγγ μ hN O h κ j
      (algebraMap ℂ _ z)) = algebraMap ℂ _ ((‖z‖ : ℂ) ^ (2 * N + 2)) := by
  simp_rw [chamberCellCopy_algebraMap]
  rw [← map_prod]
  congr 1
  have hp : (∏ i : Fin (2 * N + 2), if Even (κ + (i : ℕ)) then z else star z) =
      (z * star z) ^ (N + 1) := by
    simpa only [Nat.mul_succ] using Fin.prod_ite_even_add z (star z) κ (N + 1)
  rw [hp, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow, ← pow_mul]
  congr 1

variable {k N L : Fin (n + 1) → ℕ} {hk : ∀ μ, k μ + 2 = (2 * N μ + 2) * (L μ + 1)}
  {e : ∀ μ, Fin (k μ + 2) ≃ ZMod (m μ)} {ev : s → ℝ} {S S' : Fin (n + 1) → Matrix s s ℂ}
  [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s)]
  {G : (∀ ν, Fin (2 * N ν + 2)) → CubicData m r → CubicEven m s}

/-- **The layer moves of a cell array from an odd layer are the source's copies**: for `I` odd,
the cell integrand of `R_μ^I G` at `κ`, as a function of the configuration, is the source's copy
`chamberCellCopy` (QED3.tex 31a47c5 L2025–2030) from the cell `I.rev` to the cell `(κ μ).rev` of
the cells `-1 + (L_μ + 1) j < x_μ < -1 + (L_μ + 1) (j + 1)` (labels reversed) of the cell integrand
of the cell of the layer `I` of its column (`IsCellArray.layerMove_cellData_eq_shiftAut_of_odd`,
`IsCellArray.layerMove_cellData_eq_reflectAut_of_even`). For `I` even the layer move differs from
the copy by the mirror of the layer `I` (`…_of_even`, `layerMirror`). -/
theorem IsCellArray.layerMove_cellData_eq_chamberCellCopy_of_odd (hG : IsCellArray s hk e G)
    {μ : Fin (n + 1)} (he : ∀ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (he' : e μ (Fin.last (k μ + 1)) = -1) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    (hS' : S' μ = (S μ)ᴴ) (hSS' : S μ * S' μ = 1) (hN : 2 ≤ m μ)
    (hJm : ∀ c₀, (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.spinRefl γ * S μ =
      S μ * diagonal fun σ ↦ (ev σ : ℂ))
    (I : Fin (2 * N μ + 2)) (hI : (I : ℕ) % 2 = 1) (κ : ∀ ν, Fin (2 * N ν + 2)) :
    (fun c ↦ MeasureTheory.GibbsMeasure.layerMove (fieldCellMoves hk e ev S S') μ I G κ
        (cellData c) : ConfigEven s (cubicProjHom m) r) =
      chamberCellCopy hγ hγγ μ hN (-2) ((L μ : ℤ) + 1) I.rev (κ μ).rev
        (fun c ↦ G (Function.update κ μ I) (cellData c)) := by
  have hIr : (I.rev : ℕ) + I = 2 * N μ + 1 := by have := I.isLt; rw [Fin.val_rev]; omega
  have hκr : ((κ μ).rev : ℕ) + κ μ = 2 * N μ + 1 := by
    have := (κ μ).isLt; rw [Fin.val_rev]; omega
  rw [chamberCellCopy]
  split_ifs with hpar
  · have hκ : (κ μ : ℕ) % 2 = 1 := by
      rcases hpar with ⟨j, hj⟩
      omega
    have hd : (((κ μ).rev : ℕ) : ℤ) - ((I.rev : ℕ) : ℤ) = ((I : ℕ) : ℤ) - ((κ μ : ℕ) : ℤ) := by
      omega
    rw [hG.layerMove_cellData_eq_shiftAut_of_odd he hev hSS' I κ hκ,
      thickTimes_zero_sub_thickTimes_zero (hk μ) he I (κ μ), hd]
  · have hκ : (κ μ : ℕ) % 2 = 0 := by
      rcases Nat.even_or_odd (κ μ : ℕ) with ⟨j, hj⟩ | ⟨j, hj⟩
      · omega
      · exact absurd ⟨(I.rev : ℕ) / 2 + (κ μ).rev / 2, by omega⟩ hpar
    refine hG.layerMove_cellData_eq_reflectAut_of_even he hev hS' hSS' hγ hγγ hN I κ hκ ?_
      (hJm _)
    rw [thickTimes_add_thickTimes_last_add_one (hk μ) he he' (I := I) (J := κ μ) (l := I.rev)
      (l' := (κ μ).rev) (by omega) (by omega)]
    congr 1
    ring

/-- **The layer moves of a cell array from an even layer are the source's copies after the mirror
of the layer**: for `I` even, the cell integrand of `R_μ^I G` at `κ`, as a function of the
configuration, is the source's copy `chamberCellCopy` (QED3.tex 31a47c5 L2025–2030) from the cell
`I.rev` to the cell `(κ μ).rev` of the reflection `M_I` of the cell integrand of the cell of the
layer `I` of its column in the mid-plane `x_μ = -1 + (L_μ + 1) (I.rev + 1/2)` of the cell `I.rev`:
the copies of the source differ from the moves of an even layer by `M_I`
(`MirrorHeight.cubicCoord_reflectAut_add`, `reflectAut_mul_self`). -/
theorem IsCellArray.layerMove_cellData_eq_chamberCellCopy_of_even (hG : IsCellArray s hk e G)
    {μ : Fin (n + 1)} (he : ∀ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (he' : e μ (Fin.last (k μ + 1)) = -1) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    (hS' : S' μ = (S μ)ᴴ) (hSS' : S μ * S' μ = 1) (hN : 2 ≤ m μ)
    (hJm : ∀ c₀, (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.spinRefl γ * S μ =
      S μ * diagonal fun σ ↦ (ev σ : ℂ))
    (I : Fin (2 * N μ + 2)) (hI : (I : ℕ) % 2 = 0) (κ : ∀ ν, Fin (2 * N ν + 2)) :
    (fun c ↦ MeasureTheory.GibbsMeasure.layerMove (fieldCellMoves hk e ev S S') μ I G κ
        (cellData c) : ConfigEven s (cubicProjHom m) r) =
      chamberCellCopy hγ hγγ μ hN (-2) ((L μ : ℤ) + 1) I.rev (κ μ).rev
        ((MirrorHeight.cubicCoord m μ hN (-2 + ((L μ : ℤ) + 1) *
          (2 * ((I.rev : ℕ) : ℤ) + 1))).toChamberSplit.refl.reflectAut
            (MirrorHeight.cubicCoord m μ hN (-2 + ((L μ : ℤ) + 1) *
          (2 * ((I.rev : ℕ) : ℤ) + 1))).toChamberSplit.normal_dvd hγ hγγ
            (fun c ↦ G (Function.update κ μ I) (cellData c))) := by
  have hIr : (I.rev : ℕ) + I = 2 * N μ + 1 := by have := I.isLt; rw [Fin.val_rev]; omega
  have hκr : ((κ μ).rev : ℕ) + κ μ = 2 * N μ + 1 := by
    have := (κ μ).isLt; rw [Fin.val_rev]; omega
  have hd : (((κ μ).rev : ℕ) : ℤ) = ((I.rev : ℕ) : ℤ) + (I : ℕ) - (κ μ : ℕ) := by omega
  rw [chamberCellCopy]
  split_ifs with hpar
  · have hκ : (κ μ : ℕ) % 2 = 0 := by
      rcases hpar with ⟨j, hj⟩
      omega
    rw [← MulAut.mul_apply, ← MirrorHeight.cubicCoord_reflectAut_add hγ hγγ hN]
    refine hG.layerMove_cellData_eq_reflectAut_of_even he hev hS' hSS' hγ hγγ hN I κ hκ ?_
      (hJm _)
    rw [thickTimes_add_thickTimes_last_add_one (hk μ) he he' (I := I) (J := κ μ) (l := I.rev)
      (l' := (κ μ).rev) (by omega) (by omega)]
    congr 1
    ring
  · have hκ : (κ μ : ℕ) % 2 = 1 := by
      rcases Nat.even_or_odd (κ μ : ℕ) with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact absurd ⟨(I.rev : ℕ) / 2 + (κ μ).rev / 2 + 1, by omega⟩ hpar
      · omega
    have hc : (-2 : ℤ) + ((L μ : ℤ) + 1) * (((I.rev : ℕ) : ℤ) + ((κ μ).rev : ℕ) + 1) =
        (-2 + ((L μ : ℤ) + 1) * (2 * ((I.rev : ℕ) : ℤ) + 1)) +
          (((I : ℕ) : ℤ) - ((κ μ : ℕ) : ℤ)) * ((L μ : ℤ) + 1) := by
      rw [hd]
      ring
    rw [hG.layerMove_cellData_eq_shiftAut_of_odd he hev hSS' I κ hκ,
      thickTimes_zero_sub_thickTimes_zero (hk μ) he I (κ μ), hc,
      MirrorHeight.cubicCoord_reflectAut_add hγ hγγ hN
        (-2 + ((L μ : ℤ) + 1) * (2 * ((I.rev : ℕ) : ℤ) + 1))
        ((((I : ℕ) : ℤ) - ((κ μ : ℕ) : ℤ)) * ((L μ : ℤ) + 1)), MulAut.mul_apply,
      LatticeReflection.reflectAut_apply, LatticeReflection.reflectAut_apply,
      LatticeReflection.reflectFun_reflectFun _ _ hγ hγγ]
    exact ChamberSplit.normal_dvd _

end CellCopy

section ReflectionWitness

open Matrix AffineSignedPerm

/-- **The reflection hypotheses at `frameGamma` have unitary witnesses** (witness of `hS'`, `hSS'`,
`hγ` of `thickMove_eq_reflect_of_even` and of `hS'`, `hSS'`, `hS`, `hJm` of
`IsCellArray.layerMove_cellData_eq_reflectAut_of_even` and
`IsCellArray.cellFieldFunctional_cellMove_eq_chamberFold` at `γ = frameGamma`, `ev` the diagonal
of `γ'_0`, `frameGamma_zero`): the unitary intertwiners `P_μ` of `exists_sliceSpin_frameGamma`
satisfy `γ'_{e_μ} P_μ = P_μ γ'_0` (`P_μ γ'_0 P_μᴴ = γ'_{R_μ e₀}`, `R_μ e₀ = e_μ`). -/
theorem exists_sliceSpin_frameGamma_spinRefl (m : Fin 3 → ℕ) :
    ∃ P P' : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, P 0 = 1 ∧ P' 0 = 1 ∧
      (∀ μ, P μ * P' μ = 1) ∧ (∀ μ, P' μ = (P μ)ᴴ) ∧ (∀ μ v,
        P μ * spinMatrix frameGamma v * P' μ =
          spinMatrix frameGamma ((sliceIsometry m μ).signedPerm • v)) ∧
      ∀ μ (hN : 2 ≤ m μ) (c₀ : ℤ),
        (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.spinRefl frameGamma * P μ =
          P μ * diagonal fun σ ↦ ((Sum.elim ![1, -1] ![-1, 1] σ : ℝ) : ℂ) := by
  obtain ⟨P, P', hP0, hP0', hPP', hP', hP⟩ := exists_sliceSpin_frameGamma m
  have hPu (μ : Fin 3) : P μ * (P μ)ᴴ = 1 := by
    rw [← hP' μ]
    exact hPP' μ
  refine ⟨P, P', hP0, hP0', hPP', hP', hP, fun μ hN c₀ ↦ ?_⟩
  have hsingle (ν : Fin 3) : spinMatrix frameGamma (Pi.single ν 1) = frameGamma ν := by
    rw [spinMatrix, Finset.sum_eq_single ν (fun ρ _ hρ ↦ by simp [hρ]) (by simp)]
    simp
  have hsp : (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.spinRefl frameGamma =
      frameGamma μ := by
    change spinMatrix frameGamma (unitNormal (Pi.single μ 1)) = _
    have hu : unitNormal (Pi.single μ (1 : ℤ)) = Pi.single μ 1 := by
      rw [unitNormal, dotProduct_single_one_self, Int.cast_one, Real.sqrt_one, inv_one, one_smul]
      funext ν
      rcases eq_or_ne ν μ with rfl | h <;> simp [*]
    rw [hu, hsingle]
  have hR : (sliceIsometry m μ).signedPerm • (Pi.single 0 1 : Fin 3 → ℝ) = Pi.single μ 1 := by
    rw [SignedPerm.smul_single]
    change Pi.single (M := fun _ ↦ ℝ) (sliceDirs μ 0)
      (((1 : Fin 3 → ℤˣ) (sliceDirs μ 0)) • (1 : ℝ)) = _
    rw [sliceDirs_zero, Pi.one_apply, one_smul]
  have hv := hP μ (Pi.single 0 1)
  rw [hR, hsingle, hsingle, frameGamma_zero] at hv
  have hPP : (P μ)ᴴ * P μ = 1 := mul_eq_one_comm.1 (hPu μ)
  rw [hsp, ← hv, hP' μ, Matrix.mul_assoc, hPP, Matrix.mul_one]

end ReflectionWitness

/-! ### The reflection conjugates the Berezin integral of the torus -/

section ReflectedBerezin

open Matrix AffineSignedPerm
open scoped Kronecker

variable {n : ℕ} {X : Type*} [DecidableEq X] [Fintype X] {s : Type*} [Fintype s]
  [DecidableEq s]

/-- **The Grassmann reflection is a substitution after the conjugation**: for an involution `θ`
of the chamber sites, `Θ₀ = relabel (θ × id) ∘ pairMap (-(1 ⊗ Jᵀ)) (-(1 ⊗ J)) ∘ pairConj`. -/
theorem grassmannReflection_eq_relabel_pairMap_pairConj
    (θ : Equiv.Perm (X × SignedPerm (Fin (n + 1)))) (hθ : Function.Involutive θ)
    (J : Matrix s s ℂ) :
    grassmannReflection θ J = ((relabel (θ.prodCongr (Equiv.refl s))).toLinearMap ∘ₗ
      pairMap (-((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
        Jᵀ)) (-((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
          J))).comp pairConj := by
  have hsymm : θ.symm = θ := Equiv.ext fun x ↦ by
    rw [Equiv.symm_apply_eq, hθ]
  refine LinearMap.ext fun w ↦ ?_
  ext q
  obtain ⟨⟨⟨y, σ⟩, c⟩, rfl⟩ := toLex.surjective q
  have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, relabel_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map, hsymm, Equiv.refl_symm, Equiv.refl_apply]
  rcases hc with rfl | rfl
  · rw [grassmannReflection_apply_zero hθ, pairMap_apply_toLex_zero, Fintype.sum_prod_type,
      Finset.sum_eq_single (θ y) (fun y' _ hy' ↦ Finset.sum_eq_zero fun α _ ↦ by
        rw [Matrix.neg_apply, kronecker_apply, one_apply_ne (Ne.symm hy'), zero_mul, neg_zero,
            zero_mul])
      (by simp), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [pairConj, mul_comm]
  · rw [grassmannReflection_apply_one hθ, pairMap_apply_toLex_one, Fintype.sum_prod_type,
      Finset.sum_eq_single (θ y) (fun y' _ hy' ↦ Finset.sum_eq_zero fun β _ ↦ by
        rw [Matrix.neg_apply, kronecker_apply, one_apply_ne (Ne.symm hy'), zero_mul, neg_zero,
            zero_mul])
      (by simp), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp [pairConj, mul_comm]

/-- **The determinants of the spin substitutions of a reflection**:
`det(-(1 ⊗ Jᵀ)) det(-(1 ⊗ J)) = 1` for `J² = 1`. -/
theorem _root_.Matrix.det_neg_one_kronecker_transpose_mul_det_neg_one_kronecker {ι : Type*}
    [Fintype ι] [DecidableEq ι] {J : Matrix s s ℂ} (hJ : J * J = 1) :
    (-((1 : Matrix ι ι ℂ) ⊗ₖ Jᵀ)).det * (-((1 : Matrix ι ι ℂ) ⊗ₖ J)).det = 1 := by
  have hdet : J.det * J.det = 1 := by
    rw [← det_mul, hJ, det_one]
  rw [det_neg, det_neg, det_kronecker, det_kronecker, det_one, det_transpose, one_pow, one_mul,
    mul_mul_mul_comm, ← mul_pow, ← mul_pow, hdet, neg_one_mul, neg_neg, one_pow, one_pow, one_mul]

variable [AddCommGroup X] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  {p : (Fin (n + 1) → ℤ) →+ X}

/-- **The reflection conjugates the Berezin integral of the torus** ([QED3]
`eq:reg-reflected-berezin`, QED3.tex 31a47c5 L1156–1158, at `Y` the set of all chamber sites,
`θ Y = Y`; NOT the source statement for a general finite `Y`): `∫ Θ ξ = conj ∫ ξ`, the sign of
the reversal cancelling that of the exchange `ψ ↔ ψ̄`, and `det(-1 ⊗ Jᵀ) det(-1 ⊗ J) = 1` since
`J² = 1`. -/
theorem berezin_reflect (S : ChamberSplit p) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (ξ : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    berezin (Pi.basisFun ℂ _) (S.refl.grassmannReflect S.normal γ ξ) = star
      (berezin (Pi.basisFun ℂ _) ξ) := by
  have hJJ : S.spinRefl γ * S.spinRefl γ = 1 :=
    spinMatrix_mul_self_of_dotProduct hγγ S.unitNormal_dotProduct_self
  have hGR := grassmannReflection_eq_relabel_pairMap_pairConj S.refl.chamberReflectPerm
    (chamberReflect_involutive S.refl) (S.spinRefl γ)
  have hmap : mapSemilinear (grassmannReflection (chamberReflect S.refl)
      (spinMatrix γ (unitNormal S.normal))) ξ =
      map (relabel (S.refl.chamberReflectPerm.prodCongr (Equiv.refl s))).toLinearMap
        (map (pairMap (-((1 : Matrix (X × SignedPerm (Fin (n + 1)))
          (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ (S.spinRefl γ)ᵀ))
          (-((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
            S.spinRefl γ))) (mapSemilinear pairConj ξ)) := by
    change mapSemilinear (grassmannReflection S.refl.chamberReflectPerm (S.spinRefl γ)) ξ = _
    rw [hGR, ← mapSemilinear_comp, RingHom.comp_apply, mapSemilinear_eq_map, ← map_comp_map]
    rfl
  rw [LatticeReflection.grassmannReflect, hmap, ← map_reverse, ← map_reverse, berezin_map_relabel,
    berezin_map_pairMap, berezin_reverse_mapSemilinear_pairConj]
  convert one_mul (star (berezin (Pi.basisFun ℂ _) ξ)) using 2
  convert det_neg_one_kronecker_transpose_mul_det_neg_one_kronecker
    (ι := X × SignedPerm (Fin (n + 1))) hJJ

omit [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **The Grassmann reflection as a substitution of the conjugated reversal**:
`Θ ξ = relabel (θ × id) (pairMap (-(1 ⊗ Jᵀ)) (-(1 ⊗ J)) (reverse (pairConj ξ)))`. -/
theorem _root_.AffineSignedPerm.ChamberSplit.reflect_eq_map_map_reverse (S : ChamberSplit p)
    (γ : Fin (n + 1) → Matrix s s ℂ)
    (ξ : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    S.refl.grassmannReflect S.normal γ ξ = map
      (relabel (S.refl.chamberReflectPerm.prodCongr (Equiv.refl s))).toLinearMap
      (map (pairMap (-((1 : Matrix (X × SignedPerm (Fin (n + 1)))
          (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ (S.spinRefl γ)ᵀ))
          (-((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
            S.spinRefl γ))) (CliffordAlgebra.reverse (mapSemilinear pairConj ξ))) := by
  have hGR := grassmannReflection_eq_relabel_pairMap_pairConj S.refl.chamberReflectPerm
    (chamberReflect_involutive S.refl) (S.spinRefl γ)
  have hmap : mapSemilinear (grassmannReflection (chamberReflect S.refl)
      (spinMatrix γ (unitNormal S.normal))) ξ =
      map (relabel (S.refl.chamberReflectPerm.prodCongr (Equiv.refl s))).toLinearMap
        (map (pairMap (-((1 : Matrix (X × SignedPerm (Fin (n + 1)))
          (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ (S.spinRefl γ)ᵀ))
          (-((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
            S.spinRefl γ))) (mapSemilinear pairConj ξ)) := by
    change mapSemilinear (grassmannReflection S.refl.chamberReflectPerm (S.spinRefl γ)) ξ = _
    rw [hGR, ← mapSemilinear_comp, RingHom.comp_apply, mapSemilinear_eq_map, ← map_comp_map]
    rfl
  rw [LatticeReflection.grassmannReflect, hmap, ← map_reverse, ← map_reverse]

/-- **The Grassmann reflection carries the chamber action to that of the reflected link field**
(QED3.tex 31a47c5 L1148–1154: `Θ (ψ̄(x) Y ψ(x')) = ψ̄(θ x') γ_n Y* γ_n ψ(θ x)`, and reflection
permutes the oriented terms of the action): `Θ e^{-S(u)} = e^{-S(θ* u)}` for a Hermitian
Clifford family, `𝒟_{θ* u}(x, y) = J 𝒟_u(θ y, θ x)ᴴ J`. -/
theorem _root_.AffineSignedPerm.ChamberSplit.reflect_exp_gaussianForm_chamberDirac
    (S : ChamberSplit p) {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    S.refl.grassmannReflect S.normal γ (IsNilpotent.exp (gaussianForm (chamberDirac p γ w ρ M u))) =
      IsNilpotent.exp (gaussianForm (chamberDirac p γ w ρ M (reflectLinkField S.refl u))) := by
  set K := (1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
    S.spinRefl γ
  have hT : (-((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
      (S.spinRefl γ)ᵀ))ᵀ = -K := by
    rw [transpose_neg, ← kroneckerMap_transpose, transpose_one, transpose_transpose]
  have hD : reindex (S.refl.chamberReflectPerm.prodCongr (Equiv.refl s))
      (S.refl.chamberReflectPerm.prodCongr (Equiv.refl s)) (-K * (chamberDirac p γ w ρ M u)ᴴ * -K) =
        chamberDirac p γ w ρ M (reflectLinkField S.refl u) := by
    ext a b
    have h := submatrix_chamberDirac_reflectLinkField hγ hγγ S.unitNormal_dotProduct_self
      S.signedPerm_smul S.refl rfl w ρ M u a.1 b.1
    have h' := congrFun (congrFun h a.2) b.2
    rw [neg_mul, neg_mul_neg, reindex_apply, submatrix_apply,
      one_kronecker_mul_mul_one_kronecker_apply, ← conjTranspose_submatrix]
    exact h'.symm
  rw [S.reflect_eq_map_map_reverse, reverse_mapSemilinear_exp_gaussianForm,
    IsNilpotent.map_exp (isNilpotent_gaussianForm _), map_pairMap_gaussianForm, hT,
    IsNilpotent.map_exp (isNilpotent_gaussianForm _), map_relabel_gaussianForm, hD]

omit [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- The Grassmann reflection is multiplicative on products with an even left factor. -/
theorem _root_.CubicalCochain.LatticeReflection.grassmannReflect_mul_of_mem_even_left
    (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1)) (m : Fin (n + 1) → ℤ)
    (γ : Fin (n + 1) → Matrix s s ℂ)
    {x y : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) :
    θ.grassmannReflect m γ (x * y) = θ.grassmannReflect m γ x * θ.grassmannReflect m γ y := by
  rw [← Subalgebra.mem_center_iff.1 (even_le_center hx) y,
    θ.grassmannReflect_mul_of_mem_even m γ hx]
  exact Subalgebra.mem_center_iff.1 (even_le_center (θ.grassmannReflect_mem_even m γ hx)) _

open MeasureTheory in
/-- **The reflection conjugates the chamber functional** ([QED3] `eq:reg-reflected-functional`,
QED3.tex 31a47c5 L1164–1167, `Z_{θ 𝕋}[Θ G] = conj Z_𝕋[G]`, at a mirror of the torus onto itself
(a `ChamberSplit` of `X`), the reflected torus `θ 𝕋` being the reflected background `θ* τ`):
for every Grassmann-valued integrand `G` (no growth condition: both sides are Bochner integrals,
the source's bounded and Gaussian-growth classes are special cases),
`Z_{θ* τ}[c ↦ Θ G(θ c)] = conj Z_τ[G]`. NOT the source statement for a mirror carrying `𝕋` to a
different torus. -/
theorem _root_.AffineSignedPerm.ChamberSplit.chamberFunctional_reflect (S : ChamberSplit p)
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) {r : ℝ} (hr : 0 < r)
    (G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    chamberFunctional p γ w ρ M (reflectLinkField S.refl τ) r
        (fun c ↦ S.refl.grassmannReflect S.normal γ (G (reflect S.refl r 1 c))) =
      starRingEnd ℂ (chamberFunctional p γ w ρ M τ r G) := by
  have hθ := measurePreserving_reflect S.refl (k := 1) hr
  have he : MeasurableEmbedding (reflect S.refl r 1) :=
    (MeasurableEquiv.mk (Function.Involutive.toPerm _ (reflect_reflect S.refl))
      hθ.measurable hθ.measurable).measurableEmbedding
  rw [chamberFunctional_eq_integral, chamberFunctional_eq_integral, ← integral_conj]
  conv_rhs => rw [← hθ.integral_comp he]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
  simp only
  rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, sum_sq_fieldStrength_reflect, starRingEnd_apply,
    ← berezin_reflect S hγγ, S.refl.grassmannReflect_mul_of_mem_even_left S.normal γ
      (exp_gaussianForm_mem_even _),
    S.reflect_exp_gaussianForm_chamberDirac hγ hγγ, linkField_reflect, reflectLinkField_mul,
    reflectLinkField_reflectLinkField]

/-- **The reflection conjugates the chamber functional on the even insertions**
(`eq:reg-reflected-functional`, QED3.tex 31a47c5 L1164–1167, scope of `chamberFunctional_reflect`):
`Z_{θ* τ}[Θ G] = conj Z_τ[G]` for `Θ = S.refl.reflectFun S.normal γ`. -/
theorem _root_.AffineSignedPerm.ChamberSplit.chamberFunctional_reflectFun (S : ChamberSplit p)
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) {r : ℝ} (hr : 0 < r)
    (G : ConfigEven s p r) :
    chamberFunctional p γ w ρ M (reflectLinkField S.refl τ) r
      (fun c ↦ (S.refl.reflectFun S.normal γ G c : _)) =
      starRingEnd ℂ (chamberFunctional p γ w ρ M τ r fun c ↦ (G c : _)) :=
  S.chamberFunctional_reflect hγ hγγ w ρ M τ hr fun c ↦ (G c : _)

end ReflectedBerezin

/-! ### Reflections in orthogonal coordinate mirrors commute on the even insertions -/

section OrthogonalMirrors

open Matrix AffineSignedPerm

/-- **Two reflections fixing the directions commute on cells** when their maps commute and no
direction is reversed by both (two coordinate mirrors with orthogonal normals). -/
theorem _root_.CubicalCochain.LatticeReflection.cellMap_comm {X ι : Type*} [AddCommGroup X]
    {e : ι → X} {θ θ' : LatticeReflection e} (hd : θ.dirs = Equiv.refl ι)
    (hd' : θ'.dirs = Equiv.refl ι) (hto : ∀ x, θ.toFun (θ'.toFun x) = θ'.toFun (θ.toFun x))
    (hs : ∀ i, θ.sign i = 1 ∨ θ'.sign i = 1) {k : ℕ} (c : CubicalCell X ι k) :
    θ.cellMap (θ'.cellMap c) = θ'.cellMap (θ.cellMap c) := by
  classical
  have hD (θ'' : LatticeReflection e) (h : θ''.dirs = Equiv.refl ι) (c : CubicalCell X ι k) :
      ((θ''.cellMap c).dirs : Finset ι) = c.dirs := by
    rw [LatticeReflection.coe_cellMap_dirs, h]
    exact Finset.map_refl
  have hsub (θ'' : LatticeReflection e) (h : θ''.dirs = Equiv.refl ι) (x : X) (S : Finset ι) :
      θ''.toFun (x - ∑ i ∈ S, e i) = θ''.toFun x - ∑ i ∈ S, (θ''.sign i : ℤ) • e i := by
    have h' := θ''.toFun_sub_sum x S
    simp only [h, Equiv.refl_apply] at h'
    exact h'
  have hone (θ'' θ''' : LatticeReflection e) (h : ∀ i, θ''.sign i = 1 ∨ θ'''.sign i = 1)
      (S : Finset ι) : ∑ i ∈ S with θ'''.sign i = -1, (θ''.sign i : ℤ) • e i =
        ∑ i ∈ S with θ'''.sign i = -1, e i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rcases h i with h1 | h1
    · rw [h1, Units.val_one, one_smul]
    · exact absurd ((Finset.mem_filter.1 hi).2.symm.trans h1) (by decide)
  refine CubicalCell.ext ?_ ?_
  · rw [LatticeReflection.cellMap_site, LatticeReflection.cellMap_site, hD θ' hd',
      LatticeReflection.cellMap_site, LatticeReflection.cellMap_site, hD θ hd]
    simp only [hd, hd', Equiv.refl_apply]
    rw [hsub θ hd, hsub θ' hd', hone θ θ' hs, hone θ' θ (fun i ↦ (hs i).symm), hto]
    abel
  · ext i
    simp [LatticeReflection.cellMap, hd, hd']

/-- **Two reflections with commuting maps and commuting linear parts have commuting pullbacks**
(`CubicalCochain.pullback_pullback`; for reflections fixing the directions the linear parts commute,
`LatticeReflection.signedPerm_mul_comm`). -/
theorem _root_.CubicalCochain.LatticeReflection.pullback_comm {X ι : Type*} [AddCommGroup X]
    [LinearOrder ι] {e : ι → X} {θ θ' : LatticeReflection e}
    (hto : ∀ x, θ.toFun (θ'.toFun x) = θ'.toFun (θ.toFun x))
    (hsp : θ.signedPerm * θ'.signedPerm = θ'.signedPerm * θ.signedPerm) {R : Type*} [CommRing R]
    {k : ℕ} (u : CubicalCell X ι k → R) :
    pullback θ.toFun θ.dirs θ.sign e k (pullback θ'.toFun θ'.dirs θ'.sign e k u) =
      pullback θ'.toFun θ'.dirs θ'.sign e k (pullback θ.toFun θ.dirs θ.sign e k u) := by
  have hd : θ.dirs.trans θ'.dirs = θ'.dirs.trans θ.dirs := by
    have h := congrArg SemidirectProduct.right hsp
    simp only [SemidirectProduct.mul_right, LatticeReflection.signedPerm_right] at h
    exact Equiv.ext fun i ↦ (Equiv.congr_fun h i).symm
  have hs : (fun i ↦ θ.sign i * θ'.sign (θ.dirs i)) = fun i ↦ θ'.sign i * θ.sign (θ'.dirs i) := by
    funext i
    have h := congrFun (congrArg SemidirectProduct.left hsp) i
    rw [SignedPerm.mul_left_apply, SignedPerm.mul_left_apply] at h
    simpa only [LatticeReflection.signedPerm_left, LatticeReflection.signedPerm_right,
      Equiv.Perm.inv_def, LatticeReflection.dirs_symm_apply] using h
  have hf : θ'.toFun ∘ θ.toFun = θ.toFun ∘ θ'.toFun := funext fun x ↦ (hto x).symm
  rw [CubicalCochain.pullback_pullback θ'.map_add_step,
    CubicalCochain.pullback_pullback θ.map_add_step, hd, hs, hf]

/-- **Two reflections with commuting maps and commuting linear parts commute on the
configurations** (`LatticeReflection.pullback_comm`). -/
theorem reflect_comm {X ι : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι] {e : ι → X}
    {r : ℝ} {k : ℕ} {θ θ' : LatticeReflection e}
    (hto : ∀ x, θ.toFun (θ'.toFun x) = θ'.toFun (θ.toFun x))
    (hsp : θ.signedPerm * θ'.signedPerm = θ'.signedPerm * θ.signedPerm)
    (c : Configuration e r k) :
    reflect θ r k (reflect θ' r k c) = reflect θ' r k (reflect θ r k c) := by
  induction c using QuotientAddGroup.induction_on with
  | H q =>
    rw [reflect_mk, reflect_mk, reflect_mk, reflect_mk]
    congr 1
    refine Prod.ext ?_ (Subtype.ext ?_)
    · exact LatticeReflection.pullback_comm hto hsp q.1
    · exact LatticeReflection.pullback_comm hto hsp (q.2 : CubicalCell X ι (k + 1) → ℤ)

/-- **Two reflections fixing the directions have commuting linear parts.** -/
theorem _root_.CubicalCochain.LatticeReflection.signedPerm_mul_comm {X ι : Type*}
    [AddCommGroup X] {e : ι → X} {θ θ' : LatticeReflection e} (hd : θ.dirs = Equiv.refl ι)
    (hd' : θ'.dirs = Equiv.refl ι) :
    θ.signedPerm * θ'.signedPerm = θ'.signedPerm * θ.signedPerm := by
  refine SemidirectProduct.ext (funext fun i ↦ ?_) ?_
  · rw [SignedPerm.mul_left_apply, SignedPerm.mul_left_apply]
    simp only [LatticeReflection.signedPerm_left, LatticeReflection.signedPerm_right, hd, hd']
    exact mul_comm _ _
  · simp only [SemidirectProduct.mul_right, LatticeReflection.signedPerm_right, hd, hd']

/-- **The lifts to the chamber sites of two reflections with commuting maps and commuting linear
parts commute.** -/
theorem chamberReflect_comm {n : ℕ} {X : Type*} [AddCommGroup X] {p : (Fin (n + 1) → ℤ) →+ X}
    {θ θ' : LatticeReflection fun μ ↦ p (Pi.single μ 1)}
    (hto : ∀ x, θ.toFun (θ'.toFun x) = θ'.toFun (θ.toFun x))
    (hsp : θ.signedPerm * θ'.signedPerm = θ'.signedPerm * θ.signedPerm)
    (y : X × SignedPerm (Fin (n + 1))) :
    chamberReflect θ (chamberReflect θ' y) = chamberReflect θ' (chamberReflect θ y) := by
  refine Prod.ext (hto y.1) ?_
  simp only [chamberReflect_snd, ← mul_assoc, hsp]

/-- **Grassmann reflections at commuting site reflections with anticommuting Hermitian spin
matrices anticommute on the generators**: `Θ₀ (Θ₀' w) = -Θ₀' (Θ₀ w)`. -/
theorem _root_.AffineSignedPerm.grassmannReflection_grassmannReflection_comm {n : ℕ}
    {X : Type*} [DecidableEq X] [Fintype X] {s : Type*} [Fintype s] [DecidableEq s]
    {θ θ' : X × SignedPerm (Fin (n + 1)) → X × SignedPerm (Fin (n + 1))}
    (hθ : Function.Involutive θ) (hθ' : Function.Involutive θ') (hcomm : ∀ y, θ (θ' y) = θ' (θ y))
    {J J' : Matrix s s ℂ} (hJ : Jᴴ = J) (hJ' : J'ᴴ = J') (hJJ' : J * J' = -(J' * J))
    (w : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :
    grassmannReflection θ J (grassmannReflection θ' J' w) =
      -grassmannReflection θ' J' (grassmannReflection θ J w) := by
  have hc (K : Matrix s s ℂ) (hK : Kᴴ = K) (α β : s) : star (K α β) = K β α := by
    have := congrFun (congrFun hK β) α
    rwa [conjTranspose_apply] at this
  have key (A B : Matrix s s ℂ) (V : s → ℂ) (b : s) :
      ∑ α, (∑ β, V β * A β α) * B α b = ∑ β, V β * (A * B) β b := by
    simp only [Finset.sum_mul, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have key' (A B : Matrix s s ℂ) (V : s → ℂ) (b : s) :
      ∑ β, (∑ α, V α * A β α) * B b β = ∑ α, V α * (B * A) b α := by
    simp only [Finset.sum_mul, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hJJ'' : J' * J = -(J * J') := by rw [hJJ', neg_neg]
  ext q
  obtain ⟨⟨a, c⟩, rfl⟩ := toLex.surjective q
  fin_cases c
  · simp only [Fin.zero_eta, Fin.isValue, Pi.neg_apply]
    rw [grassmannReflection_apply_zero hθ, grassmannReflection_apply_zero hθ']
    simp only [grassmannReflection_apply_one hθ', grassmannReflection_apply_one hθ, star_neg,
      star_sum, star_mul', star_star, hc J hJ, hc J' hJ', neg_mul, Finset.sum_neg_distrib,
      neg_neg, hcomm, key, hJJ', Matrix.neg_apply, mul_neg]
  · simp only [Fin.mk_one, Fin.isValue, Pi.neg_apply]
    rw [grassmannReflection_apply_one hθ, grassmannReflection_apply_one hθ']
    simp only [grassmannReflection_apply_zero hθ', grassmannReflection_apply_zero hθ, star_neg,
      star_sum, star_mul', star_star, hc J hJ, hc J' hJ', neg_mul, Finset.sum_neg_distrib,
      neg_neg, hcomm, key', hJJ'', Matrix.neg_apply, mul_neg]

/-- **Semilinear substitutions anticommuting on the generators commute on even elements.** -/
theorem _root_.ExteriorAlgebra.mapSemilinear_mapSemilinear_comm_of_mem_even {R M : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] {σ : R →+* R} {f g : M →ₛₗ[σ] M}
    (hfg : ∀ v, f (g v) = -g (f v)) {x : ExteriorAlgebra R M}
    (hx : x ∈ CliffordAlgebra.even (0 : QuadraticForm R M)) :
    mapSemilinear f (mapSemilinear g x) = mapSemilinear g (mapSemilinear f x) := by
  have hE : CliffordAlgebra.involute x = x := by
    rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule] at hx
    exact CliffordAlgebra.involute_eq_of_mem_even hx
  have h : (mapSemilinear f).comp (mapSemilinear g) =
      ((mapSemilinear g).comp (mapSemilinear f)).comp
        (ExteriorAlgebra.map (-LinearMap.id)).toRingHom := by
    apply ringHom_ext
    · intro r
      simp
    · intro m
      simp [hfg]
  have h' := RingHom.congr_fun h x
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at h'
  rw [h', ← involute_eq_map_neg, hE]

/-- **The unit normals of orthogonal integer vectors are orthogonal.** -/
theorem _root_.AffineSignedPerm.unitNormal_dotProduct_eq_zero {n : ℕ} {u v : Fin (n + 1) → ℤ}
    (h : u ⬝ᵥ v = 0) : unitNormal u ⬝ᵥ unitNormal v = 0 := by
  rw [unitNormal, unitNormal, smul_dotProduct, dotProduct_smul, intCast_dotProduct_intCast, h]
  simp

/-- **Reflections in mirrors with orthogonal normals and commuting site reflections commute on
even elements** (`Θ Θ' = Θ' Θ`: the spin reflections anticommute, the sign cancels on even
monomials). -/
theorem _root_.CubicalCochain.LatticeReflection.grassmannReflect_grassmannReflect_comm_of_mem_even
    {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*} [Fintype s]
    [DecidableEq s] {p : (Fin (n + 1) → ℤ) →+ X}
      (θ θ' : LatticeReflection fun μ ↦ p (Pi.single μ 1))
    {m m' : Fin (n + 1) → ℤ} {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hθ : ∀ y, chamberReflect θ (chamberReflect θ' y) = chamberReflect θ' (chamberReflect θ y))
    (hn : m ⬝ᵥ m' = 0) {x : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) :
    θ.grassmannReflect m γ (θ'.grassmannReflect m' γ x) =
      θ'.grassmannReflect m' γ (θ.grassmannReflect m γ x) := by
  have hJJ : spinMatrix γ (unitNormal m) * spinMatrix γ (unitNormal m') =
      -(spinMatrix γ (unitNormal m') * spinMatrix γ (unitNormal m)) := by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [spinMatrix_mul_spinMatrix_add hγγ, unitNormal_dotProduct_eq_zero hn]
    simp
  rw [LatticeReflection.grassmannReflect, LatticeReflection.grassmannReflect,
    LatticeReflection.grassmannReflect, LatticeReflection.grassmannReflect,
    mapSemilinear_reverse, mapSemilinear_reverse, CliffordAlgebra.reverse_reverse,
    CliffordAlgebra.reverse_reverse]
  exact mapSemilinear_mapSemilinear_comm_of_mem_even
    (grassmannReflection_grassmannReflection_comm (chamberReflect_involutive θ)
      (chamberReflect_involutive θ') hθ (spinMatrix_isHermitian hγ _).eq
      (spinMatrix_isHermitian hγ _).eq hJJ) hx

/-- The site reflection of the coordinate mirror `x_μ = c/2` fixes the directions. -/
theorem _root_.AffineSignedPerm.MirrorHeight.cubicCoord_refl_dirs {n : ℕ}
    (m : Fin (n + 1) → ℕ) [∀ i, NeZero (m i)] {μ : Fin (n + 1)} (hN : 2 ≤ m μ) (c : ℤ) :
    (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.refl.dirs = Equiv.refl _ := by
  rw [show (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.refl =
    (LatticeReflection.cubicCoord m μ c).congrSteps (cubicProjHom_steps m) from
      SplitReflection.congrSteps_toLatticeReflection _ _, LatticeReflection.congrSteps_dirs]
  rfl

/-- The site reflection of the coordinate mirror `x_μ = c/2` reverses exactly `e_μ`. -/
theorem _root_.AffineSignedPerm.MirrorHeight.cubicCoord_refl_sign {n : ℕ}
    (m : Fin (n + 1) → ℕ) [∀ i, NeZero (m i)] {μ : Fin (n + 1)} (hN : 2 ≤ m μ) (c : ℤ)
    (i : Fin (n + 1)) :
    (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.refl.sign i = if i = μ then -1 else 1 := by
  rw [show (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.refl =
    (LatticeReflection.cubicCoord m μ c).congrSteps (cubicProjHom_steps m) from
      SplitReflection.congrSteps_toLatticeReflection _ _, LatticeReflection.congrSteps_sign]
  rfl

/-- The site reflection of the coordinate mirror `x_μ = c/2` is `x_μ ↦ c - x_μ`. -/
theorem _root_.AffineSignedPerm.MirrorHeight.cubicCoord_refl_toFun {n : ℕ}
    (m : Fin (n + 1) → ℕ) [∀ i, NeZero (m i)] {μ : Fin (n + 1)} (hN : 2 ≤ m μ) (c : ℤ)
    (x : ∀ i, ZMod (m i)) :
    (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.refl.toFun x =
      Function.update x μ ((c : ZMod (m μ)) - x μ) := by
  rw [show (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.refl =
    (LatticeReflection.cubicCoord m μ c).congrSteps (cubicProjHom_steps m) from
      SplitReflection.congrSteps_toLatticeReflection _ _, LatticeReflection.congrSteps_toFun,
    LatticeReflection.cubicCoord_toFun]

/-- **Reflections in mirrors with orthogonal normals commute on the even insertions**: with
commuting site and photon reflections, `Θ Θ' = Θ' Θ` on `ConfigEven`. -/
theorem _root_.CubicalCochain.LatticeReflection.reflectAut_mul_reflectAut_comm {n : ℕ}
    {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*} [Fintype s]
    [DecidableEq s] {p : (Fin (n + 1) → ℤ) →+ X} {r : ℝ}
    (θ θ' : LatticeReflection fun μ ↦ p (Pi.single μ 1)) {m m' : Fin (n + 1) → ℤ}
    (hm : m ⬝ᵥ m ∣ 2) (hm' : m' ⬝ᵥ m' ∣ 2) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hθ : ∀ y, chamberReflect θ (chamberReflect θ' y) = chamberReflect θ' (chamberReflect θ y))
    (hn : m ⬝ᵥ m' = 0)
    (hph : ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
      reflect θ r 1 (reflect θ' r 1 c) = reflect θ' r 1 (reflect θ r 1 c)) :
    θ.reflectAut (r := r) (s := s) hm hγ hγγ * θ'.reflectAut hm' hγ hγγ =
      θ'.reflectAut hm' hγ hγγ * θ.reflectAut hm hγ hγγ := by
  refine MulEquiv.ext fun G ↦ funext fun c ↦ Subtype.ext ?_
  simp only [MulAut.mul_apply, LatticeReflection.reflectAut_apply, LatticeReflection.reflectFun]
  rw [hph c, θ.grassmannReflect_grassmannReflect_comm_of_mem_even θ' hγ hγγ hθ hn (G _).2]

/-- **Reflections in coordinate mirrors of two different directions commute on the even
insertions** of `∏ᵢ ℤ/mᵢ`. -/
theorem _root_.AffineSignedPerm.MirrorHeight.cubicCoord_reflectAut_mul_reflectAut_comm {n : ℕ}
    {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ρ, γ ν * γ ρ + γ ρ * γ ν = if ν = ρ then 2 else 0) {μ ν : Fin (n + 1)}
    (hμν : μ ≠ ν) (hN : 2 ≤ m μ) (hN' : 2 ≤ m ν) (c c' : ℤ) :
    (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.refl.reflectAut
      (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.normal_dvd (r := r) (s := s) hγ hγγ *
        (MirrorHeight.cubicCoord m ν hN' c').toChamberSplit.refl.reflectAut
          (MirrorHeight.cubicCoord m ν hN' c').toChamberSplit.normal_dvd hγ hγγ =
      (MirrorHeight.cubicCoord m ν hN' c').toChamberSplit.refl.reflectAut
        (MirrorHeight.cubicCoord m ν hN' c').toChamberSplit.normal_dvd hγ hγγ *
        (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.refl.reflectAut
          (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.normal_dvd hγ hγγ := by
  have hd := MirrorHeight.cubicCoord_refl_dirs m hN c
  have hd' := MirrorHeight.cubicCoord_refl_dirs m hN' c'
  have hto (x : ∀ i, ZMod (m i)) :
      (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.refl.toFun
        ((MirrorHeight.cubicCoord m ν hN' c').toChamberSplit.refl.toFun x) =
      (MirrorHeight.cubicCoord m ν hN' c').toChamberSplit.refl.toFun
        ((MirrorHeight.cubicCoord m μ hN c).toChamberSplit.refl.toFun x) := by
    rw [MirrorHeight.cubicCoord_refl_toFun, MirrorHeight.cubicCoord_refl_toFun,
      MirrorHeight.cubicCoord_refl_toFun, MirrorHeight.cubicCoord_refl_toFun]
    funext i
    rcases eq_or_ne i μ with rfl | hi
    · simp only [Function.update_self, Function.update_of_ne hμν]
    · rcases eq_or_ne i ν with rfl | hi'
      · simp only [Function.update_self, Function.update_of_ne hi]
      · simp only [Function.update_of_ne hi, Function.update_of_ne hi']
  have hsp := LatticeReflection.signedPerm_mul_comm hd hd'
  refine LatticeReflection.reflectAut_mul_reflectAut_comm _ _ _ _ hγ hγγ
    (chamberReflect_comm hto hsp)
    ?_ (reflect_comm hto hsp)
  change (Pi.single μ 1 : Fin (n + 1) → ℤ) ⬝ᵥ Pi.single ν 1 = 0
  rw [single_dotProduct, one_mul, Pi.single_eq_of_ne hμν]

/-- **A reflection commutes with the translations fixed by its linear part** on the even
insertions: `Θ T_{p v} = T_{p v} Θ` for `R v = v`
(`LatticeReflection.reflectAut_mul_shiftAut_mul_reflectAut`;
`MirrorHeight.cubicCoord_reflectAut_mul_shiftAut_comm` is the coordinate case). -/
theorem _root_.CubicalCochain.LatticeReflection.reflectAut_mul_shiftAut_comm {n : ℕ}
    {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*} [Fintype s]
    [DecidableEq s] {p : (Fin (n + 1) → ℤ) →+ X} {r : ℝ}
    (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1)) {m : Fin (n + 1) → ℤ} (hm : m ⬝ᵥ m ∣ 2)
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {v : Fin (n + 1) → ℤ}
    (hv : θ.signedPerm • v = v) :
    θ.reflectAut (r := r) (s := s) hm hγ hγγ * shiftAut (p v) =
      shiftAut (p v) * θ.reflectAut hm hγ hγγ := by
  have h := θ.reflectAut_mul_shiftAut_mul_reflectAut (r := r) (s := s) hm hγ hγγ v
  rw [hv] at h
  calc θ.reflectAut (r := r) (s := s) hm hγ hγγ * shiftAut (p v) =
      θ.reflectAut hm hγ hγγ * shiftAut (p v) *
        (θ.reflectAut hm hγ hγγ * θ.reflectAut hm hγ hγγ) := by
        rw [θ.reflectAut_mul_self hm, mul_one]
    _ = _ := by rw [← mul_assoc, h]

/-- **A coordinate reflection commutes with the translations orthogonal to its normal** on the
even insertions of `∏ᵢ ℤ/mᵢ`: `Θ_μ T_a = T_a Θ_μ` for `a_μ = 0`
(`LatticeReflection.reflectAut_mul_shiftAut_comm`). -/
theorem _root_.AffineSignedPerm.MirrorHeight.cubicCoord_reflectAut_mul_shiftAut_comm {n : ℕ}
    {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ρ, γ ν * γ ρ + γ ρ * γ ν = if ν = ρ then 2 else 0) {μ : Fin (n + 1)}
    (hN : 2 ≤ m μ) (c : ℤ) {a : ∀ i, ZMod (m i)} (ha : a μ = 0) :
    (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.refl.reflectAut
      (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.normal_dvd (r := r) (s := s) hγ hγγ *
        shiftAut a = shiftAut a *
      (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.refl.reflectAut
        (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.normal_dvd hγ hγγ := by
  have hv : cubicProjHom m (fun i ↦ ((a i).val : ℤ)) = a := by
    funext i
    rw [cubicProjHom_apply, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hR : (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.refl.signedPerm •
      (fun i ↦ ((a i).val : ℤ)) = fun i ↦ ((a i).val : ℤ) := by
    funext i
    rw [SignedPerm.smul_apply, LatticeReflection.signedPerm_left,
      LatticeReflection.signedPerm_right, MirrorHeight.cubicCoord_refl_sign,
      MirrorHeight.cubicCoord_refl_dirs]
    by_cases hi : i = μ
    · subst hi
      simp [ha]
    · simp [hi]
  have h := LatticeReflection.reflectAut_mul_shiftAut_comm (r := r) (s := s) _
    (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.normal_dvd hγ hγγ hR
  rwa [hv] at h

end OrthogonalMirrors

/-! ### The source's fold and the folds of the cell arrays -/

section SourceFold

open Matrix AffineSignedPerm

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s] {r : ℝ} {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
  (hγγ : ∀ ν ρ, γ ν * γ ρ + γ ρ * γ ν = if ν = ρ then 2 else 0)

/-- **The source's fold of a cell content** ([QED3] `eq:slab-chessboard-norm`, QED3.tex 31a47c5
L2036–2041, `Fold_𝕋 G = ∏_{κ'} G^{[κ']}`): for the cells
`O_μ/2 + h_μ κ_μ < x_μ < O_μ/2 + h_μ (κ_μ + 1)`
of `∏ᵢ ℤ/mᵢ` (`eq:slab-cells` L2020–2023, `K μ` cells in the direction `μ`), the product over the
cells `κ'` of the copies of `g` from the cell `κ`: in each direction the source's copy
`chamberCellCopy` (translation between cells of one parity, wall reflection otherwise), composed
over the directions (`cellMove`; the copies of different directions commute on the even
insertions, `cubicCoord_reflectAut_mul_reflectAut_comm`, `cubicCoord_reflectAut_mul_shiftAut_comm`,
so this is the action of the unique element of the product of the dihedral groups carrying `κ` to
`κ'`, L2025–2030). The origins `O` are doubled integers. -/
noncomputable def chamberFold (hN : ∀ μ, 2 ≤ m μ) (O h : Fin (n + 1) → ℤ) {K : Fin (n + 1) → ℕ}
    (κ : ∀ μ, Fin (K μ)) (g : ConfigEven s (cubicProjHom m) r) : ConfigEven s (cubicProjHom m) r :=
  ∏ κ', MeasureTheory.GibbsMeasure.cellMove
    (fun μ I J ↦ chamberCellCopy hγ hγγ μ (hN μ) (O μ) (h μ) I J) κ g κ'

/-- **The mirror of the cell of a layer** in the direction `μ`, for the cells
`-1 + (L + 1) j < x_μ < -1 + (L + 1) (j + 1)` read with reversed labels `j = I.rev`: the
reflection `M_I` in the mid-plane `x_μ = -1 + (L + 1) (I.rev + 1/2)` of the cell of the layer `I`
if `I` is even, the identity if `I` is odd. The layer moves of `fieldCellMoves` are the source's
copies after it (`IsCellArray.layerMove_cellData_eq_chamberCellCopy_layerMirror`). -/
noncomputable def layerMirror (μ : Fin (n + 1)) (hN : 2 ≤ m μ) (L : ℕ) {K : ℕ} (I : Fin K) :
    MulAut (ConfigEven s (cubicProjHom m) r) :=
  if (I : ℕ) % 2 = 0 then (MirrorHeight.cubicCoord m μ hN (-2 + ((L : ℤ) + 1) *
    (2 * ((I.rev : ℕ) : ℤ) + 1))).toChamberSplit.refl.reflectAut
      (MirrorHeight.cubicCoord m μ hN (-2 + ((L : ℤ) + 1) *
    (2 * ((I.rev : ℕ) : ℤ) + 1))).toChamberSplit.normal_dvd hγ hγγ else 1

/-- **The mirror of a layer commutes with the copies of another direction.** -/
theorem commute_layerMirror_chamberCellCopy {μ ν : Fin (n + 1)} (hμν : μ ≠ ν) (hN : 2 ≤ m μ)
    (hN' : 2 ≤ m ν) (L : ℕ) {K : ℕ} (I : Fin K) (O h : ℤ) (κ κ' : ℕ) :
    Commute (layerMirror (r := r) hγ hγγ μ hN L I) (chamberCellCopy hγ hγγ ν hN' O h κ κ') := by
  unfold layerMirror chamberCellCopy
  split_ifs
  · exact MirrorHeight.cubicCoord_reflectAut_mul_shiftAut_comm hγ hγγ hN _
      (Pi.single_eq_of_ne hμν _)
  · exact MirrorHeight.cubicCoord_reflectAut_mul_reflectAut_comm hγ hγγ hμν hN hN' _ _
  · exact Commute.one_left _
  · exact Commute.one_left _

variable {k N L : Fin (n + 1) → ℕ} {hk : ∀ μ, k μ + 2 = (2 * N μ + 2) * (L μ + 1)}
  {e : ∀ μ, Fin (k μ + 2) ≃ ZMod (m μ)} {ev : s → ℝ} {S S' : Fin (n + 1) → Matrix s s ℂ}
  [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s)]
  {G : (∀ ν, Fin (2 * N ν + 2)) → CubicData m r → CubicEven m s}

/-- **The layer moves of a cell array are the source's copies after the mirror of the layer**
(`IsCellArray.layerMove_cellData_eq_chamberCellCopy_of_odd`, `…_of_even`): the cell integrand
of `R_μ^I G` at `κ`, as a function of the configuration, is the copy `chamberCellCopy` from the
cell `I.rev` to the cell `(κ μ).rev` of `layerMirror μ I` of the cell integrand of the cell of the
layer `I` of its column. -/
theorem IsCellArray.layerMove_cellData_eq_chamberCellCopy_layerMirror
    (hG : IsCellArray s hk e G) {μ : Fin (n + 1)}
    (he : ∀ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (he' : e μ (Fin.last (k μ + 1)) = -1) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    (hS' : S' μ = (S μ)ᴴ) (hSS' : S μ * S' μ = 1) (hN : 2 ≤ m μ)
    (hJm : ∀ c₀, (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.spinRefl γ * S μ =
      S μ * diagonal fun σ ↦ (ev σ : ℂ))
    (I : Fin (2 * N μ + 2)) (κ : ∀ ν, Fin (2 * N ν + 2)) :
    (fun c ↦ MeasureTheory.GibbsMeasure.layerMove (fieldCellMoves hk e ev S S') μ I G κ
        (cellData c) : ConfigEven s (cubicProjHom m) r) =
      chamberCellCopy hγ hγγ μ hN (-2) ((L μ : ℤ) + 1) I.rev (κ μ).rev
        (layerMirror hγ hγγ μ hN (L μ) I fun c ↦ G (Function.update κ μ I) (cellData c)) := by
  unfold layerMirror
  split_ifs with hI
  · exact hG.layerMove_cellData_eq_chamberCellCopy_of_even hγ hγγ he he' hev hS' hSS' hN hJm I
      hI κ
  · rw [MulAut.one_apply]
    exact hG.layerMove_cellData_eq_chamberCellCopy_of_odd hγ hγγ he he' hev hS' hSS' hN hJm I
      (Nat.mod_two_ne_zero.1 hI) κ

end SourceFold

/-- **A fold through three directions, unfolded.** -/
theorem _root_.MeasureTheory.GibbsMeasure.cellMove_three {N : Fin 3 → ℕ} {A : Type*}
    (θ : (a : Fin 3) → Fin (N a) → Fin (N a) → A → A) (κ₀ : ∀ a, Fin (N a)) (g : A)
    (κ : ∀ a, Fin (N a)) :
    MeasureTheory.GibbsMeasure.cellMove θ κ₀ g κ =
      θ 2 (κ₀ 2) (κ 2) (θ 1 (κ₀ 1) (κ 1) (θ 0 (κ₀ 0) (κ 0) g)) := by
  simp only [MeasureTheory.GibbsMeasure.cellMove, Fin.foldl_succ, Fin.foldl_zero]
  rfl

section ScalarFold

open Matrix AffineSignedPerm

variable {m : Fin 3 → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s] {r : ℝ} {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
  (hγγ : ∀ ν ρ, γ ν * γ ρ + γ ρ * γ ν = if ν = ρ then 2 else 0)
/-- The source fold of a scalar constant is its norm raised to the number of cells. -/
theorem chamberFold_algebraMap (hN : ∀ μ, 2 ≤ m μ) (O h : Fin 3 → ℤ) {N : Fin 3 → ℕ}
    (κ : ∀ μ, Fin (2 * N μ + 2)) (z : ℂ) :
    chamberFold (r := r) (s := s) hγ hγγ hN O h κ (algebraMap ℂ _ z) =
      algebraMap ℂ _ ((‖z‖ : ℂ) ^ (∏ μ, (2 * N μ + 2))) := by
  let C (μ : Fin 3) (j : Fin (2 * N μ + 2)) :=
    chamberCellCopy (r := r) (s := s) hγ hγγ μ (hN μ) (O μ) (h μ) (κ μ) j
  have hC (μ : Fin 3) (j : Fin (2 * N μ + 2)) (x : ℝ) :
      C μ j (algebraMap ℂ _ (x : ℂ)) = algebraMap ℂ _ (x : ℂ) := by
    simp only [C, chamberCellCopy_algebraMap, Complex.star_def, Complex.conj_ofReal, ite_self]
  have hmove (κ' : ∀ μ, Fin (2 * N μ + 2)) :
      MeasureTheory.GibbsMeasure.cellMove
        (fun μ I J ↦ chamberCellCopy hγ hγγ μ (hN μ) (O μ) (h μ) I J) κ
        (algebraMap ℂ (ConfigEven s (cubicProjHom m) r) z) κ' =
      C 2 (κ' 2) (C 1 (κ' 1) (C 0 (κ' 0) (algebraMap ℂ _ z))) :=
    MeasureTheory.GibbsMeasure.cellMove_three _ _ _ _
  unfold chamberFold
  simp_rw [hmove]
  have hreindex := (Fintype.prod_equiv
    (Fin.consEquiv (fun μ ↦ Fin (2 * N μ + 2)))
    (fun p ↦ C 2 (p.2 1) (C 1 (p.2 0) (C 0 p.1 (algebraMap ℂ _ z))))
    (fun κ' ↦ C 2 (κ' 2) (C 1 (κ' 1) (C 0 (κ' 0) (algebraMap ℂ _ z))))
    (fun p ↦ rfl)).symm
  rw [hreindex, Fintype.prod_prod_type, Finset.prod_comm]
  have hp (b : ∀ i : Fin 2, Fin (2 * N i.succ + 2)) :
      (∏ j : Fin (2 * N 0 + 2), C 2 (b 1) (C 1 (b 0)
        (C 0 j (algebraMap ℂ _ z)))) =
      algebraMap ℂ _ ((‖z‖ : ℂ) ^ (2 * N 0 + 2)) := by
    rw [← map_prod, ← map_prod]
    change C 2 (b 1) (C 1 (b 0) (∏ j : Fin (2 * N 0 + 2),
      chamberCellCopy hγ hγγ 0 (hN 0) (O 0) (h 0) (κ 0) j (algebraMap ℂ _ z))) = _
    rw [prod_chamberCellCopy_algebraMap]
    rw [← Complex.ofReal_pow]
    exact (congrArg (C 2 (b 1)) (hC 1 (b 0) (‖z‖ ^ (2 * N 0 + 2)))).trans
      (hC 2 (b 1) (‖z‖ ^ (2 * N 0 + 2)))
  simp_rw [hp]
  have hcard : Fintype.card (∀ i : Fin 2, Fin (2 * N i.succ + 2)) =
      (2 * N 1 + 2) * (2 * N 2 + 2) := by
    simp only [Fintype.card_pi, Fintype.card_fin, Fin.prod_univ_two]
    rfl
  rw [Finset.prod_const, Finset.card_univ, hcard, ← map_pow, ← pow_mul]
  congr 2
  simp only [Fin.prod_univ_three, mul_assoc]
end ScalarFold

section SourceFoldThree

open Matrix AffineSignedPerm

variable {m : Fin 3 → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
  (hγγ : ∀ ν ρ, γ ν * γ ρ + γ ρ * γ ν = if ν = ρ then 2 else 0)
  {k N L : Fin 3 → ℕ} {hk : ∀ μ, k μ + 2 = (2 * N μ + 2) * (L μ + 1)}
  {e : ∀ μ, Fin (k μ + 2) ≃ ZMod (m μ)} {ev : s → ℝ} {S S' : Fin 3 → Matrix s s ℂ}
  [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin 3)) × s)]
  {G : (∀ ν, Fin (2 * N ν + 2)) → CubicData m r → CubicEven m s}

/-- **The fold of a cell array is the source's copies after the mirrors of the cell** (three
directions): the cell integrand at `κ` of the fold `cellMove` of `fieldCellMoves` of the cell
`κ₀`, as a function of the configuration, is the composite of the source's copies `chamberCellCopy`
from `κ₀.rev` to `κ.rev` of `M g`, `g` the cell integrand of `κ₀` and `M = M₂ M₁ M₀` the product
of the mirrors `layerMirror` of the cell `κ₀` in its even coordinates
(`IsCellArray.layerMove_cellData_eq_chamberCellCopy_layerMirror`,
`commute_layerMirror_chamberCellCopy`). -/
theorem IsCellArray.cellMove_cellData_eq_cellMove_chamberCellCopy (hG : IsCellArray s hk e G)
    (he : ∀ μ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (he' : ∀ μ, e μ (Fin.last (k μ + 1)) = -1) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    (hS' : ∀ μ, S' μ = (S μ)ᴴ) (hSS' : ∀ μ, S μ * S' μ = 1) (hN : ∀ μ, 2 ≤ m μ)
    (hJm : ∀ μ c₀, (MirrorHeight.cubicCoord m μ (hN μ) c₀).toChamberSplit.spinRefl γ * S μ =
      S μ * diagonal fun σ ↦ (ev σ : ℂ))
    (κ₀ κ : ∀ ν, Fin (2 * N ν + 2)) :
    (fun c ↦ MeasureTheory.GibbsMeasure.cellMove (fieldCellMoves hk e ev S S') κ₀ (G κ₀) κ
        (cellData c) : ConfigEven s (cubicProjHom m) r) =
      MeasureTheory.GibbsMeasure.cellMove (fun μ I J ↦ chamberCellCopy hγ hγγ μ (hN μ) (-2)
          ((L μ : ℤ) + 1) I J) (fun μ ↦ (κ₀ μ).rev)
        ((layerMirror hγ hγγ 2 (hN 2) (L 2) (κ₀ 2) * layerMirror hγ hγγ 1 (hN 1) (L 1) (κ₀ 1) *
          layerMirror hγ hγγ 0 (hN 0) (L 0) (κ₀ 0) : MulAut (ConfigEven s (cubicProjHom m) r))
            fun c ↦ G κ₀ (cellData c))
        (fun μ ↦ (κ μ).rev) := by
  have hG1 := hG.layerMove hk e ev S S' he 0 (κ₀ 0)
  have hG2 := hG1.layerMove hk e ev S S' he 1 (κ₀ 1)
  have hκ : Function.update (Function.update (Function.update κ 2 (κ₀ 2)) 1 (κ₀ 1)) 0 (κ₀ 0) =
      κ₀ := by
    funext a
    fin_cases a <;> simp [Function.update_of_ne]
  have h1 : Function.update κ 2 (κ₀ 2) 1 = κ 1 := Function.update_of_ne (by decide) _ _
  have h0 : Function.update (Function.update κ 2 (κ₀ 2)) 1 (κ₀ 1) 0 = κ 0 := by
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  have key (a b c d e f : MulAut (ConfigEven s (cubicProjHom m) r)) (h₁ : Commute b c)
      (h₂ : Commute d e) (h₃ : Commute b e) : a * b * c * d * e * f = a * c * e * (b * d * f) := by
    calc a * b * c * d * e * f = a * (b * c) * (d * e) * f := by simp only [mul_assoc]
      _ = a * c * (b * e) * d * f := by rw [h₁.eq, h₂.eq]; simp only [mul_assoc]
      _ = a * c * e * (b * d * f) := by rw [h₃.eq]; simp only [mul_assoc]
  rw [MeasureTheory.GibbsMeasure.cellMove_eq_layerMove_three,
    hG2.layerMove_cellData_eq_chamberCellCopy_layerMirror hγ hγγ (he 2) (he' 2) hev (hS' 2)
      (hSS' 2) (hN 2) (hJm 2) (κ₀ 2) κ,
    hG1.layerMove_cellData_eq_chamberCellCopy_layerMirror hγ hγγ (he 1) (he' 1) hev (hS' 1)
      (hSS' 1) (hN 1) (hJm 1) (κ₀ 1) (Function.update κ 2 (κ₀ 2)),
    hG.layerMove_cellData_eq_chamberCellCopy_layerMirror hγ hγγ (he 0) (he' 0) hev (hS' 0)
      (hSS' 0) (hN 0) (hJm 0) (κ₀ 0) (Function.update (Function.update κ 2 (κ₀ 2)) 1 (κ₀ 1))]
  simp only [hκ, h1, h0]
  refine Eq.trans ?_ (MeasureTheory.GibbsMeasure.cellMove_three
    (N := fun μ ↦ 2 * N μ + 2) _ _ _ _).symm
  have h := DFunLike.congr_fun (key (chamberCellCopy hγ hγγ 2 (hN 2) (-2) ((L 2 : ℤ) + 1)
    (κ₀ 2).rev (κ 2).rev) (layerMirror hγ hγγ 2 (hN 2) (L 2) (κ₀ 2))
    (chamberCellCopy hγ hγγ 1 (hN 1) (-2) ((L 1 : ℤ) + 1) (κ₀ 1).rev (κ 1).rev)
    (layerMirror hγ hγγ 1 (hN 1) (L 1) (κ₀ 1))
    (chamberCellCopy hγ hγγ 0 (hN 0) (-2) ((L 0 : ℤ) + 1) (κ₀ 0).rev (κ 0).rev)
    (layerMirror hγ hγγ 0 (hN 0) (L 0) (κ₀ 0))
    (commute_layerMirror_chamberCellCopy hγ hγγ (by decide) _ _ _ _ _ _ _ _)
    (commute_layerMirror_chamberCellCopy hγ hγγ (by decide) _ _ _ _ _ _ _ _)
    (commute_layerMirror_chamberCellCopy hγ hγγ (by decide) _ _ _ _ _ _ _ _))
    (fun c ↦ G κ₀ (cellData c))
  simp only [MulAut.mul_apply] at h ⊢
  exact h

/-- **The fold of a cell array is the source's fold after the mirrors of the cell**: the product
over the cells `κ` of the fold `cellMove` of `fieldCellMoves` of the cell `κ₀`, as a function of
the configuration, is the source's fold `chamberFold` (`Fold_𝕋`, QED3.tex 31a47c5 L2036–2041) of
`M g` from the cell `κ₀.rev`, `g` the cell integrand of `κ₀` and `M = M₂ M₁ M₀` the mirrors
`layerMirror` of the cell `κ₀` in its even coordinates
(`IsCellArray.cellMove_cellData_eq_cellMove_chamberCellCopy`, reindexed by `κ ↦ κ.rev`). -/
theorem IsCellArray.prod_cellMove_cellData_eq_chamberFold (hG : IsCellArray s hk e G)
    (he : ∀ μ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (he' : ∀ μ, e μ (Fin.last (k μ + 1)) = -1) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    (hS' : ∀ μ, S' μ = (S μ)ᴴ) (hSS' : ∀ μ, S μ * S' μ = 1) (hN : ∀ μ, 2 ≤ m μ)
    (hJm : ∀ μ c₀, (MirrorHeight.cubicCoord m μ (hN μ) c₀).toChamberSplit.spinRefl γ * S μ =
      S μ * diagonal fun σ ↦ (ev σ : ℂ))
    (κ₀ : ∀ ν, Fin (2 * N ν + 2)) :
    (fun c ↦ ∏ κ, MeasureTheory.GibbsMeasure.cellMove (fieldCellMoves hk e ev S S') κ₀ (G κ₀) κ
        (cellData c) : ConfigEven s (cubicProjHom m) r) =
      chamberFold hγ hγγ hN (fun _ ↦ -2) (fun μ ↦ (L μ : ℤ) + 1) (fun μ ↦ (κ₀ μ).rev)
        ((layerMirror hγ hγγ 2 (hN 2) (L 2) (κ₀ 2) * layerMirror hγ hγγ 1 (hN 1) (L 1) (κ₀ 1) *
          layerMirror hγ hγγ 0 (hN 0) (L 0) (κ₀ 0) : MulAut (ConfigEven s (cubicProjHom m) r))
            fun c ↦ G κ₀ (cellData c)) := by
  funext c
  rw [chamberFold, Finset.prod_apply]
  exact Fintype.prod_equiv (Equiv.piCongrRight fun μ ↦ Fin.revPerm) _ _ fun κ ↦
    congrFun (hG.cellMove_cellData_eq_cellMove_chamberCellCopy hγ hγγ he he' hev hS' hSS' hN hJm
      κ₀ κ) c

end SourceFoldThree

/-! ### The mirrors of the cells and the partition functions of the folds -/

section CopyNormal

open Matrix AffineSignedPerm

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s] {r : ℝ} {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
  (hγγ : ∀ ν ρ, γ ν * γ ρ + γ ρ * γ ν = if ν = ρ then 2 else 0)

/-- **A coordinate reflection conjugates a translation along its normal to the opposite one**:
`Θ_μ T_{t e_μ} Θ_μ = T_{-t e_μ}` on the even insertions of `∏ᵢ ℤ/mᵢ`. -/
theorem _root_.AffineSignedPerm.MirrorHeight.cubicCoord_reflectAut_mul_shiftAut_single
    {μ : Fin (n + 1)} (hN : 2 ≤ m μ) (c : ℤ) (t : ZMod (m μ)) :
    (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.refl.reflectAut
      (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.normal_dvd (r := r) (s := s) hγ hγγ *
        shiftAut (Pi.single (M := fun i ↦ ZMod (m i)) μ t) *
        (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.refl.reflectAut
          (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.normal_dvd hγ hγγ =
      shiftAut (Pi.single (M := fun i ↦ ZMod (m i)) μ (-t)) := by
  have hp (z : ℤ) : cubicProjHom m (Pi.single μ z) = Pi.single (M := fun i ↦ ZMod (m i)) μ z := by
    funext i
    rcases eq_or_ne i μ with rfl | hi
    · simp [cubicProjHom_apply]
    · simp [cubicProjHom_apply, Pi.single_eq_of_ne hi]
  have hR : (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.refl.signedPerm •
      (Pi.single μ ((t.val : ℕ) : ℤ) : Fin (n + 1) → ℤ) = Pi.single μ (-((t.val : ℕ) : ℤ)) := by
    funext i
    rw [SignedPerm.smul_apply, LatticeReflection.signedPerm_left,
      LatticeReflection.signedPerm_right, MirrorHeight.cubicCoord_refl_sign,
      MirrorHeight.cubicCoord_refl_dirs]
    rcases eq_or_ne i μ with rfl | hi
    · simp
    · simp [hi]
  have h := (MirrorHeight.cubicCoord m μ hN
    c).toChamberSplit.refl.reflectAut_mul_shiftAut_mul_reflectAut
      (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.normal_dvd
    (r := r) (s := s) hγ hγγ (Pi.single μ ((t.val : ℕ) : ℤ))
  rw [hR, hp, hp] at h
  simpa [ZMod.natCast_zmod_val] using h

/-- **Two coordinate reflections in one direction conjugate to a third**:
`Θ_c Θ_{c + d₁} Θ_c = Θ_{c + d₂}` when `d₁ ≡ -d₂ mod m_μ` (`Θ_c Θ_b Θ_c = Θ_{2c - b}`). -/
theorem _root_.AffineSignedPerm.MirrorHeight.cubicCoord_reflectAut_mul_reflectAut_mul_reflectAut
    {μ : Fin (n + 1)} (hN : 2 ≤ m μ) (c d₁ d₂ : ℤ)
    (hd : ((d₁ : ℤ) : ZMod (m μ)) = -((d₂ : ℤ) : ZMod (m μ))) :
    (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.refl.reflectAut
      (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.normal_dvd (r := r) (s := s) hγ hγγ *
        (MirrorHeight.cubicCoord m μ hN (c + d₁)).toChamberSplit.refl.reflectAut
          (MirrorHeight.cubicCoord m μ hN (c + d₁)).toChamberSplit.normal_dvd hγ hγγ *
        (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.refl.reflectAut
          (MirrorHeight.cubicCoord m μ hN c).toChamberSplit.normal_dvd hγ hγγ =
      (MirrorHeight.cubicCoord m μ hN (c + d₂)).toChamberSplit.refl.reflectAut
        (MirrorHeight.cubicCoord m μ hN (c + d₂)).toChamberSplit.normal_dvd hγ hγγ := by
  rw [MirrorHeight.cubicCoord_reflectAut_add hγ hγγ hN c d₁,
    MirrorHeight.cubicCoord_reflectAut_add hγ hγγ hN c d₂, ← mul_assoc,
    MirrorHeight.cubicCoord_reflectAut_mul_shiftAut_single, hd, neg_neg]

/-- **The mirror of a cell conjugates the copies from the cell** ([QED3] QED3.tex 31a47c5
L2025–2030: the mirror `x_μ = o + h (κ + 1/2)` of the cell `κ` normalises the group generated by
the wall reflections): `M_κ G^{[κ']} M_κ = G^{[κ'']}` for `κ'' ≡ 2κ - κ' mod K`, on a torus of
`K` cells of width `h` (`K` even). -/
theorem reflectAut_mul_chamberCellCopy_mul_reflectAut {μ : Fin (n + 1)} (hN : 2 ≤ m μ) (O h : ℤ)
    {K : ℕ} (hK : (K : ℤ) * h = m μ) (hKe : Even K) {κ κ' κ'' : ℕ}
    (hκ : (κ'' : ℤ) ≡ 2 * κ - κ' [ZMOD K]) :
    (MirrorHeight.cubicCoord m μ hN (O + h * (2 * (κ : ℤ) + 1))).toChamberSplit.refl.reflectAut
      (MirrorHeight.cubicCoord m μ hN (O + h * (2 * (κ : ℤ) + 1))).toChamberSplit.normal_dvd
        (r := r) (s := s) hγ hγγ * chamberCellCopy hγ hγγ μ hN O h κ κ' *
        (MirrorHeight.cubicCoord m μ hN
          (O + h * (2 * (κ : ℤ) + 1))).toChamberSplit.refl.reflectAut
            (MirrorHeight.cubicCoord m μ hN
              (O + h * (2 * (κ : ℤ) + 1))).toChamberSplit.normal_dvd
          hγ hγγ =
      chamberCellCopy hγ hγγ μ hN O h κ κ'' := by
  obtain ⟨q, hq⟩ := (Int.ModEq.dvd hκ.symm)
  obtain ⟨K', hK'⟩ := hKe
  have hpar : Even (κ + κ') ↔ Even (κ + κ'') := by
    have hq' : (κ'' : ℤ) - (2 * κ - κ') = 2 * ((K' : ℤ) * q) := by
      rw [hq, hK']
      push_cast
      ring
    generalize (K' : ℤ) * q = t at hq'
    simp only [Nat.even_iff]
    omega
  have hd : ((((κ' : ℤ) - κ) * h : ℤ) : ZMod (m μ)) =
      -((((κ'' : ℤ) - κ) * h : ℤ) : ZMod (m μ)) := by
    rw [← Int.cast_neg, ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact ⟨-q, by rw [← hK]; linear_combination (-h) * hq⟩
  have hc (κ₁ : ℕ) : O + h * ((κ : ℤ) + κ₁ + 1) =
      (O + h * (2 * (κ : ℤ) + 1)) + (((κ₁ : ℤ) - κ) * h) := by ring
  unfold chamberCellCopy
  by_cases he : Even (κ + κ')
  · rw [ite_eq_left he, ite_eq_left (hpar.1 he),
      MirrorHeight.cubicCoord_reflectAut_mul_shiftAut_single, hd, neg_neg]
  · rw [ite_eq_right he, ite_eq_right (fun h' ↦ he (hpar.2 h')), hc κ', hc κ'']
    exact MirrorHeight.cubicCoord_reflectAut_mul_reflectAut_mul_reflectAut hγ hγγ hN _ _ _ hd

/-- The value of `x + y - z` in `Fin K` is congruent to `x + y - z` modulo `K`. -/
theorem _root_.Fin.intCast_val_add_sub_modEq {K : ℕ} (x y z : Fin K) :
    (((x + y - z : Fin K) : ℕ) : ℤ) ≡ (x : ℤ) + y - z [ZMOD K] := by
  have h1 : (((x + y : Fin K) : ℕ) : ℤ) ≡ (x : ℤ) + y [ZMOD K] := by
    rw [Fin.val_add, Int.natCast_mod]
    push_cast
    exact Int.mod_modEq _ _
  have h2 : (((x + y - z : Fin K) : ℕ) : ℤ) ≡ ((K - z : ℕ) : ℤ) + ((x + y : Fin K) : ℕ)
      [ZMOD K] := by
    rw [Fin.val_sub, Int.natCast_mod]
    push_cast
    exact Int.mod_modEq _ _
  refine (h2.trans (h1.add_left _)).trans (Int.modEq_iff_dvd.2 ⟨-1, ?_⟩)
  rw [Nat.cast_sub z.isLt.le]
  ring

/-- The mirror of the cell of a layer is an involution. -/
theorem layerMirror_mul_self (μ : Fin (n + 1)) (hN : 2 ≤ m μ) (L : ℕ) {K : ℕ} (I : Fin K) :
    layerMirror (r := r) (s := s) hγ hγγ μ hN L I * layerMirror hγ hγγ μ hN L I = 1 := by
  unfold layerMirror
  split_ifs
  · exact LatticeReflection.reflectAut_mul_self _ _ hγ hγγ
  · exact mul_one 1

/-- **The mirror of the cell of a layer conjugates the copies from the cell**
(`reflectAut_mul_chamberCellCopy_mul_reflectAut`, Lean labels): for `I` even the copy from the
cell `I.rev` to `J` becomes the copy to `2 I.rev - J`, for `I` odd the mirror is the identity. -/
theorem layerMirror_mul_chamberCellCopy_mul_inv {μ : Fin (n + 1)} (hN : 2 ≤ m μ) {L N : ℕ}
    (hK : ((2 * N + 2 : ℕ) : ℤ) * ((L : ℤ) + 1) = m μ) (I J : Fin (2 * N + 2)) :
    layerMirror (r := r) (s := s) hγ hγγ μ hN L I *
        chamberCellCopy hγ hγγ μ hN (-2) ((L : ℤ) + 1) I.rev J *
        (layerMirror hγ hγγ μ hN L I)⁻¹ =
      chamberCellCopy hγ hγγ μ hN (-2) ((L : ℤ) + 1) I.rev
        ((if (I : ℕ) % 2 = 0 then I.rev + I.rev - J else J : Fin (2 * N + 2)) : ℕ) := by
  rw [inv_eq_of_mul_eq_one_right (layerMirror_mul_self hγ hγγ μ hN L I)]
  unfold layerMirror
  split_ifs with hI
  · refine reflectAut_mul_chamberCellCopy_mul_reflectAut hγ hγγ hN (-2) ((L : ℤ) + 1) hK
      ⟨N + 1, by ring⟩ ?_
    have h := Fin.intCast_val_add_sub_modEq I.rev I.rev J
    rw [← two_mul] at h
    exact h
  · rw [one_mul, mul_one]

end CopyNormal

/-- **Three commuting normalisations in a group**: if `Aᵢ Mᵢ = Mᵢ Bᵢ` and the factors of
different indices commute as needed, `A₂ A₁ A₀ (M₂ M₁ M₀) = M₂ M₁ M₀ (B₂ B₁ B₀)`. -/
theorem _root_.mul_mul_mul_mul_eq_of_mul_eq_mul {G : Type*} [Monoid G]
    (A₀ A₁ A₂ B₀ B₁ B₂ M₀ M₁ M₂ : G)
    (h₀ : A₀ * M₀ = M₀ * B₀) (h₁ : A₁ * M₁ = M₁ * B₁) (h₂ : A₂ * M₂ = M₂ * B₂)
    (c₀₂ : Commute A₀ M₂) (c₀₁ : Commute A₀ M₁) (c₁₂ : Commute A₁ M₂) (d₁₀ : Commute B₁ M₀)
    (d₂₁ : Commute B₂ M₁) (d₂₀ : Commute B₂ M₀) :
    A₂ * A₁ * A₀ * (M₂ * M₁ * M₀) = M₂ * M₁ * M₀ * (B₂ * B₁ * B₀) := by
  calc A₂ * A₁ * A₀ * (M₂ * M₁ * M₀) = A₂ * A₁ * (A₀ * M₂) * M₁ * M₀ := by
        simp only [mul_assoc]
    _ = A₂ * A₁ * M₂ * (A₀ * M₁) * M₀ := by rw [c₀₂.eq]; simp only [mul_assoc]
    _ = A₂ * A₁ * M₂ * M₁ * (A₀ * M₀) := by rw [c₀₁.eq]; simp only [mul_assoc]
    _ = A₂ * (A₁ * M₂) * M₁ * M₀ * B₀ := by rw [h₀]; simp only [mul_assoc]
    _ = A₂ * M₂ * (A₁ * M₁) * M₀ * B₀ := by rw [c₁₂.eq]; simp only [mul_assoc]
    _ = A₂ * M₂ * M₁ * (B₁ * M₀) * B₀ := by rw [h₁]; simp only [mul_assoc]
    _ = A₂ * M₂ * M₁ * M₀ * B₁ * B₀ := by rw [d₁₀.eq]; simp only [mul_assoc]
    _ = M₂ * (B₂ * M₁) * M₀ * B₁ * B₀ := by rw [h₂]; simp only [mul_assoc]
    _ = M₂ * M₁ * (B₂ * M₀) * B₁ * B₀ := by rw [d₂₁.eq]; simp only [mul_assoc]
    _ = M₂ * M₁ * M₀ * (B₂ * B₁ * B₀) := by rw [d₂₀.eq]; simp only [mul_assoc]

section CopyNormalThree

open Matrix AffineSignedPerm

variable {m : Fin 3 → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
  (hγγ : ∀ ν ρ, γ ν * γ ρ + γ ρ * γ ν = if ν = ρ then 2 else 0)

/-- **The source's fold of the mirrored cell content is the mirrored fold** (three directions,
`Fold_𝕋 (M g) = M Fold_𝕋 g` for the mirrors `M = M₂ M₁ M₀` of the cell `κ₀` in its even
coordinates; `layerMirror_mul_chamberCellCopy_mul_inv`, `commute_layerMirror_chamberCellCopy`,
reindexed by the mirror of the labels). -/
theorem chamberFold_layerMirror {N L : Fin 3 → ℕ} (hN : ∀ μ, 2 ≤ m μ)
    (hK : ∀ μ, ((2 * N μ + 2 : ℕ) : ℤ) * ((L μ : ℤ) + 1) = m μ) (κ₀ : ∀ ν, Fin (2 * N ν + 2))
    (g : ConfigEven s (cubicProjHom m) r) :
    chamberFold hγ hγγ hN (fun _ ↦ -2) (fun μ ↦ (L μ : ℤ) + 1) (fun μ ↦ (κ₀ μ).rev)
        ((layerMirror hγ hγγ 2 (hN 2) (L 2) (κ₀ 2) * layerMirror hγ hγγ 1 (hN 1) (L 1) (κ₀ 1) *
          layerMirror hγ hγγ 0 (hN 0) (L 0) (κ₀ 0) : MulAut (ConfigEven s (cubicProjHom m) r)) g) =
      (layerMirror hγ hγγ 2 (hN 2) (L 2) (κ₀ 2) * layerMirror hγ hγγ 1 (hN 1) (L 1) (κ₀ 1) *
          layerMirror hγ hγγ 0 (hN 0) (L 0) (κ₀ 0) : MulAut (ConfigEven s (cubicProjHom m) r))
        (chamberFold hγ hγγ hN (fun _ ↦ -2) (fun μ ↦ (L μ : ℤ) + 1) (fun μ ↦ (κ₀ μ).rev) g) := by
  let Mi : Fin 3 → MulAut (ConfigEven s (cubicProjHom m) r) :=
    fun μ ↦ layerMirror hγ hγγ μ (hN μ) (L μ) (κ₀ μ)
  let C : (μ : Fin 3) → Fin (2 * N μ + 2) → MulAut (ConfigEven s (cubicProjHom m) r) :=
    fun μ J ↦ chamberCellCopy hγ hγγ μ (hN μ) (-2) ((L μ : ℤ) + 1) (κ₀ μ).rev J
  let σ : (μ : Fin 3) → Fin (2 * N μ + 2) → Fin (2 * N μ + 2) :=
    fun μ J ↦ if (κ₀ μ : ℕ) % 2 = 0 then (κ₀ μ).rev + (κ₀ μ).rev - J else J
  have hσσ (μ : Fin 3) (J : Fin (2 * N μ + 2)) : σ μ (σ μ J) = J := by
    simp only [σ]
    split_ifs
    · exact sub_sub_cancel _ _
    · rfl
  let σe : (∀ μ, Fin (2 * N μ + 2)) ≃ (∀ μ, Fin (2 * N μ + 2)) :=
    Equiv.piCongrRight fun μ ↦ ⟨σ μ, σ μ, hσσ μ, hσσ μ⟩
  have hA (μ : Fin 3) (J : Fin (2 * N μ + 2)) : C μ J * Mi μ = Mi μ * C μ (σ μ J) := by
    have h := layerMirror_mul_chamberCellCopy_mul_inv (r := r) hγ hγγ (hN μ) (hK μ) (κ₀ μ)
      (σ μ J)
    rw [show (if (κ₀ μ : ℕ) % 2 = 0 then (κ₀ μ).rev + (κ₀ μ).rev - σ μ J else σ μ J) = J from
      hσσ μ J] at h
    change Mi μ * C μ (σ μ J) * (Mi μ)⁻¹ = C μ J at h
    rw [← h, inv_mul_cancel_right]
  have hc (μ ν : Fin 3) (hνμ : ν ≠ μ) (J : Fin (2 * N μ + 2)) : Commute (C μ J) (Mi ν) :=
    (commute_layerMirror_chamberCellCopy hγ hγγ hνμ (hN ν) (hN μ) _ _ _ _ _ _).symm
  have hX (κ' : ∀ μ, Fin (2 * N μ + 2)) :
      C 2 (κ' 2) * C 1 (κ' 1) * C 0 (κ' 0) * (Mi 2 * Mi 1 * Mi 0) =
        Mi 2 * Mi 1 * Mi 0 * (C 2 (σ 2 (κ' 2)) * C 1 (σ 1 (κ' 1)) * C 0 (σ 0 (κ' 0))) :=
    mul_mul_mul_mul_eq_of_mul_eq_mul _ _ _ _ _ _ _ _ _ (hA 0 _) (hA 1 _) (hA 2 _)
      (hc 0 2 (by decide) _) (hc 0 1 (by decide) _)
      (hc 1 2 (by decide) _) (hc 1 0 (by decide) _) (hc 2 1 (by decide) _) (hc 2 0 (by decide) _)
  unfold chamberFold
  rw [map_prod]
  refine Fintype.prod_equiv σe _ _ fun κ' ↦ ?_
  refine (MeasureTheory.GibbsMeasure.cellMove_three (N := fun μ ↦ 2 * N μ + 2) _ _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg _ (MeasureTheory.GibbsMeasure.cellMove_three
    (N := fun μ ↦ 2 * N μ + 2) _ _ _ _).symm)
  have h := DFunLike.congr_fun (hX κ') g
  simp only [MulAut.mul_apply] at h
  exact h

end CopyNormalThree

section CellGauge

variable {k K L M : ℕ} {e : Fin (k + 2) ≃ ZMod M}

/-- **The interior times of a thick slab, as residues**: for a decreasing enumeration `e` of
`ℤ/M` with `e (k + 1) = -1`, an interior time of the thick slab `J` is `(L + 1) J.rev + q`,
`q < L` (the integers strictly between the walls `-1 + (L + 1) J.rev` and
`-1 + (L + 1) (J.rev + 1)`; converse of `intCast_mem_thickInterior`). -/
theorem exists_eq_natCast_of_mem_thickInterior [NeZero M] (hk : k + 2 = (K + 2) * (L + 1))
    (he : ∀ i, e (finRotate (k + 2) i) + 1 = e i) (he' : e (Fin.last (k + 1)) = -1)
    {J : Fin (K + 2)} {x : ZMod M} (hx : x ∈ thickInterior hk e J) :
    ∃ q < L, (L + 1) * (J.rev : ℕ) + q < M ∧ x = (((L + 1) * (J.rev : ℕ) + q : ℕ) : ZMod M) := by
  obtain ⟨p, hp, rfl⟩ := hx
  have hM : k + 2 = M := by simpa using Fintype.card_congr e
  have hpL : (p : ℕ) < L := by
    have := p.isLt
    have : (p : ℕ) ≠ L := fun h ↦ hp (Fin.ext (by simpa using h))
    omega
  have hJ : (J.rev : ℕ) + J = K + 1 := by rw [Fin.val_rev]; have := J.isLt; omega
  have hAB : (L + 1) * (J.rev : ℕ) + (L + 1) * J = (L + 1) * (K + 1) := by
    rw [← mul_add, hJ]
  have hC : (K + 2) * (L + 1) = (L + 1) * (K + 1) + (L + 1) := by ring
  have hsum : (L + 1) * (J.rev : ℕ) + (L - 1 - p) + ((p : ℕ) + (L + 1) * J) = k := by omega
  refine ⟨L - 1 - p, by omega, by omega, ?_⟩
  have h0 := apply_eq_apply_zero_sub he (Fin.last (k + 1))
  rw [he', Fin.val_last] at h0
  push_cast at h0
  have h0' : e 0 = ((k : ℕ) : ZMod M) := by linear_combination -h0
  rw [apply_eq_apply_zero_sub he, val_thickSlab, h0', ← hsum]
  push_cast
  ring

/-- **The translation gauge of a step along `e_μ`**: `translateGauge m 1 (A e_μ)` is `-1` exactly
on the sites with `x_μ < A` (values in `[0, m_μ)`). -/
theorem translateGauge_single {n : ℕ} {m : Fin (n + 1) → ℕ} (μ : Fin (n + 1)) (A : ZMod (m μ))
    (x : ∀ i, ZMod (m i)) :
    translateGauge m 1 (Pi.single μ A) x = if (x μ).val < A.val then -1 else 1 := by
  rw [translateGauge, Finset.prod_eq_single μ (fun ν _ hν ↦ ?_)
    (fun h ↦ absurd (Finset.mem_univ μ) h)]
  · simp only [Pi.single_eq_same, Pi.one_apply, one_mul]
    split_ifs <;> simp
  · simp [Pi.single_eq_of_ne hν]

/-- **A threshold one below a multiple of the width does not split an interior**: if
`(L + 1) ∣ A + 1`, two interior times of one thick slab are both below `A` or both not. -/
theorem val_lt_iff_val_lt_of_mem_thickInterior [NeZero M] (hk : k + 2 = (K + 2) * (L + 1))
    (he : ∀ i, e (finRotate (k + 2) i) + 1 = e i) (he' : e (Fin.last (k + 1)) = -1)
    {J : Fin (K + 2)} {x x' : ZMod M} (hx : x ∈ thickInterior hk e J)
    (hx' : x' ∈ thickInterior hk e J) {A : ℕ} (hA : L + 1 ∣ A + 1) : x.val < A ↔ x'.val < A := by
  obtain ⟨q, hq, hqM, rfl⟩ := exists_eq_natCast_of_mem_thickInterior hk he he' hx
  obtain ⟨q', hq', hqM', rfl⟩ := exists_eq_natCast_of_mem_thickInterior hk he he' hx'
  rw [ZMod.val_natCast_of_lt hqM, ZMod.val_natCast_of_lt hqM']
  obtain ⟨d, hd⟩ := hA
  have H : (L + 1) * (J.rev : ℕ) < (L + 1) * d → (L + 1) * (J.rev : ℕ) + (L + 1) ≤ (L + 1) * d :=
    fun h ↦ by
      have := Nat.lt_of_mul_lt_mul_left h
      calc (L + 1) * (J.rev : ℕ) + (L + 1) = (L + 1) * ((J.rev : ℕ) + 1) := by ring
        _ ≤ (L + 1) * d := Nat.mul_le_mul_left _ this
  generalize (L + 1) * (J.rev : ℕ) = P at H ⊢
  generalize (L + 1) * d = Q at H hd
  omega

end CellGauge

section CellReflection

open Matrix AffineSignedPerm

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s] {r : ℝ} {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
  (hγγ : ∀ ν ρ, γ ν * γ ρ + γ ρ * γ ν = if ν = ρ then 2 else 0)
  [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s)]

include hγ hγγ in
/-- **A coordinate reflection at the antiperiodic background** ([QED3]
`eq:reg-reflected-functional`, QED3.tex 31a47c5 L1164–1167, with the moved seam): on `∏ᵢ ℤ/mᵢ`
with the background `cubicBackground m 1`, the reflection in `x_μ = c₀/2` gives
`Z[Θ G] = conj Z[g · G]`, `g = translateGauge m 1 ((c₀ + 1) e_μ)` the gauge carrying the seam
`x_μ = -1 → 0` to its reflection (`ChamberSplit.chamberFunctional_reflectFun`,
`reflectLinkField_cubicCoord_cubicBackground`, `cubicBackground_translate`). -/
theorem _root_.AffineSignedPerm.MirrorHeight.chamberFunctional_cubicBackground_reflectFun
    {μ : Fin (n + 1)} (hN : 2 ≤ m μ) (c₀ : ℤ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (hr : 0 < r)
    (G : ConfigEven s (cubicProjHom m) r) :
    chamberFunctional (cubicProjHom m) γ w ρ M (cubicBackground m 1) r
        (fun c ↦ ((MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.refl.reflectFun
          (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.normal γ G c :
          ExteriorAlgebra ℂ _)) =
      starRingEnd ℂ (chamberFunctional (cubicProjHom m) γ w ρ M (cubicBackground m 1) r
        fun c ↦ (gaugeAut s (cubicProjHom m) r (translateGauge m 1
          (Pi.single μ ((c₀ + 1 : ℤ) : ZMod (m μ)))) G c : ExteriorAlgebra ℂ _)) := by
  have hb : reflectLinkField (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.refl
      (cubicBackground m 1) = cubicBackground m 1 * gaugeLinkField (cubicProjHom m)
        (translateGauge m 1 (Pi.single μ ((c₀ + 1 : ℤ) : ZMod (m μ)))) := by
    rw [show (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.refl =
      (LatticeReflection.cubicCoord m μ c₀).congrSteps (cubicProjHom_steps m) from
        SplitReflection.congrSteps_toLatticeReflection _ _,
      reflectLinkField_cubicCoord_cubicBackground, cubicBackground_translate m 1
        (cubicProjHom_single m)]
  have h := (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.chamberFunctional_reflectFun hγ hγγ
    w ρ M (reflectLinkField (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.refl
      (cubicBackground m 1)) hr G
  rwa [reflectLinkField_reflectLinkField, hb, chamberFunctional_gaugeAut] at h

variable {k N L : Fin (n + 1) → ℕ} (hk : ∀ μ, k μ + 2 = (2 * N μ + 2) * (L μ + 1))
  (e : ∀ μ, Fin (k μ + 2) ≃ ZMod (m μ))

include hγ hγγ hk e in
/-- **A cell-adapted coordinate reflection conjugates the chamber functional of a product of
insertions local in its direction**: for a mirror `x_μ = c₀/2` with `c₀ ≡ -2 mod (L_μ + 1)` (a
wall or the mid-plane of a cell of the thick slabs of `μ`) and insertions `F_i` whose fields lie
at sites with `x_μ` in one thick interior each, `Z[Θ ∏ᵢ F_i] = conj Z[∏ᵢ F_i]` at the
antiperiodic background (the gauge of the moved seam is a constant sign on each `F_i`,
`val_lt_iff_val_lt_of_mem_thickInterior`, `map_gaugeSubst_eq_self_of_mem_even`). -/
theorem chamberFunctional_cubicBackground_reflectFun_prod
    (he : ∀ μ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (he' : ∀ μ, e μ (Fin.last (k μ + 1)) = -1) {μ : Fin (n + 1)} (hN : 2 ≤ m μ) {c₀ : ℤ}
    (hc₀ : ((L μ : ℤ) + 1) ∣ c₀ + 2) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (hr : 0 < r) {ι : Type*}
    [Fintype ι] (F : ι → ConfigEven s (cubicProjHom m) r) (J : ι → Fin (2 * N μ + 2))
    (U : ι → Set ((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))))
    (hF : ∀ i c, (F i c : ExteriorAlgebra ℂ _) ∈ supportAlg ℂ (siteComps (s := s) (U i)))
    (hU : ∀ i, ∀ y ∈ U i, y.1 μ ∈ thickInterior (hk μ) (e μ) (J i)) :
    chamberFunctional (cubicProjHom m) γ w ρ M (cubicBackground m 1) r
        (fun c ↦ ((MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.refl.reflectFun
          (MirrorHeight.cubicCoord m μ hN c₀).toChamberSplit.normal γ (∏ i, F i) c :
          ExteriorAlgebra ℂ _)) =
      starRingEnd ℂ (chamberFunctional (cubicProjHom m) γ w ρ M (cubicBackground m 1) r
        fun c ↦ ((∏ i, F i) c : ExteriorAlgebra ℂ _)) := by
  rw [MirrorHeight.chamberFunctional_cubicBackground_reflectFun hγ hγγ hN c₀ w ρ M hr, map_prod]
  set g := translateGauge m 1 (Pi.single μ ((c₀ + 1 : ℤ) : ZMod (m μ))) with hg
  have hM : k μ + 2 = m μ := by simpa using Fintype.card_congr (e μ)
  have hA : L μ + 1 ∣ (((c₀ + 1 : ℤ) : ZMod (m μ))).val + 1 := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_add, Nat.cast_add, Nat.cast_one, ZMod.val_intCast,
      Int.emod_def]
    have hm : ((L μ : ℤ) + 1) ∣ (m μ : ℤ) :=
      ⟨2 * N μ + 2, by rw [← hM, hk μ]; push_cast; ring⟩
    have := dvd_sub hc₀ (dvd_mul_of_dvd_left hm ((c₀ + 1) / (m μ : ℤ)))
    convert this using 1
    ring
  have hsq (x : ∀ i, ZMod (m i)) : (g x)⁻¹ * (g x)⁻¹ = 1 := by
    rw [hg, translateGauge_single]
    split_ifs <;> simp
  have hfix : ∏ i, gaugeAut s (cubicProjHom m) r g (F i) = ∏ i, F i := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    funext c
    apply Subtype.ext
    rw [gaugeAut_apply]
    by_cases hne : (U i).Nonempty
    · obtain ⟨y₀, hy₀⟩ := hne
      refine map_gaugeSubst_eq_self_of_mem_even (ε := (g y₀.1)⁻¹) (hsq _) (fun a ha ↦ ?_)
        (hF i c) (F i c).2
      congr 1
      rw [hg, translateGauge_single, translateGauge_single]
      exact if_congr (val_lt_iff_val_lt_of_mem_thickInterior (hk μ) (he μ) (he' μ)
        (hU i _ ha) (hU i _ hy₀) hA) rfl rfl
    · refine map_gaugeSubst_eq_self_of_mem_even (ε := 1) (mul_one 1) (fun a ha ↦ ?_)
        (hF i c) (F i c).2
      exact absurd ⟨a.1, ha⟩ hne
  rw [hfix]

end CellReflection

section CellMirrorFold

open Matrix AffineSignedPerm

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s] {r : ℝ} {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
  (hγγ : ∀ ν ρ, γ ν * γ ρ + γ ρ * γ ν = if ν = ρ then 2 else 0)
  {k N L : Fin (n + 1) → ℕ} (hk : ∀ μ, k μ + 2 = (2 * N μ + 2) * (L μ + 1))
  (e : ∀ μ, Fin (k μ + 2) ≃ ZMod (m μ))

/-- **The mirror of a layer keeps the other coordinates of the fields**: if `F` has its fields
at sites with `x_ν` in the thick interior `κ ν` for `ν ∈ D`, then `layerMirror μ I F` has its
fields at such sites for `ν ∈ D \ {μ}` (`LatticeReflection.grassmannReflect_mem_supportAlg`). -/
theorem layerMirror_mem_supportAlg {μ : Fin (n + 1)} (hN : 2 ≤ m μ) (I : Fin (2 * N μ + 2))
    (κ : ∀ ν, Fin (2 * N ν + 2)) (D : Finset (Fin (n + 1)))
    {F : ConfigEven s (cubicProjHom m) r}
    (hF : ∀ c, (F c : ExteriorAlgebra ℂ _) ∈ supportAlg ℂ (siteComps (s := s)
      {y : (∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1)) |
        ∀ ν ∈ D, y.1 ν ∈ thickInterior (hk ν) (e ν) (κ ν)}))
    (c : AbelianGauge.Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1) :
    (layerMirror hγ hγγ μ hN (L μ) I F c : ExteriorAlgebra ℂ _) ∈ supportAlg ℂ (siteComps (s := s)
      {y : (∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1)) |
        ∀ ν ∈ D.erase μ, y.1 ν ∈ thickInterior (hk ν) (e ν) (κ ν)}) := by
  unfold layerMirror
  split_ifs
  · rw [LatticeReflection.reflectAut_apply]
    refine supportAlg_mono ?_ (LatticeReflection.grassmannReflect_mem_supportAlg _ _ γ (hF _))
    intro a ha ν hν
    have h := ha ν (Finset.mem_of_mem_erase hν)
    rwa [chamberReflect_fst, MirrorHeight.cubicCoord_refl_toFun,
      Function.update_of_ne (Finset.ne_of_mem_erase hν)] at h
  · rw [MulAut.one_apply]
    refine supportAlg_mono ?_ (hF c)
    intro a ha ν hν
    exact ha ν (Finset.mem_of_mem_erase hν)

variable [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s)]

include hk e in
/-- **The mirror of a layer conjugates the chamber functional of a product local in its
direction, or fixes it** (`chamberFunctional_cubicBackground_reflectFun_prod` for `I` even, the
identity for `I` odd). -/
theorem chamberFunctional_layerMirror_prod
    (he : ∀ μ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (he' : ∀ μ, e μ (Fin.last (k μ + 1)) = -1) {μ : Fin (n + 1)} (hN : 2 ≤ m μ)
    (I : Fin (2 * N μ + 2)) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (hr : 0 < r)
    (F : (∀ ν, Fin (2 * N ν + 2)) → ConfigEven s (cubicProjHom m) r) (D : Finset (Fin (n + 1)))
    (hμ : μ ∈ D)
    (hF : ∀ κ c, (F κ c : ExteriorAlgebra ℂ _) ∈ supportAlg ℂ (siteComps (s := s)
      {y : (∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1)) |
        ∀ ν ∈ D, y.1 ν ∈ thickInterior (hk ν) (e ν) (κ ν)})) :
    chamberFunctional (cubicProjHom m) γ w ρ M (cubicBackground m 1) r
        (fun c ↦ ((∏ κ, F κ) c : ExteriorAlgebra ℂ _)) =
      chamberFunctional (cubicProjHom m) γ w ρ M (cubicBackground m 1) r
        (fun c ↦ (layerMirror hγ hγγ μ hN (L μ) I (∏ κ, F κ) c : ExteriorAlgebra ℂ _)) ∨
    chamberFunctional (cubicProjHom m) γ w ρ M (cubicBackground m 1) r
        (fun c ↦ ((∏ κ, F κ) c : ExteriorAlgebra ℂ _)) =
      starRingEnd ℂ (chamberFunctional (cubicProjHom m) γ w ρ M (cubicBackground m 1) r
        (fun c ↦ (layerMirror hγ hγγ μ hN (L μ) I (∏ κ, F κ) c : ExteriorAlgebra ℂ _))) := by
  unfold layerMirror
  split_ifs
  · right
    rw [LatticeReflection.reflectAut_apply, chamberFunctional_cubicBackground_reflectFun_prod hγ hγγ
      hk e
      he he' hN ⟨2 * ((I.rev : ℕ) : ℤ) + 1, by ring⟩ w ρ M hr F (fun κ ↦ κ μ) _ hF
      (fun κ y hy ↦ hy μ hμ), Complex.conj_conj]
  · left
    rfl

end CellMirrorFold

section CellMirrorFoldThree

open Matrix AffineSignedPerm
open scoped ComplexOrder

variable {m : Fin 3 → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
  (hγγ : ∀ ν ρ, γ ν * γ ρ + γ ρ * γ ν = if ν = ρ then 2 else 0)
  {k N L : Fin 3 → ℕ} (hk : ∀ μ, k μ + 2 = (2 * N μ + 2) * (L μ + 1))
  (e : ∀ μ, Fin (k μ + 2) ≃ ZMod (m μ)) (ev : s → ℝ) (S S' : Fin 3 → Matrix s s ℂ)
  [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin 3)) × s)]
  {G : (∀ ν, Fin (2 * N ν + 2)) → CubicData m r → CubicEven m s}

/-- **The fold of a cell array has the partition function of the source's fold** ([QED3]
`eq:slab-chessboard-norm`, QED3.tex 31a47c5 L2036–2044): for a cell array `G` on `∏ᵢ ℤ/mᵢ` with
the antiperiodic background, `Z_𝕋[Fold G_{κ₀}]` of the fold `cellMove` of `fieldCellMoves` is
`Z_𝕋[Fold_𝕋 g]` of the source's fold `chamberFold` of the cell integrand `g` of `κ₀`
(`IsCellArray.prod_cellMove_cellData_eq_chamberFold`, `chamberFold_layerMirror`: the two differ
by the mirrors `M` of the cell `κ₀`; `chamberFunctional_layerMirror_prod`: each mirror conjugates
the partition function; `cellFieldFunctional_cellMove_nonneg`: it is real). -/
theorem IsCellArray.cellFieldFunctional_cellMove_eq_chamberFold (hG : IsCellArray s hk e G)
    (hr : 0 < r) (he : ∀ μ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (he' : ∀ μ, e μ (Fin.last (k μ + 1)) = -1) (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ))
    (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1) {w : Fin 4 → ℝ} (hw0 : 0 ≤ w 0) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (M : ℝ) (hS' : ∀ μ, S' μ = (S μ)ᴴ) (hSS' : ∀ μ, S μ * S' μ = 1)
    (hS : ∀ μ v, S μ * spinMatrix γ v * S' μ = spinMatrix γ ((sliceIsometry m μ).signedPerm • v))
    (hN : ∀ μ, 2 ≤ m μ)
    (hJm : ∀ μ c₀, (MirrorHeight.cubicCoord m μ (hN μ) c₀).toChamberSplit.spinRefl γ * S μ =
      S μ * diagonal fun σ ↦ (ev σ : ℂ))
    (κ₀ : ∀ ν, Fin (2 * N ν + 2)) :
    cellFieldFunctional s γ w ρ M r
        (MeasureTheory.GibbsMeasure.cellMove (fieldCellMoves hk e ev S S') κ₀ (G κ₀)) =
      chamberFunctional (cubicProjHom m) γ w ρ M (cubicBackground m 1) r
        (fun c ↦ (chamberFold hγ hγγ hN (fun _ ↦ -2) (fun μ ↦ (L μ : ℤ) + 1)
          (fun μ ↦ (κ₀ μ).rev) (fun c ↦ G κ₀ (cellData c)) c : ExteriorAlgebra ℂ _)) := by
  have hK (μ : Fin 3) : ((2 * N μ + 2 : ℕ) : ℤ) * ((L μ : ℤ) + 1) = m μ := by
    have hM : k μ + 2 = m μ := by simpa using Fintype.card_congr (e μ)
    rw [← hM, hk μ]
    push_cast
    ring
  let LF : (∀ ν, Fin (2 * N ν + 2)) → ConfigEven s (cubicProjHom m) r := fun κ c ↦
    MeasureTheory.GibbsMeasure.cellMove (fieldCellMoves hk e ev S S') κ₀ (G κ₀) κ (cellData c)
  have hLF (κ : ∀ ν, Fin (2 * N ν + 2)) c : (LF κ c : ExteriorAlgebra ℂ _) ∈
      supportAlg ℂ (siteComps (s := s) {y : (∀ i, ZMod (m i)) × SignedPerm (Fin 3) |
        ∀ ν ∈ (Finset.univ : Finset (Fin 3)), y.1 ν ∈ thickInterior (hk ν) (e ν) (κ ν)}) := by
    have h := (((hG.layerMove hk e ev S S' he 0 (κ₀ 0)).layerMove hk e ev S S' he 1
      (κ₀ 1)).layerMove hk e ev S S' he 2 (κ₀ 2)).mem_cellAlg κ (cellData c)
    rw [← MeasureTheory.GibbsMeasure.cellMove_eq_layerMove_three] at h
    refine supportAlg_mono ?_ h
    intro a ha ν _
    exact ha ν
  have hYL : (∏ κ, LF κ) = (layerMirror hγ hγγ 2 (hN 2) (L 2) (κ₀ 2) *
      layerMirror hγ hγγ 1 (hN 1) (L 1) (κ₀ 1) * layerMirror hγ hγγ 0 (hN 0) (L 0) (κ₀ 0) :
        MulAut (ConfigEven s (cubicProjHom m) r)) (chamberFold hγ hγγ hN (fun _ ↦ -2)
          (fun μ ↦ (L μ : ℤ) + 1) (fun μ ↦ (κ₀ μ).rev) (fun c ↦ G κ₀ (cellData c))) := by
    rw [← chamberFold_layerMirror hγ hγγ hN hK,
      ← hG.prod_cellMove_cellData_eq_chamberFold hγ hγγ he he' hev hS' hSS' hN hJm κ₀]
    funext c
    exact Finset.prod_apply _ _ _
  have h0 : 0 ≤ cellFieldFunctional s γ w ρ M r
      (MeasureTheory.GibbsMeasure.cellMove (fieldCellMoves hk e ev S S') κ₀ (G κ₀)) :=
    cellFieldFunctional_cellMove_nonneg hk e ev S S' hr he he' hγ hγγ hγ0 hev hw0 hρ M hSS' hS hG κ₀
  have hZ : cellFieldFunctional s γ w ρ M r
      (MeasureTheory.GibbsMeasure.cellMove (fieldCellMoves hk e ev S S') κ₀ (G κ₀)) =
      chamberFunctional (cubicProjHom m) γ w ρ M (cubicBackground m 1) r
        (fun c ↦ ((∏ κ, LF κ) c : ExteriorAlgebra ℂ _)) := by
    unfold cellFieldFunctional
    congr 1
    funext c
    rw [Finset.prod_apply]
    rfl
  have hor (a b c : ℂ) (h₁ : a = b ∨ a = starRingEnd ℂ b) (h₂ : b = c ∨ b = starRingEnd ℂ c) :
      a = c ∨ a = starRingEnd ℂ c := by
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp
  have h2 := chamberFunctional_layerMirror_prod hγ hγγ hk e he he' (hN 2) (κ₀ 2) w ρ M hr LF
    Finset.univ (Finset.mem_univ _) hLF
  rw [map_prod] at h2
  have h1 := chamberFunctional_layerMirror_prod hγ hγγ hk e he he' (hN 1) (κ₀ 1) w ρ M hr
    (fun κ ↦ layerMirror hγ hγγ 2 (hN 2) (L 2) (κ₀ 2) (LF κ)) (Finset.univ.erase 2) (by decide)
    (fun κ ↦ layerMirror_mem_supportAlg hγ hγγ hk e (hN 2) (κ₀ 2) κ _ (hLF κ))
  rw [map_prod] at h1
  have h0' := chamberFunctional_layerMirror_prod hγ hγγ hk e he he' (hN 0) (κ₀ 0) w ρ M hr
    (fun κ ↦ layerMirror hγ hγγ 1 (hN 1) (L 1) (κ₀ 1)
      (layerMirror hγ hγγ 2 (hN 2) (L 2) (κ₀ 2) (LF κ))) ((Finset.univ.erase 2).erase 1)
    (by decide) (fun κ ↦ layerMirror_mem_supportAlg hγ hγγ hk e (hN 1) (κ₀ 1) κ _
      (layerMirror_mem_supportAlg hγ hγγ hk e (hN 2) (κ₀ 2) κ _ (hLF κ)))
  have hfold : layerMirror hγ hγγ 0 (hN 0) (L 0) (κ₀ 0) (∏ κ, layerMirror hγ hγγ 1 (hN 1) (L 1)
      (κ₀ 1) (layerMirror hγ hγγ 2 (hN 2) (L 2) (κ₀ 2) (LF κ))) = chamberFold hγ hγγ hN
        (fun _ ↦ -2) (fun μ ↦ (L μ : ℤ) + 1) (fun μ ↦ (κ₀ μ).rev)
          (fun c ↦ G κ₀ (cellData c)) := by
    rw [← map_prod, ← map_prod, hYL]
    simp only [← MulAut.mul_apply]
    rw [show layerMirror hγ hγγ 0 (hN 0) (L 0) (κ₀ 0) * (layerMirror hγ hγγ 1 (hN 1) (L 1) (κ₀ 1) *
        (layerMirror hγ hγγ 2 (hN 2) (L 2) (κ₀ 2) * (layerMirror hγ hγγ 2 (hN 2) (L 2) (κ₀ 2) *
          layerMirror hγ hγγ 1 (hN 1) (L 1) (κ₀ 1) * layerMirror hγ hγγ 0 (hN 0) (L 0) (κ₀ 0)))) =
            (1 : MulAut (ConfigEven s (cubicProjHom m) r)) by
      simp only [mul_assoc]
      rw [← mul_assoc (layerMirror hγ hγγ 2 (hN 2) (L 2) (κ₀ 2)), layerMirror_mul_self, one_mul,
        ← mul_assoc (layerMirror hγ hγγ 1 (hN 1) (L 1) (κ₀ 1)), layerMirror_mul_self, one_mul,
        layerMirror_mul_self], MulAut.one_apply]
  rw [hfold] at h0'
  rcases hor _ _ _ (hor _ _ _ h2 h1) h0' with h | h
  · rw [hZ, h]
  · have hc : starRingEnd ℂ (cellFieldFunctional s γ w ρ M r
        (MeasureTheory.GibbsMeasure.cellMove (fieldCellMoves hk e ev S S') κ₀ (G κ₀))) =
        cellFieldFunctional s γ w ρ M r
          (MeasureTheory.GibbsMeasure.cellMove (fieldCellMoves hk e ev S S') κ₀ (G κ₀)) :=
      Complex.conj_eq_iff_im.2 (Complex.nonneg_iff.1 h0).2.symm
    rw [← hc, hZ, h, Complex.conj_conj]

end CellMirrorFoldThree

/-! ### Translates of the folds and the walls of the thick slabs -/

section FoldShift

open Matrix AffineSignedPerm

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s] {r : ℝ} {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
  (hγγ : ∀ ν ρ, γ ν * γ ρ + γ ρ * γ ν = if ν = ρ then 2 else 0)

/-- **The copies of a translated cell content are the translated copies of the moved cells**:
`G^{[κ']}` of the cells of doubled offset `O` of `T_{-t e_μ} g` is
`T_{-t e_μ}` of `g^{[κ']}` for the
cells of doubled offset `O + 2t` (`cubicCoord_reflectAut_add`,
`cubicCoord_reflectAut_mul_shiftAut_single`). -/
theorem chamberCellCopy_mul_shiftAut {μ : Fin (n + 1)} (hN : 2 ≤ m μ) (O h t : ℤ) (κ κ' : ℕ) :
    chamberCellCopy (r := r) (s := s) hγ hγγ μ hN O h κ κ' *
        shiftAut (Pi.single (M := fun i ↦ ZMod (m i)) μ ((-t : ℤ) : ZMod (m μ))) =
      shiftAut (Pi.single (M := fun i ↦ ZMod (m i)) μ ((-t : ℤ) : ZMod (m μ))) *
        chamberCellCopy hγ hγγ μ hN (O + 2 * t) h κ κ' := by
  unfold chamberCellCopy
  split_ifs
  · rw [shiftAut_mul, shiftAut_mul]
    exact congrArg shiftAut (add_comm _ _)
  · have hc : O + 2 * t + h * ((κ : ℤ) + κ' + 1) = (O + h * ((κ : ℤ) + κ' + 1)) + 2 * t := by
      ring
    have hR := MirrorHeight.cubicCoord_reflectAut_mul_shiftAut_single (r := r) (s := s) hγ hγγ hN
      (O + h * ((κ : ℤ) + κ' + 1)) ((-t : ℤ) : ZMod (m μ))
    have hs : Pi.single (M := fun i ↦ ZMod (m i)) μ ((-t : ℤ) : ZMod (m μ)) +
        Pi.single μ ((2 * t : ℤ) : ZMod (m μ)) = Pi.single μ (-((-t : ℤ) : ZMod (m μ))) := by
      rw [← Pi.single_add]
      congr 1
      push_cast
      ring
    have key (R T T' : MulAut (ConfigEven s (cubicProjHom m) r)) (hRR : R * R = 1)
        (h : R * T * R = T') : R * T = T' * R := by
      rw [← h, mul_assoc, hRR, mul_one]
    rw [hc, MirrorHeight.cubicCoord_reflectAut_add hγ hγγ hN (O + h * ((κ : ℤ) + κ' + 1))
      (2 * t), ← mul_assoc, shiftAut_mul, hs]
    exact key _ _ _ (LatticeReflection.reflectAut_mul_self _ _ hγ hγγ) hR

end FoldShift

section FoldShiftThree

open Matrix AffineSignedPerm

variable {m : Fin 3 → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
  (hγγ : ∀ ν ρ, γ ν * γ ρ + γ ρ * γ ν = if ν = ρ then 2 else 0)

/-- **The source's fold of a translate along `e₀`**: `Fold_𝕋 (T_{-t e₀} g)` for the cells of
doubled offsets `O` is `T_{-t e₀}` of `Fold_𝕋 g` for the cells of doubled offsets `O + 2t e₀`
(`chamberCellCopy_mul_shiftAut`; the copies of the other directions commute with the translation,
`cubicCoord_reflectAut_mul_shiftAut_comm`). -/
theorem chamberFold_shiftAut (hN : ∀ μ, 2 ≤ m μ) (O h : Fin 3 → ℤ) {K : Fin 3 → ℕ}
    (κ : ∀ μ, Fin (K μ)) (t : ℤ) (g : ConfigEven s (cubicProjHom m) r) :
    chamberFold hγ hγγ hN O h κ
        (shiftAut (Pi.single (M := fun i ↦ ZMod (m i)) 0 ((-t : ℤ) : ZMod (m 0))) g) =
      shiftAut (Pi.single (M := fun i ↦ ZMod (m i)) 0 ((-t : ℤ) : ZMod (m 0)))
        (chamberFold hγ hγγ hN (Function.update O 0 (O 0 + 2 * t)) h κ g) := by
  have hT (ν : Fin 3) (hν : ν ≠ 0) (I J : ℕ) :
      chamberCellCopy (r := r) (s := s) hγ hγγ ν (hN ν) (O ν) (h ν) I J *
          shiftAut (Pi.single (M := fun i ↦ ZMod (m i)) 0 ((-t : ℤ) : ZMod (m 0))) =
        shiftAut (Pi.single (M := fun i ↦ ZMod (m i)) 0 ((-t : ℤ) : ZMod (m 0))) *
          chamberCellCopy hγ hγγ ν (hN ν) (O ν) (h ν) I J := by
    unfold chamberCellCopy
    split_ifs
    · rw [shiftAut_mul, shiftAut_mul]
      exact congrArg shiftAut (add_comm _ _)
    · exact MirrorHeight.cubicCoord_reflectAut_mul_shiftAut_comm hγ hγγ (hN ν) _
        (Pi.single_eq_of_ne hν _)
  have h0 := chamberCellCopy_mul_shiftAut (r := r) (s := s) hγ hγγ (hN 0) (O 0) (h 0) t
  unfold chamberFold
  rw [map_prod]
  refine Finset.prod_congr rfl fun κ' _ ↦ ?_
  refine (MeasureTheory.GibbsMeasure.cellMove_three _ _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg _ (MeasureTheory.GibbsMeasure.cellMove_three _ _ _ _).symm)
  simp only [Function.update_self, Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide),
    Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide)]
  have e0 := DFunLike.congr_fun (h0 (κ 0) (κ' 0)) g
  have e1 := fun x ↦ DFunLike.congr_fun (hT 1 (by decide) (κ 1) (κ' 1)) x
  have e2 := fun x ↦ DFunLike.congr_fun (hT 2 (by decide) (κ 2) (κ' 2)) x
  simp only [MulAut.mul_apply] at e0 e1 e2
  rw [e0, e1, e2]

end FoldShiftThree

section OffWall

variable {k K L M : ℕ} {e : Fin (k + 2) ≃ ZMod M}

/-- **The interior times of a thick slab avoid the walls** `-1 + (L + 1) d`. -/
theorem ne_intCast_of_mem_thickInterior [NeZero M] (hk : k + 2 = (K + 2) * (L + 1))
    (he : ∀ i, e (finRotate (k + 2) i) + 1 = e i) (he' : e (Fin.last (k + 1)) = -1)
    {J : Fin (K + 2)} {x : ZMod M} (hx : x ∈ thickInterior hk e J) (d : ℤ) :
    x ≠ ((-1 + ((L : ℤ) + 1) * d : ℤ) : ZMod M) := by
  intro hxd
  obtain ⟨q, hq, -, rfl⟩ := exists_eq_natCast_of_mem_thickInterior hk he he' hx
  have hM : k + 2 = M := by simpa using Fintype.card_congr e
  have h1 : (((((L + 1) * (J.rev : ℕ) + q : ℕ) : ℤ)) : ZMod M) =
      ((-1 + ((L : ℤ) + 1) * d : ℤ) : ZMod M) := by
    rw [Int.cast_natCast]
    exact hxd
  obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  rw [← hM, hk] at hz
  push_cast at hz
  have hw : -1 - (q : ℤ) = ((L : ℤ) + 1) * ((K + 2) * z - d + (J.rev : ℕ)) := by
    linear_combination hz
  generalize (K + 2 : ℤ) * z - d + (J.rev : ℕ) = w at hw
  have hq' : (q : ℤ) < L := by exact_mod_cast hq
  rcases le_or_gt 0 w with h | h
  · nlinarith
  · nlinarith

end OffWall

section MirrorOffWall

open Matrix AffineSignedPerm

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s] {r : ℝ} {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
  (hγγ : ∀ ν ρ, γ ν * γ ρ + γ ρ * γ ν = if ν = ρ then 2 else 0)
  {k N L : Fin (n + 1) → ℕ} (hk : ∀ μ, k μ + 2 = (2 * N μ + 2) * (L μ + 1))
  (e : ∀ μ, Fin (k μ + 2) ≃ ZMod (m μ))

/-- **The mirror of a layer keeps a condition on another coordinate of the fields.** -/
theorem layerMirror_mem_supportAlg_of_ne {μ ν : Fin (n + 1)} (hνμ : ν ≠ μ) (hN : 2 ≤ m μ)
    (L₁ : ℕ) {K : ℕ} (I : Fin K) (P : ZMod (m ν) → Prop) {F : ConfigEven s (cubicProjHom m) r}
    (hF : ∀ c, (F c : ExteriorAlgebra ℂ _) ∈ supportAlg ℂ (siteComps (s := s)
      {y : (∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1)) | P (y.1 ν)}))
    (c : AbelianGauge.Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1) :
    (layerMirror hγ hγγ μ hN L₁ I F c : ExteriorAlgebra ℂ _) ∈ supportAlg ℂ (siteComps (s := s)
      {y : (∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1)) | P (y.1 ν)}) := by
  unfold layerMirror
  split_ifs
  · rw [LatticeReflection.reflectAut_apply]
    refine supportAlg_mono ?_ (LatticeReflection.grassmannReflect_mem_supportAlg _ _ γ (hF _))
    intro a ha
    have h : P ((chamberReflect _ a.1).1 ν) := ha
    rwa [chamberReflect_fst, MirrorHeight.cubicCoord_refl_toFun, Function.update_of_ne hνμ] at h
  · rw [MulAut.one_apply]
    exact hF c

include hk e in
/-- **The mirror of a layer carries the fields of an interior of its direction off the walls**:
the mirror of the cell `I.rev` maps a thick interior of `μ` onto a set avoiding `x_μ = -1`
(`ne_intCast_of_mem_thickInterior`). -/
theorem layerMirror_mem_supportAlg_ne_neg_one
    (he : ∀ μ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (he' : ∀ μ, e μ (Fin.last (k μ + 1)) = -1) {μ : Fin (n + 1)} (hN : 2 ≤ m μ)
    (I J : Fin (2 * N μ + 2)) {F : ConfigEven s (cubicProjHom m) r}
    (hF : ∀ c, (F c : ExteriorAlgebra ℂ _) ∈ supportAlg ℂ (siteComps (s := s)
      {y : (∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1)) | y.1 μ ∈ thickInterior (hk μ) (e μ) J}))
    (c : AbelianGauge.Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1) :
    (layerMirror hγ hγγ μ hN (L μ) I F c : ExteriorAlgebra ℂ _) ∈ supportAlg ℂ (siteComps (s := s)
      {y : (∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1)) | y.1 μ ≠ -1}) := by
  unfold layerMirror
  split_ifs
  · rw [LatticeReflection.reflectAut_apply]
    refine supportAlg_mono ?_ (LatticeReflection.grassmannReflect_mem_supportAlg _ _ γ (hF _))
    intro a ha hneg
    have h : (chamberReflect _ a.1).1 μ ∈ thickInterior (hk μ) (e μ) J := ha
    rw [chamberReflect_fst, MirrorHeight.cubicCoord_refl_toFun, Function.update_self, hneg] at h
    refine ne_intCast_of_mem_thickInterior (hk μ) (he μ) (he' μ) h (2 * ((I.rev : ℕ) : ℤ) + 1) ?_
    push_cast
    ring
  · rw [MulAut.one_apply]
    refine supportAlg_mono ?_ (hF c)
    intro a ha hneg
    refine ne_intCast_of_mem_thickInterior (hk μ) (he μ) (he' μ) ha 0 ?_
    rw [hneg]
    simp

end MirrorOffWall

/-! ### The folds of the cell arrays at the offsets `(0, -1, -1)` -/

section CellFoldOffset

open Matrix AffineSignedPerm
open scoped ComplexOrder

variable {m : Fin 3 → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
  (hγγ : ∀ ν ρ, γ ν * γ ρ + γ ρ * γ ν = if ν = ρ then 2 else 0)
  {k N L : Fin 3 → ℕ} (hk : ∀ μ, k μ + 2 = (2 * N μ + 2) * (L μ + 1))
  (e : ∀ μ, Fin (k μ + 2) ≃ ZMod (m μ)) (ev : s → ℝ) (S S' : Fin 3 → Matrix s s ℂ)
  [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin 3)) × s)]
  {G : (∀ ν, Fin (2 * N ν + 2)) → CubicData m r → CubicEven m s}

/-- **The fold of a cell array is the source's fold at the offsets `(0, -1, -1)`** ([QED3]
`eq:slab-chessboard-norm`, QED3.tex 31a47c5 L2036–2044): if the cell integrand of `κ₀` is the
translate by `-e₀` of an even insertion `g` (as for the cell arrays of
`exists_isCellArray_offset_axis`), then `Z_𝕋[Fold G_{κ₀}]` of the fold through `fieldCellMoves` is
`Z_𝕋[Fold_𝕋 g]` for the cells `o' + (L + 1) κ < x < o' + (L + 1) (κ + 1)`, `o' = (0, -1, -1)`
(`IsCellArray.cellFieldFunctional_cellMove_eq_chamberFold`, `chamberFold_shiftAut`; the
translation by `-e₀` keeps the partition function, the fields of the fold avoiding the seam plane
`x₀ = -1`, `chamberFunctional_shiftAut_single_eq`). -/
theorem IsCellArray.cellFieldFunctional_cellMove_eq_chamberFold_offset (hG : IsCellArray s hk e G)
    (hr : 0 < r) (he : ∀ μ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (he' : ∀ μ, e μ (Fin.last (k μ + 1)) = -1) (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ))
    (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1) {w : Fin 4 → ℝ} (hw0 : 0 ≤ w 0) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (M : ℝ) (hS' : ∀ μ, S' μ = (S μ)ᴴ) (hSS' : ∀ μ, S μ * S' μ = 1)
    (hS : ∀ μ v, S μ * spinMatrix γ v * S' μ = spinMatrix γ ((sliceIsometry m μ).signedPerm • v))
    (hN : ∀ μ, 2 ≤ m μ)
    (hJm : ∀ μ c₀, (MirrorHeight.cubicCoord m μ (hN μ) c₀).toChamberSplit.spinRefl γ * S μ =
      S μ * diagonal fun σ ↦ (ev σ : ℂ))
    (κ₀ : ∀ ν, Fin (2 * N ν + 2)) (g : ConfigEven s (cubicProjHom m) r)
    (hg : ∀ c, (G κ₀ (cellData c) : ExteriorAlgebra ℂ (CubicGen m s → ℂ)) =
      (shiftAut (Pi.single (M := fun i ↦ ZMod (m i)) 0 ((-1 : ℤ) : ZMod (m 0))) g c :
        ExteriorAlgebra ℂ (CubicGen m s → ℂ))) :
    cellFieldFunctional s γ w ρ M r
        (MeasureTheory.GibbsMeasure.cellMove (fieldCellMoves hk e ev S S') κ₀ (G κ₀)) =
      chamberFunctional (cubicProjHom m) γ w ρ M (cubicBackground m 1) r
        (fun c ↦ (chamberFold hγ hγγ hN (2 * ![0, -1, -1]) (fun μ ↦ (L μ : ℤ) + 1)
          (fun μ ↦ (κ₀ μ).rev) g c : ExteriorAlgebra ℂ _)) := by
  have hK (μ : Fin 3) : ((2 * N μ + 2 : ℕ) : ℤ) * ((L μ : ℤ) + 1) = m μ := by
    have hM : k μ + 2 = m μ := by simpa using Fintype.card_congr (e μ)
    rw [← hM, hk μ]
    push_cast
    ring
  have hgf : (fun c ↦ G κ₀ (cellData c)) =
      shiftAut (Pi.single (M := fun i ↦ ZMod (m i)) 0 ((-1 : ℤ) : ZMod (m 0))) g :=
    funext fun c ↦ Subtype.ext (hg c)
  have ho : Function.update (fun _ : Fin 3 ↦ (-2 : ℤ)) 0
      ((fun _ : Fin 3 ↦ (-2 : ℤ)) 0 + 2 * 1) = 2 * ![0, -1, -1] := by
    funext i
    fin_cases i <;> rfl
  have hX := chamberFold_shiftAut (r := r) hγ hγγ hN (fun _ ↦ -2) (fun μ ↦ (L μ : ℤ) + 1)
    (fun μ ↦ (κ₀ μ).rev) 1 g
  rw [ho] at hX
  let LF : (∀ ν, Fin (2 * N ν + 2)) → ConfigEven s (cubicProjHom m) r := fun κ c ↦
    MeasureTheory.GibbsMeasure.cellMove (fieldCellMoves hk e ev S S') κ₀ (G κ₀) κ (cellData c)
  have hLF (κ : ∀ ν, Fin (2 * N ν + 2)) c : (LF κ c : ExteriorAlgebra ℂ _) ∈
      supportAlg ℂ (siteComps (s := s) {y : (∀ i, ZMod (m i)) × SignedPerm (Fin 3) |
        y.1 0 ∈ thickInterior (hk 0) (e 0) (κ 0)}) := by
    have h := (((hG.layerMove hk e ev S S' he 0 (κ₀ 0)).layerMove hk e ev S S' he 1
      (κ₀ 1)).layerMove hk e ev S S' he 2 (κ₀ 2)).mem_cellAlg κ (cellData c)
    rw [← MeasureTheory.GibbsMeasure.cellMove_eq_layerMove_three] at h
    refine supportAlg_mono ?_ h
    intro a ha
    exact ha 0
  have hYL : (∏ κ, LF κ) = (layerMirror hγ hγγ 2 (hN 2) (L 2) (κ₀ 2) *
      layerMirror hγ hγγ 1 (hN 1) (L 1) (κ₀ 1) * layerMirror hγ hγγ 0 (hN 0) (L 0) (κ₀ 0) :
        MulAut (ConfigEven s (cubicProjHom m) r)) (chamberFold hγ hγγ hN (fun _ ↦ -2)
          (fun μ ↦ (L μ : ℤ) + 1) (fun μ ↦ (κ₀ μ).rev) (fun c ↦ G κ₀ (cellData c))) := by
    rw [← chamberFold_layerMirror hγ hγγ hN hK,
      ← hG.prod_cellMove_cellData_eq_chamberFold hγ hγγ he he' hev hS' hSS' hN hJm κ₀]
    funext c
    exact Finset.prod_apply _ _ _
  have hinv (μ : Fin 3) (y : ConfigEven s (cubicProjHom m) r) :
      layerMirror hγ hγγ μ (hN μ) (L μ) (κ₀ μ)
        (layerMirror hγ hγγ μ (hN μ) (L μ) (κ₀ μ) y) = y := by
    have h := DFunLike.congr_fun (layerMirror_mul_self (r := r) hγ hγγ μ (hN μ) (L μ) (κ₀ μ)) y
    rwa [MulAut.mul_apply, MulAut.one_apply] at h
  have hXL : chamberFold hγ hγγ hN (fun _ ↦ -2) (fun μ ↦ (L μ : ℤ) + 1) (fun μ ↦ (κ₀ μ).rev)
      (fun c ↦ G κ₀ (cellData c)) = layerMirror hγ hγγ 0 (hN 0) (L 0) (κ₀ 0)
        (layerMirror hγ hγγ 1 (hN 1) (L 1) (κ₀ 1)
          (layerMirror hγ hγγ 2 (hN 2) (L 2) (κ₀ 2) (∏ κ, LF κ))) := by
    rw [hYL]
    simp only [MulAut.mul_apply, hinv]
  have hsupp (c : AbelianGauge.Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1) :
      (shiftAut (Pi.single (M := fun i ↦ ZMod (m i)) 0 ((-1 : ℤ) : ZMod (m 0)))
        (chamberFold hγ hγγ hN (2 * ![0, -1, -1]) (fun μ ↦ (L μ : ℤ) + 1)
          (fun μ ↦ (κ₀ μ).rev) g) c :
          ExteriorAlgebra ℂ (CubicGen m s → ℂ)) ∈ supportAlg ℂ (siteComps (s := s)
            {y : (∀ i, ZMod (m i)) × SignedPerm (Fin 3) | y.1 0 ≠ -1}) := by
    rw [← hX, ← hgf, hXL, map_prod, map_prod, map_prod, Finset.prod_apply]
    refine coe_prod_mem _ _ fun κ _ ↦ ?_
    refine layerMirror_mem_supportAlg_ne_neg_one hγ hγγ hk e he he' (hN 0) (κ₀ 0) (κ 0) ?_ c
    intro c'
    refine layerMirror_mem_supportAlg_of_ne hγ hγγ (by decide) (hN 1) (L 1) (κ₀ 1)
      (· ∈ thickInterior (hk 0) (e 0) (κ 0)) ?_ c'
    intro c''
    exact layerMirror_mem_supportAlg_of_ne hγ hγγ (by decide) (hN 2) (L 2) (κ₀ 2)
      (· ∈ thickInterior (hk 0) (e 0) (κ 0)) (hLF κ) c''
  have hT : shiftAut (p := cubicProjHom m) (r := r) (s := s) (Pi.single 0 1) *
      shiftAut (Pi.single (M := fun i ↦ ZMod (m i)) 0 ((-1 : ℤ) : ZMod (m 0))) = 1 := by
    rw [shiftAut_mul, ← Pi.single_add, show (1 : ZMod (m 0)) + ((-1 : ℤ) : ZMod (m 0)) = 0 by simp,
      Pi.single_zero, shiftAut_zero]
  rw [hG.cellFieldFunctional_cellMove_eq_chamberFold hγ hγγ hk e ev S S' hr he he' hγ0 hev hw0 hρ
    M hS' hSS' hS hN hJm κ₀, hgf, hX,
    ← chamberFunctional_shiftAut_single_eq γ w ρ M hr 0 (fun y hy ↦ hy) hsupp]
  congr 1
  funext c
  rw [← MulAut.mul_apply, hT, MulAut.one_apply]

end CellFoldOffset

/-! ### The root form of a chessboard estimate with nonnegative folds -/

section Coordinate

open scoped ComplexOrder in
/-- **The root form of a chessboard estimate with nonnegative folds** (`‖G‖_𝕋 =
Z_𝕋[Fold_𝕋 G]^{1/N}` of [QED3, eq:slab-chessboard-norm], QED3.tex 31a47c5 L2036–2041): if
`‖x‖^N ≤ ∏ᵢ ‖yᵢ‖` with `0 ≤ yᵢ` and `N = |ι| > 0`, then `‖x‖ ≤ ∏ᵢ (Re yᵢ)^{1/N}`
(`norm_div_le_prod_rpow_of_pow_le_prod` at `z = 1`). -/
theorem norm_le_prod_re_rpow_of_pow_le_prod {ι : Type*} [Fintype ι] {N : ℕ}
    (hN : Fintype.card ι = N) (hN0 : 0 < N) {x : ℂ} {y : ι → ℂ} (hy : ∀ i, 0 ≤ y i)
    (h : ‖x‖ ^ N ≤ ∏ i, ‖y i‖) : ‖x‖ ≤ ∏ i, (y i).re ^ (1 / (N : ℝ)) := by
  subst hN
  have h' := MeasureTheory.GibbsMeasure.norm_div_le_prod_rpow_of_pow_le_prod h hN0 one_pos
  simp only [div_one] at h'
  refine h'.trans (le_of_eq (Finset.prod_congr rfl fun i _ ↦ ?_))
  rw [← Complex.re_eq_norm.2 (hy i)]

open scoped ComplexOrder in
/-- **The root form in `ℂ`**: a bound `t ≤ ∏ᵢ (Re yᵢ)^{1/N}` by nonnegative `yᵢ` is the bound
`t ≤ ∏ᵢ yᵢ^{1/N}` in `ℂ` (`Complex.ofReal_cpow`). -/
theorem ofReal_le_prod_cpow_of_le_prod_re_rpow {ι : Type*} [Fintype ι] {N : ℕ} {t : ℝ}
    {y : ι → ℂ} (hy : ∀ i, 0 ≤ y i) (h : t ≤ ∏ i, (y i).re ^ (1 / (N : ℝ))) :
    (t : ℂ) ≤ ∏ i, y i ^ (1 / (N : ℂ)) := by
  refine (Complex.real_le_real.2 h).trans_eq ?_
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  obtain ⟨h0, him⟩ := Complex.nonneg_iff.1 (hy i)
  rw [Complex.ofReal_cpow h0]
  congr 1
  · exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact him)
  · rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]

open scoped ComplexOrder in
/-- **The root form of a chessboard estimate with nonnegative folds, in `ℂ`**: if
`‖x‖^N ≤ ∏ᵢ ‖yᵢ‖` with `0 ≤ yᵢ` and `N = |ι| > 0`, then `‖x‖ ≤ ∏ᵢ yᵢ^{1/N}` in `ℂ`
(`norm_le_prod_re_rpow_of_pow_le_prod`, `ofReal_le_prod_cpow_of_le_prod_re_rpow`). -/
theorem ofReal_norm_le_prod_cpow_of_pow_le_prod {ι : Type*} [Fintype ι] {N : ℕ}
    (hN : Fintype.card ι = N) (hN0 : 0 < N) {x : ℂ} {y : ι → ℂ} (hy : ∀ i, 0 ≤ y i)
    (h : ‖x‖ ^ N ≤ ∏ i, ‖y i‖) : ((‖x‖ : ℝ) : ℂ) ≤ ∏ i, y i ^ (1 / (N : ℂ)) :=
  ofReal_le_prod_cpow_of_le_prod_re_rpow hy (norm_le_prod_re_rpow_of_pow_le_prod hN hN0 hy h)

end Coordinate

/-! ### The folded partition functions of the coordinate cells are nonnegative -/

/-- The sides `(2N_μ + 2)(L₀ + 1)` of a torus carrying the cells are at least `2`. -/
theorem two_le_of_eq_mul_succ {ι : Type*} {m N : ι → ℕ} {L₀ : ℕ}
    (hm : ∀ μ, m μ = (2 * N μ + 2) * (L₀ + 1)) (μ : ι) : 2 ≤ m μ := by
  rw [hm μ]
  calc 2 ≤ 2 * N μ + 2 := by omega
    _ ≤ (2 * N μ + 2) * (L₀ + 1) := Nat.le_mul_of_pos_right _ (by omega)

section FoldNonnegCoord

open AffineSignedPerm LatticeGauge
open scoped ComplexOrder

/-- **The folded partition functions of the coordinate cells are nonnegative** ([QED3,
eq:slab-chessboard-norm], QED3.tex 31a47c5 L2042–2044: "Its defining partition function is
nonnegative, by the first identity of eq:slab-fold-holder applied to one layer of the folded
array"; scope: the rectangular torus `C(m₀, m₁, m₂)` at the antiperiodic background, sides
`m_μ = (2N_μ + 2) h`, `h = L₀ + 1`, the open cells `o'_μ + h κ_μ < x_μ < o'_μ + h (κ_μ + 1)` of
eq:slab-cells L2020–2023 at the offsets `o' = (0, -1, -1)`, labels reversed): for
`G = F κ ∈ 𝒜(Q_κ)` read on the torus by `quotRead`, `0 ≤ Z_C[Fold_C G]`. The source's fold is the
fold of a cell array (`IsCellArray.cellFieldFunctional_cellMove_eq_chamberFold_offset`, with the
witnesses `exists_equiv_zmod_finRotate`, `exists_sliceSpin_frameGamma_spinRefl`,
`exists_isCellArray_offset_axis`), whose partition function is nonnegative
(`cellFieldFunctional_cellMove_nonneg`). -/
theorem chamberFunctional_chamberFold_nonneg {m : Fin 3 → ℕ} [∀ i, NeZero (m i)]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {r : ℝ} [Fact (0 < r)] {L₀ : ℕ} {N : Fin 3 → ℕ} (hm : ∀ μ, m μ = (2 * N μ + 2) * (L₀ + 1))
    {F : (∀ μ, Fin (2 * N μ + 2)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥ (realCell coordFrame
      (fun μ ↦ 2 * ![0, -1, -1] μ) (2 * ((L₀ : ℤ) + 1)) fun μ ↦ (((κ μ).rev : ℕ) : ℤ)))
    {w : Fin 4 → ℝ} (hw0 : 0 ≤ w 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    (κ : ∀ μ, Fin (2 * N μ + 2)) :
    0 ≤ chamberFunctional (cubicProjHom m) frameGamma w ρ M (cubicBackground m 1) r
      (fun u ↦ (chamberFold isHermitian_frameGamma frameGamma_mul_add (two_le_of_eq_mul_succ hm)
        (2 * ![0, -1, -1]) (fun _ ↦ (L₀ : ℤ) + 1) (fun μ ↦ (κ μ).rev)
        (fun u ↦ ⟨quotRead (cubicProjHom m) r (F κ) u, quotRead_mem_even (hF κ) _ _⟩ :
          ConfigEven (Fin 2 ⊕ Fin 2) (cubicProjHom m) r) u :
        ExteriorAlgebra ℂ (CubicGen m (Fin 2 ⊕ Fin 2) → ℂ))) := by
  have hr : 0 < r := Fact.out
  have hk (μ : Fin 3) : ((2 * N μ + 2) * (L₀ + 1) - 2) + 2 = (2 * N μ + 2) * (L₀ + 1) :=
    Nat.sub_add_cancel (le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega)))
  choose e he he' using fun μ ↦ exists_equiv_zmod_finRotate ((hk μ).trans (hm μ).symm)
  obtain ⟨P, P', -, -, hPP', hP', hPγ, hJm⟩ := exists_sliceSpin_frameGamma_spinRefl m
  obtain ⟨G, hG, hGF⟩ := exists_isCellArray_offset_axis hk he he' hr hF
  have hp : cubicProjHom m (-Pi.single 0 1) =
      Pi.single (M := fun i ↦ ZMod (m i)) 0 ((-1 : ℤ) : ZMod (m 0)) := by
    funext i
    rw [map_neg, cubicProjHom_single]
    rcases eq_or_ne i 0 with rfl | hi
    · simp only [Pi.neg_apply, Pi.single_eq_same, Int.cast_neg, Int.cast_one]
    · rw [Pi.neg_apply, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, neg_zero]
  refine (cellFieldFunctional_cellMove_nonneg hk e (Sum.elim ![(1 : ℝ), -1] ![-1, 1]) P P' hr
    he he' isHermitian_frameGamma frameGamma_mul_add frameGamma_zero
    sum_elim_frameSign_eq_one_or hw0 hρ M hPP' hPγ hG κ).trans_eq ?_
  refine hG.cellFieldFunctional_cellMove_eq_chamberFold_offset isHermitian_frameGamma
    frameGamma_mul_add hk e _ P P' hr he he' frameGamma_zero sum_elim_frameSign_eq_one_or hw0 hρ
    M hP' hPP' hPγ (two_le_of_eq_mul_succ hm) (fun μ c₀ ↦ hJm μ _ c₀) κ _ fun u ↦ ?_
  rw [← hp]
  exact hGF κ u

end FoldNonnegCoord

/-! ### The covering trivialization of the axis-gauged background of `D(a, 2a, c)` -/

section AxisCellGauge

open AffineSignedPerm LatticeGauge

/-- **The axis-gauged background of `D(a, 2a, c)` is a coboundary on the covering lattice**: on
the link `y → y + e_ν`, `τ_D · dg = (-1)^{φ(y + e_ν) - φ(y)}`, `φ(y) = E(y) + ⌊y₃/c⌋`
(`diagTorusBackground_mul_gaugeLinkField_mk`, `axisCoordSeam_mk_eq_zpow`). In this realization of
`χ` the generator of a torus site reads as the source's generator `ψ(y)` of a lift `y` with
`φ(y)` even (QED3.tex 31a47c5 L783–786, `ψ(x + g) = χ(g) ψ(x)`; `chamberFunctional_gaugeAut`). -/
theorem diagTorusBackground_mul_gaugeLinkField_mk_eq_zpow {a c : ℕ} [NeZero a] [NeZero c]
    (y : Fin 3 → ℤ) (ν : Fin 3) :
    (diagTorusBackground a (2 * a) c 1 1 1 *
        gaugeLinkField (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
          (diagTorusAxisGauge a c))
      (linkEquiv ((y : (Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)), ν)) =
      (-1) ^ ((axisTwistExp a (y + Pi.single ν 1) + (y + Pi.single ν 1 : Fin 3 → ℤ) 2 / (c : ℤ)) -
        (axisTwistExp a y + y 2 / (c : ℤ))) := by
  rw [diagTorusBackground_mul_gaugeLinkField_mk, axisCoordSeam_mk_eq_zpow, ← zpow_add]
  congr 1
  ring

end AxisCellGauge

/-! ### Realizations of a boundary character adapted to the insertions -/

section AdaptedGauge

open AffineSignedPerm

/-- **Two realizations of a boundary character adapted to the insertions give one functional**:
if the gauge `g` is a sign, constant on the fermion sites of each admissible insertion `Gᵢ`, then
`Z_{τ · dg}[∏ᵢ Gᵢ] = Z_τ[∏ᵢ Gᵢ]` for the insertions read on the torus by `quotRead`
(`chamberFunctional_gaugeAut`, `map_gaugeSubst_eq_self_of_mem_even`). The source's functional of
`∏ᵢ Gᵢ` (QED3.tex 31a47c5 L783–797) is therefore the same in every realization of the character
whose covering trivialization is constant on the sites of each `Gᵢ`. -/
theorem chamberFunctional_mul_gaugeLinkField_prod_quotRead {n : ℕ} {X : Type*} [AddCommGroup X]
    [DecidableEq X] [Fintype X] {s : Type*} [DecidableEq s] [Fintype s]
    [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]
    [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (g : X → Circle) {r : ℝ}
    {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {ι : Type*} [Fintype ι] {U : ι → Set (Fin (n + 1) → ℝ)}
    {F : ι → (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : ∀ i, F i ∈ admissible s r Γ (U i))
    (hg : ∀ i, ∃ ε : Circle, ε * ε = 1 ∧ ∀ x ∈ boxSites (s := s) (U i), g (p x.1.1) = ε) :
    chamberFunctional p γ w ρ M (τ * gaugeLinkField p g) r
        (fun u ↦ ((∏ i, ⟨quotRead p r (F i) u, quotRead_mem_even (hF i) p u⟩ :
          CliffordAlgebra.even (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ
            Fin 2 → ℂ))) : ExteriorAlgebra ℂ _)) =
      chamberFunctional p γ w ρ M τ r
        (fun u ↦ ((∏ i, ⟨quotRead p r (F i) u, quotRead_mem_even (hF i) p u⟩ :
          CliffordAlgebra.even (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ
            Fin 2 → ℂ))) : ExteriorAlgebra ℂ _)) := by
  let G : ι → ConfigEven s p r := fun i u ↦ ⟨quotRead p r (F i) u, quotRead_mem_even (hF i) p u⟩
  have hfix : ∏ i, gaugeAut s p r g (G i) = ∏ i, G i := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    funext u
    apply Subtype.ext
    rw [gaugeAut_apply]
    obtain ⟨ε, hε, hgε⟩ := hg i
    refine map_gaugeSubst_eq_self_of_mem_even (ε := ε⁻¹)
      (A := {a | ∃ x ∈ boxSites (s := s) (U i), ((p x.1.1, x.1.2), x.2) = a}) ?_ ?_ ?_
      (quotRead_mem_even (hF i) p u)
    · rw [← mul_inv, hε, inv_one]
    · rintro _ ⟨x, hx, rfl⟩
      exact congrArg (·⁻¹) (hgε x hx)
    · change quotRead p r (F i) u ∈ _
      rw [quotRead_apply]
      refine apply_mem_supportAlg_of_mem_admissible (hF i) (coverQuot p) (fun q hq ↦ ?_) _
      rw [coverQuot, ExteriorAlgebra.map_apply_ι]
      refine ExteriorAlgebra.ι_mem_supportAlg
        (ExteriorAlgebra.mem_supportSpan.2 fun q' hq' ↦ ?_)
      simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        LinearEquiv.coe_coe, Finsupp.linearEquivFunOnFinite_apply]
      refine Finsupp.single_apply_eq_zero.2 fun h ↦ absurd ?_ hq'
      subst h
      exact ⟨_, hq, rfl⟩
  have key := chamberFunctional_gaugeAut (γ := γ) w ρ M τ g (∏ i, G i)
  rw [map_prod, hfix] at key
  simpa only [Finset.prod_apply] using key

/-- **The insertions of the cover read on a quotient after a translation**, as even functions of
the configurations: `ι_p(τ_v F) = T_{p v} ι_p F` (`quotRead_obsTranslate`). -/
theorem mk_quotRead_obsTranslate {n : ℕ} {X : Type*} [AddCommGroup X] [Fintype X] {s : Type*}
    [Fintype s]
    [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] {r : ℝ} (hr : r ≠ 0)
    {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {U : Set (Fin (n + 1) → ℝ)}
    {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : F ∈ admissible s r Γ U)
    (p : (Fin (n + 1) → ℤ) →+ X) (v : Fin (n + 1) → ℤ) :
    (fun u ↦ ⟨quotRead p r (obsTranslate v F) u,
      quotRead_mem_even (obsTranslate_mem_admissible hF v) p u⟩ : ConfigEven s p r) =
      shiftAut (p v) (fun u ↦ ⟨quotRead p r F u, quotRead_mem_even hF p u⟩) :=
  funext fun u ↦ Subtype.ext (quotRead_obsTranslate hr hF p v u)

/-- **Translation covariance of the functional of the insertions of the cover**
(`chamberFunctional_shiftAut`, `mk_quotRead_obsTranslate`):
`Z_τ[∏ᵢ ι_p(τ_v Fᵢ)] = Z_{τ_{p v}^* τ}[∏ᵢ ι_p Fᵢ]`. -/
theorem chamberFunctional_prod_quotRead_obsTranslate {n : ℕ} {X : Type*} [AddCommGroup X]
    [DecidableEq X] [Fintype X] {s : Type*} [DecidableEq s] [Fintype s]
    [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]
    [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) {r : ℝ} (hr : 0 < r)
    {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {ι : Type*} [Fintype ι] {U : ι → Set (Fin (n + 1) → ℝ)}
    {F : ι → (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : ∀ i, F i ∈ admissible s r Γ (U i))
    (v : Fin (n + 1) → ℤ) :
    chamberFunctional p γ w ρ M τ r
        (fun u ↦ ((∏ i, ⟨quotRead p r (obsTranslate v (F i)) u,
          quotRead_mem_even (obsTranslate_mem_admissible (hF i) v) p u⟩ :
          CliffordAlgebra.even (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ
            Fin 2 → ℂ))) : ExteriorAlgebra ℂ _)) =
      chamberFunctional p γ w ρ M (pullbackLinkField
        (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) (p v)) τ) r
        (fun u ↦ ((∏ i, ⟨quotRead p r (F i) u, quotRead_mem_even (hF i) p u⟩ :
          CliffordAlgebra.even (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ
            Fin 2 → ℂ))) : ExteriorAlgebra ℂ _)) := by
  let G : ι → ConfigEven s p r := fun i u ↦ ⟨quotRead p r (F i) u, quotRead_mem_even (hF i) p u⟩
  have hG : (∏ i, (fun u ↦ ⟨quotRead p r (obsTranslate v (F i)) u,
      quotRead_mem_even (obsTranslate_mem_admissible (hF i) v) p u⟩ : ConfigEven s p r)) =
        shiftAut (p v) (∏ i, G i) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ mk_quotRead_obsTranslate hr.ne' (hF i) p v
  have key := chamberFunctional_shiftAut γ w ρ M τ hr (p v) (∏ i, G i)
  rw [← hG] at key
  simpa only [Finset.prod_apply] using key

end AdaptedGauge

/-! ### The translates of the axis-gauged background of `D(a, 2a, c)` -/

section CoordinateOffset

open AffineSignedPerm LatticeGauge
open scoped ComplexOrder

/-- **The translate of the axis-gauged background is the coboundary of the translated sign**: on
the link `y → y + e_ν`, `τ_v^*(τ_D · dg) = (-1)^{φ(y + v + e_ν) - φ(y + v)}`,
`φ(y) = E(y) + ⌊y₃/c⌋` (`diagTorusBackground_mul_gaugeLinkField_mk_eq_zpow`): its covering
trivialization is `φ(· + v)`. -/
theorem pullbackLinkField_translate_diagTorusAxis_mk_eq_zpow {a c : ℕ} [NeZero a] [NeZero c]
    (v y : Fin 3 → ℤ) (ν : Fin 3) :
    pullbackLinkField (LatticeIsometry.translate (fun μ ↦ QuotientAddGroup.mk' (diagTorus (a : ℤ)
        ((2 * a : ℕ) : ℤ) (c : ℤ)) (Pi.single μ 1)) (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          ((2 * a : ℕ) : ℤ) (c : ℤ)) v))
        (diagTorusBackground a (2 * a) c 1 1 1 *
          gaugeLinkField (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
            (diagTorusAxisGauge a c))
      (linkEquiv ((y : (Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)), ν)) =
      (-1) ^ ((axisTwistExp a (y + v + Pi.single ν 1) +
          (y + v + Pi.single ν 1 : Fin 3 → ℤ) 2 / (c : ℤ)) -
        (axisTwistExp a (y + v) + (y + v) 2 / (c : ℤ))) := by
  rw [← diagTorusBackground_mul_gaugeLinkField_mk_eq_zpow (y + v) ν, pullbackLinkField,
    AbelianGauge.cellMap_translate, AbelianGauge.orientation_translate, zpow_one]
  rfl

end CoordinateOffset

end AbelianGauge
