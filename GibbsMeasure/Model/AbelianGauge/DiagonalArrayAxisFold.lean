/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalArrayPlusFold
public import GibbsMeasure.Model.AbelianGauge.DiagonalAxisThreeOneStepFold

/-!
# The third fold of the any-side chessboard on an array of cell observables

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:fold-any-side`, the
third fold (L4517–4523) applied to the arrays of L4534–4555: for a real character expression `O`
and affine signed permutations `g κ` carrying its exponents into the open cells of the frame
`(diagFrame, A', 2t)`, `A'₂ = 1` (the link planes `x₃ ∈ ½ + tℤ` of the chain along `x₃` from
`0`), the cell array `∏_κ e^{τ O(g_κ^* F̃)}` on `D(a, b, n)` satisfies the third fold with the
fold observables

`G'_i = ∏_{l < 2k₃} ∏_{L κ = i} e^{τ O((ρ c_{i,l} ρ⁻¹ g_κ)^* F̃)}` on `D(a, b, c)`,

where `c_{i,l} = foldChainCopy e₁ 0 t (t + 1) i l` are the copies of the fold of the rotated
torus `rot D(a, b, ·)` (coordinates `y = (x₃, x₁, x₂)`) and `ρ` is the lift to `ℤ³` of the
coordinate rotation `diagTorusRotIsometry` (`y ↦ (y₂, y₃, y₁)`).

* `AbelianGauge.periodicExtension_pullback_diagTorusRotIsometry`: the periodic extension of a
  field pulled back along the rotation is `ρ^*` of its periodic extension;
* `AbelianGauge.cellTranslate_cellProj_cellEquiv_mem_slabWindowCells_axis`: the open cells read
  in the link slabs of the rotated torus;
* `AbelianGauge.prod_exp_fieldPull_eq_prod_slabLocalIns_cylinder_axis`: the hypothesis `hYG` of
  the third fold with the cylinder placement;
* `AbelianGauge.abs_integral_photonFermionWeight_diagTorus_exp_array_axis_pow_le_prod_fold`: the
  third fold of a cell array, with its witness at the printed scale `h = 18` and the odd side
  `n = 73`.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm RandomField LatticeGauge

namespace CubicalCochain

variable {ι : Type*} [Fintype ι] {k : ℕ}

/-- **The least value of a scaled linear form on a cube**: `cellMin (a w) c = a cellMin w c` for
`a ≥ 0`. -/
theorem cellMin_mul_of_nonneg {a : ℤ} (ha : 0 ≤ a) (w : ι → ℤ) (c : CubicalCell (ι → ℤ) ι k) :
    cellMin (fun i ↦ a * w i) c = a * cellMin w c := by
  simp only [cellMin, mul_add, Finset.mul_sum, mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_min_of_nonneg _ _ ha, mul_zero]

/-- **The greatest value of a scaled linear form on a cube**: `cellMax (a w) c = a cellMax w c`
for `a ≥ 0`. -/
theorem cellMax_mul_of_nonneg {a : ℤ} (ha : 0 ≤ a) (w : ι → ℤ) (c : CubicalCell (ι → ℤ) ι k) :
    cellMax (fun i ↦ a * w i) c = a * cellMax w c := by
  simp only [cellMax, mul_add, Finset.mul_sum, mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_max_of_nonneg _ _ ha, mul_zero]

end CubicalCochain

namespace AbelianGauge

open Matrix (pauli)

/-! ### The coordinate rotation on `ℤ³` -/

/-- The signed permutation of the inverse rotation: `x ↦ (x₃, x₁, x₂)`. -/
theorem signedPerm_finRotate_one (x : Fin 3 → ℤ) :
    CubicalCochain.signedPerm (finRotate 3) 1 x = ![x 2, x 0, x 1] := by
  funext i
  fin_cases i <;>
    simp only [CubicalCochain.signedPerm_apply, Pi.one_apply, Units.val_one, one_mul] <;> rfl

/-- **The lift of the coordinate rotation to `ℤ³`**, `y ↦ (y₂, y₃, y₁)`, has the inverse
`x ↦ (x₃, x₁, x₂)`. -/
theorem ofIsometry_finRotate_symm_mul_ofIsometry_finRotate :
    ofIsometry (finRotate 3).symm 1 0 * ofIsometry (finRotate 3) 1 0 = 1 := by
  refine ext_smul (R := ℤ) fun x ↦ ?_
  rw [mul_smul, one_smul, smul_eq_isometry, smul_eq_isometry]
  simp only [dirs_ofIsometry, signs_ofIsometry, translationPart_ofIsometry, isometry_apply,
    add_zero, signedPerm_finRotate_one, signedPerm_finRotate_symm_one]
  funext i
  fin_cases i <;> rfl

/-- **The periodic extension of a field pulled back along the coordinate rotation** is the
pullback of its periodic extension by the lift `ofIsometry (finRotate 3).symm 1 0` of the rotation
to `ℤ³` (`LatticeIsometry.pullback_eq`, `fieldPull_apply`; all signs `+1`). -/
theorem periodicExtension_pullback_diagTorusRotIsometry (a b c : ℕ) {k : ℕ}
    (u : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (Fin 3) k → ℝ) :
    periodicExtension (QuotientAddGroup.mk' (diagTorusRot a b c)) k
        (pullback (diagTorusRotIsometry a b c).toFun (diagTorusRotIsometry a b c).dirs
          (diagTorusRotIsometry a b c).sign
          (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) (Pi.single μ 1))
          k u) =
      fieldPull (ofIsometry (finRotate 3).symm 1 0) k
        (periodicExtension (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) k u) := by
  funext d
  have hs : (diagTorusRotIsometry a b c).sign = fun _ ↦ 1 := rfl
  have hone : ∀ i ∈ (d.dirs : Finset (Fin 3)), ¬((1 : ℤˣ) = -1) := fun _ _ ↦ by decide
  have hone' : ∀ i ∈ (d.dirs : Finset (Fin 3)), ¬((1 : Fin 3 → ℤˣ) i = -1) :=
    fun _ _ ↦ (by decide : ¬((1 : ℤˣ) = -1))
  rw [periodicExtension_apply, LatticeIsometry.pullback_eq, fieldPull_apply,
    periodicExtension_apply, dirs_ofIsometry, signs_ofIsometry]
  refine congrArg₂ (· * ·) rfl (congrArg u (CubicalCell.ext ?_ ?_))
  · rw [LatticeIsometry.cellMap_site, hs, Finset.filter_false_of_mem hone, Finset.sum_empty,
      sub_zero]
    simp only [AffineSignedPerm.cellEquiv, cubicalCellEquiv_apply, dirs_ofIsometry,
      signs_ofIsometry, translationPart_ofIsometry, isometry_apply, add_zero]
    rw [Finset.filter_false_of_mem hone', Finset.sum_empty, sub_zero]
    rfl
  · ext1
    rw [LatticeIsometry.coe_cellMap_dirs]
    rfl

/-! ### The open cells in the link slabs of the rotated torus -/

/-- **The open cells read in the link slabs of the rotated torus** ([LP1] `prop:fold-any-side`,
L4517–4523 with `lem:one-step` L4402, the third family): in the frame `(diagFrame, A, 2t)` with
`A₂ = 1` (the link planes `x₃ ∈ ½ + tℤ`), a cell of the open cell `κ`, `κ₂ = l`, carried to the
coordinates `y = (x₃, x₁, x₂)` of the rotated torus and translated by `-l t e₁`, lies in the
window `[o, H]` of the link slab of the cylinder along `e₁` whenever `o ≤ 1` and `2t ≤ H` (its
doubled heights above the slab are in `[2, 2t]`; `mapsTo_slabCells`,
`cellTranslate_cellProj_mem_slabWindowCells`). -/
theorem cellTranslate_cellProj_cellEquiv_mem_slabWindowCells_axis {S : AddSubgroup (Fin 3 → ℤ)}
    (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
    {A : Fin 3 → ℤ} (hA : A 2 = 1) {t : ℤ} (l : ℕ) {o H : ℤ} (ho : o ≤ 1) (hH : 2 * t ≤ H)
    {κ : Fin 3 → ℤ} (hκ : κ 2 = l) {k : ℕ} {c : CubicalCell (Fin 3 → ℤ) (Fin 3) k}
    (hc : c ∈ frameCell diagFrame A (2 * t) κ k) :
    cellTranslate (-(l • axisStep (S := S) t))
        (cellProj (planeCylinderHom S) (cellEquiv (ofIsometry (finRotate 3) 1 0) k c)) ∈
      slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 o H k := by
  have hw : (fun i ↦ 2 / (axisNormal ⬝ᵥ axisNormal) * axisNormal i) =
      fun i ↦ 2 * axisNormal i := by
    funext i
    norm_num [axisNormal, dotProduct, Fin.sum_univ_three]
  have hd : dotInt axisNormal (0 : Fin 3 → ℤ) = 0 := by
    simp [dotInt]
  have hmap := mapsTo_slabCells (σ := finRotate 3) (s := 1) (v := 0) (w := axisNormal)
    (w' := diagFrame 2) (fun i ↦ by fin_cases i <;> decide) (A 2 + 2 * t * κ 2)
    (A 2 + 2 * t * (κ 2 + 1)) k
  rw [hd, mul_zero, sub_zero, sub_zero] at hmap
  have hcell : cubicalCellEquiv (isometry (finRotate 3) 1 0) (finRotate 3) 1 (unitStep (Fin 3)) k
      c = cellEquiv (ofIsometry (finRotate 3) 1 0) k c := by
    simp only [AffineSignedPerm.cellEquiv, dirs_ofIsometry, signs_ofIsometry,
      translationPart_ofIsometry]
  obtain ⟨h1, h2⟩ := hmap (hc 2)
  rw [hcell] at h1 h2
  have e1 : A 2 + 2 * t * κ 2 = 1 + 2 * ((l : ℤ) * t) := by
    rw [hA, hκ]
    ring
  have e2 : A 2 + 2 * t * (κ 2 + 1) = 1 + 2 * ((l : ℤ) * t) + 2 * t := by
    rw [hA, hκ]
    ring
  rw [e1] at h1
  rw [e2] at h2
  have hs : planeHeight hS (l • axisStep (S := S) t) = 2 * ((l : ℤ) * t) := by
    rw [map_nsmul, planeHeight_axisStep, nsmul_eq_mul]
    ring
  refine cellTranslate_cellProj_mem_slabWindowCells hS hfin _ ?_ ?_
  · rw [hw, cellMin_mul_of_nonneg (by norm_num : (0 : ℤ) ≤ 2), hs]
    generalize (l : ℤ) * t = P at *
    omega
  · rw [hw, cellMax_mul_of_nonneg (by norm_num : (0 : ℤ) ≤ 2), hs]
    generalize (l : ℤ) * t = P at *
    omega

/-- **An array of cell observables read in the link slabs of the rotated torus, with the
cylinder placement** ([LP1] `prop:fold-any-side`, L4517–4523 and L4534–4555; the hypothesis `hYG`
of the third fold, the axis twin of `prod_exp_fieldPull_eq_prod_slabLocalIns_cylinder`): let `O`
be a real character expression and `g κ` affine signed permutations carrying every cell of its
exponents into the open cell `κf κ` of the frame `(diagFrame, A', 2t)` with `A' 2 = 1` and
`κf κ 2 = L κ`. Then, read on `ℤ³/Γ` in the coordinates of the rotated torus,
`∏_κ e^{τ O((ρ⁻¹ g_κ)^* F̃)} = ∏_l slabLocalIns (∏_{L κ = l} e^{τ O((ρ⁻¹ g_κ)^* ·)})
(readSlab s_l x)` for the slabs `s_l = l t e₁` of the one-step chain from `0` (windows
`[o, H l]`, `o ≤ 1`, `2t ≤ H l` on the regular slabs), `ρ⁻¹ = ofIsometry (finRotate 3) 1 0`. -/
theorem prod_exp_fieldPull_eq_prod_slabLocalIns_cylinder_axis {S Γ : AddSubgroup (Fin 3 → ℤ)}
    (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
    (hSΓ : S ≤ Γ) (r : ℝ) {A' : Fin 3 → ℤ} (hA : A' 2 = 1) {t : ℤ} {K : ℕ}
    (g₀ : PlaneCylinder S) {o : ℤ} (ho : o ≤ 1) (H : Fin (2 * K + 2) → ℤ)
    (hH : ∀ l : Fin (2 * K + 1), 2 * t ≤ H l.castSucc) {ι' : Type*} [Fintype ι']
    (L : ι' → Fin (2 * K + 1)) (κf : ι' → Fin 3 → ℤ) (hκ : ∀ κ, κf κ 2 = (L κ : ℕ))
    (g : ι' → AffineSignedPerm (Fin 3))
    {cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)}
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ κ, ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
      cellEquiv (g κ) 2 c ∈ frameCell diagFrame A' (2 * t) (κf κ) 2) (τ : ℝ)
    (x : (CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → ℝ) ×
      (CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) (1 + 1) → ℤ)) :
    ∏ κ, Real.exp (τ * O (fieldPull (ofIsometry (finRotate 3) 1 0 * g κ) 2
        (periodicExtension (QuotientAddGroup.mk' Γ) 2
          (torusField r (fun i ↦ ((planeProj hSΓ).comp (planeCylinderHom S)) (Pi.single i 1))
            x)))) =
      ∏ l : Fin (2 * K + 2), slabLocalIns (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
        (o := o) (H := H l)
        (fun c ↦ cellTranslate (-((l : ℕ) • axisStep (S := S) t))
          (cellProj (planeCylinderHom S) c))
        (fun G ↦ ∏ κ ∈ Finset.univ.filter (fun κ ↦ (L κ).castSucc = l),
          Real.exp (τ * O (fieldPull (ofIsometry (finRotate 3) 1 0 * g κ) 2 G)))
        (readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
          (oneStepChain 0 (axisStep (S := S) t) g₀ K l.castSucc) o (H l) x) := by
  rw [← Finset.prod_fiberwise Finset.univ (fun κ ↦ (L κ).castSucc) fun κ ↦
    Real.exp (τ * O (fieldPull (ofIsometry (finRotate 3) 1 0 * g κ) 2
      (periodicExtension (QuotientAddGroup.mk' Γ) 2
        (torusField r (fun i ↦ ((planeProj hSΓ).comp (planeCylinderHom S)) (Pi.single i 1))
          x))))]
  refine Finset.prod_congr rfl fun l _ ↦ (slabLocalIns_cylinder_readSlab_self hS hfin hSΓ r
    (U := {c | ∃ κ, (L κ).castSucc = l ∧ ∃ β ∈ cO.coeff.support, ∃ c₀ ∈ β.support,
      c = cellEquiv (ofIsometry (finRotate 3) 1 0 * g κ) 2 c₀})
    (Ψ := fun G ↦ ∏ κ ∈ Finset.univ.filter (fun κ ↦ (L κ).castSucc = l),
      Real.exp (τ * O (fieldPull (ofIsometry (finRotate 3) 1 0 * g κ) 2 G))) ?_ _ _
    ((oneStepChain_castSucc _ _ _ _ l).trans (zero_add _)) (o := o) (H := H l) ?_ x).symm
  · intro G G' hG
    refine Finset.prod_congr rfl fun κ hκ ↦ congrArg (fun z ↦ Real.exp (τ * z)) ?_
    refine eq_of_lift_charMonoidHom hO fun β hβ c₀ hc₀ ↦ ?_
    rw [fieldPull_apply, fieldPull_apply,
      hG _ ⟨κ, (Finset.mem_filter.1 hκ).2, β, hβ, c₀, hc₀, rfl⟩]
  · rintro c ⟨κ, hl, β, hβ, c₀, hc₀, rfl⟩
    subst hl
    have h := cellTranslate_cellProj_cellEquiv_mem_slabWindowCells_axis hS hfin hA
      ((L κ).castSucc : ℕ) (o := o) (H := H (L κ).castSucc) ho (hH (L κ))
      (by rw [Fin.val_castSucc]; exact hκ κ) (hsupp κ β hβ c₀ hc₀)
    rwa [← cellEquiv_mul] at h

/-! ### The slab reflection of the chain along `e₁` -/

/-- **The reflection of a link slab of the chain along `e₁` is covered by a mirror reflection of
the lattice**: `[R_k v] = θ_k [v]` for `θ_k = axisSlabRefl k` (`x ↦ θ x + k e₁`) and
`R_k = mirrorReflection e₁ k` (`planeCylinderHom_mirrorReflection_smul`). -/
theorem planeCylinderHom_mirrorReflection_smul_axisSlabRefl {S : AddSubgroup (Fin 3 → ℤ)}
    (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (k : ℤ) (v : Fin 3 → ℤ) :
    planeCylinderHom S (mirrorReflection axisNormal axisNormal_dvd_two k • v) =
      (axisSlabRefl hS k).toFun (planeCylinderHom S v) := by
  have haxis : (axisNormal : Fin 3 → ℤ) = Pi.single 0 1 := by
    funext i
    fin_cases i <;> rfl
  rw [planeCylinderHom_mirrorReflection_smul axisNormal_dvd_two hS k v, planeSlabRefl,
    axisSlabRefl, LatticeReflection.translate_toFun, LatticeReflection.translate_toFun]
  congr 1
  rw [← map_zsmul]
  exact congrArg (planeCylinderHom S) (congrArg (k • ·) haxis)

/-- The mirror reflection covering `axisSlabRefl k` has its linear part. -/
theorem mirrorReflection_right_axisSlabRefl {S : AddSubgroup (Fin 3 → ℤ)}
    (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (k : ℤ) :
    (mirrorReflection axisNormal axisNormal_dvd_two k).right = (axisSlabRefl hS k).signedPerm := by
  rw [signedPerm_axisSlabRefl]
  rfl

end AbelianGauge

namespace AbelianGauge

open Matrix (pauli)

/-! ### The third fold of a cell array -/

/-- **The third fold of a cell array, as printed in power form** ([LP1] `prop:fold-any-side`,
third fold L4517–4523 on the arrays of L4534–4555, the copies L4366–4373): under the data of
`abs_integral_photonFermionWeight_diagTorus_axisThree_pow_le_prod_fold` (`c = (2K + 2) t`,
`c' = (2K + 2) t'`, `n = (2K + 1) t + t'`), let `O` be a real character expression and `g κ`
affine signed permutations carrying every cell of its exponents into the open cell `κf κ` of the
frame `(diagFrame, A', 2t)`, `A'₂ = 1`, `κf κ 2 = L κ`. Then
`|Z_{D(a,b,n)}[∏_κ e^{τ O(g_κ^* F̃)}]|^{2(K+1)} ≤`
`∏_i Z_{D(a,b,c)}[∏_l ∏_{L κ = i} e^{τ O((ρ c_{i,l} ρ⁻¹ g_κ)^* F̃)}] · Z_{D(a,b,c')}[1]`,
`c_{i,l} = foldChainCopy e₁ 0 t (t + 1) i l` the copies of the fold of the rotated torus and
`ρ = ofIsometry (finRotate 3).symm 1 0` the lift of the coordinate rotation
(`periodicExtension_pullback_diagTorusRotIsometry`; `hYG` by
`prod_exp_fieldPull_eq_prod_slabLocalIns_cylinder_axis`; `hYG'` by `slabLocalIns_cylinder_readSlab`
on the even slabs, `slabLocalIns_cylinder_mirror` and `cylinder_mirror_readSlab` with the lift
`mirrorReflection e₁ (t + 1)` of `axisSlabRefl (t + 1)` on the odd ones). -/
theorem abs_integral_photonFermionWeight_diagTorus_exp_array_axis_pow_le_prod_fold {a b n : ℕ}
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (n : ℤ))] {S : AddSubgroup (Fin 3 → ℤ)}
    (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorusRot a b n ∧ axisNormal ⬝ᵥ v = 0)
    (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
    (c c' : ℕ) [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c' : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c' : ℤ))]
    (hSD : S ≤ diagTorusRot a b c) (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) (ea eb : ℤ) {K : ℕ}
    {t t' : ℤ} (ht : 1 < t) (ht' : 1 < t') (hn : (n : ℤ) = (2 * K + 1) * t + t')
    (hc : (c : ℤ) = (2 * K + 2) * t) (hc' : (c' : ℤ) = (2 * K + 2) * t') (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (H : Fin (2 * K + 2) → ℤ)
    (hH₀ : ∀ i : Fin (2 * K + 1),
      H i.castSucc = planeHeight hS (axisStep (S := S) t) + unitOfs 1 ())
    (hg₀ : ∀ i : Fin (2 * K + 1), unitOfs 1 () < H i.castSucc)
    (hH₁ : H (Fin.last (2 * K + 1)) = planeHeight hS (axisStep (S := S) t') + unitOfs 1 ())
    (hg₁ : unitOfs 1 () < H (Fin.last (2 * K + 1)))
    (hoH : ∀ i : Fin (2 * K + 1), 1 + H i.castSucc = 2 * (t + 1))
    (hHo : ∀ i : Fin (2 * K + 1), H i.castSucc + 1 = 2 * (t + 1))
    {ι' : Type*} [Fintype ι'] (L : ι' → Fin (2 * K + 1)) {A' : Fin 3 → ℤ} (hA : A' 2 = 1)
    (κf : ι' → Fin 3 → ℤ) (hκ : ∀ κ, κf κ 2 = (L κ : ℕ)) (g : ι' → AffineSignedPerm (Fin 3))
    {cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)}
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ κ, ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
      cellEquiv (g κ) 2 c ∈ frameCell diagFrame A' (2 * t) (κf κ) 2) (τ : ℝ) :
    |∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (n : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (b : ℤ) (n : ℤ))) pauli w ρ M (diagTorusBackground a b n ea eb 1) ω *
          ∏ κ, Real.exp (τ * O (fieldPull (g κ) 2 (periodicExtension
            (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (n : ℤ))) 2
              (fieldStrength _ r 1 ω))))| ^ (2 * (K + 1)) ≤
      (∏ i : Fin (2 * K + 1), ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk'
          (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight
            (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) pauli w ρ M
            (diagTorusBackground a b c ea eb 1) ω *
            ∏ l : Fin (2 * K + 2), ∏ κ ∈ Finset.univ.filter (fun κ ↦ L κ = i),
              Real.exp (τ * O (fieldPull (ofIsometry (finRotate 3).symm 1 0 *
                foldChainCopy axisNormal axisNormal_dvd_two 0 t (t + 1) i l *
                  ofIsometry (finRotate 3) 1 0 * g κ) 2 (periodicExtension
                    (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) 2
                      (fieldStrength _ r 1 ω))))) *
        ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c' : ℤ)))
          (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
            (b : ℤ) (c' : ℤ))) pauli w ρ M (diagTorusBackground a b c' ea eb 1) ω := by
  classical
  have hOc : Continuous O := (Complex.continuous_re.comp
    (AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO).continuous).congr fun F ↦ by
      simp only [Function.comp_apply, hO, Complex.ofReal_re]
  have hObd : ∀ F, |O F| ≤ ‖AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO‖ := fun F ↦ by
    have h' := (AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO).norm_coe_le_norm F
    rwa [hO, Complex.norm_real, Real.norm_eq_abs] at h'
  have hHt : ∀ i : Fin (2 * K + 1), H i.castSucc = 2 * t + 1 := fun i ↦ by
    rw [hH₀ i, planeHeight_axisStep]
  have haxis : (Pi.single 0 1 : Fin 3 → ℤ) = axisNormal := by
    funext i
    fin_cases i <;> rfl
  -- the positions of the slabs
  have hQ3 : ∀ l : Fin (2 * K + 2), (l : ℕ) • axisStep (S := S) t =
      planeCylinderHom S (0 + (((l : ℕ) : ℤ) * t) • axisNormal) := fun l ↦ by
    rw [zero_add, ← haxis, ← smul_smul, natCast_zsmul, map_nsmul]
  have hQ2 : ∀ i : Fin (2 * K + 1), ((i.castSucc : Fin (2 * K + 2)) : ℕ) • axisStep (S := S) t =
      planeCylinderHom S (0 + (((i : ℕ) : ℤ) * t) • axisNormal) := fun i ↦ by
    rw [hQ3, Fin.val_castSucc]
  have hQ1 : ∀ (i : Fin (2 * K + 1)) (l : Fin (2 * K + 2)), (l : ℕ) • axisStep (S := S) t =
      ((i.castSucc : Fin (2 * K + 2)) : ℕ) • axisStep (S := S) t +
        planeCylinderHom S (((((l : ℕ) : ℤ) - ((i : ℕ) : ℤ)) * t) • axisNormal) := fun i l ↦ by
    rw [hQ3 l, hQ2 i, ← map_add]
    congr 1
    rw [zero_add, zero_add, ← add_smul]
    congr 1
    ring
  -- the insertions of the cells of a slab
  let place : Fin (2 * K + 2) → CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →
      CubicalCell (PlaneCylinder S) (Fin 3) 2 := fun l c ↦
    cellTranslate (-((l : ℕ) • axisStep (S := S) t)) (cellProj (planeCylinderHom S) c)
  let Ψ : Fin (2 * K + 2) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ := fun l G ↦
    ∏ κ ∈ Finset.univ.filter (fun κ ↦ (L κ).castSucc = l),
      Real.exp (τ * O (fieldPull (ofIsometry (finRotate 3) 1 0 * g κ) 2 G))
  let U : Fin (2 * K + 2) → Set (CubicalCell (Fin 3 → ℤ) (Fin 3) 2) := fun l ↦
    {c | ∃ κ, (L κ).castSucc = l ∧ ∃ β ∈ cO.coeff.support, ∃ c₀ ∈ β.support,
      c = cellEquiv (ofIsometry (finRotate 3) 1 0 * g κ) 2 c₀}
  have hΨ : ∀ l (G G' : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ), (∀ c ∈ U l, G c = G' c) →
      Ψ l G = Ψ l G' := fun l G G' hG ↦
    Finset.prod_congr rfl fun κ hκ ↦ congrArg (fun z ↦ Real.exp (τ * z))
      (eq_of_lift_charMonoidHom hO fun β hβ c₀ hc₀ ↦ by
        rw [fieldPull_apply, fieldPull_apply,
          hG _ ⟨κ, (Finset.mem_filter.1 hκ).2, β, hβ, c₀, hc₀, rfl⟩])
  have hmem : ∀ l, ∀ c ∈ U l, place l c ∈
      slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1 (2 * t + 1) 2 := by
    rintro l c ⟨κ, hl, β, hβ, c₀, hc₀, rfl⟩
    subst hl
    have h := cellTranslate_cellProj_cellEquiv_mem_slabWindowCells_axis hS hfin hA
      ((L κ).castSucc : ℕ) (o := 1) (H := 2 * t + 1) le_rfl (by omega)
      (by rw [Fin.val_castSucc]; exact hκ κ) (hsupp κ β hβ c₀ hc₀)
    rwa [← cellEquiv_mul] at h
  have hΨm : ∀ l, Measurable (Ψ l) := fun l ↦ (continuous_finsetProd _ fun κ _ ↦
    Real.continuous_exp.comp
      (continuous_const.mul (hOc.comp (continuous_fieldPull _ 2)))).measurable
  -- the transport through the rotation
  have hrot := ofIsometry_finRotate_symm_mul_ofIsometry_finRotate
  have hT : ∀ (c₀ : ℕ) (g' : AffineSignedPerm (Fin 3))
      (F : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c₀ : ℤ)) (Fin 3) 2 → ℝ),
      fieldPull g' 2 (periodicExtension (QuotientAddGroup.mk' (diagTorusRot a b c₀)) 2
        (pullback (diagTorusRotIsometry a b c₀).toFun (diagTorusRotIsometry a b c₀).dirs
          (diagTorusRotIsometry a b c₀).sign (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ)
            (b : ℤ) (c₀ : ℤ))) (Pi.single μ 1)) 2 F)) =
      fieldPull (ofIsometry (finRotate 3).symm 1 0 * g') 2
        (periodicExtension (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c₀ : ℤ))) 2 F) :=
    fun c₀ g' F ↦ by rw [periodicExtension_pullback_diagTorusRotIsometry, ← fieldPull_mul]
  refine (le_of_eq ?e1).trans
    ((abs_integral_photonFermionWeight_diagTorus_axisThree_pow_le_prod_fold hSec hS hfin c c' hSD
      r w ρ M ea eb ht ht' hn hc hc' hr hw hρ H hH₀ hg₀ hH₁ hg₁ hoH hHo
      (Y := fun l ↦ slabLocalIns (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
        (o := 1) (H := H l) (place l) (Ψ l))
      (fun l ↦ measurable_slabLocalIns _ hfin 0 r (place l) (hΨm l))
      (C := Real.exp (|τ| * ‖AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO‖ * Fintype.card ι'))
      (Real.exp_pos _).le (fun l D ↦ abs_prod_exp_mul_le _ (norm_nonneg _) τ fun κ ↦ hObd _)
      ?hY1
      (G := fun F ↦ ∏ κ, Real.exp (τ * O (fieldPull (ofIsometry (finRotate 3) 1 0 * g κ) 2
        (periodicExtension (QuotientAddGroup.mk' (diagTorusRot a b n)) 2 F))))
      ?hGm ?hYG
      (G' := fun i F ↦ ∏ l : Fin (2 * K + 2), ∏ κ ∈ Finset.univ.filter (fun κ ↦ L κ = i),
        Real.exp (τ * O (fieldPull (foldChainCopy axisNormal axisNormal_dvd_two 0 t (t + 1) i l *
          (ofIsometry (finRotate 3) 1 0 * g κ)) 2
            (periodicExtension (QuotientAddGroup.mk' (diagTorusRot a b c)) 2 F))))
      ?hG'm ?hYG').trans (le_of_eq ?e2))
  case e1 =>
    refine congrArg (fun z ↦ |z| ^ (2 * (K + 1))) (integral_congr_ae (ae_of_all _ fun ω ↦
      congrArg (_ * ·) (Finset.prod_congr rfl fun κ _ ↦ congrArg (fun F ↦ Real.exp (τ * O F))
        ?_)))
    exact ((hT n _ _).trans (by rw [← mul_assoc, hrot, one_mul])).symm
  case e2 =>
    refine congrArg (· * _) (Finset.prod_congr rfl fun i _ ↦ integral_congr_ae (ae_of_all _
      fun ω ↦ congrArg (_ * ·) (Finset.prod_congr rfl fun l _ ↦ Finset.prod_congr rfl
        fun κ _ ↦ congrArg (fun F ↦ Real.exp (τ * O F)) ?_)))
    exact (hT c _ _).trans (by simp only [mul_assoc])
  case hY1 =>
    intro D
    exact Finset.prod_eq_one fun κ hκ ↦
      absurd (Finset.mem_filter.1 hκ).2 (Fin.castSucc_lt_last _).ne
  case hGm =>
    exact (continuous_finsetProd _ fun κ _ ↦ Real.continuous_exp.comp (continuous_const.mul
      (hOc.comp (continuous_fieldPull _ 2)))).measurable.comp (measurable_periodicExtension _ 2)
  case hG'm =>
    exact fun i ↦ (continuous_finsetProd _ fun l _ ↦ continuous_finsetProd _ fun κ _ ↦
      Real.continuous_exp.comp (continuous_const.mul (hOc.comp
        (continuous_fieldPull _ 2)))).measurable.comp (measurable_periodicExtension _ 2)
  case hYG =>
    intro x
    exact prod_exp_fieldPull_eq_prod_slabLocalIns_cylinder_axis hS hfin (le_of_isSection hSec) r
      hA (axisStep (n : ℤ)) le_rfl H (fun l ↦ by rw [hHt l]; omega) L κf hκ g hO hsupp τ x
  case hYG' =>
    intro i x
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hf : Finset.univ.filter (fun κ ↦ (L κ).castSucc = i.castSucc) =
        Finset.univ.filter (fun κ ↦ L κ = i) := Finset.filter_congr fun κ _ ↦ Fin.castSucc_inj
    have e0 : ∏ κ ∈ Finset.univ.filter (fun κ ↦ L κ = i), Real.exp (τ * O (fieldPull
        (foldChainCopy axisNormal axisNormal_dvd_two 0 t (t + 1) i l *
          (ofIsometry (finRotate 3) 1 0 * g κ)) 2
            (periodicExtension (QuotientAddGroup.mk' (diagTorusRot a b c)) 2
              (torusField r (fun i ↦ ((planeProj hSD).comp (planeCylinderHom S)) (Pi.single i 1))
                x)))) =
        Ψ i.castSucc (fieldPull (foldChainCopy axisNormal axisNormal_dvd_two 0 t (t + 1) i l) 2
          (periodicExtension (QuotientAddGroup.mk' (diagTorusRot a b c)) 2 (torusField r
            (fun i ↦ ((planeProj hSD).comp (planeCylinderHom S)) (Pi.single i 1)) x))) := by
      simp only [Ψ, hf, fieldPull_mul]
    refine e0.trans ?_
    by_cases he : Even (l : ℕ)
    · rw [foldChainCopy, ite_eq_left he, slabFoldIns_of_even _ _ _ he]
      exact (slabLocalIns_cylinder_readSlab hS hfin hSD r (hΨ i.castSucc) _ _ _ (hQ1 i l)
        (o := 1) (H := H i.castSucc) (fun c hc ↦ by rw [hHt i]; exact hmem _ c hc) x).symm
    · rw [foldChainCopy, ite_eq_right he, slabFoldIns_of_not_even _ _ _ he]
      exact (cylinder_mirror_readSlab hS hfin hSD r (axisSlabRefl hS (t + 1))
        (planeCylinderHom_mirrorReflection_smul_axisSlabRefl hS (t + 1))
        (mirrorReflection_right_axisSlabRefl hS (t + 1))
        (hΨ i.castSucc) _ _ _ _ (hQ2 i) (hQ3 l) (o := 1) (H := H i.castSucc)
        (fun c hc ↦ by
          rw [hHt i]
          exact cellMap_mem_slabWindowCells _ (planeHeight_axisSlabRefl hS) (by ring) (by ring)
            (hmem _ c hc)) x).symm.trans
        (slabLocalIns_cylinder_mirror hS hfin r (axisSlabRefl hS (t + 1))
          (planeHeight_axisSlabRefl hS) (hoH i) (hHo i)
          (hΨ i.castSucc) _ (fun c hc ↦ by rw [hHt i]; exact hmem _ c hc) _).symm

end AbelianGauge

namespace AbelianGauge

open Matrix (pauli)

/-- **The third fold of a cell array at the printed scale and an odd side** (`h = 18`, `m = 72`,
`n = 73`: `K = 1`, `t = 18`, `t' = 19`, three regular link slabs of height `18` along `x₃` and the
exceptional slab of height `19 = h + s`; the replacement tori `D(36, 72, 72) = D_m` and
`D(36, 72, 76)`): for every real character expression `O` in the base cell, the cells
`e^{τ O(τ_{v(κ)+e₀+e₂}^* F̃)}` of the array of `hchess` at `k = 1` (`κ ∈ [0,2] × [0,6] × [0,2]`,
their `x₃` indices `κ₂ ∈ [0, 2]` the slabs of the fold), read on `D(36, 72, 73)`, satisfy the
third fold with the copies `ρ foldChainCopy e₁ 0 18 19 i l ρ⁻¹` — the instance of
`abs_integral_photonFermionWeight_diagTorus_exp_array_axis_pow_le_prod_fold`
(`cellEquiv_translation_anySide_mem_frameCell`). -/
theorem abs_integral_photonFermionWeight_diagTorus_seventyThree_exp_anySide_axis_pow_le_prod_fold
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((72 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((72 : ℕ) : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((76 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((76 : ℕ) : ℤ))]
    (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    {cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)}
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
      c ∈ frameCell diagFrame ![0, 0, -1] (2 * ((18 : ℕ) : ℤ)) 0 2) (τ : ℝ) :
    |∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ)
        ((73 : ℕ) : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk'
          (diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((73 : ℕ) : ℤ))) pauli w ρ M
            (diagTorusBackground 36 72 73 1 1 1) ω *
          ∏ κ : (∀ μ, Fin (2 * (![1, 2 * 1 + 1, 1] : Fin 3 → ℕ) μ + 1)),
            Real.exp (τ * O (fieldPull (translation (∑ μ, ((κ μ : ℕ) : ℤ) •
              diagFrameStep (18 / 2) μ + (Pi.single 0 1 + Pi.single 2 1))) 2
                (periodicExtension (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ)
                  ((72 : ℕ) : ℤ) ((73 : ℕ) : ℤ))) 2 (fieldStrength _ r 1 ω))))| ^ (2 * (1 + 1)) ≤
      (∏ i : Fin (2 * 1 + 1), ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk'
          (diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((72 : ℕ) : ℤ))) (Pi.single μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ)
            ((72 : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground 36 72 72 1 1 1) ω *
            ∏ l : Fin (2 * 1 + 2), ∏ κ ∈ Finset.univ.filter (fun κ : (∀ μ, Fin (2 *
                (![1, 2 * 1 + 1, 1] : Fin 3 → ℕ) μ + 1)) ↦
                (⟨κ 2, (κ 2).isLt⟩ : Fin (2 * 1 + 1)) = i),
              Real.exp (τ * O (fieldPull (ofIsometry (finRotate 3).symm 1 0 *
                foldChainCopy axisNormal axisNormal_dvd_two 0 18 (18 + 1) i l *
                  ofIsometry (finRotate 3) 1 0 * translation (∑ μ, ((κ μ : ℕ) : ℤ) •
                    diagFrameStep (18 / 2) μ + (Pi.single 0 1 + Pi.single 2 1))) 2
                      (periodicExtension (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ)
                        ((72 : ℕ) : ℤ) ((72 : ℕ) : ℤ))) 2 (fieldStrength _ r 1 ω))))) *
        ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ)
          ((72 : ℕ) : ℤ) ((76 : ℕ) : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight
            (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((76 : ℕ) : ℤ))) pauli
            w ρ M (diagTorusBackground 36 72 76 1 1 1) ω := by
  have : Finite ((Fin 3 → ℤ) ⧸ diagTorusRot 36 72 73) :=
    Finite.of_equiv _ (diagTorusRotIsometry 36 72 73).toEquiv.symm
  have hSec : ∀ v, v ∈ planeSection (diagTorusRot 36 72 73) axisNormal ↔
      v ∈ diagTorusRot 36 72 73 ∧ axisNormal ⬝ᵥ v = 0 := fun _ ↦ mem_planeSection
  have hS := dotProduct_eq_zero_of_isSection hSec
  have hfin := finite_planeHeight_preimage axisNormal_dvd_two hSec
  have h18 := planeHeight_axisStep hS 18
  have h19 := planeHeight_axisStep hS 19
  have hreg : ∀ i : Fin (2 * 1 + 1),
      (if ((i.castSucc : Fin (2 * 1 + 2)) : ℕ) = 3 then (39 : ℤ) else 37) = 37 := by
    intro i
    have := i.isLt
    rw [Fin.val_castSucc, ite_eq_right (show (i : ℕ) ≠ 3 by omega)]
  exact abs_integral_photonFermionWeight_diagTorus_exp_array_axis_pow_le_prod_fold hSec hS hfin
    72 76 (planeSection_diagTorusRot_le (c' := 72)) r w ρ M 1 1 (K := 1) (t := 18) (t' := 19)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr hw hρ
    (fun l : Fin (2 * 1 + 2) ↦ if (l : ℕ) = 3 then (39 : ℤ) else 37)
    (fun i ↦ by rw [hreg i, h18]; rfl) (fun i ↦ by rw [hreg i]; decide) (by rw [h19]; rfl)
    (by decide) (fun i ↦ by rw [hreg i]; rfl) (fun i ↦ by rw [hreg i]; rfl)
    (ι' := ∀ μ, Fin (2 * (![1, 2 * 1 + 1, 1] : Fin 3 → ℕ) μ + 1))
    (fun κ ↦ (⟨κ 2, (κ 2).isLt⟩ : Fin (2 * 1 + 1))) (A' := ![2, 2, 1]) rfl
    (fun κ μ ↦ ((κ μ : ℕ) : ℤ)) (fun _ ↦ rfl)
    (fun κ ↦ translation (∑ μ, ((κ μ : ℕ) : ℤ) • diagFrameStep (18 / 2) μ +
      (Pi.single 0 1 + Pi.single 2 1))) hO
    (fun κ β hβ c hc ↦ cellEquiv_translation_anySide_mem_frameCell ⟨9, rfl⟩ κ (hsupp β hβ c hc))
    τ

end AbelianGauge
