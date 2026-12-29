/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalPlusLayerPairs
public import GibbsMeasure.Model.AbelianGauge.DiagonalTorusWallSourceClass

/-!
# The fold along `ℓ₊` with the wall copies, every height width `h ≥ 2`

[QED3] `eq:slab-chessboard-diagonal` at `𝕋 = D'(n/2, n, n)` (QED3.tex 31a47c5 L2068–2072, proof
L2081–2084, L2140–2143) for every height width `h ≥ 2`, odd or even. DiagonalPlusLayerPairs proves
it for even `h` through the copies `slabCopy` of the translation by one layer, `(h/2) e₊`, which is
not a lattice vector for odd `h`. Here the arrays of the slabs of two layers (slab height `2h`,
`prop:slab-fold-holder` L1940–1988) are read with the source's copies, the reflections in the
walls (L2023–2030): the translation by one slab of two layers, `h e₊`, is the product `Θ₊ Θ₁⁺` of
the two wall reflections of `ℓ₊`, a lattice translation for every `h`.

* **The wall reflections of the frame, any vectors `v`**
  (`diagTorusFrameReflectOne_eq_shiftAut_mul`, `commute_diagTorusFrameReflect`,
  `commute_wallCopy_diagTorusFrame`, `cellMove_cellMove_wallCopy_diagTorusFrame`):
  `Θ₁ⁱ = T_{vᵢ - Rᵢ vᵢ} Θᵢ` is a translate of `Θᵢ` along its own normal, so the wall copies of
  different directions commute and the fold of a copy is the fold of the original (L2025–2041).
* **The slabs of two layers** (`diagTorusFrameReflect_one_mul_reflectOne`,
  `conj_slabCopy_mul_pow_eq_conj_wallCopy`, `prod_plusCopy_pair_eq_prod_conj_wallCopy`):
  `antidiagShiftAut h = Θ₊ Θ₁⁺`, and the copy `M_{n,l}` of the slab `n` acts on its layer `i` as
  the conjugated wall copy from the layer `2n + i` to the layer `c(l, i)` (`pairCopyEquiv`).
* **The conjugated wall copies in the frame of the chessboard at `u`, `u₀ + u₁ = 1`**
  (`shiftAut_neg_mul_conj_wallCopy`, `isScalarPullback_conj_wallCopy`,
  `diagTorusCellLocalOfWidth_shiftAut_conj_wallCopy`,
  `isGrowthIns_diagTorusCellCellsOfWidth_shiftAut_conj_wallCopy`,
  `chamberFunctional_translate_prod_cellMove_conj_wallCopy`).
* **The background of the arrays** at `u = e₁` or, the walls of `ℓ₋` at `-1 + h ℤ` (`oddMinus`),
  `u = e₀` (`pullbackLinkField_translate_diagCoordSeam_of_step_one`,
  `pullbackLinkField_translate_diagTorusBackground_of_step_kind`,
  `diagCoord_ne_of_mem_diagSlabSitesAt`, `wallGauge_eq_one_of_mem_diagTorusCellSitesOfWidth`).
* **The arrays at the source's class `𝒜(Q_κ)`**
  (`chamberFunctional_diagTorus_shiftAut_antidiag_eq_translate_ofWidth`,
  `chamberFunctional_diagTorus_translate_prod_cellMove_wallCopy_nonneg_of_admissible`,
  `norm_chamberFunctional_diagTorus_wallCopyArray_le`,
  `norm_chamberFunctional_diagTorus_pairArray_le_wallCopy`).
* **[QED3, eq:slab-chessboard-diagonal] for every `h ≥ 2`**
  (`norm_chamberFunctional_diagTorus_diagPlus_le_prod_wallCopy_pair` at `D'(a, b, 2m)`, `N₁` odd;
  `norm_chamberFunctional_diagTorusPrime_le_prod_wallCopy` at the source torus `D'(n/2, n, n)`).
  The offsets `o = (o₋, 1, o₃)`, `o₋ = -1` or (`oddMinus`) `0`, `o₃ = -1/2` or (`site`) `0`.
  NOT the source statement in the cells (four offsets and `h ≥ 2`: for `h = 1` the slabs need four
  layers, the chain trace requiring a slab height `> 2`, DiagonalPlusWallLayers; every admissible
  offset in DiagonalPlusWallOffsets). The cubic companion is in
`DiagonalMinusChessboard`; Divergences
  LP1-GRASSMANN-SLAB.

## References

* [QED3] QED3.tex 31a47c5, §4.3, `prop:slab-fold-holder` (L1940–1988), `eq:slab-cells`
  (L2018–2030), `eq:slab-chessboard-norm` (L2036–2044), `thm:slab-chessboard` (L2045–2072), its
  proof (L2081–2084, L2140–2143).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Finset Matrix CubicalCochain CubicalCell ExteriorAlgebra
  AffineSignedPerm RandomField LatticeGauge

namespace MeasureTheory.GibbsMeasure

/-- **The copies of a slab of two layers conjugated by a commuting element are conjugated wall
copies of the layers**: for `U = Θ₀ Θ₁` and `S` commuting with `U`,
`S C(U, Θ₀; 0, l) S⁻¹ Uⁿ = S W(2n + i → 2l + i') S⁻¹`, `i ≤ 1`, `i' = i` for even `l` and
`1 - i` for odd `l` (`slabCopy_mul_zero_mul_pow_eq_wallCopy`). -/
theorem mul_slabCopy_mul_inv_mul_pow_eq_wallCopy {G : Type*} [Group G] {S U Θ₀ Θ₁ : G}
    (hU : Θ₀ * Θ₁ = U) (hSU : Commute S U) (h₀ : Θ₀ * Θ₀ = 1) (h₁ : Θ₁ * Θ₁ = 1) (n l : ℕ)
    {i : ℕ} (hi : i ≤ 1) :
    S * slabCopy U Θ₀ 0 l * S⁻¹ * U ^ n =
      S * wallCopy Θ₀ Θ₁ ((2 * n + i : ℕ) : ℤ) ((2 * l + if Even l then i else 1 - i : ℕ) : ℤ) *
        S⁻¹ := by
  subst hU
  rw [mul_assoc (S * _), ((hSU.pow_right n).inv_left).eq, ← mul_assoc, mul_assoc S,
    slabCopy_mul_zero_mul_pow_eq_wallCopy h₀ h₁ n l hi]

/-- **A conjugated involution is a translate**: `V Θ V⁻¹ = V W Θ` when `Θ² = 1` and
`Θ V⁻¹ Θ = W`. -/
theorem conj_eq_mul_mul_of_mul_inv_mul {G : Type*} [Group G] {V Θ W : G} (h2 : Θ * Θ = 1)
    (hW : Θ * V⁻¹ * Θ = W) : V * Θ * V⁻¹ = V * W * Θ := by
  calc V * Θ * V⁻¹ = V * Θ * V⁻¹ * (Θ * Θ) := by rw [h2, mul_one]
    _ = V * (Θ * V⁻¹ * Θ) * Θ := by simp only [mul_assoc]
    _ = V * W * Θ := by rw [hW]

end MeasureTheory.GibbsMeasure

namespace AbelianGauge

/-- **The doubled offsets of the cells of `D'` are those of the cells of `D` moved by `u`**,
`u = e₀` (`oddMinus`) or `u = e₁`: `(O₀, 2, O₂) + 2ℓ(-u) = (O₀ - 2, 0, O₂)` for `O₀ = 0`
(`oddMinus`) or `-2` and `O₂ = 0` (`site`) or `-1` (`oddMinus = false` is
`offset_add_two_mul_dotInt_diagFrame_neg_single_one`). -/
theorem offset_add_two_mul_dotInt_diagFrame_neg_kind {site oddMinus : Bool} (i : Fin 3) :
    (![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] : Fin 3 → ℤ) i +
        2 * dotInt (diagFrame i)
          (-(bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)) =
      ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] i := by
  fin_cases i <;> cases oddMinus <;>
    simp [dotInt_diagFrame_zero, dotInt_diagFrame_one, dotInt_diagFrame_two]

/-! ### The wall reflections of the frame as translated reflections -/

section FrameWall

variable (a b m : ℕ) {site oddMinus : Bool} {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m]

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **A frame reflection commutes with the translations it fixes**: `Θᵢ T_x = T_x Θᵢ` when
`Rᵢ x = x` (`diagTorusFrameReflect_mul_shiftAut_mul_self`, `diagTorusFrameReflect_mul_self`). -/
theorem commute_diagTorusFrameReflect_shiftAut (i : Fin 3) {x : Fin 3 → ℤ}
    (hx : (![![x 1, x 0, x 2], ![-x 1, -x 0, x 2], ![x 0, x 1, -x 2]] : Fin 3 → Fin 3 → ℤ) i = x) :
    Commute (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus i)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) x)) := by
  have h := diagTorusFrameReflect_mul_shiftAut_mul_self (site := site)
      (oddMinus := oddMinus) a b m r hγ hγγ i x
  rw [hx] at h
  have h2 := diagTorusFrameReflectOf_mul_self a b m r hγ hγγ (site := site) (oddMinus := oddMinus) i
  change _ * _ = _ * _
  calc diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus i *
        shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) x) =
      diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus i *
        shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) x) *
        (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus i * diagTorusFrameReflectOf a b m s
            r
            hγ hγγ
            site oddMinus i) := by
        rw [h2, mul_one]
    _ = shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) x) *
        diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus i := by
        rw [← mul_assoc, h]

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The reflection in the wall `1` is a translate of the reflection in the wall `0` along the
normal**: `Θ₁ⁱ = Vᵢ Θᵢ Vᵢ⁻¹ = T_{vᵢ - Rᵢ vᵢ} Θᵢ`, `vᵢ - Rᵢ vᵢ` equal to
`(v₀ - v₁)(e₀ - e₁)`, `(v₀ + v₁)(e₀ + e₁)`, `2 v₂ e₂` for `i = 0, 1, 2` (twice the normal
component of `vᵢ`). -/
theorem diagTorusFrameReflectOne_eq_shiftAut_mul (v : Fin 3 → Fin 3 → ℤ) (i : Fin 3) :
    diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v i =
      shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        ((![![v i 0 - v i 1, v i 1 - v i 0, 0], ![v i 0 + v i 1, v i 0 + v i 1, 0],
          ![0, 0, 2 * v i 2]] : Fin 3 → Fin 3 → ℤ) i)) *
        diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus i := by
  have h := diagTorusFrameReflect_mul_shiftAut_mul_self (site := site)
      (oddMinus := oddMinus) a b m r hγ hγγ i (-v i)
  have h2 := diagTorusFrameReflectOf_mul_self a b m r hγ hγγ (site := site) (oddMinus := oddMinus) i
  have hW : diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus i *
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (v i)))⁻¹ *
      diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus i =
      shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        ((![![(-v i) 1, (-v i) 0, (-v i) 2], ![-(-v i) 1, -(-v i) 0, (-v i) 2],
          ![(-v i) 0, (-v i) 1, -(-v i) 2]] : Fin 3 → Fin 3 → ℤ) i)) := by
    rw [shiftAut_inv_mk a b m r (v i)]
    exact h
  have hTT : shiftAut (s := s) (r := r)
      (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (v i)) *
      shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        ((![![(-v i) 1, (-v i) 0, (-v i) 2], ![-(-v i) 1, -(-v i) 0, (-v i) 2],
          ![(-v i) 0, (-v i) 1, -(-v i) 2]] : Fin 3 → Fin 3 → ℤ) i)) =
      shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        ((![![v i 0 - v i 1, v i 1 - v i 0, 0], ![v i 0 + v i 1, v i 0 + v i 1, 0],
          ![0, 0, 2 * v i 2]] : Fin 3 → Fin 3 → ℤ) i)) := by
    rw [shiftAut_mul, ← map_add]
    congr 2
    funext j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  exact (MeasureTheory.GibbsMeasure.conj_eq_mul_mul_of_mul_inv_mul
    (G := type_of% (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus i)) h2 hW).trans
    (congrArg (· * diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus i) hTT)

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The reflections of different directions of the frame commute** on the even insertions
(`commute_diagTorusFrameReflect_one_reflect`; the directions `ℓ₋`, `x₂`:
`commute_diagReflectAut_axisLinkReflectAut`). -/
theorem commute_diagTorusFrameReflect {i i' : Fin 3} (hii' : i ≠ i') :
    Commute (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus i)
      (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus i') := by
  have h02 : Commute (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 0)
      (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 2) := by
    cases site
    · exact commute_diagReflectAut_axisLinkReflectAut (hτσ := by decide) (hμτ := by decide)
        (hμσ := by decide) (hmem := smul_diagonal_mem_diagTorus a b (2 * m))
        (hdvd := dvd_sub_of_mem_diagTorus a b (2 * m))
        (hneg := map_diagTorus_axisNeg a b (2 * m))
        (hdvd' := dvd_two_of_mem_diagTorus a b (2 * m))
            (hmem' := smul_axis_mem_diagTorus a b m) hγ hγγ
    · exact commute_diagReflectAut_axisReflectAut (hτσ := by decide) (hμτ := by decide)
        (hμσ := by decide) (hmem := smul_diagonal_mem_diagTorus a b (2 * m))
        (hdvd := dvd_sub_of_mem_diagTorus a b (2 * m))
        (hneg := map_diagTorus_axisNeg a b (2 * m))
        (hdvd' := dvd_two_of_mem_diagTorus a b (2 * m))
            (hmem' := smul_axis_mem_diagTorus a b m) hγ hγγ
  fin_cases i <;> fin_cases i'
  · exact absurd rfl hii'
  · exact (commute_diagTorusFrameReflectOf_one_reflect a b m r hγ hγγ (site := site)
      (oddMinus := oddMinus) (i := 0)
      (by decide)).symm
  · exact h02
  · exact commute_diagTorusFrameReflectOf_one_reflect a b m r hγ hγγ (site := site)
      (oddMinus := oddMinus) (i := 0)
      (by decide)
  · exact absurd rfl hii'
  · exact commute_diagTorusFrameReflectOf_one_reflect a b m r hγ hγγ (site := site)
      (oddMinus := oddMinus) (i := 2)
      (by decide)
  · exact h02.symm
  · exact (commute_diagTorusFrameReflectOf_one_reflect a b m r hγ hγγ (site := site)
      (oddMinus := oddMinus) (i := 2)
      (by decide)).symm
  · exact absurd rfl hii'

/-- **The normal translations of the walls `1` are fixed by the other linear parts**: the vector
`vᵢ - Rᵢ vᵢ` of `diagTorusFrameReflectOne_eq_shiftAut_mul` lies along the normal of `i`, which
the linear part `R_{i'}`, `i' ≠ i`, fixes. -/
theorem diagFrameLinear_wallNormal (v : Fin 3 → Fin 3 → ℤ) {i i' : Fin 3} (h : i' ≠ i)
    {x : Fin 3 → ℤ} (hx : x = (![![v i 0 - v i 1, v i 1 - v i 0, 0],
      ![v i 0 + v i 1, v i 0 + v i 1, 0], ![0, 0, 2 * v i 2]] : Fin 3 → Fin 3 → ℤ) i) :
    (![![x 1, x 0, x 2], ![-x 1, -x 0, x 2], ![x 0, x 1, -x 2]] : Fin 3 → Fin 3 → ℤ) i' = x := by
  subst hx
  funext j
  fin_cases i <;> fin_cases i' <;> first | exact absurd rfl h | (fin_cases j <;> simp)

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The wall copies of different directions of the frame commute** ([QED3] QED3.tex 31a47c5
L2023–2025: the reflections in the planes `ℓ^a = o_a + h j` generate a product of three dihedral
groups), for any translation vectors `v`: `Θ₁ⁱ = T_{wᵢ} Θᵢ` with `wᵢ` along the normal of `i`
(`diagTorusFrameReflectOne_eq_shiftAut_mul`, `diagFrameLinear_wallNormal`), the frame reflections
of different directions commute (`commute_diagTorusFrameReflect`) and fix the other normals
(`commute_diagTorusFrameReflect_shiftAut`), so the four wall reflections commute pairwise
(`MeasureTheory.GibbsMeasure.commute_wallCopy`). -/
theorem commute_wallCopy_diagTorusFrame (v : Fin 3 → Fin 3 → ℤ) {i i' : Fin 3} (hii' : i ≠ i')
    (j k j' k' : ℤ) :
    Commute (MeasureTheory.GibbsMeasure.wallCopy
        (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus i)
        (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v i) j k)
      (MeasureTheory.GibbsMeasure.wallCopy
          (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus i')
        (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v i') j' k') := by
  have c00 := commute_diagTorusFrameReflect (site := site)
      (oddMinus := oddMinus) a b m r hγ hγγ hii'
  have hT (u u' : Fin 3 → ℤ) : Commute (shiftAut (s := s) (r := r)
      (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) u))
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) u')) := by
    change _ * _ = _ * _
    rw [shiftAut_mul, shiftAut_mul,
      add_comm (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) u)]
  have r0 := commute_diagTorusFrameReflect_shiftAut (site := site)
      (oddMinus := oddMinus) a b m r hγ hγγ i
    (diagFrameLinear_wallNormal v hii' rfl)
  have r1 := commute_diagTorusFrameReflect_shiftAut (site := site)
      (oddMinus := oddMinus) a b m r hγ hγγ i'
    (diagFrameLinear_wallNormal v hii'.symm rfl)
  have c01 : Commute (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus i)
      (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v i') := by
    rw [diagTorusFrameReflectOne_eq_shiftAut_mul (site := site)
        (oddMinus := oddMinus) a b m r hγ hγγ v i']
    exact Commute.mul_right r0 c00
  have c10 : Commute (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v i)
      (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus i') := by
    rw [diagTorusFrameReflectOne_eq_shiftAut_mul (site := site)
        (oddMinus := oddMinus) a b m r hγ hγγ v i]
    exact Commute.mul_left r1.symm c00
  have c11 : Commute (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v i)
      (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v i') := by
    rw [diagTorusFrameReflectOne_eq_shiftAut_mul (site := site)
        (oddMinus := oddMinus) a b m r hγ hγγ v i,
      diagTorusFrameReflectOne_eq_shiftAut_mul (site := site)
          (oddMinus := oddMinus) a b m r hγ hγγ v i']
    exact Commute.mul_left (Commute.mul_right (hT _ _) r1.symm) (Commute.mul_right r0 c00)
  refine MeasureTheory.GibbsMeasure.commute_wallCopy ?_ ?_ j' k'
  · exact (MeasureTheory.GibbsMeasure.commute_wallCopy c00.symm c10.symm j k).symm
  · exact (MeasureTheory.GibbsMeasure.commute_wallCopy c01.symm c11.symm j k).symm

end FrameWall

end AbelianGauge

namespace AbelianGauge

section FrameWallFold

open MeasureTheory.GibbsMeasure (cellMove)

variable (a b m : ℕ) {site oddMinus : Bool} {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m]

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The fold of a wall copy is the fold of the original** ([QED3] QED3.tex 31a47c5
L2025–2030, L2036–2041: exactly one element of the product of the dihedral groups carries a cell
to any other, so `Fold_𝕋 G^{[κ]} = Fold_𝕋 G`): the wall copies of one direction compose
(`MeasureTheory.GibbsMeasure.wallCopy_mul_wallCopy`) and those of different directions commute
(`commute_wallCopy_diagTorusFrame`), so the move `κ → κ'` of the copy of `G` in the cell `κ` is
the move `κ₀ → κ'` of `G` (`MeasureTheory.GibbsMeasure.cellMove_cellMove`); any vectors `v`. -/
theorem cellMove_cellMove_wallCopy_diagTorusFrame {N : Fin 3 → ℕ} (v : Fin 3 → Fin 3 → ℤ)
    (κ₀ κ κ' : ∀ i, Fin (2 * N i))
    (G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r) :
    cellMove (fun c j i x ↦ MeasureTheory.GibbsMeasure.wallCopy
        (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
            (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c)
        ((j : ℕ) : ℤ) ((i : ℕ) : ℤ) x) κ
        (cellMove (fun c j i x ↦ MeasureTheory.GibbsMeasure.wallCopy
          (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
          (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c) ((j : ℕ) : ℤ)
              ((i : ℕ) : ℤ) x)
          κ₀ G κ) κ' =
      cellMove (fun c j i x ↦ MeasureTheory.GibbsMeasure.wallCopy
        (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
            (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c)
        ((j : ℕ) : ℤ) ((i : ℕ) : ℤ) x) κ₀ G κ' :=
  MeasureTheory.GibbsMeasure.cellMove_cellMove
    (fun c c' hcc' u w u' w' x ↦ by
      simpa only [MulAut.mul_apply] using
        DFunLike.congr_fun (commute_wallCopy_diagTorusFrame (site := site)
            (oddMinus := oddMinus) a b m r hγ hγγ v hcc' _
            _ _ _).eq x)
    (fun c u w t x ↦ by
      rw [← MulAut.mul_apply, MeasureTheory.GibbsMeasure.wallCopy_mul_wallCopy
        (diagTorusFrameReflectOf_mul_self a b m r hγ hγγ (site := site) (oddMinus := oddMinus) c)
        (MeasureTheory.GibbsMeasure.conj_mul_conj_eq_one
          (diagTorusFrameReflectOf_mul_self a b m r hγ hγγ (site := site)
              (oddMinus := oddMinus) c))])
    κ₀ κ κ' G

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The move to a cell differing in the direction `ℓ₊` only is the wall copy of that direction**
(`MeasureTheory.GibbsMeasure.wallCopy_self` in the other directions). -/
theorem cellMove_update_one_wallCopy {N : Fin 3 → ℕ} (v : Fin 3 → Fin 3 → ℤ)
    (κ₀ : ∀ i, Fin (2 * N i)) (l : Fin (2 * N 1))
    (x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r) :
    cellMove (fun c j i x ↦ MeasureTheory.GibbsMeasure.wallCopy
        (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
            (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c)
        ((j : ℕ) : ℤ) ((i : ℕ) : ℤ) x) κ₀ x (Function.update κ₀ 1 l) =
      MeasureTheory.GibbsMeasure.wallCopy (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1)
        (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 1) ((κ₀ 1 : ℕ) : ℤ)
            ((l : ℕ) : ℤ) x := by
  have e : cellMove (fun c j i x ↦ MeasureTheory.GibbsMeasure.wallCopy
      (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
      (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c)
      ((j : ℕ) : ℤ) ((i : ℕ) : ℤ) x) κ₀ x (Function.update κ₀ 1 l) =
      MeasureTheory.GibbsMeasure.wallCopy (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 2)
        (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 2) ((κ₀ 2 : ℕ) : ℤ)
        ((κ₀ 2 : ℕ) : ℤ) (MeasureTheory.GibbsMeasure.wallCopy
          (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1)
          (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 1) ((κ₀ 1 : ℕ) : ℤ)
          ((l : ℕ) : ℤ) (MeasureTheory.GibbsMeasure.wallCopy
            (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 0)
            (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 0) ((κ₀ 0 : ℕ) : ℤ)
            ((κ₀ 0 : ℕ) : ℤ) x)) := rfl
  rw [e, MeasureTheory.GibbsMeasure.wallCopy_self, MeasureTheory.GibbsMeasure.wallCopy_self]
  rfl

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The conjugated wall copies of the direction `ℓ₊` moved by `-u`, `u₀ + u₁ = 1`**: with
`S = T_{e₀}`, `T_{-u} (S W S⁻¹) = W T_{-u}`, `W = wallCopy(Θ₊, Θ₁⁺; j, l)`. The translation
`T_{-u} S = T_{e₀ - u}` commutes with `Θ₊` (its linear part fixes `e₀ - u`, `ℓ₊(e₀ - u) = 0`,
`commute_diagTorusFrameReflect_shiftAut`) and with `Θ₁⁺ = T_{w} Θ₊`
(`diagTorusFrameReflectOne_eq_shiftAut_mul`), hence with `W`
(`MeasureTheory.GibbsMeasure.commute_wallCopy`). `u = e₁` is
`shiftAut_neg_single_one_mul_conj_wallCopy`. -/
theorem shiftAut_neg_mul_conj_wallCopy (v : Fin 3 → Fin 3 → ℤ) {u : Fin 3 → ℤ}
    (hu : u 0 + u 1 = 1) (j l : ℤ) :
    shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) *
      (shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
        MeasureTheory.GibbsMeasure.wallCopy
            (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1)
          (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 1) j l *
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹) =
      MeasureTheory.GibbsMeasure.wallCopy (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1)
          (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 1) j l *
        shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) := by
  have hcomm (u u' : Fin 3 → ℤ) : Commute
      (shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) u))
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) u')) := by
    change _ * _ = _ * _
    rw [shiftAut_mul, shiftAut_mul,
      add_comm (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) u)]
  have hΘ : Commute (shiftAut (s := s) (r := r)
      (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1 - u)))
      (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1) :=
    (commute_diagTorusFrameReflect_shiftAut (site := site) (oddMinus := oddMinus) a b m r hγ hγγ 1
        (by
      funext j
      fin_cases j
      · simp; omega
      · simp; omega
      · simp)).symm
  have hΘ1 : Commute (shiftAut (s := s) (r := r)
      (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1 - u)))
      (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 1) := by
    rw [diagTorusFrameReflectOne_eq_shiftAut_mul (site := site)
        (oddMinus := oddMinus) a b m r hγ hγγ v 1]
    exact Commute.mul_right (hcomm _ _) hΘ
  have hab : shiftAut (s := s) (r := r)
      (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) *
      shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) =
      shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (Pi.single 0 1 - u)) := by
    rw [shiftAut_mul, ← map_add, neg_add_eq_sub]
  have hac : shiftAut (s := s) (r := r)
      (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (Pi.single 0 1 - u)) *
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹ =
      shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) := by
    rw [← shiftAut_neg, shiftAut_mul, ← map_neg, ← map_add]
    exact congrArg (fun u ↦ shiftAut (s := s) (r := r)
        (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) u)) (by abel)
  exact MeasureTheory.GibbsMeasure.mul_conj_eq
    (G := type_of% (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1))
    (MeasureTheory.GibbsMeasure.commute_wallCopy hΘ hΘ1 j l) hab hac

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The conjugated wall copies of the direction `ℓ₊` moved by `-e₁`**:
`T_{-e₁} (S W S⁻¹) = W T_{-e₁}` (`shiftAut_neg_mul_conj_wallCopy` at `u = e₁`). -/
theorem shiftAut_neg_single_one_mul_conj_wallCopy (v : Fin 3 → Fin 3 → ℤ) (j l : ℤ) :
    shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-(Pi.single 1 1 : Fin 3 → ℤ))) *
      (shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
        MeasureTheory.GibbsMeasure.wallCopy
            (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1)
          (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 1) j l *
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹) =
      MeasureTheory.GibbsMeasure.wallCopy (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1)
          (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 1) j l *
        shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
          (-(Pi.single 1 1 : Fin 3 → ℤ))) :=
  shiftAut_neg_mul_conj_wallCopy a b m r hγ hγγ v (by simp) j l

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The two wall reflections of `ℓ₊` compose to the translation down by two layers**: for
`v₁₀ + v₁₁ = H`, `Θ₊ Θ₁⁺ = T_{-H e₊} = antidiagShiftAut H` (`Θ₁⁺ = T_{H e₊} Θ₊`,
`diagTorusFrameReflectOne_eq_shiftAut_mul`, `diagTorusFrameReflect_mul_shiftAut_mul_self`); a
lattice translation for every `H`, odd or even. -/
theorem diagTorusFrameReflect_one_mul_reflectOne {v : Fin 3 → Fin 3 → ℤ} {H : ℕ}
    (hv : v 1 0 + v 1 1 = H) :
    diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1 * diagTorusFrameReflectOne a b m s r hγ
        hγγ
        site oddMinus v 1 =
      antidiagShiftAut a b (2 * m) s r H := by
  rw [diagTorusFrameReflectOne_eq_shiftAut_mul (site := site)
      (oddMinus := oddMinus) a b m r hγ hγγ v 1, ← mul_assoc]
  refine (diagTorusFrameReflect_mul_shiftAut_mul_self (site := site)
      (oddMinus := oddMinus) a b m r hγ hγγ 1 _).trans ?_
  refine Eq.trans ?_ (shiftAut_inv_mk a b m r _).symm
  congr 2
  funext j
  fin_cases j <;> simp [hv]

end FrameWallFold

end AbelianGauge

namespace AbelianGauge

/-! ### The slabs of two layers as wall copies of the layers -/

section PlusWallPairs

open MeasureTheory.GibbsMeasure (slabCopy cellMove)

variable (a b m : ℕ) {site oddMinus : Bool} {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m]

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The copy of a slab of two layers on the slab `l` acts on its layer `i` as the wall copy of
the layers** from the layer `2n + i` to the layer `c(l, i)` (`pairCopyEquiv`), for every width
`H` of the layers, odd or even: with `S = T_{e₀}`, the translation by two layers
`T₊ = antidiagShiftAut H` is `Θ₊ Θ₁⁺` for `v₁₀ + v₁₁ = H`
(`diagTorusFrameReflect_one_mul_reflectOne`), so
`S C(T₊, Θ₊; 0, l) S⁻¹ T₊ⁿ = S W(2n + i → c(l, i)) S⁻¹`
(`MeasureTheory.GibbsMeasure.mul_slabCopy_mul_inv_mul_pow_eq_wallCopy`). -/
theorem conj_slabCopy_mul_pow_eq_conj_wallCopy {v : Fin 3 → Fin 3 → ℤ} {H : ℕ}
    (hv : v 1 0 + v 1 1 = H) {K L : ℕ} (hL : L = 2 * K + 1) (n l : Fin (2 * K + 2))
    (i : Fin 2) :
    (shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
      slabCopy (antidiagShiftAut a b (2 * m) s r H)
        (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 (l : ℕ) *
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹ *
      antidiagShiftAut a b (2 * m) s r H ^ (n : ℕ)
        : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) =
      (shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
        MeasureTheory.GibbsMeasure.wallCopy
            (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1)
          (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 1) ((pairLayer hL n i : ℕ) : ℤ)
          ((pairCopyEquiv hL (l, i) : ℕ) : ℤ) *
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹
          : MulAut (ConfigEven s
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) := by
  have hcomm' (u u' : Fin 3 → ℤ) : Commute
      (shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) u))
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) u')) := by
    change _ * _ = _ * _
    rw [shiftAut_mul, shiftAut_mul,
      add_comm (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) u)]
  have hcomm : Commute
      (shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))
      (antidiagShiftAut a b (2 * m) s r H) := (hcomm' _ _).inv_right
  rw [pairLayer_val, pairCopyEquiv_val]
  exact MeasureTheory.GibbsMeasure.mul_slabCopy_mul_inv_mul_pow_eq_wallCopy
    (G := type_of% (antidiagShiftAut a b (2 * m) s r H))
    (diagTorusFrameReflect_one_mul_reflectOne (site := site)
        (oddMinus := oddMinus) a b m r hγ hγγ hv) hcomm
    (diagTorusFrameReflectOf_mul_self a b m r hγ hγγ (site := site) (oddMinus := oddMinus) 1)
    (MeasureTheory.GibbsMeasure.conj_mul_conj_eq_one
      (diagTorusFrameReflectOf_mul_self a b m r hγ hγγ (site := site) (oddMinus := oddMinus) 1))
          (n : ℕ) (l : ℕ)
    (Nat.le_of_lt_succ i.isLt)

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The array of a slab of two layers is an array of conjugated wall copies of the cells** (the
arrays "obtained by retaining one layer and reflecting it throughout the straightened torus",
QED3.tex 31a47c5 L2082–2084, for the slabs of height `h' = 2h`, every width `h`): for the copies
`M_{n,l} = S C(T₊, Θ₊; 0, l) S⁻¹ T₊ⁿ` of the slab `n`, `T₊ = antidiagShiftAut H`,

  `∏_l M_{n,l} ∏_{(i, κ')} G(κ'[1 ↦ 2n + i])`
  `  = ∏_{κ''} S W(σ_n κ''₁ → κ''₁) S⁻¹ G(κ''[1 ↦ σ_n κ''₁])`,

`W` the wall copies of `Θ₊`, `Θ₁⁺`, `σ_n (c(l, i)) = 2n + i`
(`conj_slabCopy_mul_pow_eq_conj_wallCopy`, `prod_eq_prod_pairCopy`). -/
theorem prod_plusCopy_pair_eq_prod_conj_wallCopy {v : Fin 3 → Fin 3 → ℤ} {H : ℕ}
    (hv : v 1 0 + v 1 1 = H) {K : ℕ} {N : Fin 3 → ℕ} (hN : N 1 = 2 * K + 1)
    (n : Fin (2 * K + 2))
    (G : (∀ μ, Fin (2 * N μ + 2)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r) :
    ∏ l : Fin (2 * K + 2), (shiftAut (s := s) (r := r)
        (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
      slabCopy (antidiagShiftAut a b (2 * m) s r H)
        (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 (l : ℕ) *
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹ *
      antidiagShiftAut a b (2 * m) s r H ^ (n : ℕ)
        : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
        (fun u ↦ ∏ p : (Fin 2 × ∀ i : Fin 2, Fin (2 * N ((1 : Fin 3).succAbove i) + 2)),
          G (Fin.insertNth 1 (pairLayer hN n p.1) p.2) u) =
      ∏ κ'' : (∀ μ, Fin (2 * N μ + 2)),
        (shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
        MeasureTheory.GibbsMeasure.wallCopy
            (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1)
          (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 1)
          ((pairLayer hN n ((pairCopyEquiv hN).symm (κ'' 1)).2 : ℕ) : ℤ) ((κ'' 1 : ℕ) : ℤ) *
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹
          : MulAut (ConfigEven s
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
          (G (Function.update κ'' 1 (pairLayer hN n ((pairCopyEquiv hN).symm (κ'' 1)).2))) := by
  have e (Mx : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) :
      Mx (fun u ↦ ∏ p : (Fin 2 × ∀ i : Fin 2, Fin (2 * N ((1 : Fin 3).succAbove i) + 2)),
        G (Fin.insertNth 1 (pairLayer hN n p.1) p.2) u) =
        ∏ p : (Fin 2 × ∀ i : Fin 2, Fin (2 * N ((1 : Fin 3).succAbove i) + 2)),
          Mx (G (Fin.insertNth 1 (pairLayer hN n p.1) p.2)) :=
    (congrArg Mx (Finset.prod_fn Finset.univ fun p : (Fin 2 × ∀ i : Fin 2,
      Fin (2 * N ((1 : Fin 3).succAbove i) + 2)) ↦
        G (Fin.insertNth 1 (pairLayer hN n p.1) p.2)).symm).trans (map_prod Mx _ _)
  refine (Finset.prod_congr rfl fun l _ ↦ e _).trans
    (Eq.trans ?_ (prod_eq_prod_pairCopy hN _).symm)
  refine Finset.prod_congr rfl fun l _ ↦ Finset.prod_congr rfl fun p _ ↦ ?_
  have h1 : ((Fin.insertNth 1 (pairCopyEquiv hN (l, p.1)) p.2 : ∀ μ, Fin (2 * N μ + 2)) 1 : ℕ) =
      (pairCopyEquiv hN (l, p.1) : ℕ) := by rw [Fin.insertNth_apply_same]
  have h2 : (pairLayer hN n ((pairCopyEquiv hN).symm
      ((Fin.insertNth 1 (pairCopyEquiv hN (l, p.1)) p.2 : ∀ μ, Fin (2 * N μ + 2)) 1)).2 : ℕ) =
      (pairLayer hN n p.1 : ℕ) := by rw [Fin.insertNth_apply_same, Equiv.symm_apply_apply]
  refine (DFunLike.congr_fun (conj_slabCopy_mul_pow_eq_conj_wallCopy (site := site)
      (oddMinus := oddMinus) a b m r hγ hγγ
      hv hN n l p.1)
    _).trans ?_
  rw [update_insertNth_pairCopy hN n l p, h1, h2]

end PlusWallPairs

/-! ### The conjugated wall copies of `ℓ₊` in the frame of the chessboard at `u`, `u₀ + u₁ = 1` -/

section PlusWallFrame

open MeasureTheory.GibbsMeasure (cellMove)

variable (a b m : ℕ) (h : Fin 3 → ℕ) {site oddMinus : Bool} (N : Fin 3 → ℕ)
  {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m]

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
open Classical in
include hγ hγγ in
/-- **The conjugated wall copies `S W S⁻¹` of `ℓ₊` act by a pullback on the scalar factors**
(words in translations and reflections; `MeasureTheory.GibbsMeasure.wallCopy_induction`). -/
theorem isScalarPullback_conj_wallCopy (v : Fin 3 → Fin 3 → ℤ) (j l : ℤ) :
    IsScalarPullback _ r ⇑(shiftAut (s := s) (r := r)
      (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
      MeasureTheory.GibbsMeasure.wallCopy (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1)
        (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 1) j l *
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹
        : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) := by
  have hΘ : IsScalarPullback _ r ⇑(diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1) :=
    isScalarPullback_reflectFun _ _ _
  have hC : IsScalarPullback _ r ⇑(MeasureTheory.GibbsMeasure.wallCopy
      (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1)
      (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 1) j l) :=
    MeasureTheory.GibbsMeasure.wallCopy_induction
      (G := type_of% (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1))
      (fun e ↦ IsScalarPullback _ r ⇑e) isScalarPullback_id (fun x y hx hy ↦ hy.comp hx)
      (diagTorusFrameReflectOf_mul_self a b m r hγ hγγ (site := site) (oddMinus := oddMinus) 1)
      (MeasureTheory.GibbsMeasure.conj_mul_conj_eq_one
        (diagTorusFrameReflectOf_mul_self a b m r hγ hγγ (site := site)
            (oddMinus := oddMinus) 1)) hΘ
      ((isScalarPullback_shiftFun _).comp (hΘ.comp (isScalarPullback_shiftFun _))) j l
  exact ((isScalarPullback_shiftFun _).comp hC).comp (isScalarPullback_shiftFun _)

variable [∀ i, NeZero (N i)]

open Classical in
/-- **The conjugated wall copies of `ℓ₊` carry the cell-local insertions**: if `T_{-u} x` is
local in the open cell `κ''[1 ↦ j]` of widths `h`, then `T_{-u} (S W S⁻¹ x)`,
`W = wallCopy(Θ₊, Θ₁⁺; j, κ''₁)`, is local in the open cell `κ''`
(`shiftAut_neg_mul_conj_wallCopy`, `DiagTorusCellLocalAt.wallCopy`). -/
theorem diagTorusCellLocalOfWidth_shiftAut_conj_wallCopy (ha : a = N 0 * h 0)
    (hb : b = N 1 * h 1) (hm : m = N 2 * h 2) {v k : Fin 3 → Fin 3 → ℤ}
    (hv : ∀ i, v i 0 - v i 1 = k i 0 * h 0 ∧ v i 0 + v i 1 = k i 1 * h 1 ∧ v i 2 = k i 2 * h 2)
    (hk : ∀ i, k i i = 1) {u : Fin 3 → ℤ} (hu : u 0 + u 1 = 1) (κ'' : ∀ i, Fin (2 * N i))
    (j : Fin (2 * N 1))
    {x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hx : DiagTorusCellLocalOfWidth a b m h site oddMinus s r (Function.update κ'' 1 j 0)
      (Function.update κ'' 1 j 1) (Function.update κ'' 1 j 2) (shiftAut (QuotientAddGroup.mk'
        (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) x)) :
    DiagTorusCellLocalOfWidth a b m h site oddMinus s r (κ'' 0) (κ'' 1) (κ'' 2)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-u))
        ((shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
          MeasureTheory.GibbsMeasure.wallCopy
              (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1)
            (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 1) ((j : ℕ) : ℤ)
                ((κ'' 1 : ℕ) : ℤ) *
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹
            : MulAut (ConfigEven s
              (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) x)) := by
  have hM : shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-u))
        ((shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
          MeasureTheory.GibbsMeasure.wallCopy
              (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1)
            (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 1) ((j : ℕ) : ℤ)
                ((κ'' 1 : ℕ) : ℤ) *
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹
            : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) x) =
      MeasureTheory.GibbsMeasure.wallCopy (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1)
        (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 1) ((j : ℕ) : ℤ)
            ((κ'' 1 : ℕ) : ℤ)
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
          (-u)) x) :=
    DFunLike.congr_fun
      (shiftAut_neg_mul_conj_wallCopy (site := site)
          (oddMinus := oddMinus) a b m r hγ hγγ v hu ((j : ℕ) : ℤ)
          ((κ'' 1 : ℕ) : ℤ))
      x
  rw [hM]
  have h1 := (diagTorusCellLocalAt_natCast_iff a b m h N (Function.update κ'' 1 j) _).2 hx
  rw [natCast_update_eq] at h1
  have h2 := DiagTorusCellLocalAt.wallCopy a b m h N r hγ hγγ ha hb hm hv hk 1 _ _
    ((κ'' 1 : ℕ) : ℤ) h1
  rw [Function.update_eq_self_iff.2 rfl] at h2
  exact (diagTorusCellLocalAt_natCast_iff a b m h N κ'' _).1 h2

open Classical in
/-- **The conjugated wall copies of `ℓ₊` carry the growth on the cells** (the growth form of
`diagTorusCellLocalOfWidth_shiftAut_conj_wallCopy`, `DiagTorusCellGrowthAt.wallCopy`). -/
theorem isGrowthIns_diagTorusCellCellsOfWidth_shiftAut_conj_wallCopy (ha : a = N 0 * h 0)
    (hb : b = N 1 * h 1) (hm : m = N 2 * h 2) {v k : Fin 3 → Fin 3 → ℤ}
    (hv : ∀ i, v i 0 - v i 1 = k i 0 * h 0 ∧ v i 0 + v i 1 = k i 1 * h 1 ∧ v i 2 = k i 2 * h 2)
    (hk : ∀ i, k i i = 1) {u : Fin 3 → ℤ} (hu : u 0 + u 1 = 1) {η : ℝ} (hη : 0 ≤ η)
    (κ'' : ∀ i, Fin (2 * N i)) (j : Fin (2 * N 1))
    {x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hx : IsGrowthIns _ (diagTorusCellCellsOfWidth a b m h site oddMinus (Function.update κ'' 1 j 0)
      (Function.update κ'' 1 j 1) (Function.update κ'' 1 j 2)) η (shiftAut (QuotientAddGroup.mk'
        (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) x)) :
    IsGrowthIns _ (diagTorusCellCellsOfWidth a b m h site oddMinus (κ'' 0) (κ'' 1) (κ'' 2)) η
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-u))
        ((shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
          MeasureTheory.GibbsMeasure.wallCopy
              (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1)
            (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 1) ((j : ℕ) : ℤ)
                ((κ'' 1 : ℕ) : ℤ) *
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹
            : MulAut (ConfigEven s
              (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) x)) := by
  have hM : shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-u))
        ((shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
          MeasureTheory.GibbsMeasure.wallCopy
              (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1)
            (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 1) ((j : ℕ) : ℤ)
                ((κ'' 1 : ℕ) : ℤ) *
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹
            : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) x) =
      MeasureTheory.GibbsMeasure.wallCopy (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1)
        (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 1) ((j : ℕ) : ℤ)
            ((κ'' 1 : ℕ) : ℤ)
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
          (-u)) x) :=
    DFunLike.congr_fun
      (shiftAut_neg_mul_conj_wallCopy (site := site)
          (oddMinus := oddMinus) a b m r hγ hγγ v hu ((j : ℕ) : ℤ)
          ((κ'' 1 : ℕ) : ℤ))
      x
  rw [hM]
  have h1 := (diagTorusCellGrowthAt_natCast_iff a b m h N (Function.update κ'' 1 j) _).2 hx
  rw [natCast_update_eq] at h1
  have h2 := DiagTorusCellGrowthAt.wallCopy a b m h N hγ hγγ hη ha hb hm hv hk 1 _ _
    ((κ'' 1 : ℕ) : ℤ) h1
  rw [Function.update_eq_self_iff.2 rfl] at h2
  exact (diagTorusCellGrowthAt_natCast_iff a b m h N κ'' _).1 h2

omit [∀ i, NeZero (N i)] in
open Classical in
/-- **The fold of a conjugated wall copy of `ℓ₊` is the fold of the original** (the seminorm of a
copy is the seminorm of the original, QED3.tex 31a47c5 L2025–2041, read in the frame of the
chessboard at `u`, `u₀ + u₁ = 1`): `Z^u[Fold_{κ''} S W S⁻¹ Y] = Z^u[Fold_{κ''[1 ↦ j]} Y]` on
`τ_{-u}^* τ_D`, `W = wallCopy(Θ₊, Θ₁⁺; j, κ''₁)`, any vectors `v`
(`chamberFunctional_pullback_translate_prod_cellMove`, `shiftAut_neg_mul_conj_wallCopy`,
`cellMove_update_one_wallCopy`, `cellMove_cellMove_wallCopy_diagTorusFrame`). -/
theorem chamberFunctional_translate_prod_cellMove_conj_wallCopy (v : Fin 3 → Fin 3 → ℤ)
    {u : Fin 3 → ℤ} (hu : u 0 + u 1 = 1)
    {w : Fin 4 → ℝ} {ρ : ℝ} (M : ℝ) (hr : 0 < r) (κ'' : ∀ i, Fin (2 * N i))
    (j : Fin (2 * N 1))
    (Y : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
            (-u)))
          (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
        (fun c j i x ↦
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
            (-u))).symm
          (MeasureTheory.GibbsMeasure.wallCopy
              (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
            (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c) ((j : ℕ) : ℤ)
                ((i : ℕ) : ℤ)
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-u)) x))) κ''
        ((shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
          MeasureTheory.GibbsMeasure.wallCopy
              (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1)
            (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 1) ((j : ℕ) : ℤ)
                ((κ'' 1 : ℕ) : ℤ) *
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹
            : MulAut (ConfigEven s
              (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) Y) κ') q : _)) =
      chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
            (-u)))
          (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
        (fun c j i x ↦
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
            (-u))).symm
          (MeasureTheory.GibbsMeasure.wallCopy
              (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
            (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c) ((j : ℕ) : ℤ)
                ((i : ℕ) : ℤ)
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-u)) x))) (Function.update κ'' 1 j) Y κ') q : _)) := by
  rw [chamberFunctional_pullback_translate_prod_cellMove N r M hr
      (diagTorusBackground a b (2 * m) 1 1 1) u
      (fun c j i x ↦ MeasureTheory.GibbsMeasure.wallCopy
          (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
        (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c) ((j : ℕ) : ℤ)
            ((i : ℕ) : ℤ) x) _ κ'',
    chamberFunctional_pullback_translate_prod_cellMove N r M hr
      (diagTorusBackground a b (2 * m) 1 1 1) u
      (fun c j i x ↦ MeasureTheory.GibbsMeasure.wallCopy
          (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
        (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c) ((j : ℕ) : ℤ)
            ((i : ℕ) : ℤ) x) Y
      (Function.update κ'' 1 j)]
  have hM : shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-u))
        ((shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
          MeasureTheory.GibbsMeasure.wallCopy
              (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1)
            (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 1) ((j : ℕ) : ℤ)
                ((κ'' 1 : ℕ) : ℤ) *
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹
            : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) Y) =
      MeasureTheory.GibbsMeasure.wallCopy (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1)
        (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 1) ((j : ℕ) : ℤ)
            ((κ'' 1 : ℕ) : ℤ)
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
          (-u)) Y) :=
    DFunLike.congr_fun
      (shiftAut_neg_mul_conj_wallCopy (site := site)
          (oddMinus := oddMinus) a b m r hγ hγγ v hu ((j : ℕ) : ℤ)
          ((κ'' 1 : ℕ) : ℤ))
      Y
  rw [hM]
  have e := cellMove_update_one_wallCopy (site := site) (oddMinus := oddMinus) a b m r hγ hγγ v
      (Function.update κ'' 1 j)
      (κ'' 1)
    (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
      (-u)) Y)
  simp only [Function.update_idem, Function.update_eq_self, Function.update_self] at e
  rw [← e]
  refine congrArg (fun X : ConfigEven s
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r ↦
    chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
      (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ (X q : _)))
    (Finset.prod_congr rfl fun κ' _ ↦ ?_)
  exact cellMove_cellMove_wallCopy_diagTorusFrame (site := site)
      (oddMinus := oddMinus) a b m r hγ hγγ v _ κ'' κ' _

end PlusWallFrame

end AbelianGauge

namespace LatticeGauge

section OneLevelUp

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {τ σ : Fin (n + 1)} {m : ℕ}

/-- **A translation raising the diagonal level by one moves the diagonal seam down one level**: if
`u_τ - u_σ ≡ 1 (mod 2m)`, the translate of the seam of the step `-1 → 0` of `x_τ - x_σ` is the
seam times the link field of the gauge `-1` on the level `-1`
(`pullbackLinkField_translate_diagCoordSeam_eq`; the step `-1` is
`pullbackLinkField_translate_diagCoordSeam_of_step`). -/
theorem pullbackLinkField_translate_diagCoordSeam_of_step_one [NeZero m] (hτσ : τ ≠ σ)
    (hd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) {u : Fin (n + 1) → ℤ}
    (hu : ((u τ - u σ : ℤ) : ZMod (2 * m)) = 1) :
    pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
        (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ u)) (diagCoordSeam τ σ hd) =
      diagCoordSeam τ σ hd * gaugeLinkField (QuotientAddGroup.mk' Γ)
        (diagLevelGauge hd fun z ↦ if z = -1 then -1 else 1) := by
  have : Fact (1 < 2 * m) := ⟨by have := NeZero.pos m; omega⟩
  rw [pullbackLinkField_translate_diagCoordSeam_eq hd hτσ u, hu, ZMod.val_one]
  refine congrArg (fun g ↦ diagCoordSeam τ σ hd * gaugeLinkField (QuotientAddGroup.mk' Γ)
    (diagLevelGauge hd g)) (funext fun z ↦ ?_)
  have hn1 : (-1 : ZMod (2 * m)).val = 2 * m - 1 := by
    rw [ZMod.neg_val, ite_eq_right one_ne_zero, ZMod.val_one]
  have hz := z.val_lt
  have e : z = -1 ↔ z.val = 2 * m - 1 := by
    rw [← hn1]; exact (ZMod.val_injective _).eq_iff.symm
  by_cases hz1 : z.val = 2 * m - 1
  · rw [ite_eq_left (by omega), ite_eq_left (e.2 hz1)]
  · rw [ite_eq_right (by omega), ite_eq_right (mt e.1 hz1)]

/-- **The level `o` is a wall of the open diagonal slabs with walls at `o + h ℤ`**, `o = 0` or
(`oddMinus`) `o = -1`: if `h ∣ 2m`, no chamber site of such a slab is at the level `o` (`o = 0`
is `diagCoord_ne_zero_of_mem_diagSlabSites`). -/
theorem diagCoord_ne_of_mem_diagSlabSitesAt (hd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ)
    (oddMinus : Bool) {h : ℕ} (hh : h ∣ 2 * m) {j : ℕ}
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : x ∈ diagSlabSitesAt hd (bif oddMinus then -1 else 0) h j) :
    diagCoord τ σ 0 hd x.1 ≠ bif oddMinus then -1 else 0 := by
  cases oddMinus
  · exact diagCoord_ne_zero_of_mem_diagSlabSites hd hh hx
  obtain ⟨i, hih, -, hi2, hx⟩ := exists_diagCoord_eq_of_mem_diagSlabSitesAt hd true hx
  have hi2 := hi2 rfl
  rw [hx, Bool.cond_true]
  intro h0
  have h1 : ((j * h + (i + 1) : ℕ) : ZMod (2 * m)) = 0 := by
    rw [← add_assoc, Nat.cast_add, h0, Nat.cast_one, neg_add_cancel]
  rw [ZMod.natCast_eq_zero_iff] at h1
  have hi : h ∣ i + 1 := (Nat.dvd_add_right (dvd_mul_left h j)).1 (hh.trans h1)
  have := Nat.le_of_dvd (by omega) hi
  omega

end OneLevelUp

end LatticeGauge

namespace AbelianGauge

open LatticeGauge

/-! ### The background of `D(a, b, c)` under the half-diagonal steps of either sign of `ℓ₋` -/

section HalfStepKind

variable (a b : ℕ)

/-- **The half-diagonal steps move the seam background of `D(a, b, c)` by the gauge of the walls
`ℓ₋ ≡ o`, `ℓ₊ ≡ 0`**, `o = 0` or (`oddMinus`) `o = -1` (for `ea = eb = 1`): if `u` lowers
`ℓ₊ = x₀ + x₁ (mod 2b)` by one, lowers (raises, `oddMinus`) `ℓ₋ = x₀ - x₁ (mod 2a)` by one and
`u₂ = 0`, then `τ_u^* τ_D = τ_D · dg`, `g = -1` on `ℓ₋ ≡ o` times `-1` on `ℓ₊ ≡ 0`
(`oddMinus = false` is `pullbackLinkField_translate_diagTorusBackground_of_step`). -/
theorem pullbackLinkField_translate_diagTorusBackground_of_step_kind [NeZero a] [NeZero b]
    (c : ℕ) (ec : ℤ) (oddMinus : Bool) {u : Fin 3 → ℤ}
    (hum : ((u 0 - u 1 : ℤ) : ZMod (2 * a)) = bif oddMinus then 1 else -1)
    (hup : ((u 0 + u 1 : ℤ) : ZMod (2 * b)) = -1) (hu2 : u 2 = 0) :
    pullbackLinkField (p := QuotientAddGroup.mk' (diagTorus a b c))
        (p' := QuotientAddGroup.mk' (diagTorus a b c))
        (LatticeIsometry.translate _ (QuotientAddGroup.mk' (diagTorus a b c) u))
        (diagTorusBackground a b c 1 1 ec) =
      diagTorusBackground a b c 1 1 ec * gaugeLinkField (QuotientAddGroup.mk' (diagTorus a b c))
        (diagLevelGauge (dvd_sub_of_mem_diagTorus a b c)
            (fun z ↦ if z = (bif oddMinus then -1 else 0) then -1 else 1) *
          fun x ↦ if antidiagCoord 0 1 0 (dvd_add_of_mem_diagTorus a b c) x = 0 then -1
            else 1) := by
  cases oddMinus
  · exact pullbackLinkField_translate_diagTorusBackground_of_step a b c ec hum hup hu2
  simp only [Bool.cond_true] at hum ⊢
  simp only [diagTorusBackground, zpow_one]
  rw [pullbackLinkField_mul, pullbackLinkField_mul, pullbackLinkField_zpow,
    pullbackLinkField_translate_diagCoordSeam_of_step_one (by decide) _ hum,
    pullbackLinkField_translate_antidiagCoordSeam_of_step (by decide) _ hup,
    pullbackLinkField_translate_axisCoordSeam_of_eq_zero _ hu2, gaugeLinkField_mul]
  ac_rfl

end HalfStepKind

end AbelianGauge

namespace AbelianGauge

open LatticeGauge

/-! ### The common offset of the arrays and the chessboard, cells of any widths -/

section WidthOffset

variable (a b m : ℕ) (h : Fin 3 → ℕ) {site oddMinus : Bool} (N : Fin 3 → ℕ)
  {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]

omit [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))] in
/-- **The gauge of the walls `ℓ₋ ≡ o`, `ℓ₊ ≡ 0` is `1` on the open cells of widths `h`** of the
frame of `D(a, b, 2m)`, `o = 0` or (`oddMinus`, the walls of `ℓ₋` at `-1 + h₀ ℤ`) `o = -1`
(`a = N₀ h₀`, `b = N₁ h₁`; the case `h = (2g₀, 2g₁, g₂)`, `o = 0`, is
`wallGauge_eq_one_of_mem_diagTorusCellSites`). -/
theorem wallGauge_eq_one_of_mem_diagTorusCellSitesOfWidth (ha : a = N 0 * h 0)
    (hb : b = N 1 * h 1) {j₀ j₁ j₂ : ℕ}
    {x : ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)}
    (hx : x ∈ diagTorusCellSitesOfWidth a b m h site oddMinus j₀ j₁ j₂) :
    (diagLevelGauge (dvd_sub_of_mem_diagTorus a b (2 * m))
        (fun z ↦ if z = (bif oddMinus then -1 else 0) then -1 else 1) *
      fun x ↦ if antidiagCoord 0 1 0 (dvd_add_of_mem_diagTorus a b (2 * m)) x = 0 then
        (-1 : Circle) else 1) x.1 = 1 := by
  obtain ⟨⟨h₀, h₁⟩, -⟩ := hx
  have e₀ : h 0 ∣ 2 * a := ⟨2 * N 0, by rw [ha]; ring⟩
  have e₁ : h 1 ∣ 2 * b := ⟨2 * N 1, by rw [hb]; ring⟩
  simp only [Pi.mul_apply, diagLevelGauge]
  rw [ite_eq_right (diagCoord_ne_of_mem_diagSlabSitesAt _ oddMinus e₀ h₀),
    ite_eq_right (antidiagCoord_ne_zero_of_mem_antidiagSlabSites _ e₁ h₁), mul_one]

variable [NeZero a] [NeZero b]

open Classical in
/-- **The background of the arrays of the fold along `ℓ₊` is the background of the chessboard at
`u`, cells of any widths**, for `u₀ + u₁ = 1`, `u₂ = 0` and `ℓ₋(u) ≡ -1` (`u = e₁`) or, the walls
of `ℓ₋` at `-1 + h₀ ℤ` (`oddMinus`), `ℓ₋(u) ≡ 1` (`u = e₀`) (the case `h = (2g₀, 2g₁, g₂)`,
`u = e₁`, is `chamberFunctional_diagTorus_shiftAut_antidiag_eq_translate`): for integrands `G_κ`
with local truncations `X_{R,κ} = t_{R,κ} G_κ` in the cells of widths `h` moved by `u`,
`Z_{τ_D}[T_w ∏_κ G_κ] = Z_{τ_{-u}^* τ_D}[∏_κ G_κ]`, `w = (b - 1)(e₀ + e₁)`
(`pullbackLinkField_translate_diagTorusBackground_of_step_kind` at `w + u`,
`wallGauge_eq_one_of_mem_diagTorusCellSitesOfWidth`, `gaugeAut_eq_self_of_isLocalIns_smul`). -/
theorem chamberFunctional_diagTorus_shiftAut_antidiag_eq_translate_ofWidth (ha : a = N 0 * h 0)
    (hb : b = N 1 * h 1) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) {u : Fin 3 → ℤ}
    (hu : u 0 + u 1 = 1) (hu2 : u 2 = 0)
    (hum : ((u 0 - u 1 : ℤ) : ZMod (2 * a)) = bif oddMinus then 1 else -1)
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    {X : ℕ → (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hX : ∀ R κ, DiagTorusCellLocalOfWidth a b m h site oddMinus s r (κ 0) (κ 1) (κ 2)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) (X R κ)))
    {t : ℕ → (∀ i, Fin (2 * N i)) → Configuration (fun μ ↦ QuotientAddGroup.mk'
      (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1)) r 1 → ℝ}
    (ht : ∀ R κ c, (X R κ c).1 = ((t R κ c : ℝ) : ℂ) • (G κ c).1)
    (htl : ∀ κ c, ∀ᶠ R in atTop, t R κ c = 1) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r
        (fun q ↦ ((shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
          (((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1))) (∏ κ, G κ)) q : _)) =
      chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)))
          (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ, G κ) q : _)) := by
  have hb1 : 1 ≤ b := Nat.pos_of_neZero b
  have hsplit : shiftAut (s := s) (r := r)
      (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1))) =
      shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        ((((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) + u)) *
      shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) := by
    rw [shiftAut_mul, ← map_add, add_neg_cancel_right]
  have hv0 : ((((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) + u : Fin 3 → ℤ) 0 =
      ((b - 1 : ℕ) : ℤ) + u 0 := by simp
  have hv1 : ((((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) + u : Fin 3 → ℤ) 1 =
      ((b - 1 : ℕ) : ℤ) + u 1 := by simp
  have hum' : ((((((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) + u :
      Fin 3 → ℤ) 0 - ((((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) + u :
      Fin 3 → ℤ) 1 : ℤ) : ZMod (2 * a)) = bif oddMinus then 1 else -1 := by
    rw [hv0, hv1, add_sub_add_left_eq_sub]
    exact hum
  have hup : ((((((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) + u :
      Fin 3 → ℤ) 0 + ((((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) + u :
      Fin 3 → ℤ) 1 : ℤ) : ZMod (2 * b)) = -1 := by
    have e : ((b - 1 : ℕ) : ℤ) + u 0 + (((b - 1 : ℕ) : ℤ) + u 1) = ((2 * b : ℕ) : ℤ) + -1 := by
      omega
    rw [hv0, hv1, e, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, zero_add, Int.cast_neg,
      Int.cast_one]
  have hu2' : ((((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) + u :
      Fin 3 → ℤ) 2 = 0 := by simp [hu2]
  have hgauge : gaugeAut s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r
      (diagLevelGauge (dvd_sub_of_mem_diagTorus a b (2 * m))
          (fun z ↦ if z = (bif oddMinus then -1 else 0) then -1 else 1) *
        fun x ↦ if antidiagCoord 0 1 0 (dvd_add_of_mem_diagTorus a b (2 * m)) x = 0 then
          (-1 : Circle) else 1)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) (∏ κ, G κ)) =
      shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) (∏ κ, G κ) := by
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun κ _ ↦ ?_
    obtain ⟨φ, hφ⟩ := isScalarPullback_shiftFun (s := s) (r := r)
      (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u))
    exact gaugeAut_eq_self_of_isLocalIns_smul (fun R ↦ hX R κ) (t := fun R c ↦ t R κ (φ c))
      (fun R c ↦ hφ (G κ) (X R κ) (t R κ) (ht R κ) c) (fun c ↦ (htl κ (φ c)).exists)
      (mul_one 1) fun x hx ↦ wallGauge_eq_one_of_mem_diagTorusCellSitesOfWidth (site := site)
          (oddMinus := oddMinus) a b m h N ha hb hx
  rw [hsplit, MulAut.mul_apply, chamberFunctional_shiftAut_eq_gaugeAut γ w ρ M hr
    (pullbackLinkField_translate_diagTorusBackground_of_step_kind a b (2 * m) 1 oddMinus hum' hup
      hu2'),
    hgauge]
  exact chamberFunctional_shiftAut γ w ρ M _ hr _ _

end WidthOffset

/-! ### The arrays of wall copies along `ℓ₊` -/

section WallCopyArray

open MeasureTheory.GibbsMeasure (cellMove)

variable (a b m : ℕ) (h : Fin 3 → ℕ) {site oddMinus : Bool} (N : Fin 3 → ℕ)
  {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m] [∀ i, NeZero (N i)]

open Classical in
/-- **The folds of the truncations converge at the translated offsets** (the limit inside
`norm_chamberFunctional_diagTorus_translate_le_prod_cellMove_wallCopy_of_growth`): if
`X_R = t_R · X₀` with `|t_R| ≤ 1`, `t_R → 1` eventually, `T_{-u} X_R` local in the open cell `κ`
of widths `h` and `T_{-u} X₀` of growth `e^{(1/2 - ε) ∑ F²}` on it, then
`Z^u[Fold^u_κ X_R] → Z^u[Fold^u_κ X₀]` on `τ_{-u}^* τ_D`
(`chamberFunctional_pullback_translate_prod_cellMove`,
`tendsto_chamberFunctional_prod_cellMove_wallCopy`). -/
theorem tendsto_chamberFunctional_translate_prod_cellMove_wallCopy (ha : a = N 0 * h 0)
    (hb : b = N 1 * h 1) (hm : m = N 2 * h 2) {v k : Fin 3 → Fin 3 → ℤ}
    (hv : ∀ i, v i 0 - v i 1 = k i 0 * h 0 ∧ v i 0 + v i 1 = k i 1 * h 1 ∧ v i 2 = k i 2 * h 2)
    (hk : ∀ i, k i i = 1) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) (u : Fin 3 → ℤ)
    {κ : ∀ i, Fin (2 * N i)}
    {X : ℕ → ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    {X₀ : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hX : ∀ R, DiagTorusCellLocalOfWidth a b m h site oddMinus s r (κ 0) (κ 1) (κ 2)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) (X R)))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (hX₀ : IsGrowthIns _ (diagTorusCellCellsOfWidth a b m h site oddMinus (κ 0) (κ 1) (κ 2))
        (1 / 2 - ε)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) X₀))
    {t : ℕ → Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
      (Pi.single μ 1)) r 1 → ℝ}
    (ht : ∀ R c, (X R c).1 = ((t R c : ℝ) : ℂ) • (X₀ c).1)
    (ht1 : ∀ R c, |t R c| ≤ 1) (htl : ∀ c, ∀ᶠ R in atTop, t R c = 1) :
    Tendsto (fun R : ℕ ↦ chamberFunctional
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
      (pullbackLinkField (LatticeIsometry.translate
        (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
        (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)))
        (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
      (fun c j i x ↦
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u))).symm
        (MeasureTheory.GibbsMeasure.wallCopy
            (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
          (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c) ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) x)))
      κ (X R) κ') q : _))) atTop (𝓝 (chamberFunctional
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
      (pullbackLinkField (LatticeIsometry.translate
        (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
        (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)))
        (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
      (fun c j i x ↦
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u))).symm
        (MeasureTheory.GibbsMeasure.wallCopy
            (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
          (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c) ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) x)))
      κ X₀ κ') q : _)))) := by
  obtain ⟨φ, hφ⟩ := isScalarPullback_shiftFun (s := s) (r := r)
    (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
    (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u))
  have key := tendsto_chamberFunctional_prod_cellMove_wallCopy a b m h N r hγ hγγ ha hb hm hv
    hk w ρ M (diagTorusBackground a b (2 * m) 1 1 1) hr (κ₀ := κ)
    (X := fun R ↦ shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u))
      (X R))
    (X₀ := shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) X₀)
    hX hε hε' hX₀ (t := fun R c ↦ t R (φ c))
    (fun R c ↦ hφ X₀ (X R) (t R) (ht R) c) (fun R c ↦ ht1 R (φ c)) (fun c ↦ htl (φ c))
  rw [chamberFunctional_pullback_translate_prod_cellMove N r M hr
      (diagTorusBackground a b (2 * m) 1 1 1) u _ X₀ κ]
  exact key.congr fun R ↦
    (chamberFunctional_pullback_translate_prod_cellMove N r M hr
      (diagTorusBackground a b (2 * m) 1 1 1) u _ (X R) κ).symm

open Classical in
open scoped ComplexOrder in
/-- **The folded partition functions at the translated offsets are nonnegative beyond the bounded
class** ([QED3] `eq:slab-chessboard-norm`, QED3.tex 31a47c5 L2042–2044, for integrands of growth
with local truncations, cells of widths under `hv`, `hk`): the limit of
`chamberFunctional_diagTorus_translate_prod_cellMove_wallCopy_nonneg` at the truncations
(`tendsto_chamberFunctional_translate_prod_cellMove_wallCopy`). -/
theorem chamberFunctional_diagTorus_translate_prod_cellMove_wallCopy_nonneg_of_growth
    (ha : a = N 0 * h 0) (hb : b = N 1 * h 1) (hm : m = N 2 * h 2) {v k : Fin 3 → Fin 3 → ℤ}
    (hv : ∀ i, v i 0 - v i 1 = k i 0 * h 0 ∧ v i 0 + v i 1 = k i 1 * h 1 ∧ v i 2 = k i 2 * h 2)
    (hk : ∀ i, k i i = 1) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ)
    (hr : 0 < r) (u : Fin 3 → ℤ)
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    {X : ℕ → (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hX : ∀ R κ, DiagTorusCellLocalOfWidth a b m h site oddMinus s r (κ 0) (κ 1) (κ 2)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) (X R κ)))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (hG : ∀ κ, IsGrowthIns _ (diagTorusCellCellsOfWidth a b m h site oddMinus (κ 0) (κ 1) (κ 2))
        (1 / 2 - ε)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) (G κ)))
    {t : ℕ → (∀ i, Fin (2 * N i)) → Configuration (fun μ ↦ QuotientAddGroup.mk'
      (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1)) r 1 → ℝ}
    (ht : ∀ R κ c, (X R κ c).1 = ((t R κ c : ℝ) : ℂ) • (G κ c).1)
    (ht1 : ∀ R κ c, |t R κ c| ≤ 1) (htl : ∀ κ c, ∀ᶠ R in atTop, t R κ c = 1)
    (κ : ∀ i, Fin (2 * N i)) :
    0 ≤ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)))
          (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
        (fun c j i x ↦
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u))).symm
          (MeasureTheory.GibbsMeasure.wallCopy
              (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
            (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c) ((j : ℕ) : ℤ)
                ((i : ℕ) : ℤ)
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) x)))
        κ (G κ) κ') q : _)) :=
  ge_of_tendsto' (tendsto_chamberFunctional_translate_prod_cellMove_wallCopy (site := site)
      (oddMinus := oddMinus) a b m h
      N r hγ hγγ ha
    hb hm hv hk w ρ M hr u (X := fun R ↦ X R κ) (fun R ↦ hX R κ) hε hε' (hG κ)
    (t := fun R ↦ t R κ) (fun R c ↦ ht R κ c) (fun R c ↦ ht1 R κ c) (fun c ↦ htl κ c)) fun R ↦
    chamberFunctional_diagTorus_translate_prod_cellMove_wallCopy_nonneg a b m h N r hγ hγγ ha hb
      hm hv hk hw hρ M hr u (X R) (hX R) κ

open Classical in
open scoped ComplexOrder in
/-- **The chessboard bound of an array of wall copies along `ℓ₊` on the growth class, cells of
any widths** (a step of the proof of [QED3, eq:slab-chessboard-diagonal], QED3.tex 31a47c5
L2081–2084: "apply the same inequality to each such array"; the copies of L2023–2030 for every
width): for cell integrands `G_κ` with local truncations `X_{R,κ} = t_{R,κ} G_κ` and growth
`e^{(1/2 - ε) ∑ F²}` of `T_{-u} G_κ` in the open cells of widths `h` moved by `u` (`u₀ + u₁ = 1`,
`u₂ = 0`, `ℓ₋(u) ≡ -1`, or `≡ 1` for the walls of `ℓ₋` at `-1 + h₀ ℤ`, `oddMinus`), and any
choice `σ` of a source layer for every cell, the array of the conjugated wall copies
`S W(σ κ'' → κ''₁) S⁻¹ G_{κ''[1 ↦ σ κ'']}` (`S = T_{e₀}`, `W` the wall copies of `Θ₊`, `Θ₁⁺`),
at `T_w`, `w = (b - 1)(e₀ + e₁)`, on `τ_D`:

  `|Z_D[T_w ∏_{κ''} S W S⁻¹ G_{κ''[1 ↦ σ κ'']}]| ≤ ∏_{κ''} Z^u[Fold G_{κ''[1 ↦ σ κ'']}]^{1/N}`

(`chamberFunctional_diagTorus_shiftAut_antidiag_eq_translate_ofWidth`,
`norm_chamberFunctional_diagTorus_translate_le_prod_cellMove_wallCopy_of_growth`,
`diagTorusCellLocalOfWidth_shiftAut_conj_wallCopy`,
`isGrowthIns_diagTorusCellCellsOfWidth_shiftAut_conj_wallCopy`,
`chamberFunctional_translate_prod_cellMove_conj_wallCopy`). -/
theorem norm_chamberFunctional_diagTorus_wallCopyArray_le_of_growth (ha : a = N 0 * h 0)
    (hb : b = N 1 * h 1) (hm : m = N 2 * h 2) {v k : Fin 3 → Fin 3 → ℤ}
    (hv : ∀ i, v i 0 - v i 1 = k i 0 * h 0 ∧ v i 0 + v i 1 = k i 1 * h 1 ∧ v i 2 = k i 2 * h 2)
    (hk : ∀ i, k i i = 1) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ)
    (hr : 0 < r) {u : Fin 3 → ℤ} (hu : u 0 + u 1 = 1) (hu2 : u 2 = 0)
    (hum : ((u 0 - u 1 : ℤ) : ZMod (2 * a)) = bif oddMinus then 1 else -1)
    (σ : (∀ i, Fin (2 * N i)) → Fin (2 * N 1))
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    {X : ℕ → (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hX : ∀ R κ, DiagTorusCellLocalOfWidth a b m h site oddMinus s r (κ 0) (κ 1) (κ 2)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-u)) (X R κ)))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (hG : ∀ κ, IsGrowthIns _ (diagTorusCellCellsOfWidth a b m h site oddMinus (κ 0) (κ 1) (κ 2))
        (1 / 2 - ε)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-u)) (G κ)))
    {t : ℕ → (∀ i, Fin (2 * N i)) → Configuration (fun μ ↦ QuotientAddGroup.mk'
      (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1)) r 1 → ℝ}
    (ht : ∀ R κ c, (X R κ c).1 = ((t R κ c : ℝ) : ℂ) • (G κ c).1)
    (ht1 : ∀ R κ c, |t R κ c| ≤ 1) (htl : ∀ κ c, ∀ᶠ R in atTop, t R κ c = 1) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (diagTorusBackground a b (2 * m) 1 1 1) r
          (fun q ↦ ((shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
            (((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)))
            (∏ κ'' : (∀ i, Fin (2 * N i)), (shiftAut (s := s) (r := r)
                (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
              (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
              MeasureTheory.GibbsMeasure.wallCopy
                  (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1)
                (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 1) ((σ κ'' : ℕ) : ℤ)
                ((κ'' 1 : ℕ) : ℤ) *
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (Pi.single 0 1)))⁻¹
                : MulAut (ConfigEven s
                  (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
              (G (Function.update κ'' 1 (σ κ''))))) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ'' : (∀ i, Fin (2 * N i)),
        chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-u)))
            (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-u))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
                (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
              (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c) ((j : ℕ) : ℤ)
                  ((i : ℕ) : ℤ)
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (-u)) x))) (Function.update κ'' 1 (σ κ''))
          (G (Function.update κ'' 1 (σ κ''))) κ') q : _)) ^
            (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)) := by
  choose φ hφ using fun κ'' : (∀ i, Fin (2 * N i)) ↦ by
    have h := isScalarPullback_conj_wallCopy (site := site) (oddMinus := oddMinus) a b m r hγ hγγ v
        ((σ κ'' : ℕ) : ℤ)
        ((κ'' 1 : ℕ) : ℤ)
    unfold IsScalarPullback at h
    exact h
  have hsc (R : ℕ) (κ'' : ∀ i, Fin (2 * N i)) (c : Configuration (fun μ ↦ QuotientAddGroup.mk'
      (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1)) r 1) :
      ((shiftAut (s := s) (r := r)
                (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
              (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
              MeasureTheory.GibbsMeasure.wallCopy
                  (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1)
                (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 1) ((σ κ'' : ℕ) : ℤ)
                ((κ'' 1 : ℕ) : ℤ) *
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (Pi.single 0 1)))⁻¹
                : MulAut (ConfigEven s
                  (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
          (X R (Function.update κ'' 1 (σ κ''))) c).1 =
      ((t R (Function.update κ'' 1 (σ κ'')) (φ κ'' c) : ℝ) : ℂ) •
        ((shiftAut (s := s) (r := r)
                (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
              (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
              MeasureTheory.GibbsMeasure.wallCopy
                  (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1)
                (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 1) ((σ κ'' : ℕ) : ℤ)
                ((κ'' 1 : ℕ) : ℤ) *
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (Pi.single 0 1)))⁻¹
                : MulAut (ConfigEven s
                  (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
          (G (Function.update κ'' 1 (σ κ''))) c).1 :=
    hφ κ'' (G (Function.update κ'' 1 (σ κ''))) (X R (Function.update κ'' 1 (σ κ'')))
      (t R (Function.update κ'' 1 (σ κ''))) (ht R _) c
  rw [chamberFunctional_diagTorus_shiftAut_antidiag_eq_translate_ofWidth (site := site)
      (oddMinus := oddMinus) a b m h N r
      ha hb w ρ M
      hr hu hu2 hum _ (X := fun R κ'' ↦ (shiftAut (s := s) (r := r)
                (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
              (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
              MeasureTheory.GibbsMeasure.wallCopy
                  (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1)
                (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 1) ((σ κ'' : ℕ) : ℤ)
                ((κ'' 1 : ℕ) : ℤ) *
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (Pi.single 0 1)))⁻¹
                : MulAut (ConfigEven s
                  (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
          (X R (Function.update κ'' 1 (σ κ''))))
      (fun R κ'' ↦ diagTorusCellLocalOfWidth_shiftAut_conj_wallCopy
          (site := site) (oddMinus := oddMinus) a b m h N r hγ hγγ ha hb hm hv
        hk hu κ'' (σ κ'') (hX R (Function.update κ'' 1 (σ κ''))))
      (t := fun R κ'' c ↦ t R (Function.update κ'' 1 (σ κ'')) (φ κ'' c)) hsc
      (fun κ'' c ↦ htl _ _)]
  refine (norm_chamberFunctional_diagTorus_translate_le_prod_cellMove_wallCopy_of_growth a b m h N
    r hγ hγγ ha hb hm hv hk hw hρ M hr u _
    (fun R κ'' ↦ diagTorusCellLocalOfWidth_shiftAut_conj_wallCopy (site := site)
        (oddMinus := oddMinus) a b m h N r hγ hγγ
        ha hb hm hv
      hk hu κ'' (σ κ'') (hX R (Function.update κ'' 1 (σ κ'')))) hε hε'
    (fun κ'' ↦ isGrowthIns_diagTorusCellCellsOfWidth_shiftAut_conj_wallCopy (site := site)
        (oddMinus := oddMinus) a b m h
        N r hγ hγγ ha
      hb hm hv hk hu (by linarith) κ'' (σ κ'') (hG _))
    (t := fun R κ'' c ↦ t R (Function.update κ'' 1 (σ κ'')) (φ κ'' c)) hsc
    (fun R κ'' c ↦ ht1 R _ _) (fun κ'' c ↦ htl _ _)).trans_eq
    (Finset.prod_congr rfl fun κ'' _ ↦ ?_)
  rw [chamberFunctional_translate_prod_cellMove_conj_wallCopy
      (site := site) (oddMinus := oddMinus) a b m N r hγ hγγ v hu M hr κ''
    (σ κ'') (G (Function.update κ'' 1 (σ κ'')))]

end WallCopyArray

end AbelianGauge

namespace AbelianGauge

open LatticeGauge

/-! ### The arrays of wall copies along `ℓ₊` at the source's class -/

section WallSourceArray

open MeasureTheory.GibbsMeasure (cellMove)

variable (a b m : ℕ) {site oddMinus : Bool} (N : Fin 3 → ℕ) {s : Type*} [Fintype s] [DecidableEq s]
    (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m] [∀ i, NeZero (N i)]

open Classical in
open scoped ComplexOrder in
/-- **The folded partition functions of the source's cell integrands are nonnegative, cells of one
width `H`, odd or even** ([QED3] `eq:slab-chessboard-norm`, QED3.tex 31a47c5 L2042–2044:
"its defining partition function is nonnegative", at the source's class `𝒜(Q_κ)`,
`eq:slab-admissible-product` L1552–1565, with the copies of the reflections in the walls
L2023–2030): for the open cells `Q_κ` of the diagonal frame with doubled offsets
`O = (O₀, 0, O₂) + 2ℓ(u)`, `O₀ = 0` or (`oddMinus`) `-2`, `O₂ = -1` or (`site`) `0`, and doubled
width `2H`, `a = N₀ H`, `b = N₁ H`, `m = N₂ H`, and `G_κ = ι F_κ`, `F_κ ∈ 𝒜_{Γ_κ}(Q_κ)`,
`0 ≤ Z^u[Fold^u_κ G_κ]` on `τ_{-u}^* τ_D`
(`chamberFunctional_diagTorus_translate_prod_cellMove_wallCopy_nonneg_of_growth` at the
truncations, as in
`norm_chamberFunctional_diagTorus_translate_le_prod_cellMove_wallCopy_of_admissible`); every
admissible offset is one of these (`exists_diagFrame_offset_eq`). -/
theorem chamberFunctional_diagTorus_translate_prod_cellMove_wallCopy_nonneg_of_admissible
    {H : ℕ} (ha : a = N 0 * H) (hb : b = N 1 * H) (hm : m = N 2 * H) {w : Fin 4 → ℝ} {ρ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r) (u : Fin 3 → ℤ) {O : Fin 3 → ℤ}
    (hO : ∀ i, O i = ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] i + 2 * dotInt
        (diagFrame i) u)
    {Γ : (∀ i, Fin (2 * N i)) → AddSubgroup (Fin 3 → ℤ)}
    {F : (∀ i, Fin (2 * N i)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible s r (Γ κ)
      (realCell diagFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)))
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ c, (G κ c : ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r (F κ) c)
    (κ : ∀ i, Fin (2 * N i)) :
    0 ≤ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)))
          (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
        (fun c j i x ↦
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u))).symm
          (MeasureTheory.GibbsMeasure.wallCopy
              (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
            (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus
              ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
            ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) x)))
        κ (G κ) κ') q : _)) := by
  have hH : 0 < H := by
    have h := NeZero.pos a
    rw [ha] at h
    exact Nat.pos_of_ne_zero fun h' ↦ by simp [h'] at h
  have hfin (κ : ∀ i, Fin (2 * N i)) : (cellsIn (realCell diagFrame O (2 * (H : ℤ))
      fun i ↦ ((κ i : ℕ) : ℤ)) (1 + 1)).Finite :=
    (finite_boxCells diagFrame_separates _ _ _).subset
      (cellsIn_realCell_subset_boxCells diagFrame O _ _ _)
  obtain ⟨GR, hGR⟩ : ∃ GR : ℕ → (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r,
      ∀ R κ c, (GR R κ c : ExteriorAlgebra ℂ _) =
        quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r
          (curvatureTrunc (cellsIn (realCell diagFrame O (2 * (H : ℤ))
            fun i ↦ ((κ i : ℕ) : ℤ)) (1 + 1)) R (F κ)) c :=
    ⟨fun R κ c ↦ ⟨_, quotRead_mem_even (curvatureTrunc_mem_admissible (hfin κ) (hF κ) R) _ c⟩,
      fun _ _ _ ↦ rfl⟩
  have hO' (i : Fin 3) : O i + 2 * dotInt (diagFrame i) (-u) =
      ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] i := by
    rw [hO i]
    simp only [dotInt, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    ring
  choose ε hε hε' hgr using fun κ ↦
    exists_isGrowthIns_diagTorusCellCellsOfWidth_shiftAut_quotRead (site := site)
        (oddMinus := oddMinus) hH ha hb hm hO' κ
        (hF κ)
  obtain ⟨ε₀, hε₀, hε₀', hε₀κ⟩ := exists_pos_le_half_forall_le hε
  choose t ht ht1 htl using fun κ ↦ exists_quotRead_curvatureTrunc_eq_smul_quotient
    (Γ := diagTorus a b ((2 * m : ℕ) : ℤ)) (r := r) (hfin κ) (F κ)
  exact chamberFunctional_diagTorus_translate_prod_cellMove_wallCopy_nonneg_of_growth
      (site := site) (oddMinus := oddMinus) a b m
    ![H, H, H] N r hγ hγγ ha hb hm (k := ![![1, 1, 0], ![1, 1, 0], ![0, 0, 1]])
    (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> rfl) hw hρ M hr u G (X := GR)
    (fun R κ ↦ diagTorusCellLocalOfWidth_shiftAut_quotRead_curvatureTrunc (site := site)
        (oddMinus := oddMinus) hr ha hb
        hm hO'
      (j := fun i ↦ (κ i : ℕ)) (fun _ ↦ Int.cast_natCast _) (hF κ) R (hGR R κ)) hε₀ hε₀'
    (fun κ ↦ IsGrowthIns.mono_exp (hgr κ (G κ) (hG κ)) (by linarith [hε₀κ κ]))
    (t := fun R κ ↦ t κ R) (fun R κ c ↦ by rw [hGR, hG]; exact ht κ R c)
    (fun R κ c ↦ ht1 κ R c) (fun κ c ↦ htl κ c) κ

open Classical in
open scoped ComplexOrder in
/-- **The chessboard bound of an array of wall copies along `ℓ₊` at the source's class, cells of
one width `H`, odd or even** (a step of the proof of [QED3, eq:slab-chessboard-diagonal], QED3.tex
31a47c5 L2081–2084): for the cell integrands `G_κ = ι F_κ`, `F_κ ∈ 𝒜_{Γ_κ}(Q_κ)`, `Q_κ` the open
cells of the diagonal frame with doubled offsets `O = (-2, 2, -1)` or (`oddMinus`, the walls of
`ℓ₋` at `-1 + H ℤ` in the frame of `D`) `(0, 2, -1)` (`site`: `O₂ = 0`) and width `H`
(`a = N₀ H`, `b = N₁ H`, `m = N₂ H`), `u = e₁` or (`oddMinus`) `u = e₀`, and any choice `σ` of a
source layer for every cell,

  `|Z_D[T_w ∏_{κ''} S W S⁻¹ G_{κ''[1 ↦ σ κ'']}]| ≤ ∏_{κ''} Z^u[Fold G_{κ''[1 ↦ σ κ'']}]^{1/N}`,

the folds with the wall copies of the source (`V₀ = V₁` the translation by `H e₀`, `V₂` by `H e₂`)
(`norm_chamberFunctional_diagTorus_wallCopyArray_le_of_growth` at the truncations `ι F_κ^{(R)}`). -/
theorem norm_chamberFunctional_diagTorus_wallCopyArray_le {H : ℕ} (ha : a = N 0 * H)
    (hb : b = N 1 * H) (hm : m = N 2 * H) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r) {Γ : (∀ i, Fin (2 * N i)) → AddSubgroup (Fin 3 → ℤ)}
    {F : (∀ i, Fin (2 * N i)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible s r (Γ κ)
      (realCell diagFrame ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] (2 * (H : ℤ))
          fun i ↦ ((κ i : ℕ) : ℤ)))
    (σ : (∀ i, Fin (2 * N i)) → Fin (2 * N 1))
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ c, (G κ c : ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r (F κ) c) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (diagTorusBackground a b (2 * m) 1 1 1) r
          (fun q ↦ ((shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
            (((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)))
            (∏ κ'' : (∀ i, Fin (2 * N i)), (shiftAut (s := s) (r := r)
                (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
              (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
              MeasureTheory.GibbsMeasure.wallCopy
                  (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1)
                (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus
                  ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] 1) ((σ κ'' : ℕ) : ℤ)
                ((κ'' 1 : ℕ) : ℤ) *
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (Pi.single 0 1)))⁻¹
                : MulAut (ConfigEven s
                  (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
              (G (Function.update κ'' 1 (σ κ''))))) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ'' : (∀ i, Fin (2 * N i)),
        chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-(bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))))
            (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-(bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
                (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
              (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus
                ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
              ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (-(bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))) x)))
                    (Function.update κ'' 1 (σ κ''))
          (G (Function.update κ'' 1 (σ κ''))) κ') q : _)) ^
            (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)) := by
  have hH : 0 < H := by
    have h := NeZero.pos a
    rw [ha] at h
    exact Nat.pos_of_ne_zero fun h' ↦ by simp [h'] at h
  have hfin (κ : ∀ i, Fin (2 * N i)) : (cellsIn (realCell diagFrame
      ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] (2 * (H : ℤ))
      fun i ↦ ((κ i : ℕ) : ℤ)) (1 + 1)).Finite :=
    (finite_boxCells diagFrame_separates _ _ _).subset
      (cellsIn_realCell_subset_boxCells diagFrame _ _ _ _)
  obtain ⟨GR, hGR⟩ : ∃ GR : ℕ → (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r,
      ∀ R κ c, (GR R κ c : ExteriorAlgebra ℂ _) =
        quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r
          (curvatureTrunc (cellsIn (realCell diagFrame
              ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] (2 * (H :
              ℤ))
            fun i ↦ ((κ i : ℕ) : ℤ)) (1 + 1)) R (F κ)) c :=
    ⟨fun R κ c ↦ ⟨_, quotRead_mem_even (curvatureTrunc_mem_admissible (hfin κ) (hF κ) R) _ c⟩,
      fun _ _ _ ↦ rfl⟩
  choose ε hε hε' hgr using fun κ ↦
    exists_isGrowthIns_diagTorusCellCellsOfWidth_shiftAut_quotRead (site := site)
        (oddMinus := oddMinus) hH ha hb hm
      offset_add_two_mul_dotInt_diagFrame_neg_kind κ (hF κ)
  obtain ⟨ε₀, hε₀, hε₀', hε₀κ⟩ := exists_pos_le_half_forall_le hε
  choose t ht ht1 htl using fun κ ↦ exists_quotRead_curvatureTrunc_eq_smul_quotient
    (Γ := diagTorus a b ((2 * m : ℕ) : ℤ)) (r := r) (hfin κ) (F κ)
  exact norm_chamberFunctional_diagTorus_wallCopyArray_le_of_growth (site := site)
      (oddMinus := oddMinus) a b m ![H, H, H]
      N r hγ hγγ
    ha hb hm (k := ![![1, 1, 0], ![1, 1, 0], ![0, 0, 1]]) (fun i ↦ by fin_cases i <;> simp)
    (fun i ↦ by fin_cases i <;> rfl) hw hρ M hr (by cases oddMinus <;> simp)
        (by cases oddMinus <;> simp)
    (by cases oddMinus <;> simp) σ G (X := GR)
    (fun R κ ↦ diagTorusCellLocalOfWidth_shiftAut_quotRead_curvatureTrunc (site := site)
        (oddMinus := oddMinus) hr ha hb hm
      offset_add_two_mul_dotInt_diagFrame_neg_kind (j := fun i ↦ (κ i : ℕ))
      (fun _ ↦ Int.cast_natCast _) (hF κ) R (hGR R κ)) hε₀ hε₀'
    (fun κ ↦ IsGrowthIns.mono_exp (hgr κ (G κ) (hG κ)) (by linarith [hε₀κ κ]))
    (t := fun R κ ↦ t κ R) (fun R κ c ↦ by rw [hGR, hG]; exact ht κ R c)
    (fun R κ c ↦ ht1 κ R c) (fun κ c ↦ htl κ c)

end WallSourceArray

/-! ### The arrays of the slabs of two layers at the source's class, every width -/

section WallPairArray

open MeasureTheory.GibbsMeasure (slabCopy cellMove)

variable (a b m : ℕ) {site oddMinus : Bool} {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m]

open Classical in
open scoped ComplexOrder in
/-- **The chessboard bound of an array of a slab of two layers at the source's class, every
width** (a step of the proof of [QED3, eq:slab-chessboard-diagonal], QED3.tex 31a47c5 L2081–2084,
"apply the same inequality to each such array", for the slabs of height `h' = 2h` and any width
`h = H`, odd or even): for the cell integrands `G_κ = ι F_κ`, `F_κ ∈ 𝒜_{Γ_κ}(Q_κ)`, `Q_κ` the open
cells of the diagonal frame with doubled offsets `O = (-2, 2, -1)` (or, `site`, `(-2, 2, 0)`) and
width `H`, on the brick `0 ≤ κ_μ < 2N_μ + 2`, `N₁ = 2K + 1`, and the array of the slab `n`,
`Y_n = ∏_l M_{n,l} ∏_{(i, κ')} G(κ'[1 ↦ 2n + i])`, `M_{n,l} = S C(T₊, Θ₊; 0, l) S⁻¹ T₊ⁿ`,
`T₊ = antidiagShiftAut H`, at `T_w` on `τ_D`:

  `|Z_D[T_w Y_n]| ≤ ∏_{κ''} Z^u[Fold G_{κ''[1 ↦ σ_n κ''₁]}]^{1/N}` in `ℂ`,

the folds with the wall copies (`prod_plusCopy_pair_eq_prod_conj_wallCopy`,
`norm_chamberFunctional_diagTorus_wallCopyArray_le`). -/
theorem norm_chamberFunctional_diagTorus_pairArray_le_wallCopy
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)] {H K : ℕ} {N : Fin 3 → ℕ}
    (hN : N 1 = 2 * K + 1) (ha : a = (N 0 + 1) * H) (hb : b = (N 1 + 1) * H)
    (hm : m = (N 2 + 1) * H) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ)
    (hr : 0 < r) {Γ : (∀ i, Fin (2 * N i + 2)) → AddSubgroup (Fin 3 → ℤ)}
    {F : (∀ i, Fin (2 * N i + 2)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible s r (Γ κ)
      (realCell diagFrame ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] (2 * (H : ℤ))
          fun i ↦ ((κ i : ℕ) : ℤ)))
    (G : (∀ i, Fin (2 * N i + 2)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ c, (G κ c : ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r (F κ) c)
    (n : Fin (2 * K + 2)) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (diagTorusBackground a b (2 * m) 1 1 1) r
          (fun q ↦ ((shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
            (((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)))
            (∏ l : Fin (2 * K + 2), (shiftAut (s := s) (r := r)
                (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
              (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
              slabCopy (antidiagShiftAut a b (2 * m) s r H)
                (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 (l : ℕ) *
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (Pi.single 0 1)))⁻¹ *
              antidiagShiftAut a b (2 * m) s r H ^ (n : ℕ)
                : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
              (fun u ↦ ∏ p : (Fin 2 × ∀ i : Fin 2, Fin (2 * N ((1 : Fin 3).succAbove i) + 2)),
                G (Fin.insertNth 1 (pairLayer hN n p.1) p.2) u))) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ'' : (∀ i, Fin (2 * N i + 2)),
        chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-(bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))))
            (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-(bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
                (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
              (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus
                ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
              ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (-(bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))) x)))
          (Function.update κ'' 1 (pairLayer hN n ((pairCopyEquiv hN).symm (κ'' 1)).2))
          (G (Function.update κ'' 1 (pairLayer hN n ((pairCopyEquiv hN).symm (κ'' 1)).2))) κ')
            q : _)) ^ (1 / ((∏ i, (2 * N i + 2) : ℕ) : ℂ)) := by
  rw [prod_plusCopy_pair_eq_prod_conj_wallCopy (site := site) (oddMinus := oddMinus) a b m r hγ hγγ
    (v := ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]]) (H := H) (by simp) hN n G]
  exact norm_chamberFunctional_diagTorus_wallCopyArray_le (site := site)
      (oddMinus := oddMinus) a b m (fun i ↦ N i + 1) r
      hγ hγγ ha hb
    hm hw hρ M hr hF (fun κ'' ↦ pairLayer hN n ((pairCopyEquiv hN).symm (κ'' 1)).2) G hG

end WallPairArray

end AbelianGauge

namespace AbelianGauge

open LatticeGauge

/-! ### `eq:slab-chessboard-diagonal` at `D'(a, b, 2m)` for every height width `h ≥ 2` -/

section WallPairChessboard

open MeasureTheory.GibbsMeasure (slabCopy cellMove)
open Matrix (fromBlocks fromBlocks_neg_anticomm pauli pauli_mul_add_pauli_mul)

variable {a b m : ℕ} {site oddMinus : Bool} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ) ∧ diagPlusNormal ⬝ᵥ v = 0)
  (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))] (r : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) ×
    (Fin 2 ⊕ Fin 2))]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [NeZero a] [NeZero b] [NeZero m]

open Classical in
open scoped ComplexOrder in
include hSec hfin in
/-- **The chessboard estimate of `D'(a, b, 2m)` by the seminorms of `D(a, b, 2m)` for every height
width `h ≥ 2`, odd or even** ([QED3] `eq:slab-chessboard-diagonal`, QED3.tex 31a47c5 L2068–2072,
at `𝕋 = D'`, for the rectangular diagonal tori `a = (N₀ + 1) h`, `b = (N₁ + 1) h`,
`2m = 2(N₂ + 1) h`, `N₁` odd, with the spin matrices `γ_μ = diag(σ_μ, -σ_μ)` (L744); proof
L2081–2084, L2140–2143, with the slab height `h' = 2h` of `prop:slab-fold-holder`, L1940–1988,
and the copies of the reflections in the walls, L2023–2030): for the cell integrands
`G_κ = ι F_κ` of the source's class, `F_κ ∈ 𝒜(Q_κ)` (`eq:slab-admissible-product` L1552–1565),
`Q_κ` the open cells of the diagonal frame (`eq:slab-cells` L2018–2023) with the offsets
`o = (o₋, 1, o₃)`, `o₋ = -1` or (`oddMinus`) `0`, `o₃ = -1/2` or (`site`) `0` (doubled
`(2o₋, 2, 2o₃)`) and width `h`, `0 ≤ κ_a < 2N_a + 2`,

  `|Z_{D'}[∏_κ G_κ]| ≤ ∏_κ ‖G_κ‖_D`,  `‖G‖_D = Z_D[Fold_D G]^{1/N}`, `N = ∏_a (2N_a + 2)`,

`Z_{D'}` on `τ_D(1, 0, 1)` (`χ(b e₊) = +1`), `Z_D` on `τ_{-u}^* τ_D(1, 1, 1)`, `u = e₁` or
(`oddMinus`, the chessboard of `D` with the walls of `ℓ₋` at `-1 + h ℤ`) `u = e₀`, with the folds of
the wall copies of the cells (`eq:slab-chessboard-norm` L2036–2041; `V₀ = V₁` the translation by
`h e₀`, `V₂` by `h e₂`). The fold along `ℓ₊` with two layers per slab
(`norm_chamberFunctional_diagTorus_diagPlus_pow_le_pauli_shift_pair`, slab height `2h > 2`), its
copies read as conjugated wall copies of the layers (`plusCopy_eq_slabCopy`,
`prod_plusCopy_pair_eq_prod_conj_wallCopy`: the translation by two layers `h e₊` is the product of
the two wall reflections of `ℓ₊`, a lattice translation for every `h`), the chessboard of `D` of
each array (`norm_chamberFunctional_diagTorus_pairArray_le_wallCopy`), the exponents
(`prod_prod_update_pairCopy_eq_prod_pow`) and the nonnegative folds
(`chamberFunctional_diagTorus_translate_prod_cellMove_wallCopy_nonneg_of_admissible`). NOT the
source statement in the cells: four offsets and `h ≥ 2` (every `h ≥ 1` and every admissible offset:
`norm_chamberFunctional_diagTorusPrime_le_prod_wallCopy_of_admissible_offset`). -/
theorem norm_chamberFunctional_diagTorus_diagPlus_le_prod_wallCopy_pair [Fact (0 < r)] {H : ℕ}
    (hH : 1 < H) {N : Fin 3 → ℕ} {K : ℕ} (hN : N 1 = 2 * K + 1)
    (ha : a = (N 0 + 1) * H) (hb : b = (N 1 + 1) * H) (hm : m = (N 2 + 1) * H)
    {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ)
    {F : (∀ μ, Fin (2 * N μ + 2)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] (2 * (H : ℤ))
          fun μ ↦
          ((κ μ : ℕ) : ℤ))) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (diagTorusBackground a b (2 * m) 1 0 1) r
        (fun u ↦ ((∏ κ, ⟨quotRead (QuotientAddGroup.mk'
            (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ))) r (F κ) u,
          quotRead_mem_even (hF κ) _ _⟩ : CliffordAlgebra.even (0 : QuadraticForm ℂ
            (((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))) : ExteriorAlgebra ℂ _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-(bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))))
            (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-(bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
              (diagTorusFrameReflectOf a b m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
                (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus c)
              (diagTorusFrameReflectOne a b m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
                (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus
                ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
              ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (-(bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))) x))) κ
          (fun u ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r (F κ) u,
            quotRead_mem_even (hF κ) _ _⟩) κ') q : _)) ^
          (1 / ((∏ i, (2 * N i + 2) : ℕ) : ℂ)) := by
  have hj' : (1 : ℤ) < ((H : ℕ) : ℤ) := by exact_mod_cast hH
  have hx₀ : planeHeight hS (planeCylinderHom S (Pi.single 0 1)) = 1 := by
    rw [planeHeight_planeCylinderHom_diagPlus]
    simp
  have hH' : 2 * ((H : ℕ) : ℤ) =
      planeHeight hS (((H : ℕ) : ℤ) • planeCylinderHom S diagPlusNormal) + diagOfs () := by
    rw [planeHeight_zsmul_diagPlusNormal]
    simp [diagOfs]
  have hoH : diagOfs () + 2 * ((H : ℕ) : ℤ) = 2 * ((H : ℕ) : ℤ) := by simp [diagOfs]
  have hHo : 2 * ((H : ℕ) : ℤ) + diagOfs () = 2 * ((H : ℕ) : ℤ) := by simp [diagOfs]
  have ha' : (2 * (N 0 : ℤ) + 2) * ((H : ℕ) : ℤ) ≤ 2 * (a : ℤ) :=
    le_of_eq (by rw [ha]; push_cast; ring)
  have hb' : (b : ℤ) = (2 * (K : ℤ) + 2) * ((H : ℕ) : ℤ) := by
    rw [hb, hN]
    push_cast
    ring
  have hc' : (2 * (N 2 : ℤ) + 2) * ((H : ℕ) : ℤ) ≤ ((2 * m : ℕ) : ℤ) :=
    le_of_eq (by rw [hm]; push_cast; ring)
  have ho : (![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] : Fin 3 → ℤ) 1 =
      2 * planeHeight hS (planeCylinderHom S (Pi.single 0 1)) := by
    rw [hx₀]; norm_num
  have hfold := norm_chamberFunctional_diagTorus_diagPlus_pow_le_pauli_shift_pair hSec hS hfin r
    w ρ M hj' rfl hH' hoH hHo hN ha' hb' hc' (planeCylinderHom S (Pi.single 0 1)) hx₀ ho 1 1 hw hρ
    hF
  have hO (i : Fin 3) :
      (![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] : Fin 3 → ℤ) i =
      ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] i + 2 * dotInt (diagFrame i)
          (bif oddMinus then Pi.single 0 1 else Pi.single 1 1) := by
    have h := offset_add_two_mul_dotInt_diagFrame_neg_kind (site := site) (oddMinus := oddMinus) i
    simp only [dotInt, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at h ⊢
    linarith
  have hnn (κ : ∀ μ, Fin (2 * N μ + 2)) :=
    chamberFunctional_diagTorus_translate_prod_cellMove_wallCopy_nonneg_of_admissible
        (site := site) (oddMinus := oddMinus) a b m
      (fun i ↦ N i + 1) r isHermitian_fromBlocks_pauli
      (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) ha hb hm hw hρ M Fact.out
      (bif oddMinus then Pi.single 0 1 else Pi.single 1 1) hO hF (fun κ u ↦ ⟨quotRead
      (QuotientAddGroup.mk'
      (diagTorus a b ((2 * m : ℕ) : ℤ))) r (F κ) u, quotRead_mem_even (hF κ) _ _⟩)
      (fun _ _ ↦ rfl) κ
  refine Complex.ofReal_le_prod_cpow_one_div_of_pow_le (norm_nonneg _) hnn
    (by omega : 2 * K + 2 ≠ 0) ?_
  refine hfold.trans ((Finset.prod_le_prod₀ (fun n _ ↦ norm_nonneg _) fun n _ ↦ ?_).trans_eq
    (prod_prod_update_pairCopy_eq_prod_pow hN _))
  simp only [plusCopy_eq_slabCopy hSec hS r isHermitian_fromBlocks_pauli
    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) (g := H)
    (v := ((H : ℕ) : ℤ) • planeCylinderHom S diagPlusNormal) rfl]
  exact Complex.le_prod_rpow_re_of_ofReal_le_prod_cpow (fun κ'' ↦ hnn _)
    (norm_chamberFunctional_diagTorus_pairArray_le_wallCopy (site := site)
        (oddMinus := oddMinus) a b m r
      isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) hN ha hb hm
      hw hρ M Fact.out hF (fun κ u ↦ ⟨quotRead (QuotientAddGroup.mk'
        (diagTorus a b ((2 * m : ℕ) : ℤ))) r (F κ) u, quotRead_mem_even (hF κ) _ _⟩)
      (fun _ _ ↦ rfl) n)

end WallPairChessboard

/-! ### `eq:slab-chessboard-diagonal` at the source torus `D'(n/2, n, n)` for every `h ≥ 2` -/

section WallPairSource

variable {site oddMinus : Bool}

open MeasureTheory.GibbsMeasure (slabCopy cellMove)
open Matrix (fromBlocks fromBlocks_neg_anticomm pauli pauli_mul_add_pauli_mul)

open Classical in
open scoped ComplexOrder in
/-- **[QED3, eq:slab-chessboard-diagonal] at `𝕋 = D'(n/2, n, n)` for every height width
`h ≥ 2`, odd or even** (QED3.tex 31a47c5 L2068–2072, proof L2081–2084, L2140–2143;
`γ_μ = diag(σ_μ, -σ_μ)`, L744): for `n = 2m ∈ 2hℤ`, `m = (k + 1) h`, `h ≥ 2` (`n ≥ 8` is
`k ≥ 1` for `h ≤ 3`; the statement holds for every `k`), the cells `Q_κ` of the diagonal frame
with the offsets `o = (o₋, 1, o₃)`, `o₋ = -1` or (`oddMinus`) `0`, `o₃ = -1/2` or (`site`) `0`,
and width `h`, represented by
`0 ≤ κ₁ < n/h`, `0 ≤ κ₂ < 2n/h`, `0 ≤ κ₃ < n/h` (L2066–2067), and `G_κ = ι F_κ`, `F_κ ∈ 𝒜(Q_κ)`,

  `|Z_{D'(n/2, n, n)}[∏_κ G_κ]| ≤ ∏_κ ‖G_κ‖_{D(n/2, n, n)}`,

the seminorms with the folds of the source's copies (the reflections in the walls, L2023–2030).
`norm_chamberFunctional_diagTorus_diagPlus_le_prod_wallCopy_pair` at `N = (k, 2k + 1, k)`, its
hypotheses witnessed at `D(m, 2m, 2m)`: the section `planeSection D (e₀ + e₁)`
(`mem_planeSection`), the finite fibres of its heights (`finite_planeHeight_preimage`). The case
of even `h` is also `norm_chamberFunctional_diagTorusPrime_le_prod_slabCopy_of_pos` (with the
copies `slabCopy`, which are these wall copies, `slabCopy_diagTorusFrame_eq_wallCopy`). NOT the
source statement in the cells (four offsets, `h ≥ 2`; every `h ≥ 1` and every admissible offset:
`norm_chamberFunctional_diagTorusPrime_le_prod_wallCopy_of_admissible_offset`). The cubic
companion is in `DiagonalMinusChessboard`. -/
theorem norm_chamberFunctional_diagTorusPrime_le_prod_wallCopy {m H k : ℕ} (hH : 1 < H)
    (hm : m = (k + 1) * H) [NeZero m]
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
          fun μ ↦
          ((κ μ : ℕ) : ℤ))) :
    ((‖chamberFunctional (QuotientAddGroup.mk'
          (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (diagTorusBackground m (2 * m) (2 * m) 1 0 1) r
        (fun u ↦ ((∏ κ, ⟨quotRead (QuotientAddGroup.mk'
            (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r (F κ) u,
          quotRead_mem_even (hF κ) _ _⟩ : CliffordAlgebra.even (0 : QuadraticForm ℂ
            (((((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) ×
              SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))) :
            ExteriorAlgebra ℂ _))‖ : ℝ) : ℂ) ≤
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
          (fun u ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
            ((2 * m : ℕ) : ℤ))) r (F κ) u, quotRead_mem_even (hF κ) _ _⟩) κ') q : _)) ^
          (1 / ((∏ i, (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 2) : ℕ) : ℂ)) := by
  have hSec : ∀ v, v ∈ planeSection (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
      diagPlusNormal ↔ v ∈ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ) ∧
        diagPlusNormal ⬝ᵥ v = 0 := fun _ ↦ mem_planeSection
  exact norm_chamberFunctional_diagTorus_diagPlus_le_prod_wallCopy_pair (site := site)
      (oddMinus := oddMinus) hSec
    (dotProduct_eq_zero_of_isSection hSec)
    (finite_planeHeight_preimage diagPlusNormal_dvd_two hSec) r hH (N := ![k, 2 * k + 1, k])
    (K := k) rfl (by exact hm)
    (by rw [hm]; change 2 * ((k + 1) * H) = (2 * k + 1 + 1) * H; ring)
    (by exact hm) hw hρ M hF

end WallPairSource

end AbelianGauge
