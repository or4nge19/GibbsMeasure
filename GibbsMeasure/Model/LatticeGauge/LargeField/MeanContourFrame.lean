/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TracelessComplexBasis
public import GibbsMeasure.Model.LatticeGauge.LargeField.OrderedScalarProductCells
public import GibbsMeasure.Model.LatticeGauge.CellPathAverage

/-!
# The mean-contour frame

The frame of the ordered scalar transports `T_U(z, x)` of T. Bałaban, CMP 99 (1985), 389, (3.19),
at the averaged contour variables of CMP 109 (1987), 249, (0.10)–(0.12): at a layer `j` and a
site `x` of the finest level `K`, the traceless adjoint colour of the transport of depth `j` to
`x` (`meanContourFrame`; the identity where the transport is not unitary). On the coordinates of
a traceless field `Λ` its cell kernel is `∑_{x ∈ cell} Ad(T(x)) Λ(x)`
(`euclideanField_cellKernelMatrix_meanContourFrame_mulVec`), which is `L^{d j}` times the
ordered scalar product on the block of the corner (`orderedScalarProduct_cast_apply_eq_smul_sum`);
so the products vanish on the cells where the cell kernel does
(`orderedScalarProduct_cast_apply_eq_zero_of_cellKernelMatrix`).
-/

@[expose] public section

open Finset
open scoped Matrix

namespace LatticeGauge.LargeField

open Multiscale

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Fintype κ]
  [DecidableEq κ] {cβ : ℂ}

open Classical in
variable (L N : ℕ) in
/-- **The mean-contour frame** at the layer `j` and the site `x` of the finest level `K`: the
traceless adjoint colour (in the coordinates of `β`) of the ordered scalar transport of depth `j`
to `x` from the site of level `K - j` of `x` (`scalarTransport`), the identity where that
transport is not unitary. The depth is clamped to `K - (K - j) = min j K`. The identity branch is
read only at a non-unitary transport; the kernel theorems here read the frame on cells whose
transports are unitary (`eventuallyChosenAt_scalarTransport_mem_unitary_of_layer`). -/
noncomputable def meanContourFrame (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then cβ else 0)
    (hcβ : cβ ≠ 0) {K : ℕ} (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    (j : ℕ) (x : ι → ZMod (towerSize L N K)) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ :=
  if h : scalarTransport L N (K - j) (K - (K - j))
      (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K j)) U)
      (castSite ι (towerSize L N K) (towerSize L N (K - j + (K - (K - j)))) x) ∈
        unitary (Matrix n n ℂ) then
    (Matrix.tracelessAdjointColour β hβ hcβ ⟨_, h⟩ :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
  else 1

section Frame

variable (L N : ℕ) (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
  (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then cβ else 0) (hcβ : cβ ≠ 0)
  {K : ℕ} (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ) (j : ℕ)
  (x : ι → ZMod (towerSize L N K))

theorem meanContourFrame_of_mem_unitary
    (h : scalarTransport L N (K - j) (K - (K - j))
      (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K j)) U)
      (castSite ι (towerSize L N K) (towerSize L N (K - j + (K - (K - j)))) x) ∈
        unitary (Matrix n n ℂ)) :
    meanContourFrame L N β hβ hcβ U j x =
      (Matrix.tracelessAdjointColour β hβ hcβ ⟨_, h⟩ :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) := by
  unfold meanContourFrame
  exact dite_eq_left h

/-- The mean-contour frame is unitary. -/
theorem meanContourFrame_mem_unitary :
    meanContourFrame L N β hβ hcβ U j x ∈
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) := by
  unfold meanContourFrame
  split
  · exact (Matrix.tracelessAdjointColour β hβ hcβ _).2
  · exact one_mem _

/-- The mean-contour frame is onto. -/
theorem surjective_meanContourFrame :
    Function.Surjective (meanContourFrame L N β hβ hcβ U j x) := fun y ↦
  ⟨star (meanContourFrame L N β hβ hcβ U j x) y,
    DFunLike.congr_fun (Unitary.mul_star_self_of_mem
      (meanContourFrame_mem_unitary L N β hβ hcβ U j x)) y⟩

/-- **The frame on the complexified coordinates** where the transport `T` is unitary: the
coordinates of `X` go to those of `T X T⋆`. -/
theorem meanContourFrame_toLp_repr
    (h : scalarTransport L N (K - j) (K - (K - j))
      (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K j)) U)
      (castSite ι (towerSize L N K) (towerSize L N (K - j + (K - (K - j)))) x) ∈
        unitary (Matrix n n ℂ)) (X : tracelessSubmodule n) :
    meanContourFrame L N β hβ hcβ U j x (WithLp.toLp 2 ⇑((tracelessComplexBasis β).repr X)) =
      WithLp.toLp 2 ⇑((tracelessComplexBasis β).repr (tracelessConj n
        (scalarTransport L N (K - j) (K - (K - j))
          (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K j)) U)
          (castSite ι (towerSize L N K) (towerSize L N (K - j + (K - (K - j)))) x)) X)) := by
  rw [meanContourFrame_of_mem_unitary L N β hβ hcβ U j x h]
  exact tracelessAdjointColour_toLp_repr_tracelessComplexBasis β hβ hcβ ⟨_, h⟩ X

end Frame

variable (L N : ℕ) in
/-- **The ordered scalar product read on the finest level**: `Q'_j(U) Λ` at a site `ct` of the
level `K - j` is `L^{-d j} ∑ Ad(T(x)) Λ(x)` over the sites `x` of the level `K` in the block of
`ct`. -/
theorem orderedScalarProduct_cast_apply_eq_smul_sum [NeZero L] [NeZero N] {K : ℕ} (j : ℕ)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    (Λ : (ι → ZMod (towerSize L N K)) → tracelessSubmodule n)
    (ct : ι → ZMod (towerSize L N (K - j))) :
    orderedScalarProduct L N (K - j) (K - (K - j))
        (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K j)) W)
        (cast (levelSiteField_cast_eq L N (Nat.sub_le K j)) Λ) ct =
      ((((L : ℝ) ^ (Fintype.card ι * (K - (K - j))))⁻¹ : ℝ) : ℂ) •
        ∑ x ∈ univ.filter (fun x : ι → ZMod (towerSize L N K) ↦ towerIndex L N K (K - j) x = ct),
          tracelessConj n (scalarTransport L N (K - j) (K - (K - j))
            (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K j)) W)
            (castSite ι (towerSize L N K) (towerSize L N (K - j + (K - (K - j)))) x)) (Λ x) := by
  have he : towerSize L N (K - j + (K - (K - j))) = towerSize L N K := by
    rw [Nat.add_sub_cancel' (Nat.sub_le K j)]
  rw [orderedScalarProduct_apply]
  congr 1
  refine Finset.sum_nbij' (castSite ι _ (towerSize L N K)) (castSite ι (towerSize L N K) _)
    (fun x' hx' ↦ ?_) (fun x hx ↦ ?_) (fun x' _ ↦ castSite_castSite he x')
    (fun x _ ↦ castSite_castSite he.symm x) (fun x' _ ↦ ?_)
  · exact mem_filter.2 ⟨mem_univ _,
      (towerIndex_castSite_add_sub (Nat.sub_le K j) x').trans (mem_filter.1 hx').2⟩
  · refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have h1 := towerIndex_castSite_add_sub (L := L) (N := N) (Nat.sub_le K j)
      (castSite ι (towerSize L N K) (towerSize L N (K - j + (K - (K - j)))) x)
    rw [castSite_castSite he.symm] at h1
    exact h1.symm.trans (mem_filter.1 hx).2
  · have hl : cast (levelSiteField_cast_eq L N (Nat.sub_le K j)) Λ x' =
        Λ (castSite ι (towerSize L N (K - j + (K - (K - j)))) (towerSize L N K) x') :=
      cast_siteFun_apply he.symm Λ x'
    rw [hl, castSite_castSite he x']

variable (L N : ℕ) in
/-- **The cell kernel of the mean-contour frame on the coordinates of a traceless field**: where
the transports of the cell of `c` are unitary, the row of `c` is the coordinate vector of
`∑_{x ∈ cell} Ad(T(x)) Λ(x)`. -/
theorem euclideanField_cellKernelMatrix_meanContourFrame_mulVec [NeZero L] [NeZero N]
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then cβ else 0)
    (hcβ : cβ ≠ 0) {K k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    {v : (ι → ZMod (towerSize L N K)) × κ → ℂ}
    {Λ : (ι → ZMod (towerSize L N K)) → tracelessSubmodule n}
    (hΛ : ∀ x, euclideanField v x = WithLp.toLp 2 ⇑((tracelessComplexBasis β).repr (Λ x)))
    (c : ι → ZMod (towerSize L N K))
    (hT : ∀ x, layerCorner L k Ω x = c →
      scalarTransport L N (K - layer k Ω c) (K - (K - layer k Ω c))
        (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K _)) U)
        (castSite ι (towerSize L N K)
          (towerSize L N (K - layer k Ω c + (K - (K - layer k Ω c)))) x) ∈
        unitary (Matrix n n ℂ)) :
    euclideanField (cellKernelMatrix L k Ω
        (fun c x ↦ meanContourFrame L N β hβ hcβ U (layer k Ω c) x) *ᵥ v) c =
      WithLp.toLp 2 ⇑((tracelessComplexBasis β).repr
        (∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
          tracelessConj n (scalarTransport L N (K - layer k Ω c) (K - (K - layer k Ω c))
            (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K _)) U)
            (castSite ι (towerSize L N K)
              (towerSize L N (K - layer k Ω c + (K - (K - layer k Ω c)))) x)) (Λ x))) := by
  have e1 : euclideanField (cellKernelMatrix L k Ω
      (fun c x ↦ meanContourFrame L N β hβ hcβ U (layer k Ω c) x) *ᵥ v) c =
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        meanContourFrame L N β hβ hcβ U (layer k Ω c) x (euclideanField v x) := by
    ext h
    exact cellKernelMatrix_mulVec v c h
  rw [e1, map_sum (tracelessComplexBasis β).repr, Finsupp.coe_finsetSum, WithLp.toLp_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [hΛ x]
  exact meanContourFrame_toLp_repr L N β hβ hcβ U (layer k Ω c) x (hT x (mem_filter.1 hx).2)
    (Λ x)

variable (L N : ℕ) in
/-- **The ordered scalar products vanish on the cells where the cell kernel does**: at a corner
`c` whose cell has unitary transports, if the row of `c` of the cell kernel of the mean-contour
frame kills the coordinates of `Λ`, the ordered scalar product of `Λ` to the level `K - layer c`
vanishes at the site of `c`. -/
theorem orderedScalarProduct_cast_apply_eq_zero_of_cellKernelMatrix [NeZero L] [NeZero N]
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then cβ else 0)
    (hcβ : cβ ≠ 0) {K k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hgeom : IsMultiscaleGeometry L k Ω) (hkK : k ≤ K)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    {v : (ι → ZMod (towerSize L N K)) × κ → ℂ}
    {Λ : (ι → ZMod (towerSize L N K)) → tracelessSubmodule n}
    (hΛ : ∀ x, euclideanField v x = WithLp.toLp 2 ⇑((tracelessComplexBasis β).repr (Λ x)))
    {c : ι → ZMod (towerSize L N K)} (hc : layerCorner L k Ω c = c)
    (hT : ∀ x, layerCorner L k Ω x = c →
      scalarTransport L N (K - layer k Ω c) (K - (K - layer k Ω c))
        (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K _)) U)
        (castSite ι (towerSize L N K)
          (towerSize L N (K - layer k Ω c + (K - (K - layer k Ω c)))) x) ∈
        unitary (Matrix n n ℂ))
    (hv : euclideanField (cellKernelMatrix L k Ω
      (fun c x ↦ meanContourFrame L N β hβ hcβ U (layer k Ω c) x) *ᵥ v) c = 0) :
    orderedScalarProduct L N (K - layer k Ω c) (K - (K - layer k Ω c))
      (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K _)) U)
      (cast (levelSiteField_cast_eq L N (Nat.sub_le K _)) Λ)
      (towerIndex L N K (K - layer k Ω c) c) = 0 := by
  have hfil : univ.filter (fun x : ι → ZMod (towerSize L N K) ↦
      towerIndex L N K (K - layer k Ω c) x = towerIndex L N K (K - layer k Ω c) c) =
      univ.filter (fun x ↦ layerCorner L k Ω x = c) := by
    refine Finset.filter_congr fun x _ ↦ ?_
    rw [layerCorner_eq_iff hgeom.one_le hgeom.nested hgeom.block hc,
      towerIndex_eq_iff (Nat.sub_le K _), Nat.sub_sub_self ((layer_le k Ω c).trans hkK)]
  have h0 := (euclideanField_cellKernelMatrix_meanContourFrame_mulVec L N β hβ hcβ U hΛ c
    hT).symm.trans (hv.trans (WithLp.toLp_zero (V := κ → ℂ) 2).symm)
  have hS := (tracelessComplexBasis β).repr.map_eq_zero_iff.1
    (DFunLike.coe_injective ((WithLp.toLp_injective 2 h0).trans Finsupp.coe_zero.symm))
  rw [orderedScalarProduct_cast_apply_eq_smul_sum L N (layer k Ω c) U Λ, hfil, hS, smul_zero]

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.meanContourFrame' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.meanContourFrame

/-- info:
'LatticeGauge.LargeField.meanContourFrame_of_mem_unitary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.meanContourFrame_of_mem_unitary

/-- info:
'LatticeGauge.LargeField.meanContourFrame_mem_unitary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.meanContourFrame_mem_unitary

/-- info:
'LatticeGauge.LargeField.surjective_meanContourFrame' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.surjective_meanContourFrame

/-- info:
'LatticeGauge.LargeField.meanContourFrame_toLp_repr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.meanContourFrame_toLp_repr

/-- info:
'LatticeGauge.LargeField.orderedScalarProduct_cast_apply_eq_smul_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.orderedScalarProduct_cast_apply_eq_smul_sum

/-- info:
'LatticeGauge.LargeField.euclideanField_cellKernelMatrix_meanContourFrame_mulVec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.euclideanField_cellKernelMatrix_meanContourFrame_mulVec

/-- info:
'LatticeGauge.LargeField.orderedScalarProduct_cast_apply_eq_zero_of_cellKernelMatrix' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.orderedScalarProduct_cast_apply_eq_zero_of_cellKernelMatrix
