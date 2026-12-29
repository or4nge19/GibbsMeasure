/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondRead
public import GibbsMeasure.Model.LatticeGauge.LargeField.MeanContourFrame
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCellKernelWard

/-!
# `Q D G' R = 0` for the rows of the straightened average and the mean-contour frame

T. Bałaban, CMP 99 (1985), 389, (3.113)–(3.115) at the average of CMP 109 (1987), 249,
(0.11)–(0.12): the rows of the straightened average on the bonds of the levels kill the covariant
differences of the fields that the cell kernel of the mean-contour frame kills, so they satisfy
the field `ward` of `IsLevelBondRows` for that frame: a reduction to two premises (the plain
iterate defined on the coarse link of every row; the transports unitary on every cell), both
discharged on the layered plaquette class in `MemberLevelBondWardLayer`.

* `sum_torusDiffMatrix_mulVec_smul_eq_neg`: in the complexified traceless basis the covariant
  difference of the coordinates of `Λ` is minus the gauge direction of `Λ`;
* `orderedScalarProduct_eq_zero_of_isLevelBond`: the ordered scalar products of `Λ` vanish at the
  two end points of the coarse link of every bond of the levels;
* `levelBond_mulVec_torusDiffMatrix_mulVec_eq_zero`: the kernel form;
* `mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_meanContourFrame`: the field `ward`.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

open LargeField

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Fintype κ]
  [DecidableEq κ] {cβ : ℂ}

/-- **The covariant difference in the complexified traceless basis is minus the gauge direction**:
for a unitary field `u` and the coordinates `v` of a traceless field `Λ` in `tracelessComplexBasis`,
the form `l ↦ ∑_h (D v)(l, h) b h` on the links of the level `i + (K - i)` is
`l ↦ -(Λ(l₋) - Ad(u l) Λ(l₊))`. -/
theorem sum_torusDiffMatrix_mulVec_smul_eq_neg
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then cβ else 0)
    (hcβ : cβ ≠ 0) {L N K i : ℕ} [NeZero L] [NeZero N] (hi : i ≤ K)
    (u : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
    {v : (ι → ZMod (towerSize L N K)) × κ → ℂ}
    {Λ : (ι → ZMod (towerSize L N K)) → tracelessSubmodule n}
    (hΛ : ∀ x, euclideanField v x = WithLp.toLp 2 ⇑((tracelessComplexBasis β).repr (Λ x))) :
    (fun l : LatticeLink (ι → ZMod (towerSize L N (i + (K - i)))) ι ↦ ∑ h,
      (torusDiffMatrix (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ (u l)) *ᵥ v)
        (((castLink (towerSize L N (i + (K - i))) (towerSize L N K) l).site, l.dir), h) •
          tracelessComplexBasis β h) =
      -(fun l ↦ cast (levelSiteField_cast_eq L N hi) Λ l.site -
        tracelessConj n (cast (levelFieldUnits_cast_eq L N hi) (Unitary.toUnits ∘ u) l :
          Matrix n n ℂ) (cast (levelSiteField_cast_eq L N hi) Λ (l.site + Pi.single l.dir 1))) := by
  have he : towerSize L N K = towerSize L N (i + (K - i)) := by rw [Nat.add_sub_cancel' hi]
  funext l
  have hD (h : κ) : (torusDiffMatrix (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ (u l)) *ᵥ v)
      (((castLink (towerSize L N (i + (K - i))) (towerSize L N K) l).site, l.dir), h) =
      (tracelessComplexBasis β).repr (tracelessConj n
        (u (castLink (towerSize L N (i + (K - i))) (towerSize L N K) l) : Matrix n n ℂ)
          (Λ ((castLink (towerSize L N (i + (K - i))) (towerSize L N K) l).site +
            Pi.single l.dir 1)) -
        Λ (castLink (towerSize L N (i + (K - i))) (towerSize L N K) l).site) h := by
    rw [torusDiffMatrix, covariantDiffMatrix_mulVec, ite_eq_left_iff.2 fun h ↦ absurd trivial h]
    simp only [hΛ, tracelessAdjointColour_toLp_repr_tracelessComplexBasis, map_sub,
      Finsupp.coe_sub, Pi.sub_apply]
    rfl
  simp only [hD, Pi.neg_apply]
  rw [(tracelessComplexBasis β).sum_repr, cast_siteFun_apply he, cast_siteFun_apply he,
    cast_linkField_apply he, castSite_add_single_of_eq he.symm, neg_sub]
  rfl

/-- **The ordered scalar products vanish at the end points of the bonds of the levels** for a
traceless field `Λ` whose coordinates the cell kernel of the mean-contour frame kills, where the
transports are unitary on every cell: at a bond `(j, y, μ)`, the products to the level `K - j`
vanish at the sites of `y` and of `y + L^j e_μ`. -/
theorem orderedScalarProduct_eq_zero_of_isLevelBond
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then cβ else 0)
    (hcβ : cβ ≠ 0) {L N K k : ℕ} [NeZero L] [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hgeom : IsMultiscaleGeometry L k Ω)
    (hkK : k ≤ K) (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    {v : (ι → ZMod (towerSize L N K)) × κ → ℂ}
    {Λ : (ι → ZMod (towerSize L N K)) → tracelessSubmodule n}
    (hΛ : ∀ x, euclideanField v x = WithLp.toLp 2 ⇑((tracelessComplexBasis β).repr (Λ x)))
    (hT : ∀ c x, layerCorner L k Ω c = c → layerCorner L k Ω x = c →
      scalarTransport L N (K - layer k Ω c) (K - (K - layer k Ω c))
        (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K _)) U)
        (castSite ι (towerSize L N K)
          (towerSize L N (K - layer k Ω c + (K - (K - layer k Ω c)))) x) ∈
        unitary (Matrix n n ℂ))
    (hv : cellKernelMatrix L k Ω
      (fun c x ↦ meanContourFrame L N β hβ hcβ U (layer k Ω c) x) *ᵥ v = 0)
    {j : ℕ} {y : ι → ZMod (towerSize L N K)} {μ : ι}
    (hlb : IsLevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω j y μ) (hjk : j ≤ k) :
    orderedScalarProduct L N (K - j) (K - (K - j))
        (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K j)) U)
        (cast (levelSiteField_cast_eq L N (Nat.sub_le K j)) Λ) (towerIndex L N K (K - j) y) = 0 ∧
      orderedScalarProduct L N (K - j) (K - (K - j))
        (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K j)) U)
        (cast (levelSiteField_cast_eq L N (Nat.sub_le K j)) Λ)
        (towerIndex L N K (K - j) y + Pi.single μ 1) = 0 := by
  have hjK : j ≤ K := hjk.trans hkK
  have hcell (c : ι → ZMod (towerSize L N K)) (hc : layerCorner L k Ω c = c) :
      orderedScalarProduct L N (K - layer k Ω c) (K - (K - layer k Ω c))
        (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K _)) U)
        (cast (levelSiteField_cast_eq L N (Nat.sub_le K _)) Λ)
        (towerIndex L N K (K - layer k Ω c) c) = 0 :=
    orderedScalarProduct_cast_apply_eq_zero_of_cellKernelMatrix L N β hβ hcβ hgeom hkK U hΛ hc
      (fun x hx ↦ hT c x hc hx) (by rw [hv]; rfl)
  refine ⟨orderedScalarProduct_cast_apply_eq_zero_of_layer_le L N U Λ hgeom hkK hjK ?_
      fun c hc _ ↦ hcell c hc,
    orderedScalarProduct_cast_apply_eq_zero_of_layer_le L N U Λ hgeom hkK hjK ?_
      fun c hc _ ↦ hcell c hc⟩
  · intro x hx
    rw [towerIndex_eq_iff (Nat.sub_le K j), Nat.sub_sub_self hjK] at hx
    exact hlb.2.1 x (hx.trans hlb.1)
  · intro x hx
    have hsh : (L ^ j) • (Pi.single μ 1 : ι → ZMod (towerSize L N K)) =
        Pi.single μ ((L ^ (K - (K - j)) : ℕ) : ZMod (towerSize L N K)) := by
      rw [Nat.sub_sub_self hjK]
      funext ν
      rw [Pi.smul_apply, Pi.single_apply, Pi.single_apply]
      split_ifs
      · exact Nat.smul_one_eq_cast _
      · exact smul_zero _
    have h1 := towerIndex_add_single_pow (L := L) (N := N) (Nat.sub_le K j) y μ
    rw [← h1, ← hsh, towerIndex_eq_iff (Nat.sub_le K j), Nat.sub_sub_self hjK,
      blockCorner_add_pow_smul_single (NeZero.pos L) ((pow_dvd_pow L hjk).trans hgeom.pow_dvd),
      hlb.1] at hx
    exact hlb.2.2.1 x hx

/-- **The kernel form of (3.115) for the rows of the straightened average**: on a unitary field
whose plain iterate is defined on the coarse link of every row and whose transports are unitary
on every cell, the rows `Q` of the straightened average in `tracelessComplexBasis β` kill `D v` for
every `v` killed by the cell kernel of the mean-contour frame. -/
theorem levelBond_mulVec_torusDiffMatrix_mulVec_eq_zero [Nonempty n]
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then cβ else 0)
    (hcβ : cβ ≠ 0) {L N K k : ℕ} [NeZero L] [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hgeom : IsMultiscaleGeometry L k Ω)
    (hkK : k ≤ K) (u : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
    (s : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → ℂ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun
      (r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (p : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦ s r.1 *
        (tracelessComplexBasis β).repr (fderiv ℂ (fun a ↦
          straightenedIterate L N (K - (r.1.1.1.1 : ℕ)) (K - (K - (r.1.1.1.1 : ℕ)))
            (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (r.1.1.1.1 : ℕ)))
              (Unitary.toUnits ∘ u)) a
            ⟨towerIndex L N K (K - (r.1.1.1.1 : ℕ)) r.1.1.1.2, r.1.1.2⟩) 0
          (Pi.single (castLink (towerSize L N K)
            (towerSize L N (K - (r.1.1.1.1 : ℕ) + (K - (K - (r.1.1.1.1 : ℕ))))) ⟨p.1.1, p.1.2⟩)
              (tracelessComplexBasis β p.2))) r.2)
    (hdom : ∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
      complexLevelAverageDefined (Matrix n n ℂ) L N (K - (c.1.1.1 : ℕ)) (K - (K - (c.1.1.1 : ℕ)))
        (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (c.1.1.1 : ℕ))) (Unitary.toUnits ∘ u))
        ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩)
    (hT : ∀ c x, layerCorner L k Ω c = c → layerCorner L k Ω x = c →
      scalarTransport L N (K - layer k Ω c) (K - (K - layer k Ω c))
        (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K _)) (Unitary.toUnits ∘ u))
        (castSite ι (towerSize L N K)
          (towerSize L N (K - layer k Ω c + (K - (K - layer k Ω c)))) x) ∈
        unitary (Matrix n n ℂ))
    (v : (ι → ZMod (towerSize L N K)) × κ → ℂ)
    (hv : cellKernelMatrix L k Ω (fun c x ↦
      meanContourFrame L N β hβ hcβ (Unitary.toUnits ∘ u) (layer k Ω c) x) *ᵥ v = 0) :
    Q *ᵥ (torusDiffMatrix (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ (u l)) *ᵥ v) = 0 := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : (ι → ZMod (towerSize L N K)) → tracelessSubmodule n,
      ∀ x, euclideanField v x = WithLp.toLp 2 ⇑((tracelessComplexBasis β).repr (Λ x)) :=
    ⟨fun x ↦ (tracelessComplexBasis β).equivFun.symm fun h ↦ v (x, h), fun x ↦ by
      rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
      rfl⟩
  funext r
  obtain ⟨c, i⟩ := r
  have hO := orderedScalarProduct_eq_zero_of_isLevelBond β hβ hcβ hgeom hkK
    (Unitary.toUnits ∘ u) hΛ hT hv c.2 (Nat.le_of_lt_succ c.1.1.1.2)
  rw [levelBond_mulVec_apply_eq_fderiv_straightenedIterate (tracelessComplexBasis β)
      (Unitary.toUnits ∘ u) s Q hQ _ c i,
    sum_torusDiffMatrix_mulVec_smul_eq_neg β hβ hcβ (Nat.sub_le K (c.1.1.1 : ℕ)) u hΛ, map_neg,
    fderiv_straightenedIterate_apply_gaugeDirection_eq_zero (K - (c.1.1.1 : ℕ))
      (K - (K - (c.1.1.1 : ℕ))) _ (hdom c) _ hO.1 hO.2]
  simp only [neg_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero]

/-- **`Q D G' R = 0` for the rows of the straightened average and the mean-contour frame** (the
field `ward` of `IsLevelBondRows` at the colour field `Ad u` and the cell kernel of the frame),
on a unitary field whose plain iterate is defined on the coarse link of every row and whose
transports are unitary on every cell. -/
theorem mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_meanContourFrame [Nonempty n]
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then cβ else 0)
    (hcβ : cβ ≠ 0) {L N K k : ℕ} [NeZero L] [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hgeom : IsMultiscaleGeometry L k Ω)
    (hkK : k ≤ K) (u : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
    (s : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → ℂ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun
      (r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (p : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦ s r.1 *
        (tracelessComplexBasis β).repr (fderiv ℂ (fun a ↦
          straightenedIterate L N (K - (r.1.1.1.1 : ℕ)) (K - (K - (r.1.1.1.1 : ℕ)))
            (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (r.1.1.1.1 : ℕ)))
              (Unitary.toUnits ∘ u)) a
            ⟨towerIndex L N K (K - (r.1.1.1.1 : ℕ)) r.1.1.1.2, r.1.1.2⟩) 0
          (Pi.single (castLink (towerSize L N K)
            (towerSize L N (K - (r.1.1.1.1 : ℕ) + (K - (K - (r.1.1.1.1 : ℕ))))) ⟨p.1.1, p.1.2⟩)
              (tracelessComplexBasis β p.2))) r.2)
    (hdom : ∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
      complexLevelAverageDefined (Matrix n n ℂ) L N (K - (c.1.1.1 : ℕ)) (K - (K - (c.1.1.1 : ℕ)))
        (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (c.1.1.1 : ℕ))) (Unitary.toUnits ∘ u))
        ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩)
    (hT : ∀ c x, layerCorner L k Ω c = c → layerCorner L k Ω x = c →
      scalarTransport L N (K - layer k Ω c) (K - (K - layer k Ω c))
        (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K _)) (Unitary.toUnits ∘ u))
        (castSite ι (towerSize L N K)
          (towerSize L N (K - layer k Ω c + (K - (K - layer k Ω c)))) x) ∈
        unitary (Matrix n n ℂ)) (a : ℝ) :
    Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ →
        ((ι → ZMod (towerSize L N K)) × ι) × κ) *
      (torusDiffMatrix (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ (u l))).submatrix
        (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ →
          ((ι → ZMod (towerSize L N K)) × ι) × κ)
        (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} →
            (ι → ZMod (towerSize L N K)) × κ) *
      (multiscaleOperatorOn univ L k Ω (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ (u l))
        (cellKernelMatrix L k Ω (fun c x ↦
          meanContourFrame L N β hβ hcβ (Unitary.toUnits ∘ u) (layer k Ω c) x)) a)⁻¹ *
      multiscaleLandauProjection univ L k Ω
        (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ (u l))
        (cellKernelMatrix L k Ω (fun c x ↦
          meanContourFrame L N β hβ hcβ (Unitary.toUnits ∘ u) (layer k Ω c) x)) a = 0 :=
  mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_mulVec hgeom _ a
    (fun c _ ↦ surjective_meanContourFrame L N β hβ hcβ (Unitary.toUnits ∘ u) (layer k Ω c) c) Q
    fun v hv ↦ levelBond_mulVec_torusDiffMatrix_mulVec_eq_zero β hβ hcβ hgeom hkK u s Q hQ hdom
      hT v hv

/-- The premises `hdom` and `hT` of the field `ward` hold jointly at the constant identity field.
Exercises: (i) premise satisfiability only (all plain iterates are `1` and defined, all
transports are `1`). -/
example {L N K k : ℕ} [NeZero L] [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} :
    (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
      complexLevelAverageDefined (Matrix n n ℂ) L N (K - (c.1.1.1 : ℕ)) (K - (K - (c.1.1.1 : ℕ)))
        (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (c.1.1.1 : ℕ)))
          (Unitary.toUnits ∘ (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
            unitary (Matrix n n ℂ))))
        ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) ∧
    (∀ c x, layerCorner L k Ω c = c → layerCorner L k Ω x = c →
      scalarTransport L N (K - layer k Ω c) (K - (K - layer k Ω c))
        (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K _))
          (Unitary.toUnits ∘ (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
            unitary (Matrix n n ℂ))))
        (castSite ι (towerSize L N K)
          (towerSize L N (K - layer k Ω c + (K - (K - layer k Ω c)))) x) ∈
        unitary (Matrix n n ℂ)) := by
  have h1 : (Unitary.toUnits ∘ (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (Matrix n n ℂ))) = 1 := funext fun _ ↦ map_one Unitary.toUnits
  have key : ∀ (a b : ℕ) (e : a = b), cast (congrArg (fun q ↦
      LatticeLink (ι → ZMod (towerSize L N q)) ι → (Matrix n n ℂ)ˣ) e)
        (1 : LatticeLink (ι → ZMod (towerSize L N a)) ι → (Matrix n n ℂ)ˣ) = 1 := by
    intro a b e
    subst e
    rfl
  refine ⟨fun c ↦ ?_, fun c x _ _ ↦ ?_⟩
  · rw [h1, key K _ (Nat.add_sub_cancel' (Nat.sub_le K (c.1.1.1 : ℕ))).symm]
    exact complexLevelAverageDefined_one _ _ _
  · rw [h1, key K _ (Nat.add_sub_cancel' (Nat.sub_le K (layer k Ω c))).symm, scalarTransport_one]
    exact one_mem _

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.sum_torusDiffMatrix_mulVec_smul_eq_neg' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_torusDiffMatrix_mulVec_smul_eq_neg

/-- info:
'LatticeGauge.Multiscale.orderedScalarProduct_eq_zero_of_isLevelBond' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.orderedScalarProduct_eq_zero_of_isLevelBond

/-- info:
'LatticeGauge.Multiscale.levelBond_mulVec_torusDiffMatrix_mulVec_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.levelBond_mulVec_torusDiffMatrix_mulVec_eq_zero

/-- info:
'LatticeGauge.Multiscale.mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_meanContourFrame'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_meanContourFrame
