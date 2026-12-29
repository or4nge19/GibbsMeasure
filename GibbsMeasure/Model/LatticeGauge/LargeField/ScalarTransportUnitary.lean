/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.AccumulatedTopFactor
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatAveragingRows
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatAveragingTransport
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCone
public import GibbsMeasure.Model.LatticeGauge.LargeField.OrderedScalarProductCells

/-!
# Locality and unitarity of the ordered scalar transport

The ordered scalar transport of T. Bałaban, CMP 99 (1985), 389, (3.19), at the averaged contour
variables reads the field only on the block of its site (`scalarTransport_congr_block`) and is
unitary along a tower of unitary fields (`scalarTransport_mem_unitary_of_tower`), hence on a block
where the field agrees with one of unitary complex tower
(`scalarTransport_cast_mem_unitary_of_eqOn_block`).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

variable (L N : ℕ) [NeZero L] [NeZero N] in
/-- **The ordered scalar transport reads the field only on the block of `x`**: fields agreeing on
the links with both end points in the block of level `m` of `x` give the same transport. -/
theorem scalarTransport_congr_block (m : ℕ) : ∀ (k : ℕ)
    {U U' : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ}
    {x : ι → ZMod (towerSize L N (m + k))},
    (∀ l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι,
      towerIndex L N (m + k) m l.site = towerIndex L N (m + k) m x →
      towerIndex L N (m + k) m (l.site + Pi.single l.dir 1) = towerIndex L N (m + k) m x →
      U l = U' l) →
    scalarTransport L N m k U x = scalarTransport L N m k U' x
  | 0, _, _, _, _ => rfl
  | k + 1, U, U', x, hU => by
    have hb (y : ι → ZMod (towerSize L N (m + (k + 1)))) :
        towerIndex L N (m + (k + 1)) m y =
          towerIndex L N (m + k) m (torusBlockIndex L (towerSize L N (m + k)) y) :=
      towerIndex_succ_eq_towerIndex_torusBlockIndex (Nat.le_add_right m k) y
    rw [scalarTransport_succ L N m k U x, scalarTransport_succ L N m k U' x]
    congr 1
    · refine scalarTransport_congr_block m k fun l h1 h2 ↦
        complexBlockAverage_congr_of_readLinks fun l' hl' ↦ hU l' ?_ ?_
      · rcases (torusBlockIndex_mem_of_mem_blockAverageReadLinks hl').1 with h3 | h3
        · exact (hb _).trans ((congrArg (towerIndex L N (m + k) m) h3).trans (h1.trans (hb x).symm))
        · exact (hb _).trans ((congrArg (towerIndex L N (m + k) m) h3).trans (h2.trans (hb x).symm))
      · rcases (torusBlockIndex_mem_of_mem_blockAverageReadLinks hl').2 with h3 | h3
        · exact (hb _).trans ((congrArg (towerIndex L N (m + k) m) h3).trans (h1.trans (hb x).symm))
        · exact (hb _).trans ((congrArg (towerIndex L N (m + k) m) h3).trans (h2.trans (hb x).symm))
    · refine complexContourMean_congr fun Γ hΓ l hl ↦ ?_
      obtain ⟨h1, h2⟩ := torusBlockIndex_of_mem_pathLinks_contourFamily L _
        (mem_blockOffsets.2 (torusBlockOffset_mem_box x)) hΓ hl
      exact hU l ((hb _).trans ((congrArg (towerIndex L N (m + k) m) h1).trans (hb x).symm))
        ((hb _).trans ((congrArg (towerIndex L N (m + k) m) h2).trans (hb x).symm))

variable (L N : ℕ) [NeZero L] [NeZero N] in
/-- **The ordered scalar transport along a unitary tower is unitary**: if `F i = 𝓜 (F (i + 1))` on
`[m, m + k)` and `F` is unitary on `(m, m + k]`, the transport of depth `k` of `F (m + k)` is. -/
theorem scalarTransport_mem_unitary_of_tower (m : ℕ)
    (F : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → (Matrix n n ℂ)ˣ) : ∀ (k : ℕ),
    (∀ i, m ≤ i → i < m + k → F i = complexBlockAverage L (towerSize L N i) (F (i + 1))) →
    (∀ i, m < i → i ≤ m + k → ∀ l, (F i l : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ)) →
    ∀ x : ι → ZMod (towerSize L N (m + k)),
      scalarTransport L N m k (F (m + k)) x ∈ unitary (Matrix n n ℂ)
  | 0, _, _, _ => by
    change (1 : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ)
    exact one_mem _
  | k + 1, hF, hU, x => by
    have hF' : complexBlockAverage L (towerSize L N (m + k)) (F (m + (k + 1))) = F (m + k) :=
      (hF (m + k) (Nat.le_add_right m k) (by omega)).symm
    rw [scalarTransport_succ L N m k (F (m + (k + 1))) x, hF']
    refine mul_mem (scalarTransport_mem_unitary_of_tower m F k
      (fun i h1 h2 ↦ hF i h1 (by omega)) (fun i h1 h2 ↦ hU i h1 (by omega)) _) ?_
    obtain ⟨v, hv, hvu⟩ := exists_complexContourMean_eq_unitary_of_block L
      (M := towerSize L N (m + k)) (z := torusBlockIndex L (towerSize L N (m + k)) x)
      (mem_blockOffsets.2 (torusBlockOffset_mem_box x)) fun l _ _ ↦
        hU (m + (k + 1)) (by omega) le_rfl l
    exact (congrArg (fun A : Matrix n n ℂ ↦ A ∈ unitary (Matrix n n ℂ)) hv).mpr hvu

omit [Fintype ι] [LinearOrder ι] in
/-- A site of the block of `s` lies at offsets below `L^{K-i}` from the corner of the block. -/
theorem val_sub_towerCorner_lt_of_towerIndex_eq {L N K i : ℕ} [NeZero L] [NeZero N] (hi : i ≤ K)
    {x : ι → ZMod (towerSize L N K)} {s : ι → ZMod (towerSize L N i)}
    (hx : towerIndex L N K i x = s) (ν : ι) :
    (x ν - towerCorner L N K i s ν).val < L ^ (K - i) := by
  have hP : 0 < L ^ (K - i) := pow_pos (NeZero.pos L) _
  have h1 := congrArg ZMod.val (congrFun hx ν)
  rw [val_towerIndex hi] at h1
  have h2 := val_towerCorner (L := L) (N := N) (K := K) hi s ν
  rw [← h1] at h2
  have hle : (towerCorner L N K i s ν).val ≤ (x ν).val := by
    rw [h2]
    exact Nat.div_mul_le_self _ _
  rw [ZMod.val_sub hle, h2]
  have e := Nat.div_add_mod' ((x ν).val) (L ^ (K - i))
  have := Nat.mod_lt ((x ν).val) hP
  omega

omit [Fintype ι] in
/-- **A link inside a block starts below `L^{K-i} - 1` from the corner in its own direction** (on a
torus of side at least `2 L^{K-i}`, where a link of a block cannot wrap around). -/
theorem val_sub_towerCorner_lt_sub_one_of_towerIndex_eq {L N K i : ℕ} [NeZero L] [NeZero N]
    (hi : i ≤ K) (hM : 2 ≤ towerSize L N i) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι)
    {s : ι → ZMod (towerSize L N i)} (h1 : towerIndex L N K i l.site = s)
    (h2 : towerIndex L N K i (l.site + Pi.single l.dir 1) = s) :
    (l.site l.dir - towerCorner L N K i s l.dir).val < L ^ (K - i) - 1 := by
  have hu := val_sub_towerCorner_lt_of_towerIndex_eq hi h1 l.dir
  have hw := val_sub_towerCorner_lt_of_towerIndex_eq hi h2 l.dir
  have hT : towerSize L N K = L ^ (K - i) * towerSize L N i := by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
  have hside : 2 * L ^ (K - i) ≤ towerSize L N K := by
    rw [hT, mul_comm 2]
    exact Nat.mul_le_mul_left _ hM
  have h1lt : 1 < towerSize L N K := by omega
  have e : (l.site + Pi.single l.dir 1 : ι → ZMod (towerSize L N K)) l.dir -
      towerCorner L N K i s l.dir =
      (l.site l.dir - towerCorner L N K i s l.dir) + 1 := by
    rw [Pi.add_apply, Pi.single_eq_same]
    ring
  have hsum : (l.site l.dir - towerCorner L N K i s l.dir).val +
      (1 : ZMod (towerSize L N K)).val < towerSize L N K := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1lt]
    omega
  rw [e, ZMod.val_add_of_lt hsum, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1lt] at hw
  omega

variable (L N : ℕ) [NeZero L] [NeZero N] in
/-- **The transports of a block are unitary where the field agrees on the block with a field of
unitary complex tower**: if `U = V` on the links with both end points in the block `z` of the level
`i` and the complex averages of `V` are unitary on the levels `(i, K]`, the transports of depth
`K - i` of `U` at the sites of the block are unitary. -/
theorem scalarTransport_cast_mem_unitary_of_eqOn_block {K i : ℕ} (hi : i ≤ K)
    (U V : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    (z : ι → ZMod (towerSize L N i))
    (hUV : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, towerIndex L N K i l.site = z →
      towerIndex L N K i (l.site + Pi.single l.dir 1) = z → U l = V l)
    (hV : ∀ t, i < t → t ≤ K → ∀ l,
      (finestComplexAverage L N K t V l : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ))
    (x : ι → ZMod (towerSize L N K)) (hx : towerIndex L N K i x = z) :
    scalarTransport L N i (K - i) (cast (levelFieldUnits_cast_eq L N hi) U)
      (castSite ι (towerSize L N K) (towerSize L N (i + (K - i))) x) ∈
        unitary (Matrix n n ℂ) := by
  have he : towerSize L N (i + (K - i)) = towerSize L N K := by rw [Nat.add_sub_cancel' hi]
  have hxz : towerIndex L N (i + (K - i)) i
      (castSite ι (towerSize L N K) (towerSize L N (i + (K - i))) x) = z := by
    have h3 := towerIndex_castSite_add_sub (L := L) (N := N) hi
      (castSite ι (towerSize L N K) (towerSize L N (i + (K - i))) x)
    rw [castSite_castSite he.symm] at h3
    exact h3.symm.trans hx
  have h1 : scalarTransport L N i (K - i) (cast (levelFieldUnits_cast_eq L N hi) U)
      (castSite ι (towerSize L N K) (towerSize L N (i + (K - i))) x) =
      scalarTransport L N i (K - i) (cast (levelFieldUnits_cast_eq L N hi) V)
        (castSite ι (towerSize L N K) (towerSize L N (i + (K - i))) x) := by
    refine scalarTransport_congr_block L N i (K - i) fun l hl₁ hl₂ ↦ ?_
    rw [cast_linkField_apply he.symm, cast_linkField_apply he.symm]
    refine hUV _ ((towerIndex_castSite_add_sub hi l.site).trans (hl₁.trans hxz)) ?_
    have h4 := towerIndex_castSite_add_sub (L := L) (N := N) hi (l.site + Pi.single l.dir 1)
    rw [castSite_add_single_of_eq he] at h4
    exact h4.trans (hl₂.trans hxz)
  obtain ⟨F, hF⟩ : ∃ F : (t : ℕ) → LatticeLink (ι → ZMod (towerSize L N t)) ι → (Matrix n n ℂ)ˣ,
      F = fun t b ↦ finestComplexAverage L N K t V b := ⟨_, rfl⟩
  have hcast {s t : ℕ} (ht : s = t) : F s = cast (congrArg (fun q ↦
      LatticeLink (ι → ZMod (towerSize L N q)) ι → (Matrix n n ℂ)ˣ) ht.symm) (F t) := by
    subst ht
    rfl
  have htop : F K = V := by
    rw [hF]
    exact funext fun l ↦ finestComplexAverage_self V l
  have hFV : cast (levelFieldUnits_cast_eq L N hi) V = F (i + (K - i)) := by
    rw [hcast (Nat.add_sub_cancel' hi), htop]
  rw [h1, hFV]
  refine scalarTransport_mem_unitary_of_tower L N i F (K - i) (fun t ht₁ ht₂ ↦ ?_)
    (fun t ht₁ ht₂ ↦ ?_) _
  · rw [hF]
    exact finestComplexAverage_succ (by omega) V
  · rw [hF]
    exact hV t ht₁ (by omega)

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.scalarTransport_congr_block' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.scalarTransport_congr_block

/-- info:
'LatticeGauge.LargeField.scalarTransport_mem_unitary_of_tower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.scalarTransport_mem_unitary_of_tower

/-- info:
'LatticeGauge.LargeField.val_sub_towerCorner_lt_of_towerIndex_eq'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.val_sub_towerCorner_lt_of_towerIndex_eq

/-- info:
'LatticeGauge.LargeField.val_sub_towerCorner_lt_sub_one_of_towerIndex_eq'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.val_sub_towerCorner_lt_sub_one_of_towerIndex_eq

/-- info:
'LatticeGauge.LargeField.scalarTransport_cast_mem_unitary_of_eqOn_block'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.scalarTransport_cast_mem_unitary_of_eqOn_block
