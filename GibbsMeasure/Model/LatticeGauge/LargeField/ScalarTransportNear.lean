/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ScalarTransportUnitary
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.ComplexDomain

/-!
# The ordered scalar transport near `1`

The averaged contour variable of a field near `1` on a block is near `1`
(`norm_complexContourMean_sub_one_le_of_block`), and the ordered scalar transport of
T. Bałaban, CMP 99 (1985), 389, (3.19), at the averaged contour variables of CMP 109 (1987),
249, (0.10)–(0.12), is near `1` along a tower whose levels are near `1` on the block of its site
(`norm_scalarTransport_sub_one_le_of_tower`, `norm_scalarTransport_cast_sub_one_le_of_eqOn_block`):
the distance is `exp (33 d L ∑ δ) - 1` for the link bounds `δ` of the levels.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

variable (L : ℕ) [NeZero L] in
/-- **The averaged contour variable of a field near `1` on a block is near `1`**: if the links
with both end points in the block of `z` and their inverses are within `δ` of `1`, with
`d L δ ≤ 1/160`, the averaged contour variable of an offset of the block from its centre is within
`exp (33 d L δ) - 1` of `1`. -/
theorem norm_complexContourMean_sub_one_le_of_block {A : Type*} [CStarAlgebra A] [Nontrivial A]
    {M : ℕ} [NeZero M] {U : LatticeLink (ι → ZMod (L * M)) ι → Aˣ} {z : ι → ZMod M}
    {m : ι → ℤ} (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : (Fintype.card ι * L : ℝ) * δ ≤ 1 / 160)
    (hU : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, torusBlockIndex L M l.site = z →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) = z →
      ‖(U l : A) - 1‖ ≤ δ ∧ ‖(↑(U l)⁻¹ : A) - 1‖ ≤ δ) :
    ‖complexContourMean (Pi.single · 1) U (torusBlockCenter L M z) m - 1‖ ≤
      Real.exp (33 * ((Fintype.card ι * L : ℝ) * δ)) - 1 := by
  classical
  obtain ⟨U', hU'⟩ : ∃ U' : LatticeLink (ι → ZMod (L * M)) ι → Aˣ, U' = fun l ↦
      if torusBlockIndex L M l.site = z ∧ torusBlockIndex L M (l.site + Pi.single l.dir 1) = z
      then U l else 1 := ⟨_, rfl⟩
  have hglob : ∀ l, ‖(U' l : A) - 1‖ ≤ δ ∧ ‖(↑(U' l)⁻¹ : A) - 1‖ ≤ δ := by
    intro l
    rw [hU']
    dsimp only
    split_ifs with h
    · exact hU l h.1 h.2
    · simp [hδ0]
  have hone : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      ‖(((1 : LatticeLink (ι → ZMod (L * M)) ι → Aˣ) l : Aˣ) : A) - 1‖ ≤ 0 ∧
        ‖(↑((1 : LatticeLink (ι → ZMod (L * M)) ι → Aˣ) l)⁻¹ : A) - 1‖ ≤ 0 := fun _ ↦ by simp
  have hmean : complexContourMean (Pi.single · 1) U' (torusBlockCenter L M z) m =
      complexContourMean (Pi.single · 1) U (torusBlockCenter L M z) m :=
    complexContourMean_congr fun Γ hΓ l hl ↦ by
      rw [hU']
      exact ite_eq_left (torusBlockIndex_of_mem_pathLinks_contourFamily L z hm hΓ hl)
  have hlen : ∀ Γ ∈ contourFamily m, Γ.length ≤ Fintype.card ι * L := fun Γ hΓ ↦
    length_le_of_mem_contourFamily_blockOffsets hm hΓ
  set x : ℝ := (Fintype.card ι * L : ℝ) * δ with hx
  have hx0 : 0 ≤ x := by rw [hx]; exact mul_nonneg (by positivity) hδ0
  have hexp (k : ℕ) : (1 + δ) ^ (k * (Fintype.card ι * L)) ≤ Real.exp (k * x) := by
    calc (1 + δ) ^ (k * (Fintype.card ι * L)) ≤ (Real.exp δ) ^ (k * (Fintype.card ι * L)) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp δ]) _
      _ = Real.exp (k * x) := by
          rw [← Real.exp_nat_mul, hx]
          congr 1
          push_cast
          ring
  have hP : (1 + δ) ^ (Fintype.card ι * L) ≤ Real.exp x := by
    have h := hexp 1
    rwa [one_mul, Nat.cast_one, one_mul] at h
  have hd : (1 + δ) ^ (2 * (Fintype.card ι * L)) - 1 ≤ 4 * x := by
    have h1 := hexp 2
    have h2 := Real.abs_exp_sub_one_le (x := 2 * x)
      (by rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 * x by linarith)]; linarith)
    rw [abs_of_nonneg (show (0 : ℝ) ≤ Real.exp (2 * x) - 1 by
        linarith [Real.add_one_le_exp (2 * x)]),
      abs_of_nonneg (show (0 : ℝ) ≤ 2 * x by linarith)] at h2
    push_cast at h1
    linarith
  have hd0 : 0 ≤ (1 + δ) ^ (2 * (Fintype.card ι * L)) - 1 := by
    linarith [one_le_pow₀ (show (1 : ℝ) ≤ 1 + δ by linarith) (n := 2 * (Fintype.card ι * L))]
  have hd40 : (1 + δ) ^ (2 * (Fintype.card ι * L)) - 1 ≤ 1 / 40 := by linarith
  have h := norm_complexContourMean_mul_inverse_sub_one_le (Pi.single · 1) hone hglob le_rfl hδ0
    hlen (by norm_num) hd40 (torusBlockCenter L M z)
  rw [complexContourMean_one, Ring.inverse_one, mul_one, hmean] at h
  simp only [add_zero, one_pow, sub_self, mul_zero, mul_one] at h
  refine h.trans ?_
  have hq : 1 / (1 - 4 * ((1 + δ) ^ (2 * (Fintype.card ι * L)) - 1)) ≤ Real.exp (32 * x) := by
    have h1 : 1 - 16 * x ≤ 1 - 4 * ((1 + δ) ^ (2 * (Fintype.card ι * L)) - 1) := by linarith
    have h2 : 0 < 1 - 16 * x := by linarith
    rw [div_le_iff₀ (by linarith)]
    calc (1 : ℝ) ≤ (1 + 32 * x) * (1 - 16 * x) := by
          nlinarith [mul_nonneg hx0 (show (0 : ℝ) ≤ 1 / 32 - x by linarith)]
      _ ≤ Real.exp (32 * x) * (1 - 4 * ((1 + δ) ^ (2 * (Fintype.card ι * L)) - 1)) :=
          mul_le_mul (by linarith [Real.add_one_le_exp (32 * x)]) h1 h2.le (Real.exp_pos _).le
  have h3 : 1 / (1 - 4 * ((1 + δ) ^ (2 * (Fintype.card ι * L)) - 1)) *
      (1 + δ) ^ (Fintype.card ι * L) ≤ Real.exp (33 * x) := by
    rw [show 33 * x = 32 * x + x by ring, Real.exp_add]
    exact mul_le_mul hq hP (by positivity) (Real.exp_pos _).le
  linarith

variable (L N : ℕ) [NeZero L] [NeZero N] [Nonempty n] in
/-- **The ordered scalar transport along a tower near `1` on a block is near `1`**: if
`F i = 𝓜 (F (i + 1))` on `[m, m + k)` and on the levels `(m, m + k]` the links of `F i` with both
end points in the block of level `m` of `x`, and their inverses, are within `δ i` of `1`
(`d L δ i ≤ 1/160`), the transport of depth `k` of `F (m + k)` at `x` is within
`exp (33 d L ∑_{m < i ≤ m + k} δ i) - 1` of `1`. -/
theorem norm_scalarTransport_sub_one_le_of_tower (m : ℕ)
    (F : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → (Matrix n n ℂ)ˣ)
    (δ : ℕ → ℝ) : ∀ (k : ℕ),
    (∀ i, m ≤ i → i < m + k → F i = complexBlockAverage L (towerSize L N i) (F (i + 1))) →
    (∀ i, m < i → i ≤ m + k → 0 ≤ δ i ∧ (Fintype.card ι * L : ℝ) * δ i ≤ 1 / 160) →
    ∀ x : ι → ZMod (towerSize L N (m + k)),
    (∀ i, m < i → i ≤ m + k → ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      towerIndex L N i m l.site = towerIndex L N (m + k) m x →
      towerIndex L N i m (l.site + Pi.single l.dir 1) = towerIndex L N (m + k) m x →
      ‖(F i l : Matrix n n ℂ) - 1‖ ≤ δ i ∧ ‖(↑(F i l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ δ i) →
    ‖scalarTransport L N m k (F (m + k)) x - 1‖ ≤
      Real.exp (33 * ((Fintype.card ι * L : ℝ) * ∑ i ∈ Ioc m (m + k), δ i)) - 1
  | 0, _, _, _, _ => by
    change ‖(1 : Matrix n n ℂ) - 1‖ ≤ _
    simp
  | k + 1, hF, hδ, x, hb => by
    have hF' : complexBlockAverage L (towerSize L N (m + k)) (F (m + (k + 1))) = F (m + k) :=
      (hF (m + k) (Nat.le_add_right m k) (by omega)).symm
    have hx (y : ι → ZMod (towerSize L N (m + (k + 1)))) :
        towerIndex L N (m + (k + 1)) m y =
          towerIndex L N (m + k) m (torusBlockIndex L (towerSize L N (m + k)) y) :=
      towerIndex_succ_eq_towerIndex_torusBlockIndex (Nat.le_add_right m k) y
    rw [scalarTransport_succ L N m k (F (m + (k + 1))) x, hF']
    have ih := norm_scalarTransport_sub_one_le_of_tower m F δ k
      (fun i h1 h2 ↦ hF i h1 (by omega)) (fun i h1 h2 ↦ hδ i h1 (by omega))
      (torusBlockIndex L (towerSize L N (m + k)) x)
      (fun i h1 h2 l hl1 hl2 ↦ hb i h1 (by omega) l (hl1.trans (hx x).symm)
        (hl2.trans (hx x).symm))
    have hmean := norm_complexContourMean_sub_one_le_of_block L
      (M := towerSize L N (m + k)) (z := torusBlockIndex L (towerSize L N (m + k)) x)
      (U := F (m + (k + 1))) (torusBlockOffset_mem_blockOffsets x)
      (hδ (m + (k + 1)) (by omega) le_rfl).1 (hδ (m + (k + 1)) (by omega) le_rfl).2
      fun l h1 h2 ↦ hb (m + (k + 1)) (by omega) le_rfl l
        ((hx l.site).trans ((congrArg (towerIndex L N (m + k) m) h1).trans (hx x).symm))
        ((hx _).trans ((congrArg (towerIndex L N (m + k) m) h2).trans (hx x).symm))
    refine (norm_mul_sub_one_le_mul_one_add ih hmean).trans (le_of_eq ?_)
    have hs : ∑ i ∈ Ioc m (m + (k + 1)), δ i = ∑ i ∈ Ioc m (m + k), δ i + δ (m + (k + 1)) :=
      Finset.sum_Ioc_succ_top (Nat.le_add_right m k) δ
    rw [hs, show (33 : ℝ) * ((Fintype.card ι * L : ℝ) *
        (∑ i ∈ Ioc m (m + k), δ i + δ (m + (k + 1)))) =
      33 * ((Fintype.card ι * L : ℝ) * ∑ i ∈ Ioc m (m + k), δ i) +
        33 * ((Fintype.card ι * L : ℝ) * δ (m + (k + 1))) by ring, Real.exp_add]
    ring

variable (L N : ℕ) [NeZero L] [NeZero N] in
/-- **The transports of a block read the field on the block**, at the finest level `K` read as
`i + (K - i)`: fields agreeing on the links with both end points in the block `z` of the level `i`
give the same transports of depth `K - i` at the sites of the block. -/
theorem scalarTransport_cast_eq_of_eqOn_block {K i : ℕ} (hi : i ≤ K)
    (U V : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    (z : ι → ZMod (towerSize L N i))
    (hUV : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, towerIndex L N K i l.site = z →
      towerIndex L N K i (l.site + Pi.single l.dir 1) = z → U l = V l)
    (x : ι → ZMod (towerSize L N K)) (hx : towerIndex L N K i x = z) :
    scalarTransport L N i (K - i) (cast (levelFieldUnits_cast_eq L N hi) U)
        (castSite ι (towerSize L N K) (towerSize L N (i + (K - i))) x) =
      scalarTransport L N i (K - i) (cast (levelFieldUnits_cast_eq L N hi) V)
        (castSite ι (towerSize L N K) (towerSize L N (i + (K - i))) x) := by
  have he : towerSize L N (i + (K - i)) = towerSize L N K := by rw [Nat.add_sub_cancel' hi]
  have hxz : towerIndex L N (i + (K - i)) i
      (castSite ι (towerSize L N K) (towerSize L N (i + (K - i))) x) = z := by
    have h3 := towerIndex_castSite_add_sub (L := L) (N := N) hi
      (castSite ι (towerSize L N K) (towerSize L N (i + (K - i))) x)
    rw [castSite_castSite he.symm] at h3
    exact h3.symm.trans hx
  refine scalarTransport_congr_block L N i (K - i) fun l hl₁ hl₂ ↦ ?_
  rw [cast_linkField_apply he.symm, cast_linkField_apply he.symm]
  refine hUV _ ((towerIndex_castSite_add_sub hi l.site).trans (hl₁.trans hxz)) ?_
  have h4 := towerIndex_castSite_add_sub (L := L) (N := N) hi (l.site + Pi.single l.dir 1)
  rw [castSite_add_single_of_eq he] at h4
  exact h4.trans (hl₂.trans hxz)

variable (L N : ℕ) [NeZero L] [NeZero N] [Nonempty n] in
/-- **The transports of a block are near `1` where the field agrees on the block with one whose
complex tower is near `1` there**: if `U = V` on the links with both end points in the block `z`
of the level `i` and on the levels `(i, K]` the links of the complex averages of `V` in the block,
and their inverses, are within `δ t` of `1` (`d L δ t ≤ 1/160`), the transports of depth `K - i`
of `U` at the sites of the block are within `exp (33 d L ∑_{i < t ≤ K} δ t) - 1` of `1`. -/
theorem norm_scalarTransport_cast_sub_one_le_of_eqOn_block {K i : ℕ} (hi : i ≤ K)
    (U V : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    (z : ι → ZMod (towerSize L N i))
    (hUV : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, towerIndex L N K i l.site = z →
      towerIndex L N K i (l.site + Pi.single l.dir 1) = z → U l = V l)
    (δ : ℕ → ℝ)
    (hδ : ∀ t, i < t → t ≤ K → 0 ≤ δ t ∧ (Fintype.card ι * L : ℝ) * δ t ≤ 1 / 160)
    (hV : ∀ t, i < t → t ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N t)) ι,
      towerIndex L N t i l.site = z → towerIndex L N t i (l.site + Pi.single l.dir 1) = z →
      ‖(finestComplexAverage L N K t V l : Matrix n n ℂ) - 1‖ ≤ δ t ∧
        ‖(↑(finestComplexAverage L N K t V l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ δ t)
    (x : ι → ZMod (towerSize L N K)) (hx : towerIndex L N K i x = z) :
    ‖scalarTransport L N i (K - i) (cast (levelFieldUnits_cast_eq L N hi) U)
      (castSite ι (towerSize L N K) (towerSize L N (i + (K - i))) x) - 1‖ ≤
      Real.exp (33 * ((Fintype.card ι * L : ℝ) * ∑ t ∈ Ioc i K, δ t)) - 1 := by
  have he : towerSize L N (i + (K - i)) = towerSize L N K := by rw [Nat.add_sub_cancel' hi]
  have hxz : towerIndex L N (i + (K - i)) i
      (castSite ι (towerSize L N K) (towerSize L N (i + (K - i))) x) = z := by
    have h3 := towerIndex_castSite_add_sub (L := L) (N := N) hi
      (castSite ι (towerSize L N K) (towerSize L N (i + (K - i))) x)
    rw [castSite_castSite he.symm] at h3
    exact h3.symm.trans hx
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
  have hFt : ∀ t, i ≤ t → t < i + (K - i) →
      F t = complexBlockAverage L (towerSize L N t) (F (t + 1)) := by
    intro t ht₁ ht₂
    rw [hF]
    exact finestComplexAverage_succ (by omega) V
  have hbt : ∀ t, i < t → t ≤ i + (K - i) → ∀ l : LatticeLink (ι → ZMod (towerSize L N t)) ι,
      towerIndex L N t i l.site = towerIndex L N (i + (K - i)) i
        (castSite ι (towerSize L N K) (towerSize L N (i + (K - i))) x) →
      towerIndex L N t i (l.site + Pi.single l.dir 1) = towerIndex L N (i + (K - i)) i
        (castSite ι (towerSize L N K) (towerSize L N (i + (K - i))) x) →
      ‖(F t l : Matrix n n ℂ) - 1‖ ≤ δ t ∧ ‖(↑(F t l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ δ t := by
    intro t ht₁ ht₂ l hl₁ hl₂
    rw [hF]
    exact hV t ht₁ (by omega) l (hl₁.trans hxz) (hl₂.trans hxz)
  have h := norm_scalarTransport_sub_one_le_of_tower L N i F δ (K - i) hFt
    (fun t ht₁ ht₂ ↦ hδ t ht₁ (by omega))
    (castSite ι (towerSize L N K) (towerSize L N (i + (K - i))) x) hbt
  have hs : Ioc i (i + (K - i)) = Ioc i K := by rw [Nat.add_sub_cancel' hi]
  rw [hs] at h
  rw [scalarTransport_cast_eq_of_eqOn_block L N hi U V z hUV x hx, hFV]
  exact h

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.norm_complexContourMean_sub_one_le_of_block' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.norm_complexContourMean_sub_one_le_of_block

/-- info:
'LatticeGauge.LargeField.norm_scalarTransport_sub_one_le_of_tower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.norm_scalarTransport_sub_one_le_of_tower

/-- info:
'LatticeGauge.LargeField.scalarTransport_cast_eq_of_eqOn_block' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.scalarTransport_cast_eq_of_eqOn_block

/-- info:
'LatticeGauge.LargeField.norm_scalarTransport_cast_sub_one_le_of_eqOn_block' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.norm_scalarTransport_cast_sub_one_le_of_eqOn_block
