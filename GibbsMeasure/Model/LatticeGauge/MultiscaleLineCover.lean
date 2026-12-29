/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandauCover
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineAverage

/-!
# Mixed line sums under finite torus covers

Every retained row reads its own level. Complete blocks map bijectively onto
their images, including when a base block fills the torus.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

open Abelian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ℕ} [NeZero m] [NeZero n]
  (h : m ∣ n)

/-- Summing a pulled-back field counts each base site equally, with the exact
fibre cardinality. This form requires no bound on the covering degree. -/
theorem sum_comp_torusReduce {M : Type*} [AddCommMonoid M] (f : (ι → ZMod m) → M) :
    ∑ x, f (torusReduce ι h x) =
      #(univ.filter (torusReduce ι h · = 0)) • ∑ y, f y := by
  have hcard (y : ι → ZMod m) : #(univ.filter (torusReduce ι h · = y)) =
      #(univ.filter (torusReduce ι h · = 0)) := by
    obtain ⟨z, rfl⟩ := exists_torusReduce_eq h y
    apply card_bij (fun x _ ↦ x - z)
    · intro x hx
      exact mem_filter.2 ⟨mem_univ _, by rw [map_sub, (mem_filter.1 hx).2, sub_self]⟩
    · intro x _ y _ hxy
      exact sub_left_injective hxy
    · intro x hx
      refine ⟨x + z, mem_filter.2 ⟨mem_univ _, ?_⟩, by abel⟩
      rw [map_add, (mem_filter.1 hx).2, zero_add]
  rw [← sum_fiberwise univ (torusReduce ι h)]
  rw [smul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  calc
    _ = ∑ x ∈ univ.filter (torusReduce ι h · = y), f y :=
      sum_congr rfl fun x hx ↦ congrArg f (mem_filter.1 hx).2
    _ = _ := by rw [sum_const, hcard]

/-- A complete lifted block maps bijectively onto its base block. -/
theorem sum_block_filter_torusReduce {M : Type*} [AddCommMonoid M] {L j : ℕ}
    (hL : 0 < L) (hLm : L ^ j ∣ m) (c : ι → ZMod n) (f : (ι → ZMod m) → M) :
    ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = c), f (torusReduce ι h x) =
      ∑ y ∈ univ.filter (fun y ↦ blockCorner L j y = torusReduce ι h c), f y := by
  apply sum_bij (fun x _ ↦ torusReduce ι h x)
  · intro x hx
    exact mem_filter.2 ⟨mem_univ _, by
      rw [← torusReduce_blockCorner h hLm, (mem_filter.1 hx).2]⟩
  · intro x hx y hy hxy
    exact eq_of_torusReduce_eq_of_blockCorner_eq h hL hLm
      ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm) hxy
  · intro y hy
    obtain ⟨x, hxy, hxc⟩ := exists_torusReduce_eq_blockCorner_eq h hLm (mem_filter.1 hy).2
    exact ⟨x, mem_filter.2 ⟨mem_univ _, hxc⟩, hxy⟩
  · intro _ _
    rfl

/-- Being a retained mixed row is preserved and reflected by a finite cover.
The outer domain and every layer domain are pulled back together. -/
theorem isLevelBond_filter_torusReduce_iff {L k j : ℕ}
    {Ω : ℕ → Finset (ι → ZMod m)} (hgeom : IsMultiscaleGeometry L k Ω)
    (hj : j ≤ k) (S : Finset (ι → ZMod m)) (y : ι → ZMod n) (μ : ι) :
    IsLevelBond (univ.filter (torusReduce ι h · ∈ S)) L k
        (fun i ↦ univ.filter (torusReduce ι h · ∈ Ω i)) j y μ ↔
      IsLevelBond S L k Ω j (torusReduce ι h y) μ := by
  have hd := (pow_dvd_pow L hj).trans hgeom.pow_dvd
  have hc : blockCorner L j y = y ↔
      blockCorner L j (torusReduce ι h y) = torusReduce ι h y := by
    constructor
    · intro hc
      rw [← torusReduce_blockCorner h hd, hc]
    · intro hc
      exact eq_of_torusReduce_eq_of_blockCorner_eq h hgeom.one_le hd
        (blockCorner_blockCorner hgeom.one_le j y)
        ((torusReduce_blockCorner h hd y).trans hc)
  have hb (c : ι → ZMod n) :
      (∀ x, blockCorner L j x = c →
        layer k (fun i ↦ univ.filter (torusReduce ι h · ∈ Ω i)) x ≤ j) ↔
      (∀ x, blockCorner L j x = torusReduce ι h c → layer k Ω x ≤ j) := by
    constructor
    · intro hx x hxc
      obtain ⟨z, hzx, hzc⟩ := exists_torusReduce_eq_blockCorner_eq h hd hxc
      simpa only [layer_filter_torusReduce, hzx] using hx z hzc
    · intro hx x hxc
      rw [layer_filter_torusReduce]
      exact hx _ ((torusReduce_blockCorner h hd x).symm.trans (congrArg _ hxc))
  simp only [IsLevelBond, hc]
  rw [hb y, hb (y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n))]
  simp only [layer_filter_torusReduce, map_add, map_nsmul,
    torusReduce_single, mem_filter, mem_univ, true_and]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- Flat line sums commute with periodic pullback at every level dividing the base side.
A line may wrap on the base torus; its occurrences remain in the sum. -/
theorem levelLineSum_one_filter_torusReduce {L j : ℕ} (hL : 0 < L) (hLm : L ^ j ∣ m)
    (o : List ι) (v : ((ι → ZMod m) × ι) × κ → ℂ) (y : ι → ZMod n) (μ : ι) :
    levelLineSum o L j (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (fun b ↦ v ((torusReduce ι h b.1.1, b.1.2), b.2)) y μ =
      levelLineSum o L j 1 v (torusReduce ι h y) μ := by
  have hf {t : ℕ} [NeZero t] (w : ((ι → ZMod t) × ι) × κ → ℂ) (c : ι → ZMod t) :
      levelLineSum o L j 1 w c μ =
        ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = c),
          ∑ s ∈ range (L ^ j), euclideanField w (x + s • (Pi.single μ 1), μ) := by
    simp [levelLineSum, blockTransport, lineTransport]
  rw [hf, hf]
  refine Eq.trans ?_ (sum_block_filter_torusReduce h hL hLm y
    (fun x ↦ ∑ s ∈ range (L ^ j), euclideanField v (x + s • (Pi.single μ 1), μ)))
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun t _ ↦ ?_
  ext i
  change v ((torusReduce ι h (x + t • (Pi.single μ 1)), μ), i) = _
  rw [map_add, map_nsmul, torusReduce_single]
  rfl

omit [DecidableEq κ] in
/-- The actual flat mixed line energy scales by the exact fibre cardinality.
Each retained row uses its own tower depth, and the entire outer domain is lifted. -/
theorem lineAverageEnergy_one_filter_torusReduce {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod m)} (hgeom : IsMultiscaleGeometry L k Ω)
    (S : Finset (ι → ZMod m)) (o : List ι) (a : ℝ)
    (v : ((ι → ZMod m) × ι) × κ → ℂ) :
    lineAverageEnergy (univ.filter (torusReduce ι h · ∈ S)) o L k
        (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j))
        (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) a
        (fun b ↦ v ((torusReduce ι h b.1.1, b.1.2), b.2)) =
      #(univ.filter (torusReduce ι h · = 0)) • lineAverageEnergy S o L k Ω 1 a v := by
  unfold lineAverageEnergy
  rw [smul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.le_of_lt_succ (mem_range.1 hj)
  have hd := (pow_dvd_pow L hjk).trans hgeom.pow_dvd
  simp only [isLevelBond_filter_torusReduce_iff h hgeom hjk,
    levelLineSum_one_filter_torusReduce h hgeom.one_le hd]
  exact sum_comp_torusReduce h (fun y : ι → ZMod m ↦ ∑ μ : ι,
    if IsLevelBond S L k Ω j y μ then levelBondWeight (Fintype.card ι) L j a *
      ‖levelLineSum o L j 1 v y μ‖ ^ 2 else 0)

end LatticeGauge.Multiscale
