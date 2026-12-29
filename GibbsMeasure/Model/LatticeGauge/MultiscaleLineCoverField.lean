/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineCover
public import GibbsMeasure.Model.LatticeGauge.ConstantCurvatureTower

/-!
# Covariant line sums under finite torus covers

For `m ∣ n` and the reduction `π = torusReduce : (ℤ/n)^ι → (ℤ/m)^ι`, the axial and straight
transports of a pulled-back field are those of the field from the image, so the covariant line sums
of a pulled-back field and vector are the line sums at the image (`levelLineSum_comp_torusReduce`;
the flat case is `levelLineSum_one_filter_torusReduce`). A ball sum of a pulled-back function is at
most the covering degree `q ^ d` times the ball sum at the image
(`sum_filter_dist_comp_torusReduce_le`).
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

open Abelian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ℕ} [NeZero m] [NeZero n]
  (h : m ∣ n)

omit [Fintype ι] in
/-- **The axial transport of a block under a cover**: for blocks of side dividing `m`, the axial
transport of a pulled-back field is that of the field at the image. -/
theorem blockTransport_comp_torusReduce {G : Type*} [Group G] {L j : ℕ} (hL : 0 < L)
    (hLm : L ^ j ∣ m) (o : List ι) (U : LatticeLink (ι → ZMod m) ι → G) (x : ι → ZMod n) :
    blockTransport o L j (fun l ↦ U ⟨torusReduce ι h l.site, l.dir⟩) x =
      blockTransport o L j U (torusReduce ι h x) := by
  have hv (μ : ι) : ((torusReduce ι h x) μ - blockCorner L j (torusReduce ι h x) μ).val =
      (x μ - blockCorner L j x μ).val := by
    have he : torusReduce ι h (x - blockCorner L j x) =
        torusReduce ι h x - blockCorner L j (torusReduce ι h x) := by
      rw [map_sub, torusReduce_blockCorner h hLm]
    have hh := val_torusReduce h (x - blockCorner L j x) μ
    rw [he] at hh
    have hsmall : (x μ - blockCorner L j x μ).val < m := by
      rw [blockCorner_apply_eq_sub, sub_sub_cancel, ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans_lt ((Nat.mod_lt _ (pow_pos hL j)).trans_le
        (Nat.le_of_dvd (NeZero.pos m) hLm))
    simpa only [Pi.sub_apply, Nat.mod_eq_of_lt hsmall] using hh
  simp only [blockTransport]
  rw [pathHolonomy_comp_map (torusReduce ι h) (torusReduce_single h),
    torusReduce_blockCorner h hLm]
  congr 2
  funext μ
  exact_mod_cast (hv μ).symm

omit [Fintype ι] [NeZero m] [NeZero n] in
/-- **The straight transport under a cover.** -/
theorem lineTransport_comp_torusReduce {G : Type*} [Group G] (U : LatticeLink (ι → ZMod m) ι → G)
    (x : ι → ZMod n) (μ : ι) (t : ℕ) :
    lineTransport (fun l ↦ U ⟨torusReduce ι h l.site, l.dir⟩) x μ t =
      lineTransport U (torusReduce ι h x) μ t :=
  pathHolonomy_comp_map (torusReduce ι h) (torusReduce_single h) U x _

variable {κ : Type*} [Fintype κ]

/-- **Covariant line sums under a cover**: at every level whose blocks divide the base side, the
line sum of a pulled-back field and vector is the line sum at the image. -/
theorem levelLineSum_comp_torusReduce {L j : ℕ} (hL : 0 < L) (hLm : L ^ j ∣ m) (o : List ι)
    (U : LatticeLink (ι → ZMod m) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (v : ((ι → ZMod m) × ι) × κ → ℂ) (y : ι → ZMod n) (μ : ι) :
    levelLineSum o L j (fun l ↦ U ⟨torusReduce ι h l.site, l.dir⟩)
        (fun b ↦ v ((torusReduce ι h b.1.1, b.1.2), b.2)) y μ =
      levelLineSum o L j U v (torusReduce ι h y) μ := by
  unfold levelLineSum
  refine Eq.trans ?_ (sum_block_filter_torusReduce h hL hLm y (fun x ↦ ∑ t ∈ range (L ^ j),
    ((blockTransport o L j U x * lineTransport U x μ t :
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
      (euclideanField v (x + t • (Pi.single μ 1 : ι → ZMod m), μ))))
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun t _ ↦ ?_
  rw [blockTransport_comp_torusReduce h hL hLm, lineTransport_comp_torusReduce h]
  congr 1
  ext i
  change v ((torusReduce ι h (x + t • (Pi.single μ 1 : ι → ZMod n)), μ), i) = _
  rw [map_add, map_nsmul, torusReduce_single]
  rfl

/-- **Ball sums under a cover of degree `q`**: the sum of a nonnegative pulled-back function over
the links at distance at most `r` from `y` is at most `q ^ d` times the sum over the links at
distance at most `r` from the image of `y`. -/
theorem sum_filter_dist_comp_torusReduce_le {q : ℕ} (hq : n = q * m) (y : ι → ZMod n) (r : ℝ)
    (f : (ι → ZMod m) × ι → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ univ.filter (fun x : (ι → ZMod n) × ι ↦
        ((addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x.1 y : ℝ) ≤ r),
      f (torusReduce ι h x.1, x.2) ≤
    ((q ^ Fintype.card ι : ℕ) : ℝ) * ∑ x ∈ univ.filter (fun x : (ι → ZMod m) × ι ↦
        ((addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod m))).dist x.1
          (torusReduce ι h y) : ℝ) ≤ r), f x := by
  have h1 : ∑ x ∈ univ.filter (fun x : (ι → ZMod n) × ι ↦
        ((addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x.1 y : ℝ) ≤ r),
      f (torusReduce ι h x.1, x.2) ≤ ∑ x : (ι → ZMod n) × ι,
        (if ((addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod m))).dist
          (torusReduce ι h x.1) (torusReduce ι h y) : ℝ) ≤ r then f (torusReduce ι h x.1, x.2)
          else 0) := by
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx ↦ mem_filter.2 ⟨mem_univ _, ?_⟩)
      fun _ _ _ ↦ hf _
    exact (Nat.cast_le.2 (dist_torusReduce_le h x.1 y)).trans (mem_filter.1 hx).2
  have h2 : ∑ x : (ι → ZMod n) × ι,
        (if ((addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod m))).dist
          (torusReduce ι h x.1) (torusReduce ι h y) : ℝ) ≤ r then f (torusReduce ι h x.1, x.2)
          else 0) = #(univ.filter (torusReduce ι h · = 0)) • ∑ x : (ι → ZMod m) × ι,
        (if ((addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod m))).dist
          x.1 (torusReduce ι h y) : ℝ) ≤ r then f x else 0) := by
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, smul_sum]
    exact sum_congr rfl fun ν _ ↦ sum_comp_torusReduce h (fun s ↦
      if ((addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod m))).dist
        s (torusReduce ι h y) : ℝ) ≤ r then f (s, ν) else 0)
  have h3 : 0 ≤ ∑ x : (ι → ZMod m) × ι,
      (if ((addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod m))).dist
        x.1 (torusReduce ι h y) : ℝ) ≤ r then f x else 0) :=
    sum_nonneg fun x _ ↦ ite_nonneg (hf x) le_rfl
  refine h1.trans (h2.trans_le ?_)
  rw [nsmul_eq_mul, sum_filter]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_filter_torusReduce_le h hq 0) h3

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.blockTransport_comp_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.blockTransport_comp_torusReduce

/-- info:
'LatticeGauge.Multiscale.lineTransport_comp_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.lineTransport_comp_torusReduce

/-- info:
'LatticeGauge.Multiscale.levelLineSum_comp_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.levelLineSum_comp_torusReduce

/-- info:
'LatticeGauge.Multiscale.sum_filter_dist_comp_torusReduce_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_filter_dist_comp_torusReduce_le
