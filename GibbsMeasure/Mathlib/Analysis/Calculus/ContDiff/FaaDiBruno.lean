/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.Sort
public import GibbsMeasure.Mathlib.Order.Partition.Finpartition

/-!
# Faà di Bruno's formula over set partitions

Mathlib's Faà di Bruno formula (`iteratedFDeriv_comp`) sums over `OrderedFinpartition n`: set
partitions of `Fin n` whose parts carry their increasing parametrization and are ordered by their
greatest elements. These are exactly the set partitions of `Fin n`:
`OrderedFinpartition.equivFinpartition n : OrderedFinpartition n ≃ Finpartition univ` sends `c` to
the partition into the ranges of its parametrizations (`OrderedFinpartition.toFinpartition`); an
ordered finpartition is recovered from its parts by ordering them by their greatest elements.

For a scalar inner function the outer derivative is symmetric, and the formula becomes a sum over
the set partitions of any finset `s` of a linear order, each part `B` contributing the mixed
derivative of `f` along the directions `v i`, `i ∈ B`, in increasing order
(`iteratedFDeriv_comp_eq_sum_finpartition`):

  `D^{#s} (g ∘ f) x (v_s) = ∑_P (∏_{B ∈ P} D^{#B} f x (v_B)) • g^{(#P)} (f x)`.

For `g = exp` this is `D^{#s} (exp ∘ f) x (v_s) = exp (f x) ∑_P ∏_{B ∈ P} D^{#B} f x (v_B)`
(`iteratedFDeriv_exp_comp_eq_sum_finpartition`).

Searched at the pin `d13f23b7`: Mathlib states Faà di Bruno over `OrderedFinpartition` only, and
notes that a bijection with `Finpartition` would be the natural proof of finiteness; open PR
`#39434` adds applied forms of the `OrderedFinpartition` formula.
-/

@[expose] public section

open Finset Function
open scoped ContDiff

namespace OrderedFinpartition

variable {n : ℕ} (c : OrderedFinpartition n)

/-- The `m`-th part of `c`, as a finset. -/
def part (m : Fin c.length) : Finset (Fin n) :=
  univ.map ⟨c.emb m, (c.emb_strictMono m).injective⟩

@[simp]
theorem mem_part {m : Fin c.length} {j : Fin n} : j ∈ c.part m ↔ ∃ r, c.emb m r = j := by
  simp [part]

theorem coe_part (m : Fin c.length) : (c.part m : Set (Fin n)) = Set.range (c.emb m) := by
  ext
  simp

@[simp]
theorem card_part (m : Fin c.length) : #(c.part m) = c.partSize m := by
  simp [part]

theorem part_nonempty (m : Fin c.length) : (c.part m).Nonempty :=
  ⟨c.emb m ⟨0, c.partSize_pos m⟩, c.mem_part.2 ⟨_, rfl⟩⟩

theorem disjoint_part {m m' : Fin c.length} (h : m ≠ m') : Disjoint (c.part m) (c.part m') := by
  rw [← disjoint_coe, coe_part, coe_part]
  exact c.disjoint (Set.mem_univ m) (Set.mem_univ m') h

theorem part_injective : Injective c.part := fun m m' h ↦ by
  by_contra hne
  obtain ⟨j, hj⟩ := c.part_nonempty m
  exact disjoint_left.1 (c.disjoint_part hne) hj (h ▸ hj)

/-- The greatest element of the `m`-th part. -/
def lastEmb (m : Fin c.length) : Fin n :=
  c.emb m ⟨c.partSize m - 1, Nat.sub_one_lt_of_lt (c.partSize_pos m)⟩

theorem lastEmb_strictMono : StrictMono c.lastEmb :=
  c.parts_strictMono

theorem lastEmb_mem (m : Fin c.length) : c.lastEmb m ∈ c.part m :=
  c.mem_part.2 ⟨_, rfl⟩

theorem max'_part (m : Fin c.length) : (c.part m).max' (c.part_nonempty m) = c.lastEmb m := by
  refine le_antisymm (max'_le _ _ _ fun j hj ↦ ?_) (le_max' _ _ (c.lastEmb_mem m))
  obtain ⟨r, rfl⟩ := c.mem_part.1 hj
  exact (c.emb_strictMono m).monotone (Fin.le_iff_val_le_val.2 (by have := r.2; simp; omega))

/-- **The set partition underlying an ordered finpartition**: the parts of `c`. -/
def toFinpartition : Finpartition (univ : Finset (Fin n)) :=
  Finpartition.ofExistsUnique (univ.image c.part) (fun _ _ ↦ subset_univ _)
    (fun j _ ↦ ⟨c.part (c.index j), ⟨mem_image_of_mem _ (mem_univ _),
      c.mem_part.2 ⟨_, c.emb_invEmbedding j⟩⟩, by
        rintro t ⟨ht, hjt⟩
        obtain ⟨m, -, rfl⟩ := mem_image.1 ht
        by_contra hne
        exact disjoint_left.1 (c.disjoint_part fun h ↦ hne (congrArg c.part h)) hjt
          (c.mem_part.2 ⟨_, c.emb_invEmbedding j⟩)⟩)
    (fun h ↦ by
      obtain ⟨m, -, hm⟩ := mem_image.1 h
      exact (c.part_nonempty m).ne_empty hm)

theorem parts_toFinpartition : c.toFinpartition.parts = univ.image c.part :=
  rfl

theorem card_parts_toFinpartition : #c.toFinpartition.parts = c.length := by
  rw [parts_toFinpartition, card_image_of_injective _ c.part_injective, card_univ,
    Fintype.card_fin]

theorem prod_parts_toFinpartition {M : Type*} [CommMonoid M] (f : Finset (Fin n) → M) :
    ∏ B ∈ c.toFinpartition.parts, f B = ∏ m, f (c.part m) := by
  rw [parts_toFinpartition, prod_image fun m _ m' _ h ↦ c.part_injective h]

/-- An ordered finpartition is determined by its parts, in their order. -/
theorem ext_of_part {c d : OrderedFinpartition n} (hlen : c.length = d.length)
    (h : ∀ m, c.part m = d.part (Fin.cast hlen m)) : c = d := by
  obtain ⟨l, ps, hps, emb, hemb, hmax, hdisj, hcov⟩ := c
  obtain ⟨l', ps', hps', emb', hemb', hmax', hdisj', hcov'⟩ := d
  dsimp only at hlen
  subst hlen
  have hsize : ps = ps' := funext fun m ↦ by simpa [part] using congrArg Finset.card (h m)
  subst hsize
  have hemb_eq : emb = emb' := funext fun m ↦
    ((hemb m).range_inj_of_wellFoundedLT (hemb' m)).1 (by
      simpa [coe_part] using congrArg (fun B : Finset (Fin n) ↦ (B : Set (Fin n))) (h m))
  subst hemb_eq
  rfl

theorem toFinpartition_injective : Injective (toFinpartition (n := n)) := by
  intro c d h
  have hlen : c.length = d.length := by
    rw [← c.card_parts_toFinpartition, h, d.card_parts_toFinpartition]
  have hmem (e : OrderedFinpartition n) (m : Fin e.length) : e.part m ∈ e.toFinpartition.parts :=
    mem_image_of_mem _ (mem_univ m)
  have hmax {B C : Finset (Fin n)} (hBC : B = C) (hB : B.Nonempty) (hC : C.Nonempty) :
      B.max' hB = C.max' hC := by
    subst hBC
    rfl
  have hrange : Set.range c.lastEmb = Set.range (d.lastEmb ∘ Fin.cast hlen) := by
    ext j
    simp only [Set.mem_range, comp_apply]
    constructor
    · rintro ⟨m, rfl⟩
      obtain ⟨m', -, hm'⟩ := mem_image.1 (h ▸ hmem c m)
      refine ⟨Fin.cast hlen.symm m', ?_⟩
      rw [Fin.cast_cast, Fin.cast_eq_self, ← c.max'_part, ← d.max'_part]
      exact hmax hm' _ _
    · rintro ⟨m, rfl⟩
      obtain ⟨m', -, hm'⟩ := mem_image.1 (h.symm ▸ hmem d (Fin.cast hlen m))
      refine ⟨m', ?_⟩
      rw [← c.max'_part, ← d.max'_part]
      exact hmax hm' _ _
  have hlast : c.lastEmb = d.lastEmb ∘ Fin.cast hlen :=
    (c.lastEmb_strictMono.range_inj_of_wellFoundedLT
      (d.lastEmb_strictMono.comp (Fin.cast_strictMono hlen))).1 hrange
  refine ext_of_part hlen fun m ↦ c.toFinpartition.eq_of_mem_parts (hmem c m)
    (h ▸ hmem d (Fin.cast hlen m)) (c.lastEmb_mem m) ?_
  rw [congr_fun hlast m]
  exact d.lastEmb_mem _

theorem toFinpartition_surjective : Surjective (toFinpartition (n := n)) := by
  intro P
  classical
  let mx : P.parts → Fin n := fun B ↦ B.1.max' (P.nonempty_of_mem_parts B.2)
  have hmx_part (B : P.parts) : P.part (mx B) = B.1 := P.part_eq_of_mem B.2 (max'_mem _ _)
  have mx_inj : Injective mx := fun B B' hBB' ↦
    Subtype.ext (by rw [← hmx_part B, ← hmx_part B', hBB'])
  let M : Finset (Fin n) := univ.image mx
  have hM : #M = #P.parts := by
    rw [card_image_of_injective _ mx_inj, card_univ, Fintype.card_coe]
  let enum := M.orderEmbOfFin hM
  have henum (m : Fin #P.parts) : ∃ B : P.parts, mx B = enum m := by
    have := M.orderEmbOfFin_mem hM m
    simp only [M, mem_image, mem_univ, true_and] at this
    exact this
  have hsurj (B : P.parts) : ∃ m, enum m = mx B := by
    have : mx B ∈ Set.range enum := by
      rw [range_orderEmbOfFin]
      exact mem_coe.2 (mem_image_of_mem _ (mem_univ B))
    exact this
  have hmax {B C : Finset (Fin n)} (hBC : B = C) (hB : B.Nonempty) (hC : C.Nonempty) :
      B.max' hB = C.max' hC := by
    subst hBC
    rfl
  let blk : Fin #P.parts → Finset (Fin n) := fun m ↦ P.part (enum m)
  have hblk_mem (m : Fin #P.parts) : blk m ∈ P.parts := P.part_mem.2 (mem_univ _)
  have hblk_ne (m : Fin #P.parts) : (blk m).Nonempty := P.nonempty_of_mem_parts (hblk_mem m)
  have hblk_max (m : Fin #P.parts) : (blk m).max' (hblk_ne m) = enum m := by
    obtain ⟨B, hB⟩ := henum m
    rw [← hB]
    exact hmax (show blk m = B.1 by simp only [blk, ← hB, hmx_part]) _ _
  have hblk_inj : Injective blk := fun m m' h ↦ enum.injective (by
    rw [← hblk_max m, ← hblk_max m']
    exact hmax h _ _)
  let c : OrderedFinpartition n :=
    { length := #P.parts
      partSize := fun m ↦ #(blk m)
      partSize_pos := fun m ↦ card_pos.2 (hblk_ne m)
      emb := fun m ↦ (blk m).orderEmbOfFin rfl
      emb_strictMono := fun m ↦ ((blk m).orderEmbOfFin rfl).strictMono
      parts_strictMono := by
        convert enum.strictMono using 2 with m
        rw [← hblk_max m]
        exact orderEmbOfFin_last rfl (card_pos.2 (hblk_ne m))
      disjoint := fun m _ m' _ hmm' ↦ by
        simp only [onFun, range_orderEmbOfFin]
        exact disjoint_coe.2 (P.disjoint (hblk_mem m) (hblk_mem m') (hblk_inj.ne hmm'))
      cover := fun j ↦ by
        obtain ⟨m, hm⟩ := hsurj ⟨P.part j, P.part_mem.2 (mem_univ j)⟩
        refine ⟨m, ?_⟩
        rw [range_orderEmbOfFin, mem_coe]
        change j ∈ P.part (enum m)
        rw [hm, hmx_part]
        exact P.mem_part (mem_univ j) }
  have hcpart (m : Fin c.length) : c.part m = blk m := by
    apply coe_injective
    rw [coe_part]
    exact range_orderEmbOfFin _ _
  refine ⟨c, Finpartition.ext ?_⟩
  ext B
  rw [parts_toFinpartition, mem_image]
  simp only [mem_univ, true_and, hcpart]
  constructor
  · rintro ⟨m, rfl⟩
    exact hblk_mem m
  · intro hB
    obtain ⟨m, hm⟩ := hsurj ⟨B, hB⟩
    exact ⟨m, by simp only [blk, hm, hmx_part]⟩

/-- **Ordered finpartitions are set partitions**: `c ↦ c.toFinpartition` is a bijection
`OrderedFinpartition n ≃ Finpartition univ`. -/
noncomputable def equivFinpartition (n : ℕ) :
    OrderedFinpartition n ≃ Finpartition (univ : Finset (Fin n)) :=
  Equiv.ofBijective toFinpartition ⟨toFinpartition_injective, toFinpartition_surjective⟩

@[simp]
theorem equivFinpartition_apply (c : OrderedFinpartition n) :
    equivFinpartition n c = c.toFinpartition :=
  rfl

end OrderedFinpartition

/-! ### Faà di Bruno's formula for a scalar inner function -/

namespace Finpartition

variable {ι : Type*} [LinearOrder ι]

/-- The partitions of `s` are the partitions of `Fin #s`, along the increasing enumeration of
`s`. -/
noncomputable def equivFinUniv (s : Finset ι) :
    Finpartition (univ : Finset (Fin #s)) ≃ Finpartition s :=
  (Equiv.ofBijective _ (mapEmbedding_bijective (s.orderEmbOfFin rfl).toEmbedding)).trans
    { toFun := fun P ↦ P.copy (map_orderEmbOfFin_univ s rfl)
      invFun := fun P ↦ P.copy (map_orderEmbOfFin_univ s rfl).symm
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

theorem parts_equivFinUniv (s : Finset ι) (P : Finpartition (univ : Finset (Fin #s))) :
    (equivFinUniv s P).parts =
      P.parts.map (Finset.mapEmbedding (s.orderEmbOfFin rfl).toEmbedding).toEmbedding :=
  rfl

end Finpartition

section FaaDiBruno

variable {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [LinearOrder ι]

/-- The mixed derivative along `v ∘ B.orderEmbOfFin h` depends only on `B`. -/
theorem iteratedFDeriv_comp_orderEmbOfFin {f : E → F} {x : E} (v : ι → E) {B : Finset ι}
    {k : ℕ} (h : #B = k) :
    iteratedFDeriv 𝕜 k f x (v ∘ B.orderEmbOfFin h) =
      iteratedFDeriv 𝕜 #B f x (v ∘ B.orderEmbOfFin rfl) := by
  subst h
  rfl

/-- **Faà di Bruno's formula over set partitions**, for a scalar inner function: the mixed
derivative of `g ∘ f` along `v i`, `i ∈ s`, is the sum over the partitions `P` of `s` of
`g^{(#P)} (f x)` times the product over the parts `B` of the mixed derivatives of `f` along
`v i`, `i ∈ B`. -/
theorem iteratedFDeriv_comp_eq_sum_finpartition {g : 𝕜 → F} {f : E → 𝕜} {x : E} {N : ℕ∞ω}
    (hg : ContDiffAt 𝕜 N g (f x)) (hf : ContDiffAt 𝕜 N f x) (s : Finset ι) (hs : #s ≤ N)
    (v : ι → E) :
    iteratedFDeriv 𝕜 #s (g ∘ f) x (v ∘ s.orderEmbOfFin rfl) =
      ∑ P : Finpartition s,
        (∏ B ∈ P.parts, iteratedFDeriv 𝕜 #B f x (v ∘ B.orderEmbOfFin rfl)) •
          iteratedDeriv #P.parts g (f x) := by
  rw [iteratedFDeriv_comp hg hf hs]
  simp only [FormalMultilinearSeries.taylorComp, _root_.sum_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
    OrderedFinpartition.applyOrderedFinpartition_apply, ftaylorSeries,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  refine Fintype.sum_equiv ((OrderedFinpartition.equivFinpartition #s).trans
    (Finpartition.equivFinUniv s)) _ _ fun c ↦ ?_
  have hpart (m : Fin c.length) :
      iteratedFDeriv 𝕜 (c.partSize m) f x ((v ∘ s.orderEmbOfFin rfl) ∘ c.emb m) =
        iteratedFDeriv 𝕜 #((c.part m).map (s.orderEmbOfFin rfl).toEmbedding) f x
          (v ∘ ((c.part m).map (s.orderEmbOfFin rfl).toEmbedding).orderEmbOfFin rfl) := by
    have hcard : #((c.part m).map (s.orderEmbOfFin rfl).toEmbedding) = c.partSize m := by
      rw [card_map, OrderedFinpartition.card_part]
    rw [← iteratedFDeriv_comp_orderEmbOfFin v hcard, comp_assoc]
    congr 2
    refine orderEmbOfFin_unique hcard (fun r ↦ ?_) ((s.orderEmbOfFin rfl).strictMono.comp
      (c.emb_strictMono m))
    exact mem_map_of_mem _ (c.mem_part.2 ⟨r, rfl⟩)
  simp only [Equiv.trans_apply, OrderedFinpartition.equivFinpartition_apply,
    Finpartition.parts_equivFinUniv, prod_map, card_map, c.card_parts_toFinpartition,
    c.prod_parts_toFinpartition, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, hpart]
  rfl

/-- **Faà di Bruno's formula for `exp`**: the mixed derivative of `exp ∘ f` along `v i`, `i ∈ s`,
is `exp (f x) ∑_P ∏_{B ∈ P} D^{#B} f x (v_B)`. -/
theorem iteratedFDeriv_exp_comp_eq_sum_finpartition {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x : E} {N : ℕ∞ω} (hf : ContDiffAt ℝ N f x) (s : Finset ι)
    (hs : #s ≤ N) (v : ι → E) :
    iteratedFDeriv ℝ #s (fun y ↦ Real.exp (f y)) x (v ∘ s.orderEmbOfFin rfl) =
      Real.exp (f x) *
        ∑ P : Finpartition s, ∏ B ∈ P.parts, iteratedFDeriv ℝ #B f x (v ∘ B.orderEmbOfFin rfl) := by
  rw [show (fun y ↦ Real.exp (f y)) = Real.exp ∘ f from rfl,
    iteratedFDeriv_comp_eq_sum_finpartition Real.contDiff_exp.contDiffAt hf s hs v, mul_sum]
  refine sum_congr rfl fun P _ ↦ ?_
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp, smul_eq_mul, mul_comm]

end FaaDiBruno
