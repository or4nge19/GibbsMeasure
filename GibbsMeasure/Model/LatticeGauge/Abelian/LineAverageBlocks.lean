/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumMajorant

/-!
# The one-step line average reads only the links of two blocks

The straight-line block average `Abelian.torusLineAverage L M f c` at a coarse link `c` of
`(ℤ/M)^ι` (the flat average of T. Bałaban, CMP 95 (1984), (1.11)) is an average of `f` over the
links `(L z + p + t e_μ, μ)`, `t < L`, `z = c.site`, `μ = c.dir`: each such link has both ends in
the blocks `z` and `z + e_μ` (`torusBlockIndex_add_nsmul_single_eq_or`).

* `Abelian.torusLineAverage_le_of_le_of_mem_pair`: if `f ≤ g` on the links with both ends in the
  two blocks of `c`, then the line averages at `c` compare;
* `Abelian.torusLineAverage_congr_of_block`: hence two fields that agree on those links have the
  same line average at `c`.
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Mono

variable {L M : ℕ} [NeZero L] [NeZero M]

/-- Said first: about the carrier's straight-line block average (CMP 95 (1.11)); no printed
counterpart as stated.

**The one-step line average of a link reads only the links of its two blocks**: if `f ≤ g` on the
links whose two ends lie in the blocks of `c.site` and `c.site + e_μ`, then
`torusLineAverage f c ≤ torusLineAverage g c`. -/
theorem Abelian.torusLineAverage_le_of_le_of_mem_pair
    {f g : LatticeLink (ι → ZMod (L * M)) ι → ℝ} (c : LatticeLink (ι → ZMod M) ι)
    (hfg : ∀ b : LatticeLink (ι → ZMod (L * M)) ι,
      torusBlockIndex L M b.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      torusBlockIndex L M (b.site + Pi.single b.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) → f b ≤ g b) :
    Abelian.torusLineAverage L M f c ≤ Abelian.torusLineAverage L M g c := by
  rw [Abelian.torusLineAverage_eq_sum, Abelian.torusLineAverage_eq_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun p _ ↦ sum_le_sum fun t ht ↦ ?_)
    (by positivity)
  have ht' : t < L := mem_range.1 ht
  have hs := torusBlockIndex_add_nsmul_single_eq_or (torusBlockSite L M c.site p) c.dir ht'.le
  have hs' := torusBlockIndex_add_nsmul_single_eq_or (torusBlockSite L M c.site p) c.dir
    (Nat.succ_le_of_lt ht')
  rw [torusBlockIndex_torusBlockSite] at hs hs'
  rw [succ_nsmul, ← add_assoc] at hs'
  exact hfg _ (mem_insert.2 (hs.imp id mem_singleton.2)) (mem_insert.2 (hs'.imp id mem_singleton.2))

/-- info:
'LatticeGauge.Abelian.torusLineAverage_le_of_le_of_mem_pair'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Abelian.torusLineAverage_le_of_le_of_mem_pair

end Mono

section Congr

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The straight-line average reads the links of two blocks**: two fields that agree on the
links with both ends in the blocks `c.site` or `c.site + e_{c.dir}` have the same straight-line
average at the coarse link `c` (both comparisons of
`Abelian.torusLineAverage_le_of_le_of_mem_pair`). -/
theorem Abelian.torusLineAverage_congr_of_block {A B : LatticeLink (ι → ZMod (L * N)) ι → ℝ}
    (c : LatticeLink (ι → ZMod N) ι)
    (h : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      (torusBlockIndex L N l.site = c.site ∨
        torusBlockIndex L N l.site = c.site + Pi.single c.dir 1) →
      (torusBlockIndex L N (l.site + Pi.single l.dir 1) = c.site ∨
        torusBlockIndex L N (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
      A l = B l) :
    Abelian.torusLineAverage L N A c = Abelian.torusLineAverage L N B c := by
  have key : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      torusBlockIndex L N l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      torusBlockIndex L N (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) → A l = B l := fun l h1 h2 ↦
    h l ((mem_insert.1 h1).imp id mem_singleton.1) ((mem_insert.1 h2).imp id mem_singleton.1)
  exact le_antisymm
    (Abelian.torusLineAverage_le_of_le_of_mem_pair c fun l h1 h2 ↦ (key l h1 h2).le)
    (Abelian.torusLineAverage_le_of_le_of_mem_pair c fun l h1 h2 ↦ (key l h1 h2).ge)

/-- info:
'LatticeGauge.Abelian.torusLineAverage_congr_of_block'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Abelian.torusLineAverage_congr_of_block

end Congr

end LatticeGauge
