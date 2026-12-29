/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.IterContourRecursion
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedRows
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineAverageBlocks

/-!
# The contour potential of `k` steps reads only the links inside its block

The contour potential of `k` steps (`iterContourPotential`, the iterated double-contour averages of
T. Bałaban, CMP 109 (1987), (0.4)) at a site `z` of `(ℤ/N)^ι` reads the field on the finest torus
`(ℤ/L^k N)^ι` only on the links with both ends in the block of side `L^k` over `z`
(`⌊x_μ / L^k⌋ = z_μ` for every `μ`), for odd `L`:

* `torusLineAverage_congr_of_block` (in `LineAverageBlocks.lean`): the straight-line average at a
  coarse link `c` reads only the links with both ends in the blocks `c.site` and
  `c.site + e_{c.dir}` (every `L`);
* `iterContourPotential_congr_of_block`: two fields that agree on the links inside the block of
  side `L^k` over `z` have the same contour potential of `k` steps at `z` (odd `L`), by induction
  on `k` from the recursion `P_{k+1} X = P_k (Q X) + P_1 X ∘ c_k` and the locality of one contour
  potential (`contourPotential_congr_of_block`);
* `abs_iterContourPotential_le_of_block`: hence `|P_k X (z)| ≤ 2 d (L^k - 1) M` as soon as
  `|X| ≤ M` on the links inside that block (`abs_iterContourPotential_le` asks for the bound on
  the links within `2 (d + 1)(L^k - 1)` of the centre, beyond the block).
-/

@[expose] public section

open Finset

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Locality

variable {L N : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] in
/-- `⌊x / L^{k+1}⌋ = ⌊⌊x / L⌋ / L^k⌋`, read through the block index of side `L`. -/
theorem val_div_pow_succ_eq_val_torusBlockIndex_div {M : ℕ} [NeZero M] (k : ℕ)
    (x : ι → ZMod (L * M)) (μ : ι) :
    (x μ).val / L ^ (k + 1) = (torusBlockIndex L M x μ).val / L ^ k := by
  rw [val_torusBlockIndex, Nat.div_div_eq_div_mul, pow_succ']

/-- info:
'LatticeGauge.Abelian.val_div_pow_succ_eq_val_torusBlockIndex_div'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms val_div_pow_succ_eq_val_torusBlockIndex_div

/-- **The contour potential of `k` steps reads only the links inside its block** (odd `L`): two
fields that agree on the links with both ends in the block of side `L^k` over `z`
(`⌊x_μ / L^k⌋ = z_μ` for every `μ`) have the same contour potential of `k` steps at `z`. -/
theorem iterContourPotential_congr_of_block (hLo : Odd L) (k : ℕ)
    {X X' : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ} (z : ι → ZMod N)
    (h : ∀ l : LatticeLink (ι → ZMod (towerSize L N k)) ι,
      (∀ μ, (l.site μ).val / L ^ k = (z μ).val) →
      (∀ μ, ((l.site + Pi.single l.dir 1 : ι → ZMod (towerSize L N k)) μ).val / L ^ k =
        (z μ).val) → X l = X' l) :
    iterContourPotential L N k X z = iterContourPotential L N k X' z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change iterContourPotential L N k (torusLineAverage L (towerSize L N k) X) z +
        contourPotential L (towerSize L N k) X (iterCentre L N k z) =
      iterContourPotential L N k (torusLineAverage L (towerSize L N k) X') z +
        contourPotential L (towerSize L N k) X' (iterCentre L N k z)
    have hX : ∀ l : LatticeLink (ι → ZMod (L * towerSize L N k)) ι,
        (∀ μ, (torusBlockIndex L (towerSize L N k) l.site μ).val / L ^ k = (z μ).val) →
        (∀ μ, (torusBlockIndex L (towerSize L N k) (l.site + Pi.single l.dir 1) μ).val /
          L ^ k = (z μ).val) → X l = X' l := fun l h1 h2 ↦
      h l (fun μ ↦ (val_div_pow_succ_eq_val_torusBlockIndex_div k l.site μ).trans (h1 μ))
        (fun μ ↦ (val_div_pow_succ_eq_val_torusBlockIndex_div k _ μ).trans (h2 μ))
    have hp : 0 < L ^ k := pow_pos (NeZero.pos L) _
    have hc : ∀ μ, (iterCentre L N k z μ).val / L ^ k = (z μ).val := fun μ ↦ by
      rw [val_iterCentre hLo, Nat.mul_add_div hp, Nat.div_eq_of_lt (Nat.div_lt_self hp one_lt_two),
        add_zero]
    have h1 : iterContourPotential L N k (torusLineAverage L (towerSize L N k) X) z =
        iterContourPotential L N k (torusLineAverage L (towerSize L N k) X') z :=
      ih (X := torusLineAverage L (towerSize L N k) X)
        (X' := torusLineAverage L (towerSize L N k) X') fun c hc₁ hc₂ ↦
          torusLineAverage_congr_of_block c fun l hl hl' ↦ hX l
            (by rcases hl with he | he <;> rw [he] <;> assumption)
            (by rcases hl' with he | he <;> rw [he] <;> assumption)
    have h2 : contourPotential L (towerSize L N k) X (iterCentre L N k z) =
        contourPotential L (towerSize L N k) X' (iterCentre L N k z) :=
      contourPotential_congr_of_block (iterCentre L N k z) fun l hl hl' ↦ hX l
        (fun μ ↦ by rw [hl]; exact hc μ) (fun μ ↦ by rw [hl']; exact hc μ)
    rw [h1, h2]

/-- info:
'LatticeGauge.Abelian.iterContourPotential_congr_of_block'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iterContourPotential_congr_of_block

/-- **The contour potential of `k` steps is bounded by the field inside its block** (odd
`L ≥ 3`): if `|X| ≤ M` on the links with both ends in the block of side `L^k` over `z`, then
`|P_k X (z)| ≤ 2 d (L^k - 1) M`. -/
theorem abs_iterContourPotential_le_of_block (hLo : Odd L) (hL : 3 ≤ L) (k : ℕ)
    (X : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (z : ι → ZMod N)
    (hX : ∀ l : LatticeLink (ι → ZMod (towerSize L N k)) ι,
      (∀ μ, (l.site μ).val / L ^ k = (z μ).val) →
      (∀ μ, ((l.site + Pi.single l.dir 1 : ι → ZMod (towerSize L N k)) μ).val / L ^ k =
        (z μ).val) → |X l| ≤ M) :
    |iterContourPotential L N k X z| ≤ 2 * Fintype.card ι * ((L : ℝ) ^ k - 1) * M := by
  classical
  let X' : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ := fun l ↦
    if (∀ μ, (l.site μ).val / L ^ k = (z μ).val) ∧
      (∀ μ, ((l.site + Pi.single l.dir 1 : ι → ZMod (towerSize L N k)) μ).val / L ^ k =
        (z μ).val) then X l else 0
  have hX' : ∀ l, X' l = if (∀ μ, (l.site μ).val / L ^ k = (z μ).val) ∧
      (∀ μ, ((l.site + Pi.single l.dir 1 : ι → ZMod (towerSize L N k)) μ).val / L ^ k =
        (z μ).val) then X l else 0 :=
    fun _ ↦ rfl
  have hXX' : iterContourPotential L N k X z = iterContourPotential L N k X' z :=
    iterContourPotential_congr_of_block hLo k z fun l h1 h2 ↦ by
      rw [hX', ite_eq_left ⟨h1, h2⟩]
  rw [hXX']
  refine abs_iterContourPotential_le (by omega) k X' hM z fun l _ ↦ ?_
  rw [hX']
  split_ifs with H
  · exact hX l H.1 H.2
  · rw [abs_zero]
    exact hM

/-- info:
'LatticeGauge.Abelian.abs_iterContourPotential_le_of_block'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_iterContourPotential_le_of_block

end Locality

end LatticeGauge.Abelian
