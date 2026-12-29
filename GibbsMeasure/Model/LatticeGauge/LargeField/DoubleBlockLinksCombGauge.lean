/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.DoubleBlockCombGauge
public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotChart

/-!
# Every link of the double block is a bond of the integer double box

At the flat background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed
(here: part (c) of the witness chain of D3, whose bundle is on the flat tier; the statements below
hold at every unitary background with small plaquettes on the double block). WEAKER THAN THE PRINT
only by the coarse side: `M ≥ 3` (`M ≥ 4` for part (c)), which every coarse torus of the print has.
T. Bałaban, CMP 98 (1985) 17, proof of Proposition 1 (the axial gauge from a site, before (46)),
localised to the double block `B(c₋) ∪ B(c₊)` of a coarse link `c` (98/D first paragraph).

Part (c) of the witness chain of D3 (`exp_argSelfAdjoint_gaugeTransform_combGauge_doubleBlock`)
is stated at the bonds `⟨m, ν⟩` of the integer double box `[L ĉ, L ĉ + (L - 1) + L e_μ]` (`ĉ` the
representatives of `c₋`, `μ` the direction of `c`); its converse step is here: on a coarse torus
of side `M ≥ 3`, every link of `LargeField.doubleBlockLinks L M c` (both end points
in the two blocks) is the reduction of such a bond.

* `torusBlockIndex_torusCast_apply_of_eq`: the block index of the reduction of an integer point
  with coordinate `L ĉ + k` is `ĉ + ⌊k / L⌋`.
* `div_eq_zero_or_of_torusBlockIndex_torusCast`: if the reduction lies in the double block, then
  `⌊k / L⌋ = 0`, or `⌊k / L⌋ = 1` in the direction of `c`; `mem_Icc_of_div_eq_zero_or`: then the
  coordinate lies in the interval of the integer double box.
* `exists_mem_integerBox_of_mem_doubleBlockLinks`: the converse (`M ≥ 3`).
* `exp_argSelfAdjoint_gaugeTransform_combGauge_of_mem_doubleBlockLinks`: part (c) at EVERY link of
  the double block (`M ≥ 4`): the comb-gauged link is `exp (i Y)`, `Y` Hermitian,
  `‖Y‖ ≤ (π / 2) (d - 1) (2 L - 1) α`.
-/

@[expose] public section

open Complex
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [LinearOrder ι]

section Box

omit [LinearOrder ι] in
/-- **The block index of a reduced integer point**: if `m κ = L ĉ + k`, the block of side `L` of
the reduction of `m` to the torus of side `L M` has coordinate `ĉ + ⌊k / L⌋` in `ZMod M`. -/
theorem torusBlockIndex_torusCast_apply_of_eq {L M : ℕ} [NeZero L] {m : ι → ℤ} {κ : ι}
    {ĉ k : ℕ} (hk : m κ = (L : ℤ) * ĉ + k) :
    torusBlockIndex L M (ZMod.torusCast (L * M) m) κ = ((ĉ + k / L : ℕ) : ZMod M) := by
  have hL : 0 < L := NeZero.pos L
  have hx : ZMod.torusCast (L * M) m κ = ((L * ĉ + k : ℕ) : ZMod (L * M)) := by
    rw [ZMod.torusCast_apply, hk, ← Int.cast_natCast (R := ZMod (L * M)), Nat.cast_add,
      Nat.cast_mul]
  change (((ZMod.torusCast (L * M) m κ).val / L : ℕ) : ZMod M) = _
  rw [hx, ZMod.val_natCast, Nat.mod_mul_right_div_self, ZMod.natCast_mod, Nat.mul_add_div hL]

/-- **An integer point whose reduction lies in the double block** of `c` (coarse torus of side
`M ≥ 2`, blocks of side `L`): if `m κ = L ĉ_κ + k` with `0 ≤ k < L M`, then `⌊k / L⌋ = 0`, or
`κ` is the direction of `c` and `⌊k / L⌋ = 1`. -/
theorem div_eq_zero_or_of_torusBlockIndex_torusCast {L M : ℕ} [NeZero L] [NeZero M]
    (hM : 2 ≤ M) (c : LatticeLink (ι → ZMod M) ι) {m : ι → ℤ} {κ : ι} {k : ℕ}
    (hkLM : k < L * M) (hk : m κ = (L : ℤ) * (c.site κ).val + k)
    (h : torusBlockIndex L M (ZMod.torusCast (L * M) m) = c.site ∨
      torusBlockIndex L M (ZMod.torusCast (L * M) m) = c.site + Pi.single c.dir 1) :
    k / L = 0 ∨ (κ = c.dir ∧ k / L = 1) := by
  have hL : 0 < L := NeZero.pos L
  have hq : k / L < M := (Nat.div_lt_iff_lt_mul hL).2 (by rwa [mul_comm] at hkLM)
  have hB := torusBlockIndex_torusCast_apply_of_eq (M := M) hk
  have h' : ((k / L : ℕ) : ZMod M) = 0 ∨ (κ = c.dir ∧ ((k / L : ℕ) : ZMod M) = 1) := by
    rcases h with h | h
    · left
      have h1 := congrFun h κ
      rw [hB, Nat.cast_add, ZMod.natCast_zmod_val] at h1
      exact add_left_cancel (h1.trans (add_zero _).symm)
    · have h1 := congrFun h κ
      rw [hB, Nat.cast_add, ZMod.natCast_zmod_val, Pi.add_apply] at h1
      by_cases hκ : κ = c.dir
      · right
        refine ⟨hκ, ?_⟩
        rw [hκ, Pi.single_eq_same] at h1
        exact add_left_cancel h1
      · left
        rw [Pi.single_eq_of_ne hκ, add_zero] at h1
        exact add_left_cancel (h1.trans (add_zero _).symm)
  rcases h' with h' | ⟨hκ, h'⟩
  · left
    exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).1 h') hq
  · right
    refine ⟨hκ, ?_⟩
    have h1 : ((k / L : ℕ) : ZMod M) = ((1 : ℕ) : ZMod M) := by rw [h', Nat.cast_one]
    rw [ZMod.natCast_eq_natCast_iff'] at h1
    rwa [Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt (by omega : 1 < M)] at h1

/-- **The integer box of a reduced point in the double block**: under the conclusion of
`div_eq_zero_or_of_torusBlockIndex_torusCast`, `m κ` lies in `[L ĉ_κ, L ĉ_κ + (L - 1) + L δ]`
(`δ = 1` in the direction of `c`). -/
theorem mem_Icc_of_div_eq_zero_or {L : ℕ} [NeZero L] {μ κ : ι} {ĉ k : ℕ} {x : ℤ}
    (hk : x = (L : ℤ) * ĉ + k) (h : k / L = 0 ∨ (κ = μ ∧ k / L = 1)) :
    (L : ℤ) * ĉ ≤ x ∧ x ≤ (L : ℤ) * ĉ + (L - 1) + if κ = μ then (L : ℤ) else 0 := by
  have hL : 0 < L := NeZero.pos L
  rcases h with h | ⟨hκ, h⟩
  · have hkL : k < 1 * L := (Nat.div_lt_iff_lt_mul hL).1 (by omega)
    split_ifs <;> omega
  · have hkL : k < 2 * L := (Nat.div_lt_iff_lt_mul hL).1 (by omega)
    split_ifs
    omega

/-- **Every link of the double block is a bond of the integer double box** (the converse of
`torusBlockIndex_torusCast_of_mem_integerBox`; CMP 98, proof of Proposition 1, localised to the
double block, 98/D first paragraph; `M ≥ 3`, which every coarse torus of the print has): on a
coarse torus of side `M ≥ 3` with
blocks of side `L`, every link `b` with both end points in the blocks of `c₋` and `c₊`
(`LargeField.doubleBlockLinks L M c`) is `⟨m, ν⟩` reduced, with `m` and `m + e_ν` in the integer
box `[L ĉ, L ĉ + (L - 1) + L e_μ]` (`ĉ` the representatives of `c₋`, `μ` the direction of `c`).
The lift is the representative of each coordinate in `[L ĉ_κ, L ĉ_κ + L M)`; `M ≥ 3` keeps the
end point of the lift inside the box. -/
theorem exists_mem_integerBox_of_mem_doubleBlockLinks [Fintype ι] {L M : ℕ} [NeZero L]
    [NeZero M] (hM : 3 ≤ M) (c : LatticeLink (ι → ZMod M) ι)
    {b : LatticeLink (ι → ZMod (L * M)) ι} (hb : b ∈ LargeField.doubleBlockLinks L M c) :
    ∃ m : ι → ℤ, ZMod.torusCast (L * M) m = b.site ∧
      m ∈ integerBox (fun κ ↦ (L : ℤ) * (c.site κ).val)
        (fun κ ↦ (L : ℤ) * (c.site κ).val + (L - 1) + if κ = c.dir then (L : ℤ) else 0) ∧
      m + Pi.single b.dir 1 ∈ integerBox (fun κ ↦ (L : ℤ) * (c.site κ).val)
        (fun κ ↦ (L : ℤ) * (c.site κ).val + (L - 1) + if κ = c.dir then (L : ℤ) else 0) := by
  have hL : 0 < L := NeZero.pos L
  have hLM : (0 : ℤ) < ((L * M : ℕ) : ℤ) := Nat.cast_pos.2 (Nat.mul_pos hL (NeZero.pos M))
  have hb' := (Finset.mem_filter.1 hb).2
  obtain ⟨m, hm⟩ : ∃ m : ι → ℤ, m = fun κ ↦ (L : ℤ) * (c.site κ).val +
      ((((b.site κ).val : ℤ) - (L : ℤ) * (c.site κ).val) % ((L * M : ℕ) : ℤ)) := ⟨_, rfl⟩
  have hk : ∀ κ, ∃ k : ℕ, k < L * M ∧ m κ = (L : ℤ) * (c.site κ).val + k := fun κ ↦ by
    have h0 := Int.emod_nonneg (((b.site κ).val : ℤ) - (L : ℤ) * (c.site κ).val) hLM.ne'
    have h1 := Int.emod_lt_of_pos (((b.site κ).val : ℤ) - (L : ℤ) * (c.site κ).val) hLM
    refine ⟨((((b.site κ).val : ℤ) - (L : ℤ) * (c.site κ).val) % ((L * M : ℕ) : ℤ)).toNat,
      by omega, ?_⟩
    rw [hm, Int.toNat_of_nonneg h0]
  have hcast : ZMod.torusCast (L * M) m = b.site := by
    funext κ
    rw [ZMod.torusCast_apply, hm]
    dsimp only
    rw [Int.cast_add, ZMod.intCast_mod, Int.cast_sub, add_sub_cancel, Int.cast_natCast,
      ZMod.natCast_zmod_val]
  have hend : ZMod.torusCast (L * M) (m + Pi.single b.dir 1) = b.site + Pi.single b.dir 1 := by
    rw [map_add, hcast, ZMod.torusCast_single]
  have hdiv : ∀ κ (k : ℕ), k < L * M → m κ = (L : ℤ) * (c.site κ).val + k →
      k / L = 0 ∨ (κ = c.dir ∧ k / L = 1) := fun κ k hkLM hkκ ↦
    div_eq_zero_or_of_torusBlockIndex_torusCast (by omega) c hkLM hkκ (by rw [hcast]; exact hb'.1)
  refine ⟨m, hcast, fun κ ↦ ?_, fun κ ↦ ?_⟩
  · obtain ⟨k, hkLM, hkκ⟩ := hk κ
    exact mem_Icc_of_div_eq_zero_or hkκ (hdiv κ k hkLM hkκ)
  · obtain ⟨k, hkLM, hkκ⟩ := hk κ
    have hbox := mem_Icc_of_div_eq_zero_or hkκ (hdiv κ k hkLM hkκ)
    by_cases hκ : κ = b.dir
    · have hk2 : k + 1 < L * M := by
        have h3 : L * 3 ≤ L * M := Nat.mul_le_mul_left L hM
        rcases hdiv κ k hkLM hkκ with h | ⟨-, h⟩
        · have : k < 1 * L := (Nat.div_lt_iff_lt_mul hL).1 (by omega)
          omega
        · have : k < 2 * L := (Nat.div_lt_iff_lt_mul hL).1 (by omega)
          omega
      have hk1 : (m + Pi.single b.dir 1 : ι → ℤ) κ =
          (L : ℤ) * (c.site κ).val + ((k + 1 : ℕ) : ℤ) := by
        rw [Pi.add_apply, hκ, Pi.single_eq_same, ← hκ, hkκ]
        push_cast
        ring
      have h' : torusBlockIndex L M (ZMod.torusCast (L * M) (m + Pi.single b.dir 1)) = c.site ∨
          torusBlockIndex L M (ZMod.torusCast (L * M) (m + Pi.single b.dir 1)) =
            c.site + Pi.single c.dir 1 := by
        rw [hend]
        exact hb'.2
      exact mem_Icc_of_div_eq_zero_or hk1
        (div_eq_zero_or_of_torusBlockIndex_torusCast (by omega) c hk2 hk1 h')
    · rw [Pi.add_apply, Pi.single_eq_of_ne hκ, add_zero]
      exact hbox

end Box

section Comb

/-- **Part (c) of the witness chain of D3 at every link of the double block** (CMP 98, proof of
Proposition 1, before (46), localised to the double block, 98/D first paragraph; the plaquette
premise of the (139) clause of D3 in the reviewer's localised text, RULING 21 item 4 (ii)). At
the flat background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed. On the
torus of side `L M` with `M ≥ 4`, let the plaquettes of a unitary background `U` with all corners in
the double block of the coarse link `c` be within `α` of `1`, `(d - 1) (2 L - 1) α < 2`, and let
`h` be the comb gauge from the corner `L ĉ` of the block of `c₋`. Then EVERY link `b` of the double
block (`LargeField.doubleBlockLinks L M c`) satisfies `U^h(b) = exp (i Y)` with
`Y = arg U^h(b)` Hermitian and `‖Y‖ ≤ (π / 2) (d - 1) (2 L - 1) α`. D3 itself stays uncompiled
(RULING 21 item 4). -/
theorem exp_argSelfAdjoint_gaugeTransform_combGauge_of_mem_doubleBlockLinks [Fintype ι]
    {L M : ℕ} [NeZero L] [NeZero M] (hM : 4 ≤ M) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (U : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (c : LatticeLink (ι → ZMod M) ι) {α : ℝ} (hα : 0 ≤ α)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
        torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ α)
    (h2 : ((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α < 2)
    {b : LatticeLink (ι → ZMod (L * M)) ι} (hb : b ∈ LargeField.doubleBlockLinks L M c) :
    NormedSpace.exp (Complex.I • (Unitary.argSelfAdjoint (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1))
        (combGauge o (ZMod.torusCast (L * M) fun κ ↦ (L : ℤ) * (c.site κ).val) U) U b) : A)) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (combGauge o (ZMod.torusCast (L * M) fun κ ↦ (L : ℤ) * (c.site κ).val) U) U b ∧
      ‖Unitary.argSelfAdjoint (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1))
        (combGauge o (ZMod.torusCast (L * M) fun κ ↦ (L : ℤ) * (c.site κ).val) U) U b)‖ ≤
        π / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α) := by
  obtain ⟨m, hm, hbox, hbox'⟩ :=
    exists_mem_integerBox_of_mem_doubleBlockLinks (by omega) c hb
  have hb2 : b = ⟨ZMod.torusCast (L * M) m, b.dir⟩ := by
    rw [hm]
  rw [hb2]
  exact (exp_argSelfAdjoint_gaugeTransform_combGauge_doubleBlock hM ho ho' U c hα hU h2 rfl rfl
    hbox hbox').2.2

end Comb

end LatticeGauge
