/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalCubeTower
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataLocality

/-!
# The read cones of the rows near a cube

The `k`-fold average on a bond `b` reads only links in the blocks of its end points, so a margin
`2 L^k` about the block of `b` contains its read cone (T. Bałaban, CMP 102 (1985) 277, §F).

* `mem_torusBox_add_of_towerIndex_eq`: the end-point blocks of a bond near a box;
* `mem_torusBox_of_mem_levelReadLinks`: the read cone of a bond near a box;
* `mem_cubeTowerOuterBox_of_mem_levelReadLinks`: the near rows of the cube tower read only `□_q`.
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- If a site of the block of `b.site` lies in `c + [-r, r)^ι`, the blocks of both end points of
`b` lie in `c + [-(r + 2 L^{k-i}), r + 2 L^{k-i})^ι`. -/
theorem mem_torusBox_add_of_towerIndex_eq {i k : ℕ} (hik : i ≤ k) {r : ℕ}
    {c x₀ x : ι → ZMod (towerSize L N k)} {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hx₀ : x₀ ∈ torusBox (c - fun _ ↦ (r : ZMod (towerSize L N k))) (2 * r))
    (hx₀b : towerIndex L N k i x₀ = b.site)
    (hx : towerIndex L N k i x = b.site ∨ towerIndex L N k i x = b.site + Pi.single b.dir 1) :
    x ∈ torusBox (c - fun _ ↦ ((r + 2 * L ^ (k - i) : ℕ) : ZMod (towerSize L N k)))
      (2 * (r + 2 * L ^ (k - i))) := by
  have hT : towerSize L N k = L ^ (k - i) * towerSize L N i := by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hik]
  rw [mem_torusBox_iff_val] at hx₀ ⊢
  simp only [Pi.sub_apply] at hx₀ ⊢
  intro ν
  have hc : c ν - ((r + 2 * L ^ (k - i) : ℕ) : ZMod (towerSize L N k)) =
      c ν - (r : ZMod (towerSize L N k)) - ((2 * L ^ (k - i) : ℕ) : ZMod (towerSize L N k)) := by
    push_cast
    ring
  have key (t : ℕ) (ht : t ≤ 1)
      (h : towerIndex L N k i x ν = towerIndex L N k i x₀ ν + (t : ZMod (towerSize L N i))) :
      (x ν - (c ν - ((r + 2 * L ^ (k - i) : ℕ) : ZMod (towerSize L N k)))).val <
        2 * (r + 2 * L ^ (k - i)) := by
    rw [hc]
    have h1 := val_sub_sub_lt_of_natCast_div_eq (u := x ν) (u₀ := x₀ ν)
      (R := 2 * L ^ (k - i)) hT (by omega) (hx₀ ν) h
    have h2 : (t + 1) * L ^ (k - i) ≤ 2 * L ^ (k - i) :=
      Nat.mul_le_mul_right (L ^ (k - i)) (by omega)
    omega
  rcases hx with hx | hx
  · exact key 0 (Nat.zero_le 1) (by rw [hx, hx₀b, Nat.cast_zero, add_zero])
  · by_cases hν : ν = b.dir
    · subst hν
      exact key 1 le_rfl (by rw [hx, hx₀b, Nat.cast_one]; simp)
    · exact key 0 (Nat.zero_le 1) (by
        rw [hx, hx₀b, Nat.cast_zero, add_zero]
        simp [Pi.single_eq_of_ne hν])

/-- The read cone of `b` lies in `c + [-(r + 2 L^k), r + 2 L^k)^ι` once a site of the block of
`b.site` lies in `c + [-r, r)^ι`. -/
theorem mem_torusBox_of_mem_levelReadLinks {i k r : ℕ} {c x₀ : ι → ZMod (towerSize L N (i + k))}
    {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hx₀ : x₀ ∈ torusBox (c - fun _ ↦ (r : ZMod (towerSize L N (i + k)))) (2 * r))
    (hx₀b : towerIndex L N (i + k) i x₀ = b.site)
    {l : LatticeLink (ι → ZMod (towerSize L N (i + k))) ι} (hl : l ∈ levelReadLinks L N i k {b}) :
    l.site ∈ torusBox (c - fun _ ↦ ((r + 2 * L ^ k : ℕ) : ZMod (towerSize L N (i + k))))
        (2 * (r + 2 * L ^ k)) ∧
      l.site + Pi.single l.dir 1 ∈ torusBox
        (c - fun _ ↦ ((r + 2 * L ^ k : ℕ) : ZMod (towerSize L N (i + k))))
        (2 * (r + 2 * L ^ k)) := by
  obtain ⟨b', hb', h₁, h₂⟩ := towerIndex_mem_of_mem_levelReadLinks i k hl
  rw [Set.mem_singleton_iff] at hb'
  subst hb'
  exact ⟨by simpa only [Nat.add_sub_cancel_left] using
      mem_torusBox_add_of_towerIndex_eq (Nat.le_add_right i k) hx₀ hx₀b h₁,
    by simpa only [Nat.add_sub_cancel_left] using
      mem_torusBox_add_of_towerIndex_eq (Nat.le_add_right i k) hx₀ hx₀b h₂⟩

/-- **The near rows of the cube tower read only `□_q`**: for `k ≤ q`, a bond whose block meets the
box of radius `r_q - 2 L^q` reads only links with both end points in `□_q`. -/
theorem mem_cubeTowerOuterBox_of_mem_levelReadLinks {P A q i k : ℕ} (hPA : 2 ≤ P + A)
    (hkq : k ≤ q) (h0 : 2 * cubeTowerOuterRadius L P A q q ≤ towerSize L N (i + k))
    {c x₀ : ι → ZMod (towerSize L N (i + k))} {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hx₀ : x₀ ∈ torusBox (c - fun _ ↦
        ((cubeTowerOuterRadius L P A q q - 2 * L ^ q : ℕ) : ZMod (towerSize L N (i + k))))
      (2 * (cubeTowerOuterRadius L P A q q - 2 * L ^ q)))
    (hx₀b : towerIndex L N (i + k) i x₀ = b.site)
    {l : LatticeLink (ι → ZMod (towerSize L N (i + k))) ι} (hl : l ∈ levelReadLinks L N i k {b}) :
    l.site ∈ torusBox
        (c - fun _ ↦ (cubeTowerOuterRadius L P A q q : ZMod (towerSize L N (i + k))))
        (2 * cubeTowerOuterRadius L P A q q) ∧
      l.site + Pi.single l.dir 1 ∈ torusBox
        (c - fun _ ↦ (cubeTowerOuterRadius L P A q q : ZMod (towerSize L N (i + k))))
        (2 * cubeTowerOuterRadius L P A q q) := by
  have hr := mul_pow_le_cubeTowerOuterRadius_self L P A q
  have hLk : L ^ k ≤ L ^ q := Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne L)) hkq
  have h2 : 2 * L ^ q ≤ (P + A) * L ^ q := Nat.mul_le_mul_right _ hPA
  have hle : cubeTowerOuterRadius L P A q q - 2 * L ^ q + 2 * L ^ k ≤
      cubeTowerOuterRadius L P A q q := by
    omega
  have h := mem_torusBox_of_mem_levelReadLinks hx₀ hx₀b hl
  exact ⟨torusBox_sub_subset hle h0 c h.1, torusBox_sub_subset hle h0 c h.2⟩

end LatticeGauge

/-- info:
'LatticeGauge.mem_torusBox_add_of_towerIndex_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.mem_torusBox_add_of_towerIndex_eq

/-- info:
'LatticeGauge.mem_torusBox_of_mem_levelReadLinks'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.mem_torusBox_of_mem_levelReadLinks

/-- info:
'LatticeGauge.mem_cubeTowerOuterBox_of_mem_levelReadLinks'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.mem_cubeTowerOuterBox_of_mem_levelReadLinks
