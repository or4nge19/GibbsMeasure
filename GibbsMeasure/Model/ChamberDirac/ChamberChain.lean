/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.Mirror

/-!
# The chamber sites of a torus as blocks of a chain of levels of its cylinder

On a quotient `X` of `ℤⁿ⁺¹` (through `p`) with an integer height `h` along an integer normal `m`,
`h (p v) = (2 / ‖m‖²) ⟨m, v⟩`, ‖m‖² ∈ {1, 2}, the chamber site `(k, r)` (the fermion site
`k + r v₀`) lies at the doubled height `2 h(k) + sign ⟨m, r v₀⟩`, the **key** of the site
(`chamberKey`, the sign is `leadSign (r⁻¹ m)`). Keys are odd (`odd_chamberKey`): no chamber site
lies on a level, the levels being the even keys. **A bond moves the key by at most `2`**
(`abs_chamberKey_chamberNeighbor_sub_le`): it crosses at most one level; at a diagonal normal
(`‖m‖² = 2`) a bond of type `n + 1` keeps the key (`chamberKey_chamberNeighbor_last`).
Translations shift the keys by twice the height (`chamberKey_translate`).

For a chain `s₀, …, s_r` of points of the cylinder with offsets `o₀, …, o_r` (`o_r = o₀`) and
increasing levels `a_j = h(s_j) + o_j`, and a torus `T` with `π : X →+ T` onto with kernel
`ℤ (s_r - s₀)`, **the chamber sites of the torus are the chamber sites of the standard blocks**
`2 o_j < key < 2 H_j`, `H_j = h(s_{j+1} - s_j) + o_{j+1}`, read at the `s_j` (`torusChamberEquiv`,
`torusChamberEquiv_symm_apply`). The levels are even keys, so the offsets place them on any level
plane: for a coordinate direction (`h (p v) = 2 v_μ`) the offset `0` is a site plane and an odd
offset a link plane, which no chamber site lies in either.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.2: a fermion bond crosses at most one mirror of a chain, and no fermion site lies in a
  mirror.
-/

@[expose] public section

open Finset

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X]

/-! ### The key of a chamber site -/

section Key

variable (h : X →+ ℤ) (m : Fin (n + 1) → ℤ)

/-- **The key of a chamber site**: its doubled height `2 h(k) + sign ⟨m, r v₀⟩`. -/
def chamberKey (x : X × SignedPerm (Fin (n + 1))) : ℤ :=
  2 * h x.1 + leadSign (x.2⁻¹ • m)

variable {h m}

theorem leadSign_inv_smul_eq_one_or (hm : m ⬝ᵥ m ∣ 2) (r : SignedPerm (Fin (n + 1))) :
    leadSign (r⁻¹ • m) = 1 ∨ leadSign (r⁻¹ • m) = -1 :=
  leadSign_eq_one_or (by rw [SignedPerm.dotProduct_smul_smul]; exact hm)

/-- **Keys are odd**: no chamber site lies on a level. -/
theorem odd_chamberKey (hm : m ⬝ᵥ m ∣ 2) (x : X × SignedPerm (Fin (n + 1))) :
    Odd (chamberKey h m x) := by
  rcases leadSign_inv_smul_eq_one_or hm x.2 with hs | hs <;> simp only [chamberKey, hs]
  · exact ⟨h x.1, rfl⟩
  · exact ⟨h x.1 - 1, by ring⟩

theorem chamberKey_ne_two_mul (hm : m ⬝ᵥ m ∣ 2) (x : X × SignedPerm (Fin (n + 1))) (a : ℤ) :
    chamberKey h m x ≠ 2 * a := by
  rcases leadSign_inv_smul_eq_one_or hm x.2 with hs | hs <;> simp only [chamberKey, hs] <;> omega

/-- **Translations shift the keys by twice the height.** -/
theorem chamberKey_translate (x : X × SignedPerm (Fin (n + 1))) (v : X) :
    chamberKey h m (x.1 + v, x.2) = chamberKey h m x + 2 * h v := by
  simp only [chamberKey, map_add]
  ring

variable (p : (Fin (n + 1) → ℤ) →+ X)

/-- **A bond moves the key by at most `2`**: it crosses at most one level. -/
theorem abs_chamberKey_chamberNeighbor_sub_le (hm : m ⬝ᵥ m ∣ 2)
    (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v)) (x : X × SignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) : |chamberKey h m (chamberNeighbor p x i) - chamberKey h m x| ≤ 2 := by
  have h1 := leadSign_inv_smul_eq_one_or hm x.2
  have h2 := leadSign_inv_smul_eq_one_or hm (chamberNeighbor p x i).2
  by_cases hil : i = Fin.last (n + 1)
  · subst hil
    have hw := coord_eq_of_dotProduct_self_dvd
      (show (x.2⁻¹ • m) ⬝ᵥ (x.2⁻¹ • m) ∣ 2 by rw [SignedPerm.dotProduct_smul_smul]; exact hm) 0
    have hc : 2 / (m ⬝ᵥ m) = 1 ∨ 2 / (m ⬝ᵥ m) = 2 := by
      rcases dotProduct_self_eq_one_or_two hm with h | h <;> simp [h]
    have hfst : h (chamberNeighbor p x (Fin.last (n + 1))).1 =
        h x.1 + 2 / (m ⬝ᵥ m) * (x.2⁻¹ • m) 0 := by
      rw [chamberNeighbor_last_fst_eq, map_add, hh, dotProduct_smul_single_zero]
    have happ := inv_smul_chamberNeighbor_last_apply p x m
    by_cases h0 : (x.2⁻¹ • m) 0 = 0
    · have hside : (chamberNeighbor p x (Fin.last (n + 1))).2⁻¹ • m = x.2⁻¹ • m := by
        ext k
        rw [happ]
        split_ifs with hk
        · rw [hk, h0, neg_zero]
        · rfl
      rw [chamberKey, chamberKey, hside, hfst, h0, mul_zero, add_zero]
      simp
    · have hs1 : leadSign (x.2⁻¹ • m) = (x.2⁻¹ • m) 0 :=
        leadSign_eq_of h0 fun k hk ↦ absurd hk (Fin.not_lt_zero k)
      have hs2 : leadSign ((chamberNeighbor p x (Fin.last (n + 1))).2⁻¹ • m) =
          -(x.2⁻¹ • m) 0 := by
        rw [leadSign_eq_of (j := 0) (by rw [happ, ite_eq_left rfl]; exact neg_ne_zero.2 h0)
          fun k hk ↦ absurd hk (Fin.not_lt_zero k), happ, ite_eq_left rfl]
      rw [chamberKey, chamberKey, hs1, hs2, hfst]
      rw [abs_le]
      rcases hc with hc | hc <;> rw [hc] <;> rcases hw with hw | hw | hw <;> rw [hw] <;>
        constructor <;> omega
  · rw [chamberKey, chamberKey, chamberNeighbor_fst_of_ne p x hil, abs_le]
    constructor <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega

/-- **At a diagonal normal a bond of type `n + 1` keeps the key** (`‖m‖² = 2`): it crosses no
level, and the crossing pairs of a level are joined by bonds of the other types only. -/
theorem chamberKey_chamberNeighbor_last (hm2 : m ⬝ᵥ m = 2)
    (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v)) (x : X × SignedPerm (Fin (n + 1))) :
    chamberKey h m (chamberNeighbor p x (Fin.last (n + 1))) = chamberKey h m x := by
  have hfst : h (chamberNeighbor p x (Fin.last (n + 1))).1 = h x.1 + (x.2⁻¹ • m) 0 := by
    rw [chamberNeighbor_last_fst_eq, map_add, hh, dotProduct_smul_single_zero, hm2]
    norm_num
  have happ := inv_smul_chamberNeighbor_last_apply p x m
  by_cases h0 : (x.2⁻¹ • m) 0 = 0
  · have hside : (chamberNeighbor p x (Fin.last (n + 1))).2⁻¹ • m = x.2⁻¹ • m := by
      ext k
      rw [happ]
      split_ifs with hk
      · rw [hk, h0, neg_zero]
      · rfl
    rw [chamberKey, chamberKey, hside, hfst, h0, add_zero]
  · have hs1 : leadSign (x.2⁻¹ • m) = (x.2⁻¹ • m) 0 :=
      leadSign_eq_of h0 fun k hk ↦ absurd hk (Fin.not_lt_zero k)
    have hs2 : leadSign ((chamberNeighbor p x (Fin.last (n + 1))).2⁻¹ • m) =
        -(x.2⁻¹ • m) 0 := by
      rw [leadSign_eq_of (j := 0) (by rw [happ, ite_eq_left rfl]; exact neg_ne_zero.2 h0)
        fun k hk ↦ absurd hk (Fin.not_lt_zero k), happ, ite_eq_left rfl]
    rw [chamberKey, chamberKey, hs1, hs2, hfst]
    ring

end Key

/-! ### The torus chamber sites as the chamber sites of the standard blocks -/

section Torus

variable {T : Type*} [AddCommGroup T] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}

variable (h m) in
/-- **The standard chamber block between the levels `o` and `H`**: the chamber sites with
`2 o < key < 2 H`. -/
def stdChamberBlock (o H : ℤ) : Set (X × SignedPerm (Fin (n + 1))) :=
  {x | 2 * o < chamberKey h m x ∧ chamberKey h m x < 2 * H}

/-- **The torus chamber site of a cylinder chamber site read at `v`**: `(π (k + v), r)`. -/
def chamberProj (π : X →+ T) (v : X) (x : X × SignedPerm (Fin (n + 1))) :
    T × SignedPerm (Fin (n + 1)) :=
  (π (x.1 + v), x.2)

/-- Odd keys between the levels of a chain lie in exactly one slab. -/
theorem eq_of_mem_slab {r : ℕ} {a : Fin (r + 1) → ℤ} (ha : StrictMono a) {k : ℤ} {j j' : Fin r}
    (hj : 2 * a j.castSucc < k ∧ k < 2 * a j.succ)
    (hj' : 2 * a j'.castSucc < k ∧ k < 2 * a j'.succ) : j = j' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have : a j.succ ≤ a j'.castSucc :=
      ha.monotone (Fin.le_def.2 (by simp only [Fin.val_succ, Fin.val_castSucc]; omega))
    omega
  · have : a j'.succ ≤ a j.castSucc :=
      ha.monotone (Fin.le_def.2 (by simp only [Fin.val_succ, Fin.val_castSucc]; omega))
    omega

/-- An odd key between the end levels of a chain lies in a slab of the chain. -/
theorem exists_mem_slab {r : ℕ} {a : Fin (r + 1) → ℤ} {k : ℤ} (hk : ∀ c, k ≠ 2 * c)
    (h0 : 2 * a 0 < k) (hr : k < 2 * a (Fin.last r)) :
    ∃ j : Fin r, 2 * a j.castSucc < k ∧ k < 2 * a j.succ := by
  induction r with
  | zero => exact absurd (h0.trans hr) (lt_irrefl _)
  | succ r ih =>
    by_cases hlast : k < 2 * a (Fin.last r).castSucc
    · obtain ⟨j, hj⟩ := ih (a := fun i ↦ a i.castSucc) h0 hlast
      exact ⟨j.castSucc, hj⟩
    · refine ⟨Fin.last r, ?_, ?_⟩
      · have := hk (a (Fin.last r).castSucc)
        omega
      · simpa using hr

variable (π : X →+ T) {r : ℕ} (s : Fin (r + 1) → X) (o : Fin (r + 1) → ℤ)

/-- **Every torus chamber site is read from exactly one chamber site of a standard block.** -/
theorem existsUnique_chamberProj (hm : m ⬝ᵥ m ∣ 2) (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ k : ℤ, x = k • (s (Fin.last r) - s 0))
    (hπ : π (s (Fin.last r) - s 0) = 0) (hP : 0 < h (s (Fin.last r) - s 0))
    (ho : o (Fin.last r) = o 0) (hmono : StrictMono fun j ↦ h (s j) + o j)
    (d : T × SignedPerm (Fin (n + 1))) :
    ∃! q : Σ _ : Fin r, X × SignedPerm (Fin (n + 1)),
      q.2 ∈ stdChamberBlock h m (o q.1.castSucc) (h (s q.1.succ - s q.1.castSucc) + o q.1.succ) ∧
        chamberProj π (s q.1.castSucc) q.2 = d := by
  set g := s (Fin.last r) - s 0 with hg
  set P := h g with hPdef
  have hlast : h (s (Fin.last r)) + o (Fin.last r) = h (s 0) + o 0 + P := by
    simp only [P, g, map_sub, ho]
    ring
  have hodd : ∀ y : X × SignedPerm (Fin (n + 1)), ∀ c, chamberKey h m y ≠ 2 * c :=
    fun y c ↦ chamberKey_ne_two_mul hm y c
  -- the lift in the strip `(2 a₀, 2 a₀ + 2P)`
  obtain ⟨x₀, hx₀⟩ := hsurj d.1
  set k₀ := chamberKey h m (x₀, d.2)
  set a₀ := h (s 0) + o 0 with ha₀
  have h2P : 0 < 2 * P := by omega
  have hrem0 := Int.emod_nonneg (k₀ - 2 * a₀) h2P.ne'
  have hrem1 := Int.emod_lt_of_pos (k₀ - 2 * a₀) h2P
  have hdiv := Int.mul_ediv_add_emod (k₀ - 2 * a₀) (2 * P)
  set q := (k₀ - 2 * a₀) / (2 * P)
  set y : X × SignedPerm (Fin (n + 1)) := (x₀ + (-q) • g, d.2)
  have hky : chamberKey h m y = k₀ - 2 * P * q := by
    rw [show y = ((x₀, d.2).1 + (-q) • g, (x₀, d.2).2) from rfl, chamberKey_translate, map_zsmul,
      smul_eq_mul]
    ring
  have hy0 : 2 * (h (s 0) + o 0) < chamberKey h m y := by
    have hne := hodd y a₀
    rw [hky] at hne ⊢
    omega
  have hy1 : chamberKey h m y < 2 * (h (s (Fin.last r)) + o (Fin.last r)) := by
    rw [hky, hlast]
    omega
  obtain ⟨j, hj⟩ := exists_mem_slab (a := fun j ↦ h (s j) + o j) (hodd y) hy0 hy1
  have hproj : ∀ (v : X) (z : X × SignedPerm (Fin (n + 1))),
      chamberProj π v (z.1 - v, z.2) = (π z.1, z.2) := fun v z ↦ by
    simp [chamberProj]
  refine ⟨⟨j, (y.1 - s j.castSucc, y.2)⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [show ((y.1 - s j.castSucc, y.2) : X × SignedPerm (Fin (n + 1))) =
      (y.1 + -s j.castSucc, y.2) by rw [sub_eq_add_neg], chamberKey_translate, map_neg]
    linarith [hj.1]
  · rw [show ((y.1 - s j.castSucc, y.2) : X × SignedPerm (Fin (n + 1))) =
      (y.1 + -s j.castSucc, y.2) by rw [sub_eq_add_neg], chamberKey_translate, map_neg, map_sub]
    linarith [hj.2]
  · rw [hproj]
    refine Prod.ext ?_ rfl
    simp only [y, map_add, map_zsmul, hπ, smul_zero, add_zero, hx₀]
  · -- uniqueness
    rintro ⟨j', x'⟩ ⟨⟨hx'0, hx'1⟩, hx'⟩
    dsimp only at hx'0 hx'1 hx'
    have hd1 : π (x'.1 + s j'.castSucc) = d.1 := congrArg Prod.fst hx'
    have hd2 : x'.2 = d.2 := congrArg Prod.snd hx'
    set y' : X × SignedPerm (Fin (n + 1)) := (x'.1 + s j'.castSucc, x'.2)
    have hky' : chamberKey h m y' = chamberKey h m x' + 2 * h (s j'.castSucc) :=
      chamberKey_translate x' _
    have hmono' : ∀ i i' : Fin (r + 1), i ≤ i' → h (s i) + o i ≤ h (s i') + o i' :=
      fun i i' hii' ↦ hmono.monotone hii'
    have hy'0 : 2 * (h (s 0) + o 0) < chamberKey h m y' := by
      have := hmono' 0 j'.castSucc (Fin.zero_le _)
      rw [hky']
      omega
    have hy'1 : chamberKey h m y' < 2 * (h (s 0) + o 0) + 2 * P := by
      have := hmono' j'.succ (Fin.last r) (Fin.le_last _)
      rw [hky']
      simp only [map_sub] at hx'1
      omega
    -- the two lifts differ by a multiple of the closing vector
    obtain ⟨c, hc⟩ := hker (y'.1 - y.1) (by
      rw [map_sub, sub_eq_zero]
      simp only [y', y, map_add, map_zsmul, hπ, smul_zero, add_zero, hx₀, hd1])
    have hkey : chamberKey h m y' = chamberKey h m y + 2 * P * c := by
      rw [show y' = (y.1 + c • g, y.2) from Prod.ext (by rw [← hc, add_sub_cancel]) hd2,
        chamberKey_translate, map_zsmul, smul_eq_mul]
      ring
    have hc0 : c = 0 := by
      have hy1' : chamberKey h m y < 2 * (h (s 0) + o 0) + 2 * P := by
        rw [hlast] at hy1; linarith
      by_contra hc0
      rcases lt_or_gt_of_ne hc0 with hlt | hgt
      · nlinarith
      · nlinarith
    have hyy : y' = y := Prod.ext (by rw [← sub_eq_zero, hc, hc0, zero_smul]) hd2
    have hjj : j' = j := by
      refine eq_of_mem_slab (a := fun j ↦ h (s j) + o j) hmono (k := chamberKey h m y) ?_ hj
      rw [← hyy, hky']
      simp only [map_sub] at hx'1
      constructor <;> linarith
    subst hjj
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ hd2))
    have := congrArg Prod.fst hyy
    simp only [y'] at this
    simp only
    rw [← this, add_sub_cancel_right]

/-- **The torus chamber sites are the chamber sites of the standard blocks** of a chain: the
torus chamber site `(π (k + s_j), r)` for the chamber site `(k, r)` of the standard block `j`. -/
noncomputable def torusChamberEquiv (hm : m ⬝ᵥ m ∣ 2) (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ k : ℤ, x = k • (s (Fin.last r) - s 0))
    (hπ : π (s (Fin.last r) - s 0) = 0) (hP : 0 < h (s (Fin.last r) - s 0))
    (ho : o (Fin.last r) = o 0) (hmono : StrictMono fun j ↦ h (s j) + o j) :
    T × SignedPerm (Fin (n + 1)) ≃
      Σ j : Fin r, stdChamberBlock h m (o j.castSucc) (h (s j.succ - s j.castSucc) + o j.succ) :=
  (Equiv.ofBijective
    (fun q : Σ j : Fin r,
        stdChamberBlock h m (o j.castSucc) (h (s j.succ - s j.castSucc) + o j.succ) ↦
      chamberProj π (s q.1.castSucc) q.2.1) ⟨fun q q' hqq' ↦ by
      obtain ⟨j, x, hx⟩ := q
      obtain ⟨j', x', hx'⟩ := q'
      have hu := existsUnique_chamberProj π s o hm hsurj hker hπ hP ho hmono
        (chamberProj π (s j.castSucc) x)
      have h1 := hu.unique (y₁ := ⟨j, x⟩) (y₂ := ⟨j', x'⟩) ⟨hx, rfl⟩ ⟨hx', hqq'.symm⟩
      cases h1
      rfl, fun d ↦ by
      obtain ⟨⟨j, x⟩, hx, hd⟩ :=
        (existsUnique_chamberProj π s o hm hsurj hker hπ hP ho hmono d).exists
      exact ⟨⟨j, x, hx⟩, hd⟩⟩).symm

theorem torusChamberEquiv_symm_apply (hm : m ⬝ᵥ m ∣ 2) (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ k : ℤ, x = k • (s (Fin.last r) - s 0))
    (hπ : π (s (Fin.last r) - s 0) = 0) (hP : 0 < h (s (Fin.last r) - s 0))
    (ho : o (Fin.last r) = o 0) (hmono : StrictMono fun j ↦ h (s j) + o j)
    (q : Σ j : Fin r, stdChamberBlock h m (o j.castSucc) (h (s j.succ - s j.castSucc) + o j.succ)) :
    (torusChamberEquiv π s o hm hsurj hker hπ hP ho hmono).symm q =
      chamberProj π (s q.1.castSucc) q.2.1 :=
  rfl

end Torus

end AffineSignedPerm
