/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CubeTowerOuterRetained

/-!
# The cube tower of CMP 102b §F at a top layer below the depth

T. Bałaban, CMP 102 (1985) 277, §F, (144), (148): the cubes `□_n = c + [-r_n, r_n)^ι` of an
observation at layer `q`. The print takes `q = k` (F.md:9); here the depth `k` of the torus is
kept and the boxes above `q` are empty.

* `cubeTowerOuterRadius`: the radii, `0` above `q`;
* `IsDomainSequence.inter_cubeTowerOuterBox`: the domains `Ω_n ∩ □′_n` (`□′_0 = □̃`) form a
  domain sequence with separation `min ϱ A`;
* `mem_inter_cubeTowerOuterBox_iff`, `layer_inter_cubeTowerOuterBox_eq`: on `□_q`, off `Ω_{q+1}`,
  the local and the original memberships and layers agree.
-/

@[expose] public section

open Finset

namespace LatticeGauge

/-- **The radii of the cube tower at the top layer `q`** (CMP 102b (144), (148)): `P L^q + 2 A L^q`
for `□̃`, `P L^q + A ∑_{n ≤ i ≤ q} L^i` for `1 ≤ n ≤ q`, and `0` above `q`. -/
def cubeTowerOuterRadius (L P A q n : ℕ) : ℕ :=
  if n = 0 then P * L ^ q + 2 * A * L ^ q
  else if n ≤ q then P * L ^ q + A * ∑ i ∈ Ico n (q + 1), L ^ i else 0

theorem cubeTowerOuterRadius_succ_le {L : ℕ} (hL : 2 ≤ L) (P A q n : ℕ) :
    cubeTowerOuterRadius L P A q (n + 1) ≤ cubeTowerOuterRadius L P A q n := by
  have hfirst : n = 0 → A * ∑ i ∈ Ico (n + 1) (q + 1), L ^ i ≤ 2 * A * L ^ q := by
    rintro rfl
    have hs : ∑ i ∈ Ico (0 + 1) (q + 1), L ^ i ≤ ∑ i ∈ Ico 0 (q + 1), L ^ i :=
      sum_le_sum_of_subset (Ico_subset_Ico_left (Nat.zero_le _))
    calc A * ∑ i ∈ Ico (0 + 1) (q + 1), L ^ i ≤ A * (2 * L ^ q) :=
          Nat.mul_le_mul_left A (hs.trans (sum_Ico_pow_lt_two_mul_pow hL q).le)
      _ = 2 * A * L ^ q := by ring
  have hmono : A * ∑ i ∈ Ico (n + 1) (q + 1), L ^ i ≤ A * ∑ i ∈ Ico n (q + 1), L ^ i :=
    Nat.mul_le_mul_left A (sum_le_sum_of_subset (Ico_subset_Ico_left (Nat.le_succ n)))
  rw [cubeTowerOuterRadius, cubeTowerOuterRadius, ite_eq_right (show ¬(n + 1 = 0) by omega)]
  by_cases hq : n + 1 ≤ q
  · rw [ite_eq_left hq]
    by_cases h0 : n = 0
    · rw [ite_eq_left h0]
      have := hfirst h0
      omega
    · rw [ite_eq_right h0, ite_eq_left (show n ≤ q by omega)]
      omega
  · rw [ite_eq_right hq]
    exact Nat.zero_le _

theorem cubeTowerOuterRadius_le_of_le {L : ℕ} (hL : 2 ≤ L) (P A q : ℕ) {m n : ℕ} (h : m ≤ n) :
    cubeTowerOuterRadius L P A q n ≤ cubeTowerOuterRadius L P A q m := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact (cubeTowerOuterRadius_succ_le hL P A q n).trans ih

theorem cubeTowerOuterRadius_of_lt {L P A q n : ℕ} (h : q < n) :
    cubeTowerOuterRadius L P A q n = 0 := by
  rw [cubeTowerOuterRadius, ite_eq_right (show ¬n = 0 by omega),
    ite_eq_right (show ¬n ≤ q by omega)]

/-- **The collars** of CMP 102b (144): `A L^n ≤ r_n - r_{n+1}` below the top layer. -/
theorem mul_pow_le_cubeTowerOuterRadius_sub {L : ℕ} (hL : 2 ≤ L) (P A : ℕ) {q n : ℕ}
    (hn : n + 1 ≤ q) :
    A * L ^ n ≤ cubeTowerOuterRadius L P A q n - cubeTowerOuterRadius L P A q (n + 1) := by
  rw [cubeTowerOuterRadius, cubeTowerOuterRadius, ite_eq_right (show ¬(n + 1 = 0) by omega),
    ite_eq_left hn]
  by_cases h0 : n = 0
  · rw [ite_eq_left h0]
    have key : A * L ^ n + A * ∑ i ∈ Ico (n + 1) (q + 1), L ^ i ≤ 2 * A * L ^ q := by
      subst h0
      have hs : ∑ i ∈ Ico 0 (q + 1), L ^ i = L ^ 0 + ∑ i ∈ Ico (0 + 1) (q + 1), L ^ i :=
        sum_eq_sum_Ico_succ_bot (by omega) _
      calc A * L ^ 0 + A * ∑ i ∈ Ico (0 + 1) (q + 1), L ^ i =
            A * ∑ i ∈ Ico 0 (q + 1), L ^ i := by rw [hs, mul_add]
        _ ≤ A * (2 * L ^ q) := Nat.mul_le_mul_left A (sum_Ico_pow_lt_two_mul_pow hL q).le
        _ = 2 * A * L ^ q := by ring
    omega
  · rw [ite_eq_right h0, ite_eq_left (show n ≤ q by omega),
      sum_eq_sum_Ico_succ_bot (show n < q + 1 by omega), mul_add]
    omega

@[simp]
theorem cubeTowerOuterRadius_zero (L P A q : ℕ) :
    cubeTowerOuterRadius L P A q 0 = P * L ^ q + 2 * A * L ^ q := by
  rw [cubeTowerOuterRadius, ite_eq_left rfl]

theorem mul_pow_le_cubeTowerOuterRadius_self (L P A q : ℕ) :
    (P + A) * L ^ q ≤ cubeTowerOuterRadius L P A q q := by
  have e1 : (P + A) * L ^ q = P * L ^ q + A * L ^ q := add_mul _ _ _
  have e2 : 2 * A * L ^ q = 2 * (A * L ^ q) := by ring
  rw [cubeTowerOuterRadius]
  by_cases h0 : q = 0
  · rw [ite_eq_left h0]
    omega
  · rw [ite_eq_right h0, ite_eq_left le_rfl, Nat.Ico_succ_singleton, sum_singleton]
    omega

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}

/-- **The boxes of the cube tower form a domain sequence** with separation `A`, for a centre on
the grid of side `M L^q` and the margin `2 r̃ ≤ L^k N`. -/
theorem isDomainSequence_cubeTowerOuterBox (hL : 2 ≤ L) {A P q : ℕ} (hMN : M ∣ N)
    (hMA : M ∣ A) (hMP : M ∣ P) {c : ι → ZMod (towerSize L N k)}
    (hc : ∀ ν, M * L ^ q ∣ (c ν).val)
    (h0 : 2 * cubeTowerOuterRadius L P A q 0 ≤ towerSize L N k) :
    IsDomainSequence L N k M (A : ℝ) fun n ↦ torusBox
      (c - fun _ ↦ (cubeTowerOuterRadius L P A q n : ZMod (towerSize L N k)))
        (2 * cubeTowerOuterRadius L P A q n) := by
  have hq (n : ℕ) (hpos : 0 < cubeTowerOuterRadius L P A q n) : n ≤ q := by
    by_contra h
    rw [cubeTowerOuterRadius_of_lt (by omega)] at hpos
    exact lt_irrefl 0 hpos
  refine isDomainSequence_torusBox (r := cubeTowerOuterRadius L P A q) (fun n hn ↦ ?_)
    (fun n _ hpos ν ↦ ?_) (fun n _ ↦ ?_)
    (fun n _ ↦ cubeTowerOuterRadius_succ_le hL P A q n) h0 (fun n _ hpos ↦ ?_)
  · rw [towerSize_eq, mul_comm M]
    exact mul_dvd_mul (pow_dvd_pow L hn) hMN
  · exact dvd_trans (mul_dvd_mul_left M (pow_dvd_pow L (hq n hpos))) (hc ν)
  · unfold cubeTowerOuterRadius
    split_ifs with h1 h2
    · exact dvd_add (mul_dvd_mul hMP (pow_dvd_pow L (by omega)))
        (mul_dvd_mul (dvd_mul_of_dvd_right hMA 2) (pow_dvd_pow L (by omega)))
    · exact dvd_add (mul_dvd_mul hMP (pow_dvd_pow L h2))
        (mul_dvd_mul hMA (dvd_sum fun i hi ↦ pow_dvd_pow L (mem_Ico.1 hi).1))
    · exact dvd_zero _
  · exact_mod_cast mul_pow_le_cubeTowerOuterRadius_sub hL P A (hq (n + 1) hpos)

/-- **The cube tower `Ω_n ∩ □′_n` at the top layer `q`** (CMP 102b (144), (148)) is a domain
sequence with separation `min ϱ A`. -/
theorem IsDomainSequence.inter_cubeTowerOuterBox (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hL : 2 ≤ L) {A P q : ℕ} (hMN : M ∣ N) (hMA : M ∣ A) (hMP : M ∣ P)
    {c : ι → ZMod (towerSize L N k)} (hc : ∀ ν, M * L ^ q ∣ (c ν).val)
    (h0 : 2 * cubeTowerOuterRadius L P A q 0 ≤ towerSize L N k) :
    IsDomainSequence L N k M (min ϱ (A : ℝ)) fun n ↦ Ω n ∩ torusBox
      (c - fun _ ↦ (cubeTowerOuterRadius L P A q n : ZMod (towerSize L N k)))
        (2 * cubeTowerOuterRadius L P A q n) :=
  hΩ.inter (isDomainSequence_cubeTowerOuterBox hL hMN hMA hMP hc h0)

/-- On `□_q` and off `Ω_{q+1}` the local and the original memberships agree. -/
theorem mem_inter_cubeTowerOuterBox_iff (hΩ : IsDomainSequence L N k M ϱ Ω) (hL : 2 ≤ L)
    {A P q : ℕ} {c x : ι → ZMod (towerSize L N k)}
    (h0 : 2 * cubeTowerOuterRadius L P A q 0 ≤ towerSize L N k)
    (hx : x ∈ torusBox (c - fun _ ↦ (cubeTowerOuterRadius L P A q q : ZMod (towerSize L N k)))
      (2 * cubeTowerOuterRadius L P A q q))
    (hx' : q + 1 ≤ k → x ∉ Ω (q + 1)) {n : ℕ} (hn : n ≤ k) :
    x ∈ Ω n ∩ torusBox (c - fun _ ↦ (cubeTowerOuterRadius L P A q n : ZMod (towerSize L N k)))
      (2 * cubeTowerOuterRadius L P A q n) ↔ x ∈ Ω n := by
  by_cases hnq : n ≤ q
  · have h0n := cubeTowerOuterRadius_le_of_le hL P A q (Nat.zero_le n)
    have hB := torusBox_sub_subset (cubeTowerOuterRadius_le_of_le hL P A q hnq) (by omega) c hx
    simp only [mem_inter, hB, and_true]
  · have hxn : x ∉ Ω n := fun h ↦ hx' (by omega) (hΩ.antitone_le (by omega) hn h)
    simp only [mem_inter, hxn, false_and]

/-- On `□_q` and off `Ω_{q+1}` the layers of `Ω_n ∩ □′_n`, of its torus-rooted form and of `Ω`
agree. -/
theorem layer_inter_cubeTowerOuterBox_eq (hΩ : IsDomainSequence L N k M ϱ Ω) (hL : 2 ≤ L)
    {A P q : ℕ} {c x : ι → ZMod (towerSize L N k)}
    (h0 : 2 * cubeTowerOuterRadius L P A q 0 ≤ towerSize L N k)
    (hx : x ∈ torusBox (c - fun _ ↦ (cubeTowerOuterRadius L P A q q : ZMod (towerSize L N k)))
      (2 * cubeTowerOuterRadius L P A q q))
    (hx' : q + 1 ≤ k → x ∉ Ω (q + 1)) :
    Multiscale.layer k (fun n ↦ Ω n ∩ torusBox
        (c - fun _ ↦ (cubeTowerOuterRadius L P A q n : ZMod (towerSize L N k)))
          (2 * cubeTowerOuterRadius L P A q n)) x = Multiscale.layer k Ω x ∧
      Multiscale.layer k (fun n ↦ if n = 0 then univ else Ω n ∩ torusBox
        (c - fun _ ↦ (cubeTowerOuterRadius L P A q n : ZMod (towerSize L N k)))
          (2 * cubeTowerOuterRadius L P A q n)) x = Multiscale.layer k Ω x := by
  have h : Multiscale.layer k (fun n ↦ Ω n ∩ torusBox
      (c - fun _ ↦ (cubeTowerOuterRadius L P A q n : ZMod (towerSize L N k)))
        (2 * cubeTowerOuterRadius L P A q n)) x = Multiscale.layer k Ω x :=
    Multiscale.layer_congr fun _ hn ↦ mem_inter_cubeTowerOuterBox_iff hΩ hL h0 hx hx' hn
  exact ⟨h, (Multiscale.layer_ite_zero_univ k _ x).trans h⟩

/-- **Below the top layer the local domains are the cubes** (CMP 102b (150)) once
`□̃ ⊆ Ω_{q-1}`. -/
theorem inter_cubeTowerOuterBox_eq_of_subset (hΩ : IsDomainSequence L N k M ϱ Ω) (hL : 2 ≤ L)
    {A P q : ℕ} (hqk : q ≤ k) {c : ι → ZMod (towerSize L N k)}
    (h0 : 2 * cubeTowerOuterRadius L P A q 0 ≤ towerSize L N k)
    (hsub : torusBox (c - fun _ ↦ (cubeTowerOuterRadius L P A q 0 : ZMod (towerSize L N k)))
      (2 * cubeTowerOuterRadius L P A q 0) ⊆ Ω (q - 1)) {n : ℕ} (hn : n < q) :
    Ω n ∩ torusBox (c - fun _ ↦ (cubeTowerOuterRadius L P A q n : ZMod (towerSize L N k)))
      (2 * cubeTowerOuterRadius L P A q n) = torusBox
      (c - fun _ ↦ (cubeTowerOuterRadius L P A q n : ZMod (towerSize L N k)))
      (2 * cubeTowerOuterRadius L P A q n) :=
  inter_eq_right.2 ((torusBox_sub_subset (cubeTowerOuterRadius_le_of_le hL P A q (Nat.zero_le n))
    h0 c).trans (hsub.trans (hΩ.antitone_le (by omega) (by omega))))

/-- Above the top layer the local domains are empty. -/
theorem inter_cubeTowerOuterBox_eq_empty [Nonempty ι] {A P q n : ℕ}
    (c : ι → ZMod (towerSize L N k)) (hn : q < n) :
    Ω n ∩ torusBox (c - fun _ ↦ (cubeTowerOuterRadius L P A q n : ZMod (towerSize L N k)))
      (2 * cubeTowerOuterRadius L P A q n) = ∅ := by
  rw [cubeTowerOuterRadius_of_lt hn]
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  rw [mem_inter, mem_torusBox_iff_val] at hx
  have := hx.2 (Classical.arbitrary ι)
  omega

end LatticeGauge
