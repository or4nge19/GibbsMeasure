/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CubeTowerDomainSequence

/-!
# The cube tower of CMP 102b §F at the larger cube `□̃`: (144) and (148)

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277 (CMP 102b), §F, the extract `balaban1985-3/sections` (not a scan).
F.md:7–9: the cubes of (144) have `dist(□_{n+1}, □_n^c) = R₁M₁L^nη` and "`□̃` is a cube with
`dist(□, □̃^c) = 2R₁M₁L^jη`". 
A READING, because the carrier derives the layers from the domains: the print gives two objects. The
constraint layers are defined directly, F.md:33–37, (148): "`Λ′₀ = □₁^c ∩ □̃`", and the constraints
are imposed on them ((154), (156): "on `Λ′_j`"); the regularity domains are named after (150),
F.md:51: "where `Ω′_j = □_j`, `j = 0, 1, …, k-1`, `Ω′_k = □″_k`", and the bounds (152) are "on
`Ω′_j`". CMP 99a §F has the same two objects (the extract `10.1007@BF01466594`, F.md:53, (1.131):
"`Λ′₀ = T ∖ □₁`"; F.md:63, (1.132): "`𝔘_k({□_j}, L³α₀) ∩ Ax_k(ℭ_k, 1)`"). The extract does not
derive the first from the second by Introduction.md:15, and at level `0` they differ
(`cubeTower_sum_lt_and_ssubset`). This statement takes the domain sequence whose layers are (148)'s;
its lowest domain `□̃` is larger than the print's regularity domain `□₀`.
The quotations are those of the print (CMP 102b p. 301; CMP 99a p. 99).
In the units of the finest lattice (`j = k`, `A = R₁M₁`, `P` = Bałaban's `M`, centre `c`):
`□_n = c + [-r_n, r_n)^ι`, `r_n = P L^k + A ∑_{n ≤ i ≤ k} L^i`, and `□̃ = c + [-r̃, r̃)^ι`,
`r̃ = P L^k + 2 A L^k`.

* `sum_Ico_pow_lt_two_mul_pow`: `∑_{0 ≤ i ≤ k} L^i < 2 L^k` for `L ≥ 2` (the sum of CMP 99a §F,
  the extract `10.1007@BF01466594`, F.md:21–25);
* `torusBox_sub_ssubset_of_lt`: centred boxes of radii `r' < r` (`2 r` at most the side) are
  strictly nested, the corner of the larger one lying outside the smaller one;
* `cubeTower_sum_lt_and_ssubset`: `□₀ ⊊ □̃` and `□₀ ∖ □₁ ⊊ □̃ ∖ □₁`: the two printed lowest layers
  differ;
* `IsDomainSequence.inter_cubeTowerOuter`: the cube tower with `Ω′₀ = □̃` (a READING) as a domain
  sequence, ADDED alongside `IsDomainSequence.inter_cubeTower` (the tower at `Ω′₀ = □₀`); its
  lowest layer is (148)'s `Λ′₀ = □̃ ∖ □₁`;
* `inter_cubeTowerOuter_hypotheses_univ`: its witness at depth `2`.
-/

@[expose] public section

open Finset

namespace LatticeGauge

/-- **The sum of the distances of the cube tower is below twice the last one**:
`∑_{0 ≤ i ≤ k} L^i < 2 L^k` for `L ≥ 2` (CMP 99a §F, the extract, F.md:21–25:
"`∑_{j=0}^{k} R₁M₁L^jη < (1 - L^{-1})^{-1} R₁M₁ ≤ 2R₁M₁`", in the units of the finest lattice). -/
theorem sum_Ico_pow_lt_two_mul_pow {L : ℕ} (hL : 2 ≤ L) (k : ℕ) :
    ∑ i ∈ Ico 0 (k + 1), L ^ i < 2 * L ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_Ico_succ_top (by omega), pow_succ]
    have h2 : L ^ k * 2 ≤ L ^ k * L := Nat.mul_le_mul_left _ hL
    generalize L ^ k * L = Q at h2 ⊢
    omega

/-- **Centred boxes of smaller radius are strictly inside**: for `r' < r` and `2 r` at most the
side of the torus, the corner `c - r` of the box `c + [-r, r)^ι` is not in `c + [-r', r')^ι`, and
the smaller box is a strict subset of the larger one. -/
theorem torusBox_sub_ssubset_of_lt {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    {T : ℕ} [NeZero T] {r r' : ℕ} (hr : r' < r) (hT : 2 * r ≤ T) (c : ι → ZMod T) :
    (c - fun _ ↦ (r : ZMod T)) ∈ torusBox (c - fun _ ↦ (r : ZMod T)) (2 * r) \
      torusBox (c - fun _ ↦ (r' : ZMod T)) (2 * r') ∧
    torusBox (c - fun _ ↦ (r' : ZMod T)) (2 * r') ⊂
      torusBox (c - fun _ ↦ (r : ZMod T)) (2 * r) := by
  obtain ⟨ν₀⟩ := ‹Nonempty ι›
  have hmem : (c - fun _ ↦ (r : ZMod T)) ∈ torusBox (c - fun _ ↦ (r : ZMod T)) (2 * r) := by
    rw [mem_torusBox_iff_val]
    intro ν
    rw [sub_self, ZMod.val_zero]
    omega
  have hnot : (c - fun _ ↦ (r : ZMod T)) ∉ torusBox (c - fun _ ↦ (r' : ZMod T)) (2 * r') := by
    rw [mem_torusBox_iff_val]
    intro h
    have h₀ := h ν₀
    have he : (c - fun _ ↦ (r : ZMod T) : ι → ZMod T) ν₀ -
        (c - fun _ ↦ (r' : ZMod T) : ι → ZMod T) ν₀ = ((T - (r - r') : ℕ) : ZMod T) := by
      rw [Nat.cast_sub (show r - r' ≤ T by omega), Nat.cast_sub hr.le, ZMod.natCast_self]
      simp only [Pi.sub_apply]
      ring
    rw [he, ZMod.val_natCast_of_lt (by omega)] at h₀
    omega
  exact ⟨mem_sdiff.2 ⟨hmem, hnot⟩,
    (Finset.ssubset_iff_of_subset (torusBox_sub_subset hr.le hT c)).2 ⟨_, hmem, hnot⟩⟩

/-- **The lowest cube of (144) is strictly inside `□̃`, and so are the two lowest layers**
(CMP 102b §F, the extract: F.md:7 (144), F.md:9 "`□̃` is a cube with `dist(□, □̃^c) =
2R₁M₁L^jη`", F.md:33 (148) "`Λ′₀ = □₁^c ∩ □̃`", F.md:51 "`Ω′_j = □_j`, `j = 0, 1, …, k-1`").
At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
At `j = k`, in the units of the finest lattice, with `□_n = c + [-r_n, r_n)^ι`,
`r_n = P L^k + A ∑_{n ≤ i ≤ k} L^i` and `□̃ = c + [-r̃, r̃)^ι`, `r̃ = P L^k + 2 A L^k` (`A = R₁M₁`,
`P` = Bałaban's `M`), `L ≥ 2`, `A > 0` and `2 r̃` at most the side of the torus: the distance
`A ∑_{0 ≤ i ≤ k} L^i` of `□` to `□₀^c` is below `2 A L^k` (CMP 99a §F, F.md:21–25), `□₀ ⊊ □̃`,
and
`□₀ ∖ □₁ ⊊ □̃ ∖ □₁`: the layer `Ω′₀ ∖ Ω′₁` of the domains after (150) (with Introduction.md:15)
is not (148)'s `Λ′₀`; it is for the domain `Ω′₀ = □̃`. The margin `2 r̃ ≤` side is a READING (the
torus is not wrapped by `□̃`; implicit in the print). -/
theorem cubeTower_sum_lt_and_ssubset {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    {T : ℕ} [NeZero T] {L : ℕ} (hL : 2 ≤ L) {k A P : ℕ} (hA : 0 < A) (c : ι → ZMod T)
    (h0 : 2 * (P * L ^ k + 2 * A * L ^ k) ≤ T) :
    A * ∑ i ∈ Ico 0 (k + 1), L ^ i < 2 * A * L ^ k ∧
    torusBox (c - fun _ ↦ ((P * L ^ k + A * ∑ i ∈ Ico 0 (k + 1), L ^ i : ℕ) : ZMod T))
        (2 * (P * L ^ k + A * ∑ i ∈ Ico 0 (k + 1), L ^ i)) ⊂
      torusBox (c - fun _ ↦ ((P * L ^ k + 2 * A * L ^ k : ℕ) : ZMod T))
        (2 * (P * L ^ k + 2 * A * L ^ k)) ∧
    torusBox (c - fun _ ↦ ((P * L ^ k + A * ∑ i ∈ Ico 0 (k + 1), L ^ i : ℕ) : ZMod T))
        (2 * (P * L ^ k + A * ∑ i ∈ Ico 0 (k + 1), L ^ i)) \
      torusBox (c - fun _ ↦ ((P * L ^ k + A * ∑ i ∈ Ico 1 (k + 1), L ^ i : ℕ) : ZMod T))
        (2 * (P * L ^ k + A * ∑ i ∈ Ico 1 (k + 1), L ^ i)) ⊂
      torusBox (c - fun _ ↦ ((P * L ^ k + 2 * A * L ^ k : ℕ) : ZMod T))
        (2 * (P * L ^ k + 2 * A * L ^ k)) \
      torusBox (c - fun _ ↦ ((P * L ^ k + A * ∑ i ∈ Ico 1 (k + 1), L ^ i : ℕ) : ZMod T))
        (2 * (P * L ^ k + A * ∑ i ∈ Ico 1 (k + 1), L ^ i)) := by
  have hlt : A * ∑ i ∈ Ico 0 (k + 1), L ^ i < 2 * A * L ^ k :=
    (mul_lt_mul_of_pos_left (sum_Ico_pow_lt_two_mul_pow hL k) hA).trans_eq (by ring)
  have h10 : A * ∑ i ∈ Ico 1 (k + 1), L ^ i ≤ A * ∑ i ∈ Ico 0 (k + 1), L ^ i :=
    Nat.mul_le_mul_left A (sum_le_sum_of_subset (Ico_subset_Ico_left (Nat.zero_le 1)))
  obtain ⟨hy, hss⟩ := torusBox_sub_ssubset_of_lt (r := P * L ^ k + 2 * A * L ^ k)
    (r' := P * L ^ k + A * ∑ i ∈ Ico 0 (k + 1), L ^ i) (by omega) h0 c
  have h1 := torusBox_sub_subset (Nat.add_le_add_left h10 (P * L ^ k))
    (show 2 * (P * L ^ k + A * ∑ i ∈ Ico 0 (k + 1), L ^ i) ≤ T by omega) c
  refine ⟨hlt, hss, (Finset.ssubset_iff_of_subset
    (sdiff_subset_sdiff hss.subset subset_rfl)).2
    ⟨c - fun _ ↦ ((P * L ^ k + 2 * A * L ^ k : ℕ) : ZMod T), ?_, ?_⟩⟩
  · exact mem_sdiff.2 ⟨(mem_sdiff.1 hy).1, fun h ↦ (mem_sdiff.1 hy).2 (h1 h)⟩
  · exact fun h ↦ (mem_sdiff.1 hy).2 (mem_sdiff.1 h).1

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}

/-- **The cube tower of CMP 102b §F at the larger cube `Ω′₀ = □̃` is a domain sequence, and its
lowest layer is (148)'s `Λ′₀`** (the extract: F.md:3–9, :33, :51). At the flat background
(U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A READING, because the carrier derives the layers from the domains: the print gives two objects. The
constraint layers are defined directly, F.md:33–37, (148): "`Λ′₀ = □₁^c ∩ □̃`", and the constraints
are imposed on them ((154), (156): "on `Λ′_j`"); the regularity domains are named after (150),
F.md:51: "where `Ω′_j = □_j`, `j = 0, 1, …, k-1`, `Ω′_k = □″_k`", and the bounds (152) are "on
`Ω′_j`". CMP 99a §F has the same two objects (the extract `10.1007@BF01466594`, F.md:53, (1.131):
"`Λ′₀ = T ∖ □₁`"; F.md:63, (1.132): "`𝔘_k({□_j}, L³α₀) ∩ Ax_k(ℭ_k, 1)`"). The extract does not
derive the first from the second by Introduction.md:15, and at level `0` they differ
(`cubeTower_sum_lt_and_ssubset`). This statement takes the domain sequence whose layers are (148)'s;
its lowest domain `□̃` is larger than the print's regularity domain `□₀`.
The quotations are those of the print (CMP 102b p. 301; CMP 99a p. 99).
This statement takes `Ω′₀ = □̃`, ADDED alongside `IsDomainSequence.inter_cubeTower` (the
tower at `Ω′₀ = □₀`). AT `j = k` (F.md:9; the truncation of the sequence is not composed here);
the margin `2 r̃ ≤ L^k N` is a READING (implicit in the print); the separation is `min ϱ A`. With
`□_n = c + [-r_n, r_n)^ι`, `r_n = P L^k + A ∑_{n ≤ i ≤ k} L^i`, and `□̃ = c + [-r̃, r̃)^ι`,
`r̃ = P L^k + 2 A L^k` (`A = R₁M₁`, `P` = Bałaban's `M`): for a domain sequence `Ω` with big
blocks of side `M` (`M₁`), `M ∣ N`, `M ∣ A`, `M ∣ P` (GENERALISATION: the print takes `P` a
multiple of `R₁M₁`, F.md:3), the centre on the grid of side `M L^k` and `L ≥ 2`, the domains
`Ω_n ∩ □′_n`, `□′_0 = □̃`, `□′_n = □_n` (`n ≥ 1`), form a domain sequence with separation
`min ϱ A`; if `□̃ ⊆ Ω_{k-1}` (F.md:9), then `Ω_n ∩ □′_n = □′_n` for `n < k`; and if moreover
`k ≥ 2` (at `k = 1` (148) defines `Λ′₀` twice, as `□₁^c ∩ □̃` and as `Λ′_{k-1}`, F.md:33–35),
the lowest layer `Ω′₀ ∖ Ω′₁` is `□̃ ∖ □₁`, (148)'s `Λ′₀`. The proof: `isDomainSequence_torusBox`
at the radii `□′_n` and `IsDomainSequence.inter`. Witness: `inter_cubeTowerOuter_hypotheses_univ`.
-/
theorem IsDomainSequence.inter_cubeTowerOuter (hΩ : IsDomainSequence L N k M ϱ Ω) (hL : 2 ≤ L)
    {A P : ℕ} (hMN : M ∣ N) (hMA : M ∣ A) (hMP : M ∣ P) {c : ι → ZMod (towerSize L N k)}
    (hc : ∀ ν, M * L ^ k ∣ (c ν).val)
    (h0 : 2 * (P * L ^ k + 2 * A * L ^ k) ≤ towerSize L N k) :
    IsDomainSequence L N k M (min ϱ (A : ℝ)) (fun n ↦ Ω n ∩ torusBox
      (c - fun _ ↦ ((if n = 0 then P * L ^ k + 2 * A * L ^ k else
        P * L ^ k + A * ∑ i ∈ Ico n (k + 1), L ^ i : ℕ) : ZMod (towerSize L N k)))
      (2 * (if n = 0 then P * L ^ k + 2 * A * L ^ k else
        P * L ^ k + A * ∑ i ∈ Ico n (k + 1), L ^ i))) ∧
    (torusBox (c - fun _ ↦ ((P * L ^ k + 2 * A * L ^ k : ℕ) : ZMod (towerSize L N k)))
        (2 * (P * L ^ k + 2 * A * L ^ k)) ⊆ Ω (k - 1) →
      ∀ n < k, Ω n ∩ torusBox
        (c - fun _ ↦ ((if n = 0 then P * L ^ k + 2 * A * L ^ k else
          P * L ^ k + A * ∑ i ∈ Ico n (k + 1), L ^ i : ℕ) : ZMod (towerSize L N k)))
        (2 * (if n = 0 then P * L ^ k + 2 * A * L ^ k else
          P * L ^ k + A * ∑ i ∈ Ico n (k + 1), L ^ i)) = torusBox
        (c - fun _ ↦ ((if n = 0 then P * L ^ k + 2 * A * L ^ k else
          P * L ^ k + A * ∑ i ∈ Ico n (k + 1), L ^ i : ℕ) : ZMod (towerSize L N k)))
        (2 * (if n = 0 then P * L ^ k + 2 * A * L ^ k else
          P * L ^ k + A * ∑ i ∈ Ico n (k + 1), L ^ i))) ∧
    (2 ≤ k → torusBox (c - fun _ ↦ ((P * L ^ k + 2 * A * L ^ k : ℕ) : ZMod (towerSize L N k)))
        (2 * (P * L ^ k + 2 * A * L ^ k)) ⊆ Ω (k - 1) →
      (Ω 0 ∩ torusBox (c - fun _ ↦ ((P * L ^ k + 2 * A * L ^ k : ℕ) : ZMod (towerSize L N k)))
        (2 * (P * L ^ k + 2 * A * L ^ k))) \ (Ω 1 ∩ torusBox
        (c - fun _ ↦ ((P * L ^ k + A * ∑ i ∈ Ico 1 (k + 1), L ^ i : ℕ) :
          ZMod (towerSize L N k))) (2 * (P * L ^ k + A * ∑ i ∈ Ico 1 (k + 1), L ^ i))) =
      torusBox (c - fun _ ↦ ((P * L ^ k + 2 * A * L ^ k : ℕ) : ZMod (towerSize L N k)))
        (2 * (P * L ^ k + 2 * A * L ^ k)) \ torusBox
        (c - fun _ ↦ ((P * L ^ k + A * ∑ i ∈ Ico 1 (k + 1), L ^ i : ℕ) :
          ZMod (towerSize L N k))) (2 * (P * L ^ k + A * ∑ i ∈ Ico 1 (k + 1), L ^ i))) := by
  have hlt0 : ∑ i ∈ Ico 0 (k + 1), L ^ i < 2 * L ^ k := sum_Ico_pow_lt_two_mul_pow hL k
  have hsub0 (n : ℕ) : A * ∑ i ∈ Ico n (k + 1), L ^ i ≤ A * ∑ i ∈ Ico 0 (k + 1), L ^ i :=
    Nat.mul_le_mul_left A (sum_le_sum_of_subset (Ico_subset_Ico_left (Nat.zero_le n)))
  have hA2 : A * ∑ i ∈ Ico 0 (k + 1), L ^ i ≤ 2 * A * L ^ k := by
    have h := Nat.mul_le_mul_left A hlt0.le
    calc A * ∑ i ∈ Ico 0 (k + 1), L ^ i ≤ A * (2 * L ^ k) := h
      _ = 2 * A * L ^ k := by ring
  have hle (n : ℕ) : (if n = 0 then P * L ^ k + 2 * A * L ^ k else
      P * L ^ k + A * ∑ i ∈ Ico n (k + 1), L ^ i) ≤ P * L ^ k + 2 * A * L ^ k := by
    have h := hsub0 n
    split_ifs <;> omega
  refine ⟨hΩ.inter (isDomainSequence_torusBox (ϱ := (A : ℝ))
    (r := fun n ↦ if n = 0 then P * L ^ k + 2 * A * L ^ k else
      P * L ^ k + A * ∑ i ∈ Ico n (k + 1), L ^ i) (fun j hj ↦ ?_)
    (fun j hj _ ν ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_) h0 (fun j hj _ ↦ ?_)),
    fun hsub n hn ↦ ?_, fun hk hsub ↦ ?_⟩
  · rw [towerSize_eq, mul_comm M]
    exact mul_dvd_mul (pow_dvd_pow L hj) hMN
  · exact dvd_trans (mul_dvd_mul_left M (pow_dvd_pow L hj)) (hc ν)
  · split_ifs
    · exact dvd_add (mul_dvd_mul hMP (pow_dvd_pow L hj))
        (mul_dvd_mul (dvd_mul_of_dvd_right hMA 2) (pow_dvd_pow L hj))
    · exact dvd_add (mul_dvd_mul hMP (pow_dvd_pow L hj))
        (mul_dvd_mul hMA (dvd_sum fun i hi ↦ pow_dvd_pow L (mem_Ico.1 hi).1))
  · rw [ite_eq_right (show ¬(j + 1 = 0) by omega)]
    by_cases hj0 : j = 0
    · rw [ite_eq_left hj0]
      have h := hsub0 (j + 1)
      omega
    · rw [ite_eq_right hj0]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left A
        (sum_le_sum_of_subset (Ico_subset_Ico_left (Nat.le_succ j)))) _
  · rw [ite_eq_right (show ¬(j + 1 = 0) by omega)]
    by_cases hj0 : j = 0
    · subst hj0
      rw [ite_eq_left rfl]
      have hs : ∑ i ∈ Ico 0 (k + 1), L ^ i = L ^ 0 + ∑ i ∈ Ico (0 + 1) (k + 1), L ^ i :=
        sum_eq_sum_Ico_succ_bot (by omega) _
      have hnat : A * L ^ 0 ≤ (P * L ^ k + 2 * A * L ^ k) -
          (P * L ^ k + A * ∑ i ∈ Ico (0 + 1) (k + 1), L ^ i) := by
        have h := hA2
        rw [hs, mul_add] at h
        omega
      exact_mod_cast hnat
    · rw [ite_eq_right hj0]
      have hs : ∑ i ∈ Ico j (k + 1), L ^ i = L ^ j + ∑ i ∈ Ico (j + 1) (k + 1), L ^ i :=
        sum_eq_sum_Ico_succ_bot (by omega) _
      have hnat : A * L ^ j ≤ (P * L ^ k + A * ∑ i ∈ Ico j (k + 1), L ^ i) -
          (P * L ^ k + A * ∑ i ∈ Ico (j + 1) (k + 1), L ^ i) := by
        rw [hs, mul_add]
        omega
      exact_mod_cast hnat
  · exact inter_eq_right.2 ((torusBox_sub_subset (hle n) h0 c).trans
      (hsub.trans (hΩ.antitone_le (by omega) (by omega))))
  · have hb0 : Ω 0 ∩ torusBox (c - fun _ ↦ ((P * L ^ k + 2 * A * L ^ k : ℕ) :
        ZMod (towerSize L N k))) (2 * (P * L ^ k + 2 * A * L ^ k)) = torusBox
        (c - fun _ ↦ ((P * L ^ k + 2 * A * L ^ k : ℕ) : ZMod (towerSize L N k)))
        (2 * (P * L ^ k + 2 * A * L ^ k)) :=
      inter_eq_right.2 (hsub.trans (hΩ.antitone_le (Nat.zero_le _) (by omega)))
    have h1 : P * L ^ k + A * ∑ i ∈ Ico 1 (k + 1), L ^ i ≤ P * L ^ k + 2 * A * L ^ k := by
      have h := hsub0 1
      omega
    have hb1 : Ω 1 ∩ torusBox (c - fun _ ↦ ((P * L ^ k + A * ∑ i ∈ Ico 1 (k + 1), L ^ i : ℕ) :
        ZMod (towerSize L N k))) (2 * (P * L ^ k + A * ∑ i ∈ Ico 1 (k + 1), L ^ i)) = torusBox
        (c - fun _ ↦ ((P * L ^ k + A * ∑ i ∈ Ico 1 (k + 1), L ^ i : ℕ) :
          ZMod (towerSize L N k))) (2 * (P * L ^ k + A * ∑ i ∈ Ico 1 (k + 1), L ^ i)) :=
      inter_eq_right.2 ((torusBox_sub_subset h1 h0 c).trans
        (hsub.trans (hΩ.antitone_le (by omega) (by omega))))
    rw [hb0, hb1]

/-- **Witness of `IsDomainSequence.inter_cubeTowerOuter`** (non-vacuous hypotheses). At the flat
background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. At depth `2`,
for every `L ≥ 2`, on the torus of side `8 L²`: the whole torus (`Ω = univ`, a domain sequence for
every side and separation), the centre `0` and `M = P = A = 1` (radii `r̃ = 3 L²`,
`r₀ = 2 L² + L + 1`, `r₁ = 2 L² + L`, `r₂ = 2 L²`) meet the hypotheses; the tower at `□̃` is a
domain sequence for every `ϱ`; with `□̃ ⊆ Ω₁` its lowest layer is `□̃ ∖ □₁`; and the lowest layer
`□₀ ∖ □₁` of the tower at `□₀` is a strict subset of it (`cubeTower_sum_lt_and_ssubset`). It does
not show the clause `Ω_n ∩ □′_n = □′_n` at `Ω ≠ univ`. -/
theorem inter_cubeTowerOuter_hypotheses_univ [Nonempty ι] (hL : 2 ≤ L) :
    (∀ ϱ : ℝ, IsDomainSequence L 8 2 1 (min ϱ ((1 : ℕ) : ℝ)) fun n ↦
      (univ : Finset (ι → ZMod (towerSize L 8 2))) ∩
        torusBox ((0 : ι → ZMod (towerSize L 8 2)) - fun _ ↦
        ((if n = 0 then 1 * L ^ 2 + 2 * 1 * L ^ 2 else 1 * L ^ 2 + 1 * ∑ i ∈ Ico n (2 + 1), L ^ i :
          ℕ) : ZMod (towerSize L 8 2)))
        (2 * (if n = 0 then 1 * L ^ 2 + 2 * 1 * L ^ 2 else
          1 * L ^ 2 + 1 * ∑ i ∈ Ico n (2 + 1), L ^ i))) ∧
    (∀ ν, 1 * L ^ 2 ∣ ((0 : ι → ZMod (towerSize L 8 2)) ν).val) ∧
    2 * (1 * L ^ 2 + 2 * 1 * L ^ 2) ≤ towerSize L 8 2 ∧
    ((univ : Finset (ι → ZMod (towerSize L 8 2))) ∩
      torusBox ((0 : ι → ZMod (towerSize L 8 2)) - fun _ ↦
        ((1 * L ^ 2 + 2 * 1 * L ^ 2 : ℕ) : ZMod (towerSize L 8 2)))
        (2 * (1 * L ^ 2 + 2 * 1 * L ^ 2))) \
      (univ ∩ torusBox ((0 : ι → ZMod (towerSize L 8 2)) - fun _ ↦
        ((1 * L ^ 2 + 1 * ∑ i ∈ Ico 1 (2 + 1), L ^ i : ℕ) : ZMod (towerSize L 8 2)))
        (2 * (1 * L ^ 2 + 1 * ∑ i ∈ Ico 1 (2 + 1), L ^ i))) =
      torusBox ((0 : ι → ZMod (towerSize L 8 2)) - fun _ ↦
        ((1 * L ^ 2 + 2 * 1 * L ^ 2 : ℕ) : ZMod (towerSize L 8 2)))
        (2 * (1 * L ^ 2 + 2 * 1 * L ^ 2)) \
      torusBox ((0 : ι → ZMod (towerSize L 8 2)) - fun _ ↦
        ((1 * L ^ 2 + 1 * ∑ i ∈ Ico 1 (2 + 1), L ^ i : ℕ) : ZMod (towerSize L 8 2)))
        (2 * (1 * L ^ 2 + 1 * ∑ i ∈ Ico 1 (2 + 1), L ^ i)) ∧
    torusBox ((0 : ι → ZMod (towerSize L 8 2)) - fun _ ↦
      ((1 * L ^ 2 + 1 * ∑ i ∈ Ico 0 (2 + 1), L ^ i : ℕ) : ZMod (towerSize L 8 2)))
      (2 * (1 * L ^ 2 + 1 * ∑ i ∈ Ico 0 (2 + 1), L ^ i)) \
      torusBox ((0 : ι → ZMod (towerSize L 8 2)) - fun _ ↦
        ((1 * L ^ 2 + 1 * ∑ i ∈ Ico 1 (2 + 1), L ^ i : ℕ) : ZMod (towerSize L 8 2)))
        (2 * (1 * L ^ 2 + 1 * ∑ i ∈ Ico 1 (2 + 1), L ^ i)) ⊂
      torusBox ((0 : ι → ZMod (towerSize L 8 2)) - fun _ ↦
        ((1 * L ^ 2 + 2 * 1 * L ^ 2 : ℕ) : ZMod (towerSize L 8 2)))
        (2 * (1 * L ^ 2 + 2 * 1 * L ^ 2)) \
      torusBox ((0 : ι → ZMod (towerSize L 8 2)) - fun _ ↦
        ((1 * L ^ 2 + 1 * ∑ i ∈ Ico 1 (2 + 1), L ^ i : ℕ) : ZMod (towerSize L 8 2)))
        (2 * (1 * L ^ 2 + 1 * ∑ i ∈ Ico 1 (2 + 1), L ^ i)) := by
  have hT : towerSize L 8 2 = L ^ 2 * 8 := towerSize_eq 2
  have hc : ∀ ν, 1 * L ^ 2 ∣ ((0 : ι → ZMod (towerSize L 8 2)) ν).val := fun ν ↦ by simp
  have h0 : 2 * (1 * L ^ 2 + 2 * 1 * L ^ 2) ≤ towerSize L 8 2 := by
    rw [hT]
    omega
  have huniv (ϱ : ℝ) : IsDomainSequence L 8 2 1 ϱ
      fun _ ↦ (univ : Finset (ι → ZMod (towerSize L 8 2))) :=
    ⟨fun _ _ ↦ subset_rfl, fun _ _ _ y _ _ ↦ mem_univ y, fun _ _ x hx ↦ absurd (mem_univ x) hx⟩
  refine ⟨fun ϱ ↦ ((huniv ϱ).inter_cubeTowerOuter hL (one_dvd _) (one_dvd _) (one_dvd _) hc
    h0).1, hc, h0, ((huniv 0).inter_cubeTowerOuter hL (one_dvd _) (one_dvd _) (one_dvd _) hc
    h0).2.2 le_rfl (subset_univ _), ?_⟩
  exact (cubeTower_sum_lt_and_ssubset hL one_pos 0 h0).2.2

end LatticeGauge
