/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.DomainSequencePatch

/-!
# The cube tower of CMP 102b §F as a domain sequence: (144) and the domains of (150)

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277 (CMP 102b), §F (the extract `balaban1985-3/sections`, not a scan):
F.md:3–9, "Let us take a cube `□` intersecting `Ω_j` but not `Ω_{j+1}`, of a size `2ML^jη` … we
construct the sequence of cubes `{□_n}` … `□_0 ⊃ □_1 ⋯ ⊃ □_j ⊃ □`,
`dist(□_{n+1}, □_n^c) = R₁M₁L^nη`, `n = 0, 1, …, j` (144) … For simplicity of notations we assume
that `j = k`", and F.md:51, the domains of (150): "`Ω′_j = □_j`, `j = 0, 1, …, k-1`,
`Ω′_k = □″_k`" (`□″_k = □_k ∩ B^k(Λ_k)`, F.md:9). Sect. F of CMP 99a (the extract
`10.1007@BF01466594`, F.md:21–27) builds the same cubes, "compatible with the block structure".
Every statement of this tier quantifies over `IsDomainSequence … ϱ` with `ϱ ≥ ϱ₀`; this file
shows that the cube tower is one, with the separation `min ϱ (R₁M₁)`.

In the units of the finest lattice (`η = 1`, the level `n` block of side `L^n`), with `j = k`, the
cube `□` of size `2PL^k` (`P` = Bałaban's `M`) centred at `c` and `A = R₁M₁`, the cube `□_n` is the
box `c + [-r_n, r_n)^ι` with `r_n = P L^k + A ∑_{n ≤ i ≤ k} L^i` (so `r_k − P L^k = A L^k`, the
distance of `□` to `□_k^c`, and `r_n − r_{n+1} = A L^n`: (144)).

* `IsDomainSequence.inter_cubeTower`: for a domain sequence `Ω` (big blocks of side `M` = `M₁`),
  `M ∣ N`, `M ∣ A`, `M ∣ P`, a centre on the grid of side `M L^k` and the margin `2 r₀ ≤ L^k N`,
  the domains `Ω_n ∩ □_n` form a domain sequence with separation `min ϱ A`; and if
  `□₀ ⊆ Ω_{k-1}` (F.md:9: `□̃ ⊂ Ω_{k-1}`, `□₀ ⊂ □̃`) then `Ω_n ∩ □_n = □_n` for `n < k`, so
  these are the domains `Ω′_n` of (150), with `Ω′_k = Ω_k ∩ □_k = □″_k`;
* `inter_cubeTower_hypotheses_univ`: its witness at depth `1` (every `L`, `Ω = univ`, `N = 8`)
  with a site outside `□₀`, a site of `□₀ ∖ □₁` and a site of `□₁`.
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}

/-- **The cube tower of CMP 102b §F is a domain sequence** ((144), (150); F.md:3–9, :51, the
extract). At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is
owed. AT `j = k` (F.md:9: "for simplicity of notations we assume that `j = k`, a general case can
be obtained by obvious rescalings"; the truncation of the sequence is not composed here), with the
cube `□` of size `2PL^k` centred at `c`, `A = R₁M₁` and, in the units of the finest lattice,
`□_n = c + [-r_n, r_n)^ι`, `r_n = P L^k + A ∑_{n ≤ i ≤ k} L^i` (`dist(□_{n+1}, □_n^c) = A L^n`,
(144); `□_{k+1} = □`): for a domain sequence `Ω` with big blocks of side `M` (`M₁`), `M ∣ N`,
`M ∣ A`, `M ∣ P` (GENERALISATION: the print takes `P` a multiple of `R₁M₁`, F.md:3), the centre
on the grid of side `M L^k` (the cubes are unions of big blocks, 99a:F.md:27) and the margin
`2 r₀ ≤ L^k N` (a READING: the torus is not wrapped by the cube; implicit in the print), the
domains `Ω_n ∩ □_n` form a domain sequence with separation `min ϱ A` (the print's tower carries
`R₁M₁ ≤ RM₁`); and if `□₀ ⊆ Ω_{k-1}` (F.md:9, `□̃ ⊂ Ω_{k-1}` with `□₀ ⊂ □̃`), then
`Ω_n ∩ □_n = □_n` for every `n < k`: the domains `Ω′_n = □_n` (`n < k`) and `Ω′_k = Ω_k ∩ □_k
= □″_k` of (150) (F.md:51, with `B^k(Λ_k) = Ω_k`). NOT this statement: the domain
sequence whose layers are (148)'s (`IsDomainSequence.inter_cubeTowerOuter`).
The proof: `isDomainSequence_torusBox` at
the radii `r_n` and `IsDomainSequence.inter`. Witness: `inter_cubeTower_hypotheses_univ`. -/
theorem IsDomainSequence.inter_cubeTower (hΩ : IsDomainSequence L N k M ϱ Ω) {A P : ℕ}
    (hMN : M ∣ N) (hMA : M ∣ A) (hMP : M ∣ P) {c : ι → ZMod (towerSize L N k)}
    (hc : ∀ ν, M * L ^ k ∣ (c ν).val)
    (h0 : 2 * (P * L ^ k + A * ∑ i ∈ Ico 0 (k + 1), L ^ i) ≤ towerSize L N k) :
    IsDomainSequence L N k M (min ϱ (A : ℝ)) (fun n ↦ Ω n ∩ torusBox
      (c - fun _ ↦ ((P * L ^ k + A * ∑ i ∈ Ico n (k + 1), L ^ i : ℕ) : ZMod (towerSize L N k)))
      (2 * (P * L ^ k + A * ∑ i ∈ Ico n (k + 1), L ^ i))) ∧
    (torusBox (c - fun _ ↦ ((P * L ^ k + A * ∑ i ∈ Ico 0 (k + 1), L ^ i : ℕ) :
        ZMod (towerSize L N k))) (2 * (P * L ^ k + A * ∑ i ∈ Ico 0 (k + 1), L ^ i)) ⊆
        Ω (k - 1) →
      ∀ n < k, Ω n ∩ torusBox
        (c - fun _ ↦ ((P * L ^ k + A * ∑ i ∈ Ico n (k + 1), L ^ i : ℕ) : ZMod (towerSize L N k)))
        (2 * (P * L ^ k + A * ∑ i ∈ Ico n (k + 1), L ^ i)) = torusBox
        (c - fun _ ↦ ((P * L ^ k + A * ∑ i ∈ Ico n (k + 1), L ^ i : ℕ) : ZMod (towerSize L N k)))
        (2 * (P * L ^ k + A * ∑ i ∈ Ico n (k + 1), L ^ i))) := by
  have hle (n : ℕ) : P * L ^ k + A * ∑ i ∈ Ico n (k + 1), L ^ i ≤
      P * L ^ k + A * ∑ i ∈ Ico 0 (k + 1), L ^ i :=
    Nat.add_le_add_left (Nat.mul_le_mul_left A
      (sum_le_sum_of_subset (Ico_subset_Ico_left (Nat.zero_le n)))) _
  refine ⟨hΩ.inter (isDomainSequence_torusBox (ϱ := (A : ℝ))
    (r := fun n ↦ P * L ^ k + A * ∑ i ∈ Ico n (k + 1), L ^ i) (fun j hj ↦ ?_)
    (fun j hj _ ν ↦ ?_) (fun j hj ↦ ?_) (fun j _ ↦ ?_) h0 (fun j hj _ ↦ ?_)),
    fun hsub n hn ↦ ?_⟩
  · rw [towerSize_eq, mul_comm M]
    exact mul_dvd_mul (pow_dvd_pow L hj) hMN
  · exact dvd_trans (mul_dvd_mul_left M (pow_dvd_pow L hj)) (hc ν)
  · exact dvd_add (mul_dvd_mul hMP (pow_dvd_pow L hj))
      (mul_dvd_mul hMA (dvd_sum fun i hi ↦ pow_dvd_pow L (mem_Ico.1 hi).1))
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left A
      (sum_le_sum_of_subset (Ico_subset_Ico_left (Nat.le_succ j)))) _
  · have hs : ∑ i ∈ Ico j (k + 1), L ^ i = L ^ j + ∑ i ∈ Ico (j + 1) (k + 1), L ^ i :=
      sum_eq_sum_Ico_succ_bot (by omega) _
    have hnat : A * L ^ j ≤ (P * L ^ k + A * ∑ i ∈ Ico j (k + 1), L ^ i) -
        (P * L ^ k + A * ∑ i ∈ Ico (j + 1) (k + 1), L ^ i) := by
      rw [hs, mul_add]
      omega
    exact_mod_cast hnat
  · exact inter_eq_right.2 ((torusBox_sub_subset (hle n) h0 c).trans
      (hsub.trans (hΩ.antitone_le (by omega) (by omega))))

/-- **Witness of `IsDomainSequence.inter_cubeTower`** (non-vacuous hypotheses). At the flat
background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. At depth `1`, for
every `L ≥ 1`, on the torus of side `8 L`: the whole torus (`Ω = univ`, a domain sequence for every
side and separation), the centre `0` and `M = P = A = 1` (radii `r₀ = 2L + 1`, `r₁ = 2L`) meet the
hypotheses, the cube tower `univ ∩ □_n` is a domain sequence for every `ϱ`, and it has a site
outside `□₀`, a site of `□₀ ∖ □₁` and a site of `□₁` (a two-layer tower whose separation clause
at `j = 0` reads an existing pair). It does not show the clause `Ω_n ∩ □_n = □_n` at `Ω ≠ univ`.
-/
theorem inter_cubeTower_hypotheses_univ [Nonempty ι] :
    (∀ ϱ : ℝ, IsDomainSequence L 8 1 1 (min ϱ ((1 : ℕ) : ℝ)) fun n ↦
      (univ : Finset (ι → ZMod (towerSize L 8 1))) ∩
        torusBox ((0 : ι → ZMod (towerSize L 8 1)) - fun _ ↦
          ((1 * L ^ 1 + 1 * ∑ i ∈ Ico n (1 + 1), L ^ i : ℕ) : ZMod (towerSize L 8 1)))
          (2 * (1 * L ^ 1 + 1 * ∑ i ∈ Ico n (1 + 1), L ^ i))) ∧
    (∀ ν, 1 * L ^ 1 ∣ ((0 : ι → ZMod (towerSize L 8 1)) ν).val) ∧
    2 * (1 * L ^ 1 + 1 * ∑ i ∈ Ico 0 (1 + 1), L ^ i) ≤ towerSize L 8 1 ∧
    (∃ x, x ∉ torusBox ((0 : ι → ZMod (towerSize L 8 1)) - fun _ ↦
      ((1 * L ^ 1 + 1 * ∑ i ∈ Ico 0 (1 + 1), L ^ i : ℕ) : ZMod (towerSize L 8 1)))
      (2 * (1 * L ^ 1 + 1 * ∑ i ∈ Ico 0 (1 + 1), L ^ i))) ∧
    (∃ y, y ∈ torusBox ((0 : ι → ZMod (towerSize L 8 1)) - fun _ ↦
      ((1 * L ^ 1 + 1 * ∑ i ∈ Ico 0 (1 + 1), L ^ i : ℕ) : ZMod (towerSize L 8 1)))
      (2 * (1 * L ^ 1 + 1 * ∑ i ∈ Ico 0 (1 + 1), L ^ i)) ∧
      y ∉ torusBox ((0 : ι → ZMod (towerSize L 8 1)) - fun _ ↦
      ((1 * L ^ 1 + 1 * ∑ i ∈ Ico 1 (1 + 1), L ^ i : ℕ) : ZMod (towerSize L 8 1)))
      (2 * (1 * L ^ 1 + 1 * ∑ i ∈ Ico 1 (1 + 1), L ^ i))) ∧
    ∃ z, z ∈ torusBox ((0 : ι → ZMod (towerSize L 8 1)) - fun _ ↦
      ((1 * L ^ 1 + 1 * ∑ i ∈ Ico 1 (1 + 1), L ^ i : ℕ) : ZMod (towerSize L 8 1)))
      (2 * (1 * L ^ 1 + 1 * ∑ i ∈ Ico 1 (1 + 1), L ^ i)) := by
  obtain ⟨ν₀⟩ := ‹Nonempty ι›
  have hL1 : 1 ≤ L := NeZero.one_le
  have hT : towerSize L 8 1 = 8 * L := by rw [towerSize_eq, pow_one, mul_comm]
  have e0 : 1 * L ^ 1 + 1 * ∑ i ∈ Ico 0 (1 + 1), L ^ i = 2 * L + 1 := by
    simp [Finset.sum_range_succ]
    ring
  have e1 : 1 * L ^ 1 + 1 * ∑ i ∈ Ico 1 (1 + 1), L ^ i = 2 * L := by
    simp
    ring
  have hc : ∀ ν, 1 * L ^ 1 ∣ ((0 : ι → ZMod (towerSize L 8 1)) ν).val := fun ν ↦ by simp
  have h0 : 2 * (1 * L ^ 1 + 1 * ∑ i ∈ Ico 0 (1 + 1), L ^ i) ≤ towerSize L 8 1 := by
    rw [e0, hT]
    omega
  have huniv (ϱ : ℝ) : IsDomainSequence L 8 1 1 ϱ
      fun _ ↦ (univ : Finset (ι → ZMod (towerSize L 8 1))) :=
    ⟨fun _ _ ↦ subset_rfl, fun _ _ _ y _ _ ↦ mem_univ y, fun _ _ x hx ↦ absurd (mem_univ x) hx⟩
  have hval (x : ι → ZMod (towerSize L 8 1)) (r m s : ℕ) (hm : m < 8 * L)
      (hx : ∀ ν, x ν + (r : ZMod (towerSize L 8 1)) = (m : ZMod (towerSize L 8 1))) :
      x ∈ torusBox (0 - fun _ ↦ (r : ZMod (towerSize L 8 1))) s ↔ m < s := by
    rw [mem_torusBox_iff_val]
    have hv : ∀ ν, (x ν - (0 - fun _ ↦ (r : ZMod (towerSize L 8 1)) :
        ι → ZMod (towerSize L 8 1)) ν).val = m := by
      intro ν
      simp only [Pi.sub_apply, Pi.zero_apply, zero_sub, sub_neg_eq_add]
      rw [hx ν, ZMod.val_natCast, hT, Nat.mod_eq_of_lt hm]
    simp only [hv]
    exact ⟨fun h ↦ h ν₀, fun h _ ↦ h⟩
  refine ⟨fun ϱ ↦ ((huniv ϱ).inter_cubeTower (one_dvd _) (one_dvd _) (one_dvd _) hc h0).1, hc,
    h0, ?_, ?_, ?_⟩
  · rw [e0]
    refine ⟨fun _ ↦ ((2 * L + 1 : ℕ) : ZMod (towerSize L 8 1)), ?_⟩
    rw [hval _ (2 * L + 1) (2 * (2 * L + 1)) _ (by omega) (fun _ ↦ by push_cast; ring)]
    omega
  · rw [e0, e1]
    refine ⟨fun _ ↦ ((8 * L - (2 * L + 1) : ℕ) : ZMod (towerSize L 8 1)), ?_, ?_⟩
    · rw [hval _ (2 * L + 1) 0 _ (by omega) (fun _ ↦ ?_)]
      · omega
      · rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ← hT, ZMod.natCast_self, Nat.cast_zero]
    · rw [hval _ (2 * L) (8 * L - 1) _ (by omega) (fun _ ↦ ?_)]
      · omega
      · rw [← Nat.cast_add]
        congr 1
        omega
  · rw [e1]
    refine ⟨0, ?_⟩
    rw [hval _ (2 * L) (2 * L) _ (by omega) (fun _ ↦ by simp)]
    omega

end LatticeGauge
