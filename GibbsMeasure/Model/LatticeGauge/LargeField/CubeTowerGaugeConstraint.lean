/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatOperatorsLayerTransport
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGauge

/-!
# The constraints (1.29) on the averages of gauge transformations at the tower with the larger cube

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 99 (1985) 75 (CMP 99a), the extract `10.1007@BF01466594/sections` (not a scan),
B.md:121, (1.29): "`(R̄₀u^j)(y) = 1` for `y ∈ Λ_j`, `j = 0, 1, …, k`", the averages of gauge
transformations of CMP 98 (78)–(80) (the extract `1103942283/sections`, C.md:191–203). On the
carrier these are `finestGaugeTransformAverage` and `LargeField.IsAveragedGaugeConstraint`
(`LargeField.ChartGauge`). Sect. F of CMP 99a sets them on the cube tower with `Λ′₀ = T ∖ □₁`
(F.md:53, (1.131)); CMP 102b uses the tower `{Ω′_j}` (F.md:51) with `Λ′₀ = □₁^c ∩ □̃` (F.md:33,
(148)). This file compares the two families of constraints.

* `levelSites_ite_zero_univ_of_lt`: below the finest level the sites of the levels of a domain
  sequence and of the torus-rooted tower are the same;
* `mem_levelSites_self_ite_zero_univ_iff`: the finest sites of the torus-rooted tower are the sites
  outside `Ω₁`;
* `LargeField.IsAveragedGaugeConstraint.mono_levelSites`: fewer sites, fewer constraints;
* `LargeField.isAveragedGaugeConstraint_ite_zero_univ_iff`: the constraints (1.29) of the
  torus-rooted tower are those of the sequence and `v = 1` at every finest site outside `Ω₁`;
* `LargeField.isAveragedGaugeConstraint_ite_zero_univ_inter_cubeTowerOuter_iff`: at the tower with
  the larger cube, the constraints in the set-up of CMP 99a §F are those of `{Ω′_j}` and `v = 1` at
  every finest site outside `□₁`. A READING, quoted in that statement.

WEAKER THAN THE PRINT, said first: these are relations between constraints; no gauge
transformation satisfying them is produced (CMP 99a Theorem 2, C.md:45, and its use at F.md:59–65
of CMP 102b are owed).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-- **Below the finest level the sites of the levels do not read the lowest domain**: for a domain
sequence and `i < K`, `Λ_{K-i}` of `Ω` and of the torus-rooted tower are the same (a site of layer
`K - i ≥ 1` lies in `Ω₀`). At the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed. -/
theorem levelSites_ite_zero_univ_of_lt {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K M : ℕ}
    [NeZero L] [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) {i : ℕ} (hi : i < K) :
    levelSites L N K (fun m ↦ if m = 0 then univ else Ω m) i = levelSites L N K Ω i := by
  unfold levelSites
  congr 1
  ext x
  simp only [Finset.mem_filter, Multiscale.layer_ite_zero_univ, ↓reduceIte, Finset.mem_univ,
    true_and]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
  have hx : x ∈ Ω (Multiscale.layer K Ω x) :=
    Multiscale.mem_of_le_layer (fun j _ hj ↦ hΩ.antitone j hj) (by omega) le_rfl
  exact hΩ.antitone_le (Nat.zero_le _) (Multiscale.layer_le K Ω x) hx

/-- **The finest sites of the torus-rooted tower are the sites outside `Ω₁`** (`K ≥ 1`; CMP 99a
§F, the extract, F.md:53, (1.131): "`Λ′₀ = T ∖ □₁`"). At the flat background (U₀ = 1), the §F use
of CMP 102b; the regular-background form is owed. -/
theorem mem_levelSites_self_ite_zero_univ_iff {ι : Type*} [Fintype ι] [LinearOrder ι]
    {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hK : 1 ≤ K) (y : ι → ZMod (towerSize L N K)) :
    y ∈ levelSites L N K (fun m ↦ if m = 0 then univ else Ω m) K ↔ y ∉ Ω 1 := by
  conv_lhs => rw [← towerIndex_self (L := L) (N := N) y]
  rw [mem_levelSites_towerIndex_iff hΩ.ite_zero_univ le_rfl, Nat.sub_self,
    Multiscale.layer_ite_zero_univ]
  simp only [↓reduceIte, Finset.mem_univ, true_and]
  constructor
  · intro h hy
    have h1 : 1 ≤ Multiscale.layer K Ω y := Nat.le_findGreatest hK hy
    omega
  · intro hy
    by_contra h
    exact hy (Multiscale.mem_of_le_layer (fun j _ hj ↦ hΩ.antitone j hj) le_rfl (by omega))

namespace LargeField

/-- **Fewer sites, fewer constraints**: if every site of a level of `Ω′` is a site of that level of
`Ω`, the constraints (1.29) for `Ω` imply those for `Ω′` (CMP 99a B.md:121, the extract). At the
flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. -/
theorem IsAveragedGaugeConstraint.mono_levelSites {ι n : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype n] [DecidableEq n] {L N K : ℕ} [NeZero L] [NeZero N]
    {F : (ι → ℤ) → Finset (List (ι × Bool))} {Ω Ω' : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {U₀ : LevelField ι n L N K} {v : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ}
    (h : IsAveragedGaugeConstraint F Ω U₀ v)
    (hs : ∀ i ≤ K, levelSites L N K Ω' i ⊆ levelSites L N K Ω i) :
    IsAveragedGaugeConstraint F Ω' U₀ v :=
  fun i hi y hy ↦ h i hi y (hs i hi hy)

/-- **The constraints (1.29) of the torus-rooted tower** (CMP 99a B.md:121 and F.md:53, (1.131),
the extract): for a domain sequence with `K ≥ 1`, the averages of `v` are `1` on the sites of the
levels of `n ↦ if n = 0 then T else Ω n` iff they are `1` on those of `Ω` and `v = 1` at every
finest site outside `Ω₁` (the two families differ on the finest level only, where the average of
`v` is `v`). At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form
is owed. -/
theorem isAveragedGaugeConstraint_ite_zero_univ_iff {ι n : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype n] [DecidableEq n] {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hK : 1 ≤ K) (F : (ι → ℤ) → Finset (List (ι × Bool))) (U₀ : LevelField ι n L N K)
    (v : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ) :
    IsAveragedGaugeConstraint F (fun m ↦ if m = 0 then univ else Ω m) U₀ v ↔
      IsAveragedGaugeConstraint F Ω U₀ v ∧ ∀ y, y ∉ Ω 1 → v y = 1 := by
  constructor
  · intro h
    refine ⟨h.mono_levelSites fun i _ ↦ levelSites_subset_ite_zero_univ Ω i, fun y hy ↦ ?_⟩
    have h' := h K le_rfl y ((mem_levelSites_self_ite_zero_univ_iff hΩ hK y).2 hy)
    rwa [finestGaugeTransformAverage_self] at h'
  · rintro ⟨h, h1⟩ i hi y hy
    rcases Nat.lt_or_ge i K with hiK | hiK
    · rw [levelSites_ite_zero_univ_of_lt hΩ hiK] at hy
      exact h i hi y hy
    · have hiK' : i = K := le_antisymm hi hiK
      subst hiK'
      rw [finestGaugeTransformAverage_self]
      exact h1 y ((mem_levelSites_self_ite_zero_univ_iff hΩ hK y).1 hy)

/-- **The constraints (1.29) at the tower with the larger cube, in the set-up of Sect. F of CMP
99a** (the extracts, not scans). At the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed. A READING, said first, with the lines quoted: CMP 102b F.md:33,
(148), reads "`Λ′₀ = □₁^c ∩ □̃`" and F.md:51 "where `Ω′_j = □_j`, `j = 0, 1, …, k-1`,
`Ω′_k = □″_k`"; CMP 99a F.md:53, (1.131), reads "`Λ′₀ = T ∖ □₁`", and B.md:121, (1.29),
"`(R̄₀u^j)(y) = 1` for `y ∈ Λ_j`, `j = 0, 1, …, k`". WEAKER THAN THE PRINT: a relation between the
two families of constraints; no gauge transformation is produced. With `□̃ = c + [-r̃, r̃)^ι`,
`r̃ = P L^K + 2 a L^K`, `□′_n = c + [-r_n, r_n)^ι`, `r_n = P L^K + a ∑_{n ≤ i ≤ K} L^i`, under the
hypotheses of `IsDomainSequence.inter_cubeTowerOuter`, `K ≥ 2` and `□̃ ⊆ Ω_{K-1}` (F.md:9): the
constraints (1.29) of the torus-rooted tower of `Ω′_n = Ω_n ∩ □′_n` (the lowest layer `T ∖ □₁`)
hold iff those of `{Ω′_j}` (the lowest layer (148)'s `Λ′₀`) hold and `v = 1` at every finest site
outside `□₁`. -/
theorem isAveragedGaugeConstraint_ite_zero_univ_inter_cubeTowerOuter_iff {ι n : Type*}
    [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K M : ℕ} [NeZero L] [NeZero N]
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hL : 2 ≤ L) {a P : ℕ} (hMN : M ∣ N) (hMA : M ∣ a) (hMP : M ∣ P)
    {c : ι → ZMod (towerSize L N K)} (hc : ∀ ν, M * L ^ K ∣ (c ν).val)
    (h0 : 2 * (P * L ^ K + 2 * a * L ^ K) ≤ towerSize L N K) (hk : 2 ≤ K)
    (hsub : torusBox (c - fun _ ↦ ((P * L ^ K + 2 * a * L ^ K : ℕ) : ZMod (towerSize L N K)))
      (2 * (P * L ^ K + 2 * a * L ^ K)) ⊆ Ω (K - 1))
    (Ω' : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (hΩ' : Ω' = fun m ↦ Ω m ∩ torusBox
      (c - fun _ ↦ ((if m = 0 then P * L ^ K + 2 * a * L ^ K else
        P * L ^ K + a * ∑ i ∈ Ico m (K + 1), L ^ i : ℕ) : ZMod (towerSize L N K)))
      (2 * (if m = 0 then P * L ^ K + 2 * a * L ^ K else
        P * L ^ K + a * ∑ i ∈ Ico m (K + 1), L ^ i)))
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (U₀ : LevelField ι n L N K)
    (v : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ) :
    IsAveragedGaugeConstraint F (fun m ↦ if m = 0 then univ else Ω' m) U₀ v ↔
      IsAveragedGaugeConstraint F Ω' U₀ v ∧ ∀ y, y ∉ torusBox
        (c - fun _ ↦ ((P * L ^ K + a * ∑ i ∈ Ico 1 (K + 1), L ^ i : ℕ) : ZMod (towerSize L N K)))
        (2 * (P * L ^ K + a * ∑ i ∈ Ico 1 (K + 1), L ^ i)) → v y = 1 := by
  obtain ⟨hD, h2, -⟩ := hΩ.inter_cubeTowerOuter hL hMN hMA hMP hc h0
  have hb1 : Ω' 1 = torusBox
      (c - fun _ ↦ ((P * L ^ K + a * ∑ i ∈ Ico 1 (K + 1), L ^ i : ℕ) : ZMod (towerSize L N K)))
      (2 * (P * L ^ K + a * ∑ i ∈ Ico 1 (K + 1), L ^ i)) := by
    rw [hΩ']
    exact h2 hsub 1 (by omega)
  rw [← hΩ'] at hD
  rw [isAveragedGaugeConstraint_ite_zero_univ_iff hD (by omega) F U₀ v, hb1]

end LargeField

end LatticeGauge
