/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CubeTowerOuterDomainSequence
public import GibbsMeasure.Model.LatticeGauge.LargeField.PreparationCounterexample
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineAverage

/-!
# The data of CMP 102b (148) on the lowest layer of the cube tower at `□̃`

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277 (CMP 102b), §F, the extract `balaban1985-3/sections` (not a scan).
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
At the tower with `Ω′₀ = □̃`
(`IsDomainSequence.inter_cubeTowerOuter`) the data of (148) on `Λ′₀` are rows of the lowest domain.
The carrier's flat `H` (`towerFlatVariationalH`) constrains every bond of layer `0` of the torus,
those outside `Ω₀` to `0`: at `Ω₀ = □̃` that is the set-up of Sect. F of CMP 99a (the extract
`10.1007@BF01466594`): F.md:53, (1.131), "`Λ′₀ = T ∖ □₁`", and F.md:59, "`U₀″` … equal to `U₀′`
on `□̃`, and equal to `1` outside `□̃`". This file compiles the facts about the domains that the
identification of the two `H` reads: the torus-rooted tower (`Ω₀` replaced by the torus) is a
domain sequence with the same layers and the same bonds of the levels, and its rows of the
finest level contain those of the tower at `□̃`. The equality of the flat operators of two
domain sequences with equal layers is `LargeField.FlatOperatorsLayerTransport`
(`towerFlatVariationalH_toFun_eq_of_layer`, `towerFlatVariationalH_eq_ite_zero_univ`).

* `IsDomainSequence.ite_zero_univ`: `Ω₀` replaced by the torus is again a domain sequence;
* `Multiscale.layer_ite_zero_univ`, `Multiscale.isLevelBond_ite_zero_univ_iff`,
  `Multiscale.layerScale_ite_zero_univ`: the same layers, bonds of the levels and scales;
* `mem_retainedBonds_last_ite_zero_univ_iff`: the rows of the finest level of the torus-rooted
  tower are the bonds with no end point in `Ω₁` (CMP 99a (1.131));
* `mem_retainedBonds_last_inter_cubeTowerOuter_iff`: at the tower with `Ω′₀ = □̃`, the rows of
  the finest level are the bonds with an end point in `□̃` and none in `□₁`: (148)'s `Λ′₀`.
-/

@[expose] public section

open Finset

namespace LatticeGauge

/-- **The layer does not read the lowest domain**: replacing `Ω 0` by the whole set does not
change `layer k Ω x` (the largest `j ≤ k` with `x ∈ Ω j`, and `0` if there is none). At the flat
background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. -/
theorem Multiscale.layer_ite_zero_univ {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    (Ω : ℕ → Finset V) (x : V) :
    Multiscale.layer k (fun n ↦ if n = 0 then univ else Ω n) x = Multiscale.layer k Ω x := by
  induction k with
  | zero => simp [Multiscale.layer]
  | succ k ih =>
    unfold Multiscale.layer at ih ⊢
    rw [Nat.findGreatest_succ, Nat.findGreatest_succ, ih]
    simp only [show ¬(k + 1 = 0) by omega, ↓reduceIte]

/-- **The bonds of the levels do not read the lowest domain** (`Multiscale.layer_ite_zero_univ`).
At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. -/
theorem Multiscale.isLevelBond_ite_zero_univ_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ}
    [NeZero T] (S : Finset (ι → ZMod T)) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod T)) (j : ℕ)
    (y : ι → ZMod T) (μ : ι) :
    Multiscale.IsLevelBond S L k (fun n ↦ if n = 0 then univ else Ω n) j y μ ↔
      Multiscale.IsLevelBond S L k Ω j y μ := by
  unfold Multiscale.IsLevelBond
  simp only [Multiscale.layer_ite_zero_univ]

/-- **The scales do not read the lowest domain** (`Multiscale.layer_ite_zero_univ`). At the flat
background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. -/
theorem Multiscale.layerScale_ite_zero_univ {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ}
    [NeZero T] (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod T)) (x : ι → ZMod T) :
    Multiscale.layerScale L k (fun n ↦ if n = 0 then univ else Ω n) x =
      Multiscale.layerScale L k Ω x := by
  unfold Multiscale.layerScale
  rw [Multiscale.layer_ite_zero_univ]

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}

/-- **The torus-rooted tower is a domain sequence**: replacing `Ω₀` by the torus keeps the
nesting, the blocks and the separation (at `j = 0` there is no site outside the torus). At the
flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. For the
cube tower this is the set-up of Sect. F of CMP 99a (the extract, F.md:53, (1.131):
"`Λ′₀ = T ∖ □₁`"). -/
theorem IsDomainSequence.ite_zero_univ (hΩ : IsDomainSequence L N k M ϱ Ω) :
    IsDomainSequence L N k M ϱ fun n ↦ if n = 0 then univ else Ω n := by
  refine ⟨fun j hj ↦ ?_, fun j hj x y hxy hx ↦ ?_, fun j hj x hx y hy ↦ ?_⟩
  · rw [ite_eq_right (show ¬(j + 1 = 0) by omega)]
    by_cases h : j = 0
    · rw [ite_eq_left h]
      exact subset_univ _
    · rw [ite_eq_right h]
      exact hΩ.antitone j hj
  · beta_reduce at hx ⊢
    by_cases h : j = 0
    · rw [ite_eq_left h]
      exact mem_univ _
    · rw [ite_eq_right h] at hx ⊢
      exact hΩ.cubes j hj x y hxy hx
  · beta_reduce at hx hy
    rw [ite_eq_right (show ¬(j + 1 = 0) by omega)] at hy
    by_cases h : j = 0
    · rw [ite_eq_left h] at hx
      exact absurd (mem_univ x) hx
    · rw [ite_eq_right h] at hx
      exact hΩ.separated j hj x hx y hy

/-- **The rows of the finest level of the torus-rooted tower** are the bonds with no end point in
`Ω₁` (`k ≥ 1`): every bond of layer `0` of the torus is constrained (CMP 99a §F, the extract,
F.md:53, (1.131): "`Λ′₀ = T ∖ □₁`"). At the flat background (U₀ = 1), the §F use of CMP 102b;
the regular-background form is owed. -/
theorem mem_retainedBonds_last_ite_zero_univ_iff (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hk : 1 ≤ k) (b : LatticeLink (ι → ZMod (towerSize L N k)) ι) :
    b ∈ retainedBonds L N k (fun n ↦ if n = 0 then univ else Ω n) (Fin.last k) ↔
      b.site ∉ Ω 1 ∧ b.target (Pi.single · 1) ∉ Ω 1 := by
  rw [mem_retainedBonds_last_iff hΩ.ite_zero_univ hk]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Or.inl (by simp), h⟩⟩

/-- **The data of (148) on `Λ′₀` are the rows of the finest level of the tower at `Ω′₀ = □̃`**
(CMP 102b §F, the extract). At the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed.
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
WEAKER THAN THE PRINT, said first: the rows are the carrier's (`retainedBonds`: an end point in
the layer, none in the next domain); their agreement with the print's rows at the interface with
`□₁` is not checked here; at `j = k`, `k ≥ 2`, under the hypotheses of
`IsDomainSequence.inter_cubeTowerOuter` and `□̃ ⊆ Ω_{k-1}` (F.md:9). With `□₁ = c + [-r₁, r₁)^ι`,
`r₁ = P L^k + A ∑_{1 ≤ i ≤ k} L^i`, `□̃ = c + [-r̃, r̃)^ι`, `r̃ = P L^k + 2 A L^k`: a link is a row
of the finest level of the tower `Ω_n ∩ □′_n` iff an end point lies in `□̃` and none in `□₁`, the
bonds of `Λ′₀ = □₁^c ∩ □̃`. By `mem_retainedBonds_last_ite_zero_univ_iff` they are rows of the
torus-rooted tower (CMP 99a (1.131)), whose layers are those of this tower
(`Multiscale.layer_ite_zero_univ`). -/
theorem mem_retainedBonds_last_inter_cubeTowerOuter_iff (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hL : 2 ≤ L) {A P : ℕ} (hMN : M ∣ N) (hMA : M ∣ A) (hMP : M ∣ P)
    {c : ι → ZMod (towerSize L N k)} (hc : ∀ ν, M * L ^ k ∣ (c ν).val)
    (h0 : 2 * (P * L ^ k + 2 * A * L ^ k) ≤ towerSize L N k) (hk : 2 ≤ k)
    (hsub : torusBox (c - fun _ ↦ ((P * L ^ k + 2 * A * L ^ k : ℕ) : ZMod (towerSize L N k)))
      (2 * (P * L ^ k + 2 * A * L ^ k)) ⊆ Ω (k - 1))
    (b : LatticeLink (ι → ZMod (towerSize L N k)) ι) :
    b ∈ retainedBonds L N k (fun n ↦ Ω n ∩ torusBox
      (c - fun _ ↦ ((if n = 0 then P * L ^ k + 2 * A * L ^ k else
        P * L ^ k + A * ∑ i ∈ Ico n (k + 1), L ^ i : ℕ) : ZMod (towerSize L N k)))
      (2 * (if n = 0 then P * L ^ k + 2 * A * L ^ k else
        P * L ^ k + A * ∑ i ∈ Ico n (k + 1), L ^ i))) (Fin.last k) ↔
      (b.site ∈ torusBox (c - fun _ ↦ ((P * L ^ k + 2 * A * L ^ k : ℕ) :
          ZMod (towerSize L N k))) (2 * (P * L ^ k + 2 * A * L ^ k)) ∨
        b.target (Pi.single · 1) ∈ torusBox (c - fun _ ↦ ((P * L ^ k + 2 * A * L ^ k : ℕ) :
          ZMod (towerSize L N k))) (2 * (P * L ^ k + 2 * A * L ^ k))) ∧
      b.site ∉ torusBox (c - fun _ ↦ ((P * L ^ k + A * ∑ i ∈ Ico 1 (k + 1), L ^ i : ℕ) :
          ZMod (towerSize L N k))) (2 * (P * L ^ k + A * ∑ i ∈ Ico 1 (k + 1), L ^ i)) ∧
      b.target (Pi.single · 1) ∉ torusBox (c - fun _ ↦
          ((P * L ^ k + A * ∑ i ∈ Ico 1 (k + 1), L ^ i : ℕ) : ZMod (towerSize L N k)))
          (2 * (P * L ^ k + A * ∑ i ∈ Ico 1 (k + 1), L ^ i)) := by
  obtain ⟨hD, h2, -⟩ := hΩ.inter_cubeTowerOuter hL hMN hMA hMP hc h0
  have hb0 : Ω 0 ∩ torusBox (c - fun _ ↦ ((if 0 = 0 then P * L ^ k + 2 * A * L ^ k else
      P * L ^ k + A * ∑ i ∈ Ico 0 (k + 1), L ^ i : ℕ) : ZMod (towerSize L N k)))
      (2 * (if 0 = 0 then P * L ^ k + 2 * A * L ^ k else
        P * L ^ k + A * ∑ i ∈ Ico 0 (k + 1), L ^ i)) =
      torusBox (c - fun _ ↦ ((P * L ^ k + 2 * A * L ^ k : ℕ) : ZMod (towerSize L N k)))
        (2 * (P * L ^ k + 2 * A * L ^ k)) := h2 hsub 0 (by omega)
  have hb1 : Ω 1 ∩ torusBox (c - fun _ ↦ ((if 1 = 0 then P * L ^ k + 2 * A * L ^ k else
      P * L ^ k + A * ∑ i ∈ Ico 1 (k + 1), L ^ i : ℕ) : ZMod (towerSize L N k)))
      (2 * (if 1 = 0 then P * L ^ k + 2 * A * L ^ k else
        P * L ^ k + A * ∑ i ∈ Ico 1 (k + 1), L ^ i)) =
      torusBox (c - fun _ ↦ ((P * L ^ k + A * ∑ i ∈ Ico 1 (k + 1), L ^ i : ℕ) :
        ZMod (towerSize L N k))) (2 * (P * L ^ k + A * ∑ i ∈ Ico 1 (k + 1), L ^ i)) :=
    h2 hsub 1 (by omega)
  rw [mem_retainedBonds_last_iff hD (by omega), hb0, hb1]

end LatticeGauge
