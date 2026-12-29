/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtNewAverageRegion
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtNewAveragePlaquetteWitness

/-!
# A witness of the bound on `B_n` on a region, with its logarithm, at a proper region

Said first, what this does NOT show: a non-commutative colour algebra (here `A = ℂ`); more than one
datum (`d = 2` with `Fin 2`, `L = 2`, `N = 56`, `K = 2`, level `1`); a non-constant twist
(`Y = e 1`, `e = min c₀ 1 / 4`); a non-zero left side at a level other than the finest one; a
domain sequence of the print (the family `Ω` below is nested, `Ω 0 = Ω 1 = {0, e₀}`, `Ω 2 = ∅`,
and the theorem asks nothing more of it).

What it shows, for `exists_levelCoord_norm_le_of_firstInequality_of_plaquette_le_levelSites` (CMP
99b p. 406 on the region `Λ_{K-i}`, with `Ũ′ⁿ = exp (i B_n)` and the bound on `B_n`) at its own
constants `ε`, `c₀`, `C` (named by their defining equations): the region `levelSites 2 56 2 Ω 1` is
displayed (at most two sites of the `112²` of level `1`: a PROPER region); every hypothesis of
the region statement holds at the displayed datum, as a conjunct; the conclusion
holds; and at the link `⟨0, 0⟩` of level `2`, over the region, both the move and the logarithm
`B_n = levelCoord` are positive.

* `levelCoord_norm_le_of_firstInequality_of_plaquette_le_levelSites_witness`: the witness.
-/

@[expose] public section

open Finset
open scoped Real

namespace LatticeGauge

/-- Said first, what it does NOT show: the colour algebra is `ℂ` (commutative); one datum; the twist
is the constant field `e 1`, `e = min c₀ 1 / 4`; the left sides are shown positive at the finest
level `m = 2` only; the family `Ω` is nested but not a domain sequence of the print.

**A witness, in the form that names the constants and shows every hypothesis, of the bound on `B_n`
on a region with its logarithm at a PROPER region** (CMP 99b p. 406): with `ε`, `c₀`, `C` the
constants of `exists_levelCoord_norm_le_of_firstInequality_of_plaquette_le_levelSites` (its own
choices, named by the equations `hε`, `hc₀`, `hC`), at `ι = Fin 2`, `L = 2`, `A = ℂ`, `N = 56`,
`K = 2`, level `1`, and the datum displayed by the equations `hΩ`, `hU`, `he`, `hY`: the domains
`Ω j = {0, e₀}` for `j ≤ 1` and `∅` above, the background `U = exp (i θ 1)` with
`θ = min ε 1 / 16` on the link `⟨0, 0⟩` and `0` elsewhere, the twist `Y = e 1` with
`e = min c₀ 1 / 4`: the plaquette `⟨0; 0, 1⟩` of `U` is not `1`; the region is
`{towerIndex 0, towerIndex e₀}` and is not the whole torus of level `1`; the two volume conditions,
`1 ≤ 2`, the plaquette bound (52) at `ε` on the neighbourhood of the region, `0 ≤ e`, `‖Y‖ ≤ e` on
the links over the region and `e 2 ≤ c₀` hold; the conclusion (the move, `Ũ′ = exp (i B_n) Ū` and
the bound on `B_n`) holds at every level `m ∈ [1, 2]` and link over the region; and the link
`⟨0, 0⟩` of level `2` lies over the region with a positive move and a positive `‖B_n‖`. -/
theorem levelCoord_norm_le_of_firstInequality_of_plaquette_le_levelSites_witness (ε c₀ C : ℝ)
    (hε : ε = (exists_levelCoord_norm_le_of_firstInequality_of_plaquette_le_levelSites
      (ι := Fin 2) (A := ℂ) (L := 2) le_rfl).choose)
    (hc₀ : c₀ = (exists_levelCoord_norm_le_of_firstInequality_of_plaquette_le_levelSites
      (ι := Fin 2) (A := ℂ) (L := 2) le_rfl).choose_spec.2.choose)
    (hC : C = (exists_levelCoord_norm_le_of_firstInequality_of_plaquette_le_levelSites
      (ι := Fin 2) (A := ℂ) (L := 2) le_rfl).choose_spec.2.choose_spec.2.choose)
    (Ω : ℕ → Finset (Fin 2 → ZMod (towerSize 2 56 2)))
    (hΩ : Ω = fun j ↦ if j ≤ 1 then
      {0, (Pi.single 0 1 : Fin 2 → ZMod (towerSize 2 56 2))} else ∅)
    (U : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) → unitary ℂ)
    (hU : U = lineField (1 : selfAdjoint ℂ)
      (fun l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) ↦
        if l = ⟨0, 0⟩ then min ε 1 / 16 else 0))
    (e : ℝ) (he : e = min c₀ 1 / 4) (Y : FineField (Fin 2) ℂ 2 56 2)
    (hY : Y = fun _ ↦ e • (1 : selfAdjoint ℂ)) :
    plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 ∧
    levelSites 2 56 2 Ω 1 = {towerIndex 2 56 2 1 (0 : Fin 2 → ZMod (towerSize 2 56 2)),
      towerIndex 2 56 2 1 (Pi.single 0 1 : Fin 2 → ZMod (towerSize 2 56 2))} ∧
    levelSites 2 56 2 Ω 1 ≠ Finset.univ ∧
    2 * (coarsePlaquetteRadius (Fin 2) 2 + 1) ≤ 2 * 56 ∧
    12 * Fintype.card (Fin 2) ^ 2 + 2 * Fintype.card (Fin 2) + 4 ≤ 56 ∧ 1 ≤ 2 ∧
    (∀ y : Fin 2 → ZMod (towerSize 2 56 2), towerIndex 2 56 2 1 y ∈ levelSites 2 56 2 Ω 1 →
      ∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      torusDist p.site y ≤
        ((Fintype.card (Fin 2) * (3 * (2 * Fintype.card (Fin 2) * 2 ^ (2 - 1))) + 1 : ℕ) :
          ℝ) + 1 →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary ℂ) : ℂ) - 1‖ ≤
        ε * (((2 : ℕ) : ℝ) ^ (2 - 1))⁻¹ ^ 2) ∧
    0 ≤ e ∧
    (∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      towerIndex 2 56 2 1 l.site ∈ levelSites 2 56 2 Ω 1 →
      towerIndex 2 56 2 1 (l.site + Pi.single l.dir 1) ∈ levelSites 2 56 2 Ω 1 →
      ‖(Y l : ℂ)‖ ≤ e) ∧
    e * ((2 : ℕ) : ℝ) ^ (2 - 1) ≤ c₀ ∧
    (∀ m, 1 ≤ m → m ≤ 2 → ∀ b : LatticeLink (Fin 2 → ZMod (towerSize 2 56 m)) (Fin 2),
      towerIndex 2 56 m 1 b.site ∈ levelSites 2 56 2 Ω 1 →
      towerIndex 2 56 m 1 (b.site + Pi.single b.dir 1) ∈ levelSites 2 56 2 Ω 1 →
      ‖((levelFieldN ℂ 2 56 2 (twistField U Y) m b : unitary ℂ) : ℂ) -
          levelFieldN ℂ 2 56 2 U m b‖ ≤ C * e * ((2 : ℕ) : ℝ) ^ (2 - m) ∧
      levelFieldN ℂ 2 56 2 (twistField U Y) m b =
        twistField (levelFieldN ℂ 2 56 2 U m) (levelCoord U m Y) b ∧
      ‖levelCoord U m Y b‖ ≤ π / 2 * (C * e * ((2 : ℕ) : ℝ) ^ (2 - m))) ∧
    towerIndex 2 56 2 1 (0 : Fin 2 → ZMod (towerSize 2 56 2)) ∈ levelSites 2 56 2 Ω 1 ∧
    towerIndex 2 56 2 1 ((0 : Fin 2 → ZMod (towerSize 2 56 2)) + Pi.single 0 1) ∈
      levelSites 2 56 2 Ω 1 ∧
    0 < ‖((levelFieldN ℂ 2 56 2 (twistField U Y) 2 ⟨0, 0⟩ : unitary ℂ) : ℂ) -
      levelFieldN ℂ 2 56 2 U 2 ⟨0, 0⟩‖ ∧
    0 < ‖levelCoord U 2 Y ⟨0, 0⟩‖ := by
  have H0 := (exists_levelCoord_norm_le_of_firstInequality_of_plaquette_le_levelSites
    (ι := Fin 2) (A := ℂ) (L := 2) le_rfl).choose_spec.2.choose_spec.2.choose_spec
  have hc₀0 : 0 < c₀ := by
    rw [hc₀]
    exact (exists_levelCoord_norm_le_of_firstInequality_of_plaquette_le_levelSites
      (ι := Fin 2) (A := ℂ) (L := 2) le_rfl).choose_spec.2.choose_spec.1
  have hε0 : 0 < ε := by
    rw [hε]
    exact (exists_levelCoord_norm_le_of_firstInequality_of_plaquette_le_levelSites
      (ι := Fin 2) (A := ℂ) (L := 2) le_rfl).choose_spec.1
  rw [← hC, ← hc₀, ← hε] at H0
  clear hC hc₀ hε
  obtain ⟨-, H⟩ := H0
  have : Fact (1 < towerSize 2 56 2) := ⟨by decide⟩
  have hone : ‖(1 : selfAdjoint ℂ)‖ = 1 := by
    change ‖((1 : selfAdjoint ℂ) : ℂ)‖ = 1
    rw [selfAdjoint.val_one, norm_one]
  have ht0 : 0 < min ε 1 / 16 := div_pos (lt_min hε0 one_pos) (by norm_num)
  have ht1 : min ε 1 / 16 ≤ 1 := by
    have := min_le_right ε 1
    linarith
  have he0 : 0 < e := by
    rw [he]
    exact div_pos (lt_min hc₀0 one_pos) (by norm_num)
  have he1 : e ≤ 1 := by
    rw [he]
    have := min_le_right c₀ 1
    linarith
  have e3 : ((2 : ℕ) : ℝ) ^ (2 - 1) = 2 := by norm_num
  have hec : e * ((2 : ℕ) : ℝ) ^ (2 - 1) ≤ c₀ := by
    rw [e3, he]
    have := min_le_left c₀ 1
    linarith
  -- the plaquettes of a field along `1`: `|curl θ| ≤ 4 t` when `|θ| ≤ t`
  have hlf : ∀ (θ : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) → ℝ) (t : ℝ),
      (∀ l, |θ l| ≤ t) → ∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      ‖((plaquetteHolonomy (Pi.single · 1) (lineField (1 : selfAdjoint ℂ) θ) p : unitary ℂ) :
        ℂ) - 1‖ ≤ 4 * t := by
    intro θ t hθ p
    rw [plaquetteHolonomy_lineField]
    refine (Unitary.norm_expUnitary_sub_one_le _).trans ?_
    rw [norm_smul, hone, mul_one, Real.norm_eq_abs, Abelian.curl_apply]
    have key : ∀ a b c d : ℝ, |a| ≤ t → |b| ≤ t → |c| ≤ t → |d| ≤ t →
        |a + b - c - d| ≤ 4 * t := by
      intro a b c d ha hb hc hd
      obtain ⟨ha1, ha2⟩ := abs_le.1 ha
      obtain ⟨hb1, hb2⟩ := abs_le.1 hb
      obtain ⟨hc1, hc2⟩ := abs_le.1 hc
      obtain ⟨hd1, hd2⟩ := abs_le.1 hd
      exact abs_le.2 ⟨by linarith, by linarith⟩
    exact key _ _ _ _ (hθ _) (hθ _) (hθ _) (hθ _)
  have hθ : ∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      |(if l = ⟨0, 0⟩ then min ε 1 / 16 else 0)| ≤ min ε 1 / 16 := by
    intro l
    split_ifs
    · exact (abs_of_pos ht0).le
    · rw [abs_zero]
      exact ht0.le
  have e2 : (((2 : ℕ) : ℝ) ^ (2 - 1))⁻¹ ^ 2 = 1 / 4 := by norm_num
  have h52 : ∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary ℂ) : ℂ) - 1‖ ≤
        ε * (((2 : ℕ) : ℝ) ^ (2 - 1))⁻¹ ^ 2 := by
    intro p
    rw [hU]
    refine (hlf _ _ hθ p).trans ?_
    rw [e2]
    have := min_le_left ε 1
    linarith
  have hYn : ∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2), ‖(Y l : ℂ)‖ ≤ e := by
    intro l
    rw [hY]
    change ‖((e • (1 : selfAdjoint ℂ) : selfAdjoint ℂ) : ℂ)‖ ≤ e
    rw [selfAdjoint.val_smul, selfAdjoint.val_one, Complex.real_smul, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos he0]
  have hv1 : 2 * (coarsePlaquetteRadius (Fin 2) 2 + 1) ≤ 2 * 56 := by
    norm_num [coarsePlaquetteRadius]
  have hv2 : 12 * Fintype.card (Fin 2) ^ 2 + 2 * Fintype.card (Fin 2) + 4 ≤ 56 := by
    norm_num
  -- the plaquette `⟨0; 0, 1⟩` carries the angle `min ε 1 / 16`
  have hne : (Pi.single (1 : Fin 2) (1 : ZMod (towerSize 2 56 2)) :
      Fin 2 → ZMod (towerSize 2 56 2)) ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    simp at h1
  have hcurl : Abelian.curl (Pi.single · 1)
      (fun l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) ↦
        if l = ⟨0, 0⟩ then min ε 1 / 16 else 0) ⟨0, 0, 1, Fin.zero_lt_one⟩ = min ε 1 / 16 := by
    rw [Abelian.curl_apply]
    simp [hne]
  -- the region: both sites of `Ω 0` have the layer `1`
  have hΩ0 : Ω 0 = {0, (Pi.single 0 1 : Fin 2 → ZMod (towerSize 2 56 2))} := by
    rw [hΩ]
    simp
  have hlayer : ∀ x ∈ ({0, Pi.single 0 1} : Finset (Fin 2 → ZMod (towerSize 2 56 2))),
      Multiscale.layer 2 Ω x = 2 - 1 := by
    intro x hx
    rw [Multiscale.layer, Nat.findGreatest_eq_iff]
    refine ⟨by norm_num, fun _ ↦ ?_, fun k hk hk2 ↦ ?_⟩
    · rw [hΩ]
      simpa using hx
    · have hk1 : ¬ k ≤ 1 := by omega
      rw [hΩ]
      simp [hk1]
  have hmem : ∀ x ∈ Ω 0, towerIndex 2 56 2 1 x ∈ levelSites 2 56 2 Ω 1 := fun x hx ↦
    Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, hlayer x (by rwa [hΩ0] at hx)⟩, rfl⟩
  have hreg : levelSites 2 56 2 Ω 1 =
      {towerIndex 2 56 2 1 (0 : Fin 2 → ZMod (towerSize 2 56 2)),
        towerIndex 2 56 2 1 (Pi.single 0 1 : Fin 2 → ZMod (towerSize 2 56 2))} := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      have hx0 := (Finset.mem_filter.1 hx).1
      rw [hΩ0] at hx0
      rcases Finset.mem_insert.1 hx0 with h | h
      · rw [h]
        exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton.1 h]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · intro hz
      rcases Finset.mem_insert.1 hz with h | h
      · rw [h]
        exact hmem 0 (by rw [hΩ0]; exact Finset.mem_insert_self _ _)
      · rw [Finset.mem_singleton.1 h]
        exact hmem _ (by rw [hΩ0]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hprop : levelSites 2 56 2 Ω 1 ≠ Finset.univ := by
    intro h
    have h1 : (Finset.univ : Finset (Fin 2 → ZMod (towerSize 2 56 1))).card ≤ 2 := by
      rw [← h, hreg]
      exact Finset.card_le_two
    norm_num [towerSize_eq] at h1
  -- the logarithm at the link `⟨0, 0⟩` of level `2`
  have hpos : 0 < ‖((levelFieldN ℂ 2 56 2 (twistField U Y) 2 ⟨0, 0⟩ : unitary ℂ) : ℂ) -
      levelFieldN ℂ 2 56 2 U 2 ⟨0, 0⟩‖ := by
    rw [hY]
    exact norm_levelFieldN_twistField_smul_one_sub_pos U he0 he1 _
  have hsmall : ‖((levelFieldN ℂ 2 56 2 (twistField U Y) 2 ⟨0, 0⟩ : unitary ℂ) : ℂ) -
      levelFieldN ℂ 2 56 2 U 2 ⟨0, 0⟩‖ ≤ e := by
    rw [levelFieldN_self, levelFieldN_self]
    have h : ((twistField U Y ⟨0, 0⟩ : unitary ℂ) : ℂ) - U ⟨0, 0⟩ =
        ((selfAdjoint.expUnitary (Y ⟨0, 0⟩) : ℂ) - 1) * (U ⟨0, 0⟩ : ℂ) := by
      change ((selfAdjoint.expUnitary (Y ⟨0, 0⟩) : ℂ) * (U ⟨0, 0⟩ : ℂ)) - U ⟨0, 0⟩ = _
      ring
    rw [h, CStarRing.norm_mul_coe_unitary]
    exact (Unitary.norm_expUnitary_sub_one_le _).trans (hYn _)
  have hab : ‖((levelFieldN ℂ 2 56 2 (twistField U Y) 2 ⟨0, 0⟩ *
      (levelFieldN ℂ 2 56 2 U 2 ⟨0, 0⟩)⁻¹ : unitary ℂ) : ℂ) - 1‖ =
      ‖((levelFieldN ℂ 2 56 2 (twistField U Y) 2 ⟨0, 0⟩ : unitary ℂ) : ℂ) -
        levelFieldN ℂ 2 56 2 U 2 ⟨0, 0⟩‖ := by
    have hb' : ((levelFieldN ℂ 2 56 2 U 2 ⟨0, 0⟩ : unitary ℂ) : ℂ) *
        (((levelFieldN ℂ 2 56 2 U 2 ⟨0, 0⟩)⁻¹ : unitary ℂ) : ℂ) = 1 := by
      rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
    have e1 : ((levelFieldN ℂ 2 56 2 (twistField U Y) 2 ⟨0, 0⟩ *
        (levelFieldN ℂ 2 56 2 U 2 ⟨0, 0⟩)⁻¹ : unitary ℂ) : ℂ) - 1 =
        (((levelFieldN ℂ 2 56 2 (twistField U Y) 2 ⟨0, 0⟩ : unitary ℂ) : ℂ) -
          levelFieldN ℂ 2 56 2 U 2 ⟨0, 0⟩) *
          (((levelFieldN ℂ 2 56 2 U 2 ⟨0, 0⟩)⁻¹ : unitary ℂ) : ℂ) := by
      rw [sub_mul, hb', Submonoid.coe_mul]
    rw [e1, CStarRing.norm_mul_coe_unitary]
  have hlog : 0 < ‖levelCoord U 2 Y ⟨0, 0⟩‖ := by
    calc (0 : ℝ) < ‖((levelFieldN ℂ 2 56 2 (twistField U Y) 2 ⟨0, 0⟩ : unitary ℂ) : ℂ) -
          levelFieldN ℂ 2 56 2 U 2 ⟨0, 0⟩‖ := hpos
      _ = ‖((levelFieldN ℂ 2 56 2 (twistField U Y) 2 ⟨0, 0⟩ *
          (levelFieldN ℂ 2 56 2 U 2 ⟨0, 0⟩)⁻¹ : unitary ℂ) : ℂ) - 1‖ := hab.symm
      _ ≤ ‖Unitary.argSelfAdjoint (levelFieldN ℂ 2 56 2 (twistField U Y) 2 ⟨0, 0⟩ *
          (levelFieldN ℂ 2 56 2 U 2 ⟨0, 0⟩)⁻¹)‖ :=
        Unitary.norm_sub_one_le_norm_argSelfAdjoint (by rw [hab]; linarith)
      _ = ‖levelCoord U 2 Y ⟨0, 0⟩‖ := rfl
  refine ⟨fun h ↦ ?_, hreg, hprop, hv1, hv2, by norm_num, fun _ _ p _ ↦ h52 p, he0.le,
    fun l _ _ ↦ hYn l, hec, fun m hm1 hm2 b hb1 hb2 ↦ ?_, ?_, ?_, hpos, hlog⟩
  · rw [hU, plaquetteHolonomy_lineField, hcurl] at h
    have h2 := norm_expUnitary_smul_one_sub_one_pos ht0 ht1
    rw [h] at h2
    simp at h2
  · exact H 56 2 hv1 hv2 Ω U 1 (by norm_num) (fun _ _ p _ ↦ h52 p) Y e he0.le
      (fun l _ _ ↦ hYn l) hec m hm1 hm2 b hb1 hb2
  · rw [hreg]
    exact Finset.mem_insert_self _ _
  · rw [hreg, zero_add]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

end LatticeGauge
