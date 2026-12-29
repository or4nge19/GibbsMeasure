/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCurvatureLeafPredicate

/-!
# Example X: the bond-form (7) does not make the class on the torus non-empty

Review RV111 (lgt `.axiomatic/work/lanes/review/rv111.md`, "Example X", by hand), compiled.
T. Bałaban, CMP 102 (1985), 277–309, (7) on p. 278, in the reading
`MixedCurvatureSmallOnDefinedOf`; the class of the conclusion of CMP 102b Theorem 1 is CMP 99a
p. 77's `𝔘_k({Ω_j})`, "a set of all gauge field configurations U on T_η", here
`domainRegularSet … (Ω 0)`: every plaquette with a corner in `Ω₀`, read through the links of a
field on the whole torus.

* `exists_edge_mixedCurvatureSmallOnDefinedOf_notMem_domainRegularSet`: at depth `0`, for three
  directions `μ < ν < κ`, every cube side `Mc ≥ 1` and every torus of side `≥ 3 Mc + 1`, the union
  `Ω₀` of the two columns of cubes `(x_μ / Mc, x_ν / Mc) ∈ {(1, 2), (2, 1)}` (meeting along a
  codimension-2 edge; RV111's example translated by `Mc` in `μ` and in `ν`) is a domain sequence
  and not the torus, and for every `w ∈ SU(n)` the field `V` equal to `w` on the link `A → y`,
  `w⁻¹` on the link `z → A` and `1` elsewhere (`z` the corner of the edge outside `Ω₀`,
  `A = z + e_ν`, `y = z + e_μ + e_ν`) has data satisfying `MixedCurvatureSmallOnDefinedOf` at every
  `ε₁ > 0` (every plaquette whose four bonds meet `Ω₀` has holonomy `1`), while no field carrying
  the same data lies in `domainRegularSet … ε εl Ω 0 (Ω 0)` once `2 ε 0 ≤ ‖w - 1‖`: the free link
  `y → y + e_κ` closes two plaquettes meeting `Ω₀`, with holonomies `w g` and `g`.

So the premise-only swap of the leaf `exists_minimalOrbit_and_unique_criticalOrbit`
(`MixedCurvatureSmall` replaced by `MixedCurvatureSmallOnDefinedOf`, the conclusion unchanged) is
false at these data whenever `w ≠ 1` (coordinator ruling 28 on RV111).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- **Example X (RV111): the bond-form (7) holds and the class on the torus is empty** (CMP 102b
(1985) (7), p. 278, in the reading `MixedCurvatureSmallOnDefinedOf`; CMP 99a p. 77, the class
`domainRegularSet … (Ω 0)` of configurations on the torus). At depth `0`, for directions
`μ < ν < κ`, a cube side `1 ≤ Mc`, a torus of side `N ≥ 3 Mc + 1`, any separation `ϱ`, any
one-step maps `A` and any `w ∈ SU(n)`: the union `Ω₀` of the columns
`(x_μ / Mc, x_ν / Mc) ∈ {(1, 2), (2, 1)}` (`Ω_j = ∅` for `j ≥ 1`) is a domain sequence and not the
torus, and there is a field `V` whose data satisfy `MixedCurvatureSmallOnDefinedOf` at every
`ε₁ > 0`, such that for every link observable `S`, all thresholds `ε`, `εl` with
`2 ε 0 ≤ ‖w - 1‖` and every field `U` with the same data, `U` is NOT in
`domainRegularSet (Pi.single · 1) S L ε εl Ω 0 (Ω 0)`. -/
theorem exists_edge_mixedCurvatureSmallOnDefinedOf_notMem_domainRegularSet {μ ν κ : ι}
    (hμν : μ < ν) (hνκ : ν < κ) {Mc : ℕ} (hMc : 1 ≤ Mc) (hN : 3 * Mc + 1 ≤ N) (ϱ : ℝ)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (w : Matrix.specialUnitaryGroup n ℂ) :
    ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 0)), IsDomainSequence L N 0 Mc ϱ Ω ∧
      (∀ j, 1 ≤ j → Ω j = ∅) ∧ Ω 0 ≠ univ ∧ ∃ V : LevelField ι n L N 0,
        (∀ ε₁ : ℝ, 0 < ε₁ →
          MixedCurvatureSmallOnDefinedOf Ω ε₁ (fun i b ↦ mixedData Ω V i b A) A) ∧
        ∀ (S : (LatticeLink (ι → ZMod (towerSize L N 0)) ι → unitary (Matrix n n ℂ)) →
            LatticeLink (ι → ZMod (towerSize L N 0)) ι → Matrix n n ℂ) (ε εl : ℕ → ℝ),
          2 * ε 0 ≤ ‖(w : Matrix n n ℂ) - 1‖ → ∀ U : LevelField ι n L N 0,
            (fun i b ↦ mixedData Ω U i b A) = (fun i b ↦ mixedData Ω V i b A) →
            toUnitaryLevelField U ∉ domainRegularSet (Pi.single · 1) S L ε εl Ω 0
              (Ω 0 : Set (ι → ZMod (towerSize L N 0))) := by
  have hT : 3 * Mc + 1 ≤ towerSize L N 0 := hN
  have : Fact (1 < towerSize L N 0) := ⟨by omega⟩
  have hμν' : μ ≠ ν := hμν.ne
  have hνμ : ν ≠ μ := hμν.ne'
  have hμκ : μ < κ := hμν.trans hνκ
  have hμκ' : μ ≠ κ := hμκ.ne
  have hκμ : κ ≠ μ := hμκ.ne'
  have hνκ' : ν ≠ κ := hνκ.ne
  have hκν : κ ≠ ν := hνκ.ne'
  -- the domain: two columns of cubes meeting along a codimension-2 edge
  obtain ⟨Ω, hΩe, hΩ0⟩ : ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 0)),
      (∀ j, 1 ≤ j → Ω j = ∅) ∧ Ω 0 = univ.filter fun x ↦
        ((x μ).val / Mc = 1 ∧ (x ν).val / Mc = 2) ∨ ((x μ).val / Mc = 2 ∧ (x ν).val / Mc = 1) :=
    ⟨fun j ↦ if j = 0 then univ.filter fun x ↦
        ((x μ).val / Mc = 1 ∧ (x ν).val / Mc = 2) ∨ ((x μ).val / Mc = 2 ∧ (x ν).val / Mc = 1)
      else ∅, fun j hj ↦ by simp [show j ≠ 0 by omega], by simp⟩
  have hseq : IsDomainSequence L N 0 Mc ϱ Ω :=
    (isDomainSequence_iff_of_forall_eq_empty hΩe).2 fun x y hxy hx ↦ by
      rw [hΩ0, Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ y, by rw [← hxy μ, ← hxy ν]; exact hx.2⟩
  have hnot2 : ∀ x : ι → ZMod (towerSize L N 0), 2 * Mc ≤ (x μ).val → 2 * Mc ≤ (x ν).val →
      x ∉ Ω 0 := by
    intro x h1 h2 hx
    rw [hΩ0, Finset.mem_filter] at hx
    have e1 : 2 ≤ (x μ).val / Mc := (Nat.le_div_iff_mul_le (by omega)).2 h1
    have e2 : 2 ≤ (x ν).val / Mc := (Nat.le_div_iff_mul_le (by omega)).2 h2
    rcases hx.2 with ⟨h3, -⟩ | ⟨-, h3⟩ <;> omega
  have hnot1 : ∀ x : ι → ZMod (towerSize L N 0), (x μ).val < 2 * Mc → (x ν).val < 2 * Mc →
      x ∉ Ω 0 := by
    intro x h1 h2 hx
    rw [hΩ0, Finset.mem_filter] at hx
    have e1 : (x μ).val / Mc < 2 := (Nat.div_lt_iff_lt_mul (by omega)).2 h1
    have e2 : (x ν).val / Mc < 2 := (Nat.div_lt_iff_lt_mul (by omega)).2 h2
    rcases hx.2 with ⟨-, h3⟩ | ⟨h3, -⟩ <;> omega
  have hd1 : (2 * Mc - 1) / Mc = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hd2 : 2 * Mc / Mc = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
  -- the coordinates
  obtain ⟨c, hc⟩ : ∃ c : ZMod (towerSize L N 0), c = ((2 * Mc - 1 : ℕ) : ZMod (towerSize L N 0)) :=
    ⟨_, rfl⟩
  have hc0 : c.val = 2 * Mc - 1 := by
    rw [hc]
    exact ZMod.val_natCast_of_lt (by omega)
  have hc1 : (c + 1).val = 2 * Mc := by
    rw [ZMod.val_add_of_lt (by rw [hc0, ZMod.val_one]; omega), hc0, ZMod.val_one]
    omega
  have hc2 : (c + 1 + 1).val = 2 * Mc + 1 := by
    rw [ZMod.val_add_of_lt (by rw [hc1, ZMod.val_one]; omega), hc1, ZMod.val_one]
  have hcm : (c - 1).val = 2 * Mc - 2 := by
    rw [ZMod.val_sub (by rw [hc0, ZMod.val_one]; omega), hc0, ZMod.val_one]
    omega
  have hn2 : ∀ x : ι → ZMod (towerSize L N 0), x μ = c + 1 → (x ν = c + 1 ∨ x ν = c + 1 + 1) →
      x ∉ Ω 0 := by
    intro x h1 h2
    refine hnot2 x (le_of_eq (by rw [h1, hc1])) ?_
    rcases h2 with h2 | h2
    · exact le_of_eq (by rw [h2, hc1])
    · rw [h2, hc2]
      omega
  have hn1 : ∀ x : ι → ZMod (towerSize L N 0), (x μ = c ∨ x μ = c - 1) → x ν = c → x ∉ Ω 0 := by
    intro x h1 h2
    refine hnot1 x ?_ (by rw [h2, hc0]; omega)
    rcases h1 with h1 | h1
    · rw [h1, hc0]
      omega
    · rw [h1, hcm]
      omega
  have hmA : ∀ x : ι → ZMod (towerSize L N 0), x μ = c → x ν = c + 1 → x ∈ Ω 0 := by
    intro x h1 h2
    rw [hΩ0, Finset.mem_filter, h1, h2, hc0, hc1, hd1, hd2]
    exact ⟨Finset.mem_univ x, by simp⟩
  have hmB : ∀ x : ι → ZMod (towerSize L N 0), x μ = c + 1 → x ν = c → x ∈ Ω 0 := by
    intro x h1 h2
    rw [hΩ0, Finset.mem_filter, h1, h2, hc0, hc1, hd1, hd2]
    exact ⟨Finset.mem_univ x, by simp⟩
  obtain ⟨z, hz⟩ : ∃ z : ι → ZMod (towerSize L N 0), ∀ κ', z κ' = c := ⟨fun _ ↦ c, fun _ ↦ rfl⟩
  have hq1 : ∀ (x : ι → ZMod (towerSize L N 0)) (d : ι),
      (x + Pi.single d 1 : ι → ZMod _) d = x d + 1 := fun x d ↦ by
    rw [Pi.add_apply, Pi.single_eq_same]
  have hqn : ∀ (x : ι → ZMod (towerSize L N 0)) (d κ' : ι), κ' ≠ d →
      (x + Pi.single d 1 : ι → ZMod _) κ' = x κ' := fun x d κ' h ↦ by
    rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
  have hs1 : ∀ (x : ι → ZMod (towerSize L N 0)) (d : ι),
      (x - Pi.single d 1 : ι → ZMod _) d = x d - 1 := fun x d ↦ by
    rw [Pi.sub_apply, Pi.single_eq_same]
  have hsn : ∀ (x : ι → ZMod (towerSize L N 0)) (d κ' : ι), κ' ≠ d →
      (x - Pi.single d 1 : ι → ZMod _) κ' = x κ' := fun x d κ' h ↦ by
    rw [Pi.sub_apply, Pi.single_eq_of_ne h, sub_zero]
  have hself : ∀ (x : ι → ZMod (towerSize L N 0)) (d : ι), x + Pi.single d 1 ≠ x := fun x d h ↦ by
    have h' := congrFun h d
    rw [Pi.add_apply, Pi.single_eq_same] at h'
    exact one_ne_zero (add_left_cancel (h'.trans (add_zero (x d)).symm))
  have hzν : z + Pi.single ν 1 ≠ z := hself z ν
  have hzμ : z + Pi.single μ 1 ≠ z := hself z μ
  -- the field
  obtain ⟨V, hV⟩ : ∃ V : LevelField ι n L N 0, V = fun l ↦
      if l = (⟨z + Pi.single ν 1, μ⟩ : LatticeLink (ι → ZMod (towerSize L N 0)) ι) then w
      else if l = (⟨z, ν⟩ : LatticeLink (ι → ZMod (towerSize L N 0)) ι) then w⁻¹ else 1 :=
    ⟨_, rfl⟩
  have hV1 : ∀ b, b ≠ ⟨z + Pi.single ν 1, μ⟩ → b ≠ ⟨z, ν⟩ → V b = 1 := fun b h1 h2 ↦ by
    rw [hV]
    exact (ite_eq_right h1).trans (ite_eq_right h2)
  have hVw : V ⟨z + Pi.single ν 1, μ⟩ = w := by
    rw [hV]
    exact ite_eq_left rfl
  have hVw' : V ⟨z, ν⟩ = w⁻¹ := by
    rw [hV]
    exact (ite_eq_right fun h ↦ hνμ (congrArg LatticeLink.dir h)).trans (ite_eq_left rfl)
  have hP₀ : plaquetteHolonomy (Pi.single · 1) V ⟨z, μ, ν, hμν⟩ = 1 := by
    have e1 : V ⟨z, μ⟩ = 1 := hV1 _ (fun h ↦ hzν (congrArg LatticeLink.site h).symm)
      (fun h ↦ hμν' (congrArg LatticeLink.dir h))
    have e2 : V ⟨z + Pi.single μ 1, ν⟩ = 1 := hV1 _ (fun h ↦ hνμ (congrArg LatticeLink.dir h))
      (fun h ↦ hzμ (congrArg LatticeLink.site h))
    simp only [plaquetteHolonomy, squareHolonomy]
    rw [e1, e2, hVw, hVw']
    simp
  -- every plaquette whose four bonds meet `Ω₀` has holonomy `1`
  have hflat : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N 0)) ι,
      (∀ b ∈ p.links (Pi.single · 1), b.site ∈ Ω 0 ∨ b.site + Pi.single b.dir 1 ∈ Ω 0) →
      plaquetteHolonomy (Pi.single · 1) V p = 1 := by
    rintro ⟨s, d1, d2, h12⟩ hmeet
    have hm1 : s ∈ Ω 0 ∨ s + Pi.single d1 1 ∈ Ω 0 :=
      hmeet ⟨s, d1⟩ (LatticePlaquette.mem_links.2 (Or.inl rfl))
    have hm2 : s + Pi.single d1 1 ∈ Ω 0 ∨ s + Pi.single d1 1 + Pi.single d2 1 ∈ Ω 0 :=
      hmeet ⟨s + Pi.single d1 1, d2⟩ (LatticePlaquette.mem_links.2 (Or.inr (Or.inl rfl)))
    have hm3 : s + Pi.single d2 1 ∈ Ω 0 ∨ s + Pi.single d2 1 + Pi.single d1 1 ∈ Ω 0 :=
      hmeet ⟨s + Pi.single d2 1, d1⟩
        (LatticePlaquette.mem_links.2 (Or.inr (Or.inr (Or.inl rfl))))
    have hm4 : s ∈ Ω 0 ∨ s + Pi.single d2 1 ∈ Ω 0 :=
      hmeet ⟨s, d2⟩ (LatticePlaquette.mem_links.2 (Or.inr (Or.inr (Or.inr rfl))))
    by_cases hP : s = z ∧ d1 = μ ∧ d2 = ν
    · have e : (⟨s, d1, d2, h12⟩ : LatticePlaquette (ι → ZMod (towerSize L N 0)) ι) =
          ⟨z, μ, ν, hμν⟩ := by
        obtain ⟨rfl, rfl, rfl⟩ := hP
        rfl
      rw [e]
      exact hP₀
    refine (plaquetteHolonomy_congr_of_links (V' := fun _ ↦ 1) fun b hb ↦
      hV1 b (fun h ↦ hP ?_) (fun h ↦ hP ?_)).trans (by simp [plaquetteHolonomy, squareHolonomy])
    · -- `b` is the link `A → y`
      rcases LatticePlaquette.mem_links.1 hb with rfl | rfl | rfl | rfl
      · obtain ⟨hs, hd⟩ := LatticeLink.mk.inj h
        replace hs : s = z + Pi.single ν 1 := hs
        replace hd : d1 = μ := hd
        have h12' : μ < d2 := hd ▸ h12
        have hμ2 : μ ≠ d2 := h12'.ne
        exfalso
        rw [hs, hd] at hm2
        have x1 : (z + Pi.single ν 1 + Pi.single μ 1 : ι → ZMod _) μ = c + 1 := by
          rw [hq1, hqn _ _ _ hμν', hz]
        have x2 : (z + Pi.single ν 1 + Pi.single μ 1 : ι → ZMod _) ν = c + 1 := by
          rw [hqn _ _ _ hνμ, hq1, hz]
        have x3 : (z + Pi.single ν 1 + Pi.single μ 1 + Pi.single d2 1 : ι → ZMod _) μ = c + 1 := by
          rw [hqn _ _ _ hμ2, hq1, hqn _ _ _ hμν', hz]
        rcases hm2 with hm | hm
        · exact hn2 _ x1 (Or.inl x2) hm
        · by_cases hνd : ν = d2
          · refine hn2 _ x3 (Or.inr ?_) hm
            rw [← hνd, hq1, hqn _ _ _ hνμ, hq1, hz]
          · refine hn2 _ x3 (Or.inl ?_) hm
            rw [hqn _ _ _ hνd, hqn _ _ _ hνμ, hq1, hz]
      · obtain ⟨hs, hd⟩ := LatticeLink.mk.inj h
        replace hs : s + Pi.single d1 1 = z + Pi.single ν 1 := hs
        replace hd : d2 = μ := hd
        have h1μ : d1 < μ := hd ▸ h12
        have hμ1 : μ ≠ d1 := h1μ.ne'
        have hν1 : ν ≠ d1 := (h1μ.trans hμν).ne'
        exfalso
        obtain rfl : s = z + Pi.single ν 1 - Pi.single d1 1 := eq_sub_of_add_eq hs
        rw [hd] at hm3
        have y1 : (z + Pi.single ν 1 - Pi.single d1 1 + Pi.single μ 1 : ι → ZMod _) μ = c + 1 := by
          rw [hq1, hsn _ _ _ hμ1, hqn _ _ _ hμν', hz]
        have y2 : (z + Pi.single ν 1 - Pi.single d1 1 + Pi.single μ 1 : ι → ZMod _) ν = c + 1 := by
          rw [hqn _ _ _ hνμ, hsn _ _ _ hν1, hq1, hz]
        have y3 : (z + Pi.single ν 1 - Pi.single d1 1 + Pi.single μ 1 + Pi.single d1 1 :
            ι → ZMod _) μ = c + 1 := by
          rw [hqn _ _ _ hμ1, hq1, hsn _ _ _ hμ1, hqn _ _ _ hμν', hz]
        have y4 : (z + Pi.single ν 1 - Pi.single d1 1 + Pi.single μ 1 + Pi.single d1 1 :
            ι → ZMod _) ν = c + 1 := by
          rw [hqn _ _ _ hν1, hqn _ _ _ hνμ, hsn _ _ _ hν1, hq1, hz]
        rcases hm3 with hm | hm
        · exact hn2 _ y1 (Or.inl y2) hm
        · exact hn2 _ y3 (Or.inl y4) hm
      · obtain ⟨hs, hd⟩ := LatticeLink.mk.inj h
        replace hs : s + Pi.single d2 1 = z + Pi.single ν 1 := hs
        replace hd : d1 = μ := hd
        have h2μ : μ < d2 := hd ▸ h12
        by_cases hνd : d2 = ν
        · rw [hνd] at hs
          exact ⟨add_right_cancel hs, hd, hνd⟩
        exfalso
        have hμ2 : μ ≠ d2 := h2μ.ne
        have hν2 : ν ≠ d2 := fun h ↦ hνd h.symm
        obtain rfl : s = z + Pi.single ν 1 - Pi.single d2 1 := eq_sub_of_add_eq hs
        rw [hd] at hm2
        have y1 : (z + Pi.single ν 1 - Pi.single d2 1 + Pi.single μ 1 : ι → ZMod _) μ = c + 1 := by
          rw [hq1, hsn _ _ _ hμ2, hqn _ _ _ hμν', hz]
        have y2 : (z + Pi.single ν 1 - Pi.single d2 1 + Pi.single μ 1 : ι → ZMod _) ν = c + 1 := by
          rw [hqn _ _ _ hνμ, hsn _ _ _ hν2, hq1, hz]
        have y3 : (z + Pi.single ν 1 - Pi.single d2 1 + Pi.single μ 1 + Pi.single d2 1 :
            ι → ZMod _) μ = c + 1 := by
          rw [hqn _ _ _ hμ2, hq1, hsn _ _ _ hμ2, hqn _ _ _ hμν', hz]
        have y4 : (z + Pi.single ν 1 - Pi.single d2 1 + Pi.single μ 1 + Pi.single d2 1 :
            ι → ZMod _) ν = c + 1 := by
          rw [hqn _ _ _ hν2, hqn _ _ _ hνμ, hsn _ _ _ hν2, hq1, hz]
        rcases hm2 with hm | hm
        · exact hn2 _ y1 (Or.inl y2) hm
        · exact hn2 _ y3 (Or.inl y4) hm
      · obtain ⟨hs, hd⟩ := LatticeLink.mk.inj h
        replace hs : s = z + Pi.single ν 1 := hs
        replace hd : d2 = μ := hd
        have h1μ : d1 < μ := hd ▸ h12
        have hμ1 : μ ≠ d1 := h1μ.ne'
        have hν1 : ν ≠ d1 := (h1μ.trans hμν).ne'
        exfalso
        rw [hs, hd] at hm3
        have x1 : (z + Pi.single ν 1 + Pi.single μ 1 : ι → ZMod _) μ = c + 1 := by
          rw [hq1, hqn _ _ _ hμν', hz]
        have x2 : (z + Pi.single ν 1 + Pi.single μ 1 : ι → ZMod _) ν = c + 1 := by
          rw [hqn _ _ _ hνμ, hq1, hz]
        have x3 : (z + Pi.single ν 1 + Pi.single μ 1 + Pi.single d1 1 : ι → ZMod _) μ = c + 1 := by
          rw [hqn _ _ _ hμ1, hq1, hqn _ _ _ hμν', hz]
        have x4 : (z + Pi.single ν 1 + Pi.single μ 1 + Pi.single d1 1 : ι → ZMod _) ν = c + 1 := by
          rw [hqn _ _ _ hν1, hqn _ _ _ hνμ, hq1, hz]
        rcases hm3 with hm | hm
        · exact hn2 _ x1 (Or.inl x2) hm
        · exact hn2 _ x3 (Or.inl x4) hm
    · -- `b` is the link `z → A`
      rcases LatticePlaquette.mem_links.1 hb with rfl | rfl | rfl | rfl
      · obtain ⟨hs, hd⟩ := LatticeLink.mk.inj h
        replace hs : s = z := hs
        replace hd : d1 = ν := hd
        have h2ν : ν < d2 := hd ▸ h12
        have hμ2 : μ ≠ d2 := (hμν.trans h2ν).ne
        have hν2 : ν ≠ d2 := h2ν.ne
        exfalso
        rw [hs] at hm4
        have w1 : (z + Pi.single d2 1 : ι → ZMod _) μ = c := by
          rw [hqn _ _ _ hμ2, hz]
        have w2 : (z + Pi.single d2 1 : ι → ZMod _) ν = c := by
          rw [hqn _ _ _ hν2, hz]
        rcases hm4 with hm | hm
        · exact hn1 _ (Or.inl (hz μ)) (hz ν) hm
        · exact hn1 _ (Or.inl w1) w2 hm
      · obtain ⟨hs, hd⟩ := LatticeLink.mk.inj h
        replace hs : s + Pi.single d1 1 = z := hs
        replace hd : d2 = ν := hd
        have h1ν : d1 < ν := hd ▸ h12
        have hν1 : ν ≠ d1 := h1ν.ne'
        exfalso
        obtain rfl : s = z - Pi.single d1 1 := eq_sub_of_add_eq hs
        have w2 : (z - Pi.single d1 1 : ι → ZMod _) ν = c := by
          rw [hsn _ _ _ hν1, hz]
        rcases hm1 with hm | hm
        · by_cases hμd : μ = d1
          · refine hn1 _ (Or.inr ?_) w2 hm
            rw [hμd, hs1, hz]
          · refine hn1 _ (Or.inl ?_) w2 hm
            rw [hsn _ _ _ hμd, hz]
        · rw [sub_add_cancel] at hm
          exact hn1 _ (Or.inl (hz μ)) (hz ν) hm
      · obtain ⟨hs, hd⟩ := LatticeLink.mk.inj h
        replace hs : s + Pi.single d2 1 = z := hs
        replace hd : d1 = ν := hd
        have h2ν : ν < d2 := hd ▸ h12
        have hμ2 : μ ≠ d2 := (hμν.trans h2ν).ne
        have hν2 : ν ≠ d2 := h2ν.ne
        exfalso
        obtain rfl : s = z - Pi.single d2 1 := eq_sub_of_add_eq hs
        have w1 : (z - Pi.single d2 1 : ι → ZMod _) μ = c := by
          rw [hsn _ _ _ hμ2, hz]
        have w2 : (z - Pi.single d2 1 : ι → ZMod _) ν = c := by
          rw [hsn _ _ _ hν2, hz]
        rcases hm4 with hm | hm
        · exact hn1 _ (Or.inl w1) w2 hm
        · rw [sub_add_cancel] at hm
          exact hn1 _ (Or.inl (hz μ)) (hz ν) hm
      · obtain ⟨hs, hd⟩ := LatticeLink.mk.inj h
        replace hs : s = z := hs
        replace hd : d2 = ν := hd
        have h1ν : d1 < ν := hd ▸ h12
        have hν1 : ν ≠ d1 := h1ν.ne'
        by_cases hμd : d1 = μ
        · exact ⟨hs, hμd, hd⟩
        exfalso
        have hμ1 : μ ≠ d1 := fun h ↦ hμd h.symm
        rw [hs] at hm1
        have w1 : (z + Pi.single d1 1 : ι → ZMod _) μ = c := by
          rw [hqn _ _ _ hμ1, hz]
        have w2 : (z + Pi.single d1 1 : ι → ZMod _) ν = c := by
          rw [hqn _ _ _ hν1, hz]
        rcases hm1 with hm | hm
        · exact hn1 _ (Or.inl (hz μ)) (hz ν) hm
        · exact hn1 _ (Or.inl w1) w2 hm
  refine ⟨Ω, hseq, hΩe, fun h ↦ hn1 z (Or.inl (hz μ)) (hz ν) (by rw [h]; exact mem_univ z), V,
    fun ε₁ hε₁ i p hpi hdef ↦ ?_, fun S ε εl hε U hU hUm ↦ ?_⟩
  · obtain rfl : i = Fin.last 0 := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
    have hall : ∀ b ∈ p.links (Pi.single · 1), b ∈ retainedBonds L N 0 Ω (Fin.last 0) :=
      hdef.resolve_left (by simp)
    rw [mixedHolonomyOf_mixedData_last_of_forall_mem (K := 0) hall,
      hflat p fun b hb ↦ meets_of_mem_retainedBonds_last (hall b hb)]
    simpa using hε₁
  · have hUV : ∀ (b : LatticeLink (ι → ZMod (towerSize L N 0)) ι)
        (hb : b ∈ retainedBonds L N 0 Ω (Fin.last 0)), U b = V b := fun b hb ↦ by
      have h := congrFun (congrFun hU (Fin.last 0)) ⟨b, hb⟩
      exact (finestAverage_self_apply_of_map U b A).symm.trans
        (h.trans (finestAverage_self_apply_of_map V b A))
    have hA : z + Pi.single ν 1 ∈ Ω 0 := by
      refine hmA _ ?_ ?_
      · rw [hqn _ _ _ hμν', hz]
      · rw [hq1, hz]
    have hAκ : z + Pi.single ν 1 + Pi.single κ 1 ∈ Ω 0 := by
      refine hmA _ ?_ ?_
      · rw [hqn _ _ _ hμκ', hqn _ _ _ hμν', hz]
      · rw [hqn _ _ _ hνκ', hq1, hz]
    have hB : z + Pi.single μ 1 ∈ Ω 0 := by
      refine hmB _ ?_ ?_
      · rw [hq1, hz]
      · rw [hqn _ _ _ hνμ, hz]
    have hBκ : z + Pi.single μ 1 + Pi.single κ 1 ∈ Ω 0 := by
      refine hmB _ ?_ ?_
      · rw [hqn _ _ _ hμκ', hq1, hz]
      · rw [hqn _ _ _ hνκ', hqn _ _ _ hνμ, hz]
    have hp1 : IsMixedPlaquette Ω (Fin.last 0) ⟨z + Pi.single ν 1, μ, κ, hμκ⟩ := by
      unfold IsMixedPlaquette
      exact ⟨Or.inl (Finset.mem_image.2 ⟨_, hA, towerIndex_self _⟩), Or.inl rfl⟩
    have hp2 : IsMixedPlaquette Ω (Fin.last 0) ⟨z + Pi.single μ 1, ν, κ, hνκ⟩ := by
      unfold IsMixedPlaquette
      exact ⟨Or.inl (Finset.mem_image.2 ⟨_, hB, towerIndex_self _⟩), Or.inl rfl⟩
    have hret : ∀ (p : LatticePlaquette (ι → ZMod (towerSize L N 0)) ι),
        IsMixedPlaquette Ω (Fin.last 0) p → ∀ b ∈ p.links (Pi.single · 1), b.site ∈ Ω 0 →
          U b = V b := fun p hp b hb hs ↦
      hUV b (mem_retainedBonds_of_isMixedPlaquette_of_mem_image hseq (Fin.val_last 0) hp hb
        (Or.inl (Finset.mem_image.2 ⟨_, hs, towerIndex_self _⟩)))
    have hsite : ∀ x : ι → ZMod (towerSize L N 0), x + Pi.single κ 1 ≠ x := fun x ↦ hself x κ
    have u1 : U ⟨z + Pi.single ν 1, μ⟩ = w :=
      (hret _ hp1 _ (LatticePlaquette.mem_links.2 (Or.inl rfl)) hA).trans hVw
    have u2 : U ⟨z + Pi.single ν 1 + Pi.single κ 1, μ⟩ = 1 :=
      (hret _ hp1 _ (LatticePlaquette.mem_links.2 (Or.inr (Or.inr (Or.inl rfl)))) hAκ).trans (hV1 _
        (fun h ↦ hsite _ (congrArg LatticeLink.site h)) (fun h ↦ hμν' (congrArg LatticeLink.dir h)))
    have u3 : U ⟨z + Pi.single ν 1, κ⟩ = 1 :=
      (hret _ hp1 _ (LatticePlaquette.mem_links.2 (Or.inr (Or.inr (Or.inr rfl)))) hA).trans (hV1 _
        (fun h ↦ hκμ (congrArg LatticeLink.dir h)) (fun h ↦ hκν (congrArg LatticeLink.dir h)))
    have u4 : U ⟨z + Pi.single μ 1, ν⟩ = 1 :=
      (hret _ hp2 _ (LatticePlaquette.mem_links.2 (Or.inl rfl)) hB).trans (hV1 _
        (fun h ↦ hνμ (congrArg LatticeLink.dir h)) (fun h ↦ hzμ (congrArg LatticeLink.site h)))
    have u5 : U ⟨z + Pi.single μ 1 + Pi.single κ 1, ν⟩ = 1 := by
      refine (hret _ hp2 _ (LatticePlaquette.mem_links.2 (Or.inr (Or.inr (Or.inl rfl)))) hBκ).trans
        (hV1 _
        (fun h ↦ hνμ (congrArg LatticeLink.dir h)) (fun h ↦ ?_))
      have h' : (z + Pi.single μ 1 + Pi.single κ 1 : ι → ZMod _) μ = z μ :=
        congrFun (congrArg LatticeLink.site h) μ
      rw [hqn _ _ _ hμκ', hq1, hz] at h'
      exact one_ne_zero (add_left_cancel (h'.trans (add_zero c).symm))
    have u6 : U ⟨z + Pi.single μ 1, κ⟩ = 1 :=
      (hret _ hp2 _ (LatticePlaquette.mem_links.2 (Or.inr (Or.inr (Or.inr rfl)))) hB).trans (hV1 _
        (fun h ↦ hκμ (congrArg LatticeLink.dir h)) (fun h ↦ hκν (congrArg LatticeLink.dir h)))
    have hg : z + Pi.single ν 1 + Pi.single μ 1 = z + Pi.single μ 1 + Pi.single ν 1 :=
      add_right_comm _ _ _
    have hlay : ∀ q : LatticePlaquette (ι → ZMod (towerSize L N 0)) ι,
        plaquetteLayer (Pi.single · 1) 0 Ω q = 0 := fun q ↦ by
      unfold plaquetteLayer Multiscale.layer
      simp only [Nat.findGreatest_zero, max_self]
    have hsp : levelSpacing L 0 = 1 := by simp [levelSpacing]
    have hmap : ∀ q : LatticePlaquette (ι → ZMod (towerSize L N 0)) ι,
        plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) q =
          Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1) U q) :=
      fun q ↦ by
        simp only [toUnitaryLevelField, plaquetteHolonomy, squareHolonomy, map_mul, map_inv]
    have h1 := hUm.1 ⟨z + Pi.single ν 1, μ, κ, hμκ⟩ (Or.inl hA)
    have h2 := hUm.1 ⟨z + Pi.single μ 1, ν, κ, hνκ⟩ (Or.inl hB)
    rw [hlay, hsp, one_pow, mul_one, hmap, Matrix.specialUnitaryGroup.coe_toUnitary] at h1 h2
    simp only [plaquetteHolonomy, squareHolonomy] at h1 h2
    rw [u1, u2, u3, hg] at h1
    rw [u4, u5, u6] at h2
    simp only [inv_one, mul_one, one_mul] at h1 h2
    have hn : ‖(w : Matrix n n ℂ) * ((U ⟨z + Pi.single μ 1 + Pi.single ν 1, κ⟩ :
        Matrix.specialUnitaryGroup n ℂ) - 1 : Matrix n n ℂ)‖ =
        ‖((U ⟨z + Pi.single μ 1 + Pi.single ν 1, κ⟩ : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ := by
      have h := CStarRing.norm_coe_unitary_mul (Matrix.specialUnitaryGroup.toUnitary w)
        (((U ⟨z + Pi.single μ 1 + Pi.single ν 1, κ⟩ : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1)
      rwa [Matrix.specialUnitaryGroup.coe_toUnitary] at h
    have key : (w : Matrix n n ℂ) - 1 =
        ((w * U ⟨z + Pi.single μ 1 + Pi.single ν 1, κ⟩ : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1 - (w : Matrix n n ℂ) *
            ((U ⟨z + Pi.single μ 1 + Pi.single ν 1, κ⟩ : Matrix.specialUnitaryGroup n ℂ) - 1 :
              Matrix n n ℂ) := by
      rw [Submonoid.coe_mul]
      noncomm_ring
    have htri := norm_sub_le
      (((w * U ⟨z + Pi.single μ 1 + Pi.single ν 1, κ⟩ : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1)
      ((w : Matrix n n ℂ) *
        ((U ⟨z + Pi.single μ 1 + Pi.single ν 1, κ⟩ : Matrix.specialUnitaryGroup n ℂ) - 1 :
          Matrix n n ℂ))
    rw [← key, hn] at htri
    linarith

/-- **Example X at the objects of the leaf** (`exists_minimalOrbit_and_unique_criticalOrbit`
at `K = k = 0`: the data `mixedData` with their default maps, the double-contour average (0.4);
the truncated sequence `truncatedDomains Ω 0`; the class of its conclusion,
`domainRegularSet … (plaquetteDivergence …) L (fun _ ↦ B₃ ε₁) (fun _ ↦ B₃ ε₁) … 0 (Ω 0)` read
on `toUnitaryLevelField`). For `w ≠ 1` in `SU(n)` (so `card n ≥ 2`) and three directions: on the
two-column domain of `exists_edge_mixedCurvatureSmallOnDefinedOf_notMem_domainRegularSet` the
data of `V` satisfy the bond-form premise `MixedCurvatureSmallOnDefinedOf` at every `ε₁ > 0`, and
for all `B₃`, `ε₁` with `2 B₃ ε₁ ≤ ‖w - 1‖` (a non-empty range of `ε₁ > 0` for every `B₃ > 0`)
no field with these data lies in the leaf's class. The premise-only swap of the leaf is therefore
false: it would give such a field (a minimal configuration in that class). -/
theorem exists_edge_mixedCurvatureSmallOnDefinedOf_notMem_leafClass {μ ν κ : ι} (hμν : μ < ν)
    (hνκ : ν < κ) {Mc : ℕ} (hMc : 1 ≤ Mc) (hN : 3 * Mc + 1 ≤ N) (ϱ : ℝ)
    (w : Matrix.specialUnitaryGroup n ℂ) (hw : w ≠ 1) :
    0 < ‖(w : Matrix n n ℂ) - 1‖ ∧
    ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 0)), IsDomainSequence L N 0 Mc ϱ Ω ∧
      Ω 0 ≠ univ ∧ ∃ V : LevelField ι n L N 0,
        (∀ ε₁ : ℝ, 0 < ε₁ → MixedCurvatureSmallOnDefinedOf (truncatedDomains Ω 0) ε₁
          (fun i b ↦ mixedData (truncatedDomains Ω 0) V i b)
          (fun j (W : LevelField ι n L N (j + 1)) ↦
            torusSpecialUnitaryBlockAverageMap L (towerSize L N j) W)) ∧
        ∀ B₃ ε₁ : ℝ, 2 * (B₃ * ε₁) ≤ ‖(w : Matrix n n ℂ) - 1‖ → ∀ U : LevelField ι n L N 0,
          (fun i b ↦ mixedData (truncatedDomains Ω 0) U i b) =
            (fun i b ↦ mixedData (truncatedDomains Ω 0) V i b) →
          U ∉ (domainRegularSet (Pi.single · 1)
            (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
            (fun _ ↦ B₃ * ε₁) (fun _ ↦ B₃ * ε₁) (truncatedDomains Ω 0) 0
            (Ω 0 : Set (ι → ZMod (towerSize L N 0)))).preimage toUnitaryLevelField := by
  refine ⟨norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hw (Subtype.ext h)), ?_⟩
  obtain ⟨Ω, hseq, hΩe, hne, V, hdef, hemp⟩ :=
    exists_edge_mixedCurvatureSmallOnDefinedOf_notMem_domainRegularSet (L := L) hμν hνκ hMc hN ϱ
      (fun j (W : LevelField ι n L N (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N j) W) w
  have htr := truncatedDomains_eq_self_of_forall_eq_empty hΩe 0
  refine ⟨Ω, hseq, hne, V, ?_, fun B₃ ε₁ h U hU ↦ ?_⟩
  · rw [htr]
    exact hdef
  · rw [htr] at hU ⊢
    exact hemp (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) (fun _ ↦ B₃ * ε₁)
      (fun _ ↦ B₃ * ε₁) h U hU

end LatticeGauge.LargeField
