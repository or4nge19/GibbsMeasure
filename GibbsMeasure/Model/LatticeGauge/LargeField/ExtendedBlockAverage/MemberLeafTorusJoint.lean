/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLeafTorus
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelLineDefectWitnessSpecialUnitary

/-!
# A joint example of the leaf form of the walk expansion, and the order of the cube sides

The leaf forms of the block-spin frame theorems on the torus `(ℤ/2L^p)⁴` of
`exists_isBalabanRepresentation_ofAt` (`MemberLeafTorus.lean`, `MemberLeafTorusBound.lean`,
`MemberLeafTorusSquare.lean`) discharge every guard on the theorems' constants; this file shows
that the remaining hypotheses of one of them hold together at the leaf's data, and why the cube
side is `M = L^m` with `m'₁ ≤ m ≤ m'`:

* `eventuallyChosenAt_m₁'_add_seven_le_r₁'_le_m'`: the order facts `m'₁ ≥ 1`, `r'₁ ≥ m'₁ + 7`,
  `m' ≥ r'₁`, `εᵥ > 0`;
* `eventuallyChosenAt_not_thirteen_mul_pow_m'_lt_pow_r₁'`: at `M = L^{m'}` the hypothesis
  `13 d M L < ϱ` fails at the leaf's separation `ϱ = L^{r'₁}`;
* `isDomainSequence_univ_cube_empty`: a domain sequence with `Ω₁` a cube (nonempty, proper);
* the `example`: all hypotheses of the leaf form of GWCover:632 together at `M = M₁ = L^{m'₁}`,
  `ϱ = L^{r'₁}`, on a curved `SU(N)`-field (ruling 452).
-/

@[expose] public section

open Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField Multiscale

/-- **The order of the large cubes, the separation and the cubes of the domains**: far enough
along the order of choice with the class constant, `L ≥ 1`, `m'₁ ≥ 1`, `r'₁ ≥ m'₁ + 7`,
`m' ≥ r'₁` and `εᵥ > 0` (`m'₁`, `r'₁`, `m'` are chosen upward in this order, `εᵥ` small and
positive between `r'₁` and `m'`; `EventuallyChosenAt`). -/
theorem eventuallyChosenAt_m₁'_add_seven_le_r₁'_le_m' :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦
      1 ≤ L ∧ 1 ≤ 𝔭.m₁' ∧ 𝔭.m₁' + 7 ≤ 𝔭.r₁' ∧ 𝔭.r₁' ≤ 𝔭.m' ∧ 0 < εᵥ := by
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [eventually_ge_atTop 1] with L hL _
  iterate 3 refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [eventually_ge_atTop 1] with m₁ hm₁
  filter_upwards [eventually_ge_atTop (m₁ + 7)] with r₁ hr₁
  filter_upwards [self_mem_nhdsWithin] with εᵥ hεᵥ
  filter_upwards [eventually_ge_atTop r₁] with m' hm'
  iterate 9 refine Eventually.of_forall fun _ ↦ ?_
  exact ⟨hL, hm₁, hr₁, hm', hεᵥ⟩

/-- **At the cube side `M = L^{m'}` the separation hypothesis of the block-spin theorems fails at
the leaf's separation**: far enough along the order of choice, `13 d L^{m'} L ≥ L^{r'₁}` (`d = 4`),
so `13 d M L < ϱ` is false at `M = L^{m'}`, `ϱ = R₁ = L^{r'₁}` (the separation of the maximal
domain sequences of the tower condition (iv), `analyticityDomainsOfAt`): `r'₁` is chosen before
`m'`. The frame theorems are therefore stated on the leaf's torus at `M = L^m` with
`m'₁ ≤ m ≤ m'` (`MemberLeafTorus.lean`), where `M₁ = L^{m'₁}` meets it (the joint `example`
below). -/
theorem eventuallyChosenAt_not_thirteen_mul_pow_m'_lt_pow_r₁' :
    EventuallyChosenAt fun L 𝔭 _ _ ↦
      ¬ (13 * Fintype.card (Fin 4) * ((L ^ 𝔭.m' : ℕ) : ℝ) * L < ((L ^ 𝔭.r₁' : ℕ) : ℝ)) :=
  eventuallyChosenAt_m₁'_add_seven_le_r₁'_le_m'.mono fun L 𝔭 _ _ h hlt ↦ by
    have h1 : L ^ 𝔭.r₁' ≤ 13 * Fintype.card (Fin 4) * L ^ 𝔭.m' * L :=
      (Nat.pow_le_pow_right h.1 h.2.2.2.1).trans ((Nat.le_mul_of_pos_left _ (by simp)).trans
        (Nat.le_mul_of_pos_right _ h.1))
    have h2 : ((L ^ 𝔭.r₁' : ℕ) : ℝ) ≤ 13 * Fintype.card (Fin 4) * ((L ^ 𝔭.m' : ℕ) : ℝ) * L := by
      exact_mod_cast h1
    linarith

/-- **The whole torus, one cube, then nothing, is a domain sequence** at every separation: `Ω₀`
the torus, `Ω₁` the cube `[0, M L)^ι` of side `M L` at the origin, `Ω_j = ∅` for `j ≥ 2` (each a
union of cubes of side `M L^j`; the separation conditions are vacuous: no site lies outside `Ω₀`
and `Ω₂` is empty). -/
theorem isDomainSequence_univ_cube_empty {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ}
    [NeZero L] [NeZero N] (M : ℕ) (ϱ : ℝ)
    [DecidablePred fun x : ι → ZMod (towerSize L N K) ↦ ∀ μ, (x μ).val / (M * L) = 0] :
    IsDomainSequence L N K M ϱ (fun j ↦ if j = 0 then univ else if j = 1 then
      univ.filter (fun x : ι → ZMod (towerSize L N K) ↦ ∀ μ, (x μ).val / (M * L) = 0) else ∅) where
  antitone j _ := by
    rcases j with _ | j
    · simp
    · simp
  cubes j _ x y hxy hx := by
    rcases j with _ | _ | j
    · simp
    · simp only [zero_add, one_ne_zero, ↓reduceIte, mem_filter, mem_univ, true_and,
        pow_one] at hx hxy ⊢
      intro μ
      rw [← hxy μ]
      exact hx μ
    · simp at hx
  separated j _ x hx y hy := by
    rcases j with _ | j
    · simp at hx
    · simp at hy

/-- **Every hypothesis of the leaf form of the walk expansion at the cubes of the print, jointly,
at the leaf's data, on a curved field** (the JOINT example of ruling 452 for the second `example`
of `MemberLeafTorus.lean`, GWCover:632 =
`IsUniformAveragingFrame.exists_isUnit_and_hasSum_walkProd_coverCutoff` on the torus `(ℤ/2L^p)⁴`
with every guard on the constants discharged): far enough along the order of choice with the class
constant `εᵥ`, for every `N ≥ 2` and `L ≥ 2`, there are data meeting all twenty hypotheses of that
form together, in its order and text (the constants of the theorem enter only through the
discharged conjuncts of its head): the level `k = 1` at `p = volumeFloor L 1 + 1`, the large cubes
`M = M₁ = L^{m'₁}` of the tower condition (iv) (`m = m'₁`), the leaf's separation
`ϱ = R₁ = L^{r'₁}` (`analyticityDomainsOfAt`), `M₀ = 1`, `A = M`, the domain sequence
`isDomainSequence_univ_cube_empty` (`Ω₁` nonempty and proper), the contour choice
`contourFamily`, the axial order `univ.toList`, `ε = εᵥ` and the one-link `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at `κ₀ = εᵥ` on
these domains, whose plaquette at the origin in the plane `(0, 1)` is not `1` (the curved field
of BLOCK-SPIN r37/r38; Codex Stage D's curved minimiser is not on this branch). The hypotheses
whose satisfiability depends on the regime, with the order facts that give them
(`eventuallyChosenAt_m₁'_add_seven_le_r₁'_le_m'`): `13 d M L < ϱ` (`r'₁ ≥ m'₁ + 7`, `L ≥ 2`),
the patch margins `2 r_j ≤ 2 L^p` (`p ≥ 12 + m' ≥ m'₁ + 5`), `M₀ L ∣ M` (`m'₁ ≥ 1`),
`m ≤ m'` (`m'₁ ≤ r'₁ ≤ m'`), `ε ≤ εᵥ` with `ε ≥ 0` (`εᵥ > 0`). -/
example (N : ℕ) (hN : 2 ≤ N) :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (p k m M M₀ A N' : ℕ) (_ : NeZero N') (y ϱ : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p)))
        (F : (Fin 4 → ℤ) → Finset (List (Fin 4 × Bool))) (o : List (Fin 4))
        (U : LevelField (Fin 4) (Fin N) L 2 p) (ε : ℝ),
      (towerSize L 2 (p - k) = N' ∧ M = L ^ m ∧ 𝔭.m₁' ≤ m ∧ m ≤ 𝔭.m' ∧
        𝔭.volumeFloor L y + k ≤ p ∧ IsDomainSequence L 2 p M ϱ Ω ∧ Ω 0 = Finset.univ ∧ 0 < k ∧
        L ^ 𝔭.m₁' ≤ 2 * A ∧ 13 * Fintype.card (Fin 4) * M * L < ϱ ∧ M₀ ∣ N' ∧ M₀ * L ∣ M ∧
        M₀ ∣ A ∧ (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L 2 p) ∧ IsContourChoice F ∧
        o.Nodup ∧ (∀ μ, μ ∈ o) ∧ 0 ≤ ε ∧ ε ≤ εᵥ ∧
        ∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
          ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
            (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L k Ω q.site ^ 2) ∧
      M = L ^ 𝔭.m₁' ∧ ϱ = ((L ^ 𝔭.r₁' : ℕ) : ℝ) ∧ (Ω 1).Nonempty ∧ (∃ x, x ∉ Ω 1) ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 := by
  refine eventuallyChosenAt_m₁'_add_seven_le_r₁'_le_m'.mono fun L 𝔭 εᵥ _ h _ hL ↦ ?_
  obtain ⟨-, hm₁, hr₁, hm', hεᵥ⟩ := h
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  obtain ⟨p, hp⟩ : ∃ p, p = 𝔭.volumeFloor L 1 + 1 := ⟨_, rfl⟩
  have hguard : 𝔭.volumeFloor L 1 + 1 ≤ p := hp.ge
  have h11 := 𝔭.add_le_of_volumeFloor_add_le hguard
  have h2p : 2 ≤ towerSize L 2 p := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p)), Ω = fun j ↦
      if j = 0 then univ else if j = 1 then
        univ.filter (fun x : Fin 4 → ZMod (towerSize L 2 p) ↦ ∀ μ, (x μ).val / (L ^ 𝔭.m₁' * L) = 0)
      else ∅ := ⟨_, rfl⟩
  obtain ⟨U, hU, hne⟩ := Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one
    (n := Fin N) (M := towerSize L 2 p) h2p (show (0 : Fin 4) < 1 by decide) (L := L) (k := 1)
    (by omega) Ω hεᵥ
  have hX : 0 < L ^ 𝔭.m₁' := pow_pos (by omega) _
  have hXL : 0 < L ^ 𝔭.m₁' * L := Nat.mul_pos hX (by omega)
  have hle : L ^ 𝔭.m₁' ≤ L ^ 𝔭.m₁' * L := Nat.le_mul_of_pos_right _ (by omega)
  have h16 : 16 ≤ L ^ 4 :=
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ L ^ 4 := Nat.pow_le_pow_left hL 4
  have h64 : 64 ≤ L ^ 6 :=
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ L ^ 6 := Nat.pow_le_pow_left hL 6
  have hpow4 : L ^ 𝔭.m₁' * L * L ^ 4 ≤ L ^ p := by
    rw [← pow_succ, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hpow6 : L ^ 𝔭.m₁' * L * L ^ 6 ≤ L ^ 𝔭.r₁' := by
    rw [← pow_succ, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h16' : 16 * (L ^ 𝔭.m₁' * L) ≤ L ^ 𝔭.m₁' * L * L ^ 4 := by
    rw [mul_comm 16]
    exact Nat.mul_le_mul_left _ h16
  have h64' : 64 * (L ^ 𝔭.m₁' * L) ≤ L ^ 𝔭.m₁' * L * L ^ 6 := by
    rw [mul_comm 64]
    exact Nat.mul_le_mul_left _ h64
  have hpatch : ∀ j ≤ 1, 2 * patchRadius L (L ^ 𝔭.m₁') (L ^ 𝔭.m₁') j 0 ≤ towerSize L 2 p := by
    intro j hj
    rw [towerSize_eq]
    have hp0 : patchRadius L (L ^ 𝔭.m₁') (L ^ 𝔭.m₁') 0 0 = 5 * L ^ 𝔭.m₁' := by
      simp [patchRadius]
    have hp1 : patchRadius L (L ^ 𝔭.m₁') (L ^ 𝔭.m₁') 1 0 =
        5 * (L ^ 𝔭.m₁' * L) + 2 * L ^ 𝔭.m₁' := by
      simp [patchRadius]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
    · rw [hp0]
      omega
    · rw [hp1]
      omega
  have h13 : 13 * Fintype.card (Fin 4) * L ^ 𝔭.m₁' * L < L ^ 𝔭.r₁' := by
    have e : 13 * Fintype.card (Fin 4) * L ^ 𝔭.m₁' * L = 52 * (L ^ 𝔭.m₁' * L) := by
      rw [Fintype.card_fin]
      ring
    rw [e]
    omega
  have h13R : 13 * Fintype.card (Fin 4) * ((L ^ 𝔭.m₁' : ℕ) : ℝ) * L < ((L ^ 𝔭.r₁' : ℕ) : ℝ) := by
    exact_mod_cast h13
  have hlt : L ^ 𝔭.m₁' * L < towerSize L 2 p := by
    rw [towerSize_eq]
    omega
  have hΩds : IsDomainSequence L 2 p (L ^ 𝔭.m₁') ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω := by
    rw [hΩ]
    exact isDomainSequence_univ_cube_empty (ι := Fin 4) (L := L) (N := 2) (K := p) _ _
  have hΩ0 : Ω 0 = univ := by
    rw [hΩ]
    simp
  have hΩ1 : (Ω 1).Nonempty := by
    refine ⟨0, ?_⟩
    rw [hΩ]
    simp only [one_ne_zero, ↓reduceIte, mem_filter, mem_univ, true_and]
    intro μ
    rw [Pi.zero_apply, ZMod.val_zero, Nat.zero_div]
  have hΩ1' : ∃ x, x ∉ Ω 1 := by
    refine ⟨fun _ ↦ ((L ^ 𝔭.m₁' * L : ℕ) : ZMod (towerSize L 2 p)), ?_⟩
    simp only [hΩ, one_ne_zero, ↓reduceIte, mem_filter, mem_univ, true_and, not_forall]
    refine ⟨0, ?_⟩
    rw [ZMod.val_cast_of_lt hlt, Nat.div_self hXL]
    exact one_ne_zero
  have hML : 1 * L ∣ L ^ 𝔭.m₁' := by
    rw [one_mul]
    exact dvd_pow_self L (by omega)
  exact ⟨p, 1, 𝔭.m₁', L ^ 𝔭.m₁', 1, L ^ 𝔭.m₁', towerSize L 2 (p - 1), inferInstance, 1,
    ((L ^ 𝔭.r₁' : ℕ) : ℝ), Ω, contourFamily, Finset.univ.toList, U, εᵥ,
    ⟨rfl, rfl, le_rfl, by omega, hguard, hΩds, hΩ0, one_pos, by omega, h13R, one_dvd _, hML,
      one_dvd _, hpatch, isContourChoice_contourFamily, Finset.nodup_toList _,
      fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ), hεᵥ.le, le_rfl, hU⟩,
    rfl, rfl, hΩ1, hΩ1', hne⟩

end LatticeGauge

/-- info:
'LatticeGauge.eventuallyChosenAt_m₁'_add_seven_le_r₁'_le_m''
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_m₁'_add_seven_le_r₁'_le_m'

/-- info:
'LatticeGauge.eventuallyChosenAt_not_thirteen_mul_pow_m'_lt_pow_r₁''
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_not_thirteen_mul_pow_m'_lt_pow_r₁'

/-- info:
'LatticeGauge.isDomainSequence_univ_cube_empty'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.isDomainSequence_univ_cube_empty
