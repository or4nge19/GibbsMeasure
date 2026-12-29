/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ScalarPlaquette
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelLineDefectWitnessSpecialUnitary
public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverFlat

/-!
# Nonflat critical points over the identity datum

One scalar link at the origin misses every straight coarse link. Lift this
field to any finer level by the face-constant extension. Its action is positive
and stationary, although the same mixed fibre contains the identity.
-/

@[expose] public section

open Finset Matrix Matrix.specialUnitaryGroup
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]
local notation "SU" => specialUnitaryGroup n ℂ
local notation "𝔸" => Matrix n n ℂ

/-- A scalar defect at the origin is invisible at the next level. -/
theorem torusSpecialUnitaryBlockAverageMap_ite_zero_of_scalar
    (hL : 2 ≤ L) {μ ν : ι} (hμν : μ ≠ ν) {g : SU} {z : ℂ} (hg : (g : 𝔸) = z • 1) :
    torusSpecialUnitaryBlockAverageMap L N (fun l ↦ if l = ⟨0, μ⟩ then g else 1) = 1 := by
  let U := fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ if l = ⟨0, μ⟩ then g else 1
  have hs (l) : ∃ w : ℂ, (U l : 𝔸) = w • 1 := by
    unfold U
    split
    · exact ⟨z, hg⟩
    · exact ⟨1, by simp⟩
  have h (x : ι → ZMod (L * N)) (i : ι) (m : ℕ) (hx : i = μ → x ν ≠ 0) :
      pathHolonomy (Pi.single · 1) U x (List.replicate m (i, true)) = 1 := by
    induction m generalizing x with
    | zero => rfl
    | succ m ih =>
      have he : (⟨x, i⟩ : LatticeLink _ ι) ≠ ⟨0, μ⟩ := fun e ↦
        hx (congrArg LatticeLink.dir e) (congrFun (congrArg LatticeLink.site e) ν)
      have ht : i = μ → (x + Pi.single i 1 : ι → ZMod (L * N)) ν ≠ 0 := by
        rintro rfl
        simpa [Pi.single_eq_of_ne hμν.symm] using hx rfl
      rw [List.replicate_succ, pathHolonomy_cons]
      change U ⟨x, i⟩ * pathHolonomy _ U (x + Pi.single i 1) _ = _
      rw [ih _ ht, mul_one]
      exact ite_eq_right he
  funext c
  rw [torusSpecialUnitaryBlockAverageMap_of_scalar hs]
  apply h
  intro _ he
  have hv := val_torusBlockCenter (L := L) c.site ν
  rw [he, ZMod.val_zero] at hv
  omega

namespace LargeField

variable {K : ℕ}
local notation "X" => ι → ZMod (towerSize L N K)
local notation "Ωₜ" => truncatedDomains (fun _ ↦ (univ : Finset (X))) K
local notation "𝓡" => (fun a : ℝ ↦ Set.preimage
  (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := K))
  (domainRegularSet (Pi.single · 1) (plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1)
    L (fun _ ↦ a) (fun _ ↦ a) (fun _ ↦ univ) K Set.univ))
local notation "S" => domainWilsonAction (ι := ι) (n := n) (L := L) (N := N) (m := K) Set.univ
local notation "J" => (fun (W : LevelField ι n L N K) l ↦ (W l : 𝔸))

/-- The block lift of a one-link field lies in the strict class whenever
the two bounds at the finest spacing pay for its defect. -/
theorem gaugeBlockLift_ite_mem_domainRegularSet {m : ℕ} (hm : m ≤ K)
    (l : LatticeLink (ι → ZMod (towerSize L N m)) ι) (g : SU) {a δ : ℝ}
    (hg : ‖(g : 𝔸) - 1‖ ≤ δ) (hp : 4 * δ < a * levelSpacing L K ^ 2)
    (hl : (Fintype.card ι : ℝ) * (2 * (4 * δ)) < a * levelSpacing L K ^ 3) :
    gaugeBlockLift L N K m (fun b ↦ if b = l then g else 1) ∈ 𝓡 a := by
  let V : LevelField ι n L N m := fun b ↦ if b = l then g else 1
  let W := toUnitaryLevelField (gaugeBlockLift L N K m V)
  have hh (p) : ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary 𝔸) : 𝔸) - 1‖ ≤ 4 * δ := by
    refine (norm_plaquetteHolonomy_gaugeBlockLift_sub_one_le hm V p).trans ?_
    rw [plaquetteHolonomy_toUnitaryLevelField]
    have bound := norm_plaquetteHolonomy_ite_sub_one_le (B := 𝔸) toUnitary
      (Pi.single · 1) l g ⟨towerIndex L N K m p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩
    exact bound.trans (mul_le_mul_of_nonneg_left hg (by norm_num))
  constructor
  · intro p _
    rw [plaquetteLayer_univ]
    exact (hh p).trans_lt hp
  · intro b _
    rw [linkLayer_univ]
    have hδ := (norm_nonneg _).trans hg
    exact (norm_plaquetteDivergence_le_of_meets (δ := 4 * δ) (Pi.single · 1)
      (by positivity) W b (fun p _ _ ↦ hh p)).trans_lt hl

/-- A nontrivial scalar colour at level one gives a positive-action
critical point in the identity fibre at every positive depth. -/
theorem exists_isCriticalConfiguration_mixedData_one_of_scalar
    (hL : 2 ≤ L) (hK : 1 ≤ K) {μ ν : ι} (hμν : μ < ν) {g : SU} {z : ℂ}
    (hz : (g : 𝔸) = z • 1) (hg : g ≠ 1) {a δ : ℝ} (hd : ‖(g : 𝔸) - 1‖ ≤ δ)
    (hp : 4 * δ < a * levelSpacing L K ^ 2)
    (hl : (Fintype.card ι : ℝ) * (2 * (4 * δ)) < a * levelSpacing L K ^ 3) :
    ∃ U : LevelField ι n L N K, 0 < S U ∧
      IsCriticalConfiguration J S (mixedData Ωₜ) (𝓡 a) (mixedData Ωₜ 1) U ∧
      IsCriticalConfiguration J S (fun _ ↦ ()) Set.univ () U := by
  let V : LevelField ι n L N 1 := fun b ↦ if b = ⟨0, μ⟩ then g else 1
  let U := gaugeBlockLift L N K 1 V
  have hN : 2 ≤ towerSize L N 1 := hL.trans (Nat.le_mul_of_pos_right _ (NeZero.pos _))
  have h1 : finestAverage L N 1 U = V := finestAverage_gaugeBlockLift_self hK hN V
  have h0 : finestAverage L N 0 U = 1 := by
    rw [finestAverage_succ hK U, h1]
    exact torusSpecialUnitaryBlockAverageMap_ite_zero_of_scalar hL hμν.ne hz
  have he : mixedData Ωₜ U = mixedData Ωₜ (1 : LevelField ι n L N K) := by
    refine (mixedData_truncatedDomains_univ (Nat.zero_le K) U).trans (Eq.trans ?_
      (mixedData_truncatedDomains_univ (Nat.zero_le K) (1 : LevelField ι n L N K)).symm)
    simp only [h0, finestAverage_one]
  refine ⟨U, ?_, ?_⟩
  · rw [domainWilsonAction_univ]
    by_contra! h
    have hf := plaquetteHolonomy_finestAverage_eq_one
      (plaquetteHolonomy_eq_one_of_levelWilsonAction_le_zero h) hK ⟨0, μ, ν, hμν⟩
    rw [h1] at hf
    exact hg ((plaquetteHolonomy_ite_eq _ hμν (pi_single_ne_zero hN ν) 0 g).symm.trans hf)
  · have hsc (p) : ∃ w : ℂ,
        ((plaquetteHolonomy (Pi.single · 1) U p : SU) : 𝔸) = w • 1 := by
      have hs (l) : ∃ w : ℂ, (toUnitary (U l) : 𝔸) = w • 1 := by
        unfold U gaugeBlockLift V
        split_ifs
        all_goals first | exact ⟨z, hz⟩ | exact ⟨1, by simp⟩
      rw [plaquetteHolonomy_eq_pathHolonomy]
      exact exists_smul_one_pathHolonomy (B := 𝔸) toUnitary
        (fun i : ι ↦ Pi.single i (1 : ZMod (towerSize L N K))) (U := U) hs p.site
        (plaquetteWord p)
    rw [← he]
    have hw : U ∈ 𝓡 a :=
      gaugeBlockLift_ite_mem_domainRegularSet (N := N) hK ⟨0, μ⟩ g hd hp hl
    exact ⟨isCriticalConfiguration_domainWilsonAction_of_scalar hw (fun p _ ↦ hsc p),
      isCriticalConfiguration_domainWilsonAction_of_scalar (U := U) (M := fun _ ↦ ())
        (R := Set.univ) trivial (fun p _ ↦ hsc p)⟩

end LargeField
end LatticeGauge
