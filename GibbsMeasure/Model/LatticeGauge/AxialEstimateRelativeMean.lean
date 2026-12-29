/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AxialEstimateLocal
public import GibbsMeasure.Model.LatticeGauge.BlockSumStepTwist

/-!
# Relative axial frames at a sliced-to-retained boundary

The relative axial frame is controlled either by the mean-slice condition and plaquettes,
or by closeness of all internal links of its block. Endpoint frame bounds transfer the
local comb estimate to an arbitrary field, including a link crossing into a retained block.
-/

@[expose] public section

open Real
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]
  {W₀ W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}

/-- Internal-link closeness controls the relative axial frame without any slice
condition in that block. This is the retained-block contribution in the local estimate
of Bałaban, CMP 99 (1985), pp. 80–82, 87, Lemma 1 and (1.65). -/
theorem norm_relativeAxialFrame_sub_one_le_of_internal {a : ℝ} (ha : 0 ≤ a)
    (x : ι → ZMod (L * N))
    (h : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      torusBlockIndex L N l.site = torusBlockIndex L N x →
      torusBlockIndex L N (l.target (Pi.single · 1)) = torusBlockIndex L N x →
      ‖(W l : Matrix n n ℂ) - W₀ l‖ ≤ a) :
    ‖((Matrix.specialUnitaryGroup.toUnitary (relativeAxialFrame L N W₀ W x) :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ (Fintype.card ι * L : ℕ) * a := by
  rw [norm_relativeAxialFrame_sub_one]
  have hpath := norm_coe_pathHolonomy_sub_le_of_pathLinks (Pi.single · 1)
    (V₀ := toUnitaryField W₀) (V₁ := toUnitaryField W)
    (x := torusBlockCenter L N (torusBlockIndex L N x))
    (w := axialWord (Finset.univ : Finset ι).toList (torusBlockOffset L N x))
    (fun l hl ↦ by
      obtain ⟨hs, ht⟩ := torusBlockIndex_of_mem_pathLinks_axialWord
        (Finset.nodup_toList _) (torusBlockIndex L N x)
        (mem_blockOffsets.1 (torusBlockOffset_mem_blockOffsets x)) hl
      exact h l hs ht)
  have hlen : (axialWord (Finset.univ : Finset ι).toList
      (torusBlockOffset L N x)).length ≤ Fintype.card ι * L :=
    length_axialWord_le (Finset.nodup_toList _) fun ν ↦ natAbs_torusBlockOffset_le x ν
  exact hpath.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) ha)

/-- Bounds on the relative axial frame at the two endpoints suffice to transfer the
local comb estimate to an arbitrary field. Plaquettes are read only over the two blocks,
as in Bałaban, CMP 99 (1985), pp. 80–82, Lemma 1. -/
theorem norm_sub_le_of_relativeAxialFrame_bounds_of_blocks {δ a η₀ η₁ : ℝ}
    (x : ι → ZMod (L * N)) (μ : ι)
    (hf₀ : ‖((Matrix.specialUnitaryGroup.toUnitary (relativeAxialFrame L N W₀ W x) :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ η₀)
    (hf₁ : ‖((Matrix.specialUnitaryGroup.toUnitary
        (relativeAxialFrame L N W₀ W (x + Pi.single μ 1)) : unitary (Matrix n n ℂ)) :
          Matrix n n ℂ) - 1‖ ≤ η₁)
    (hp₀ : IsPlaquetteBoundOver L N {torusBlockIndex L N x, torusBlockIndex L N x + Pi.single μ 1}
      δ (toUnitaryField W₀))
    (hp : IsPlaquetteBoundOver L N {torusBlockIndex L N x, torusBlockIndex L N x + Pi.single μ 1}
      δ (toUnitaryField W)) (hδ : 0 ≤ δ)
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) < 2)
    (hM : ‖(torusSpecialUnitaryBlockAverageMap L N W ⟨torusBlockIndex L N x, μ⟩ :
        Matrix n n ℂ) - torusSpecialUnitaryBlockAverageMap L N W₀ ⟨torusBlockIndex L N x, μ⟩‖
          ≤ a) :
    ‖(W ⟨x, μ⟩ : Matrix n n ℂ) - W₀ ⟨x, μ⟩‖ ≤
      a + π * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) +
        2 * (((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2 * δ) + η₀ + η₁ := by
  let u := relativeAxialFrame L N W₀ W
  let W' := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W
  have hax := pathHolonomy_gaugeTransform_relativeAxialFrame W₀ W
  have hpW' := hp.gaugeTransform u
  have hMW' : ‖(torusSpecialUnitaryBlockAverageMap L N W' ⟨torusBlockIndex L N x, μ⟩ :
      Matrix n n ℂ) - torusSpecialUnitaryBlockAverageMap L N W₀ ⟨torusBlockIndex L N x, μ⟩‖
        ≤ a := by
    dsimp only [W']
    rw [torusSpecialUnitaryBlockAverageMap_gaugeTransform, gaugeTransform_apply]
    simp only [Function.comp_apply, LatticeLink.target, u, relativeAxialFrame_torusBlockCenter,
      one_mul, inv_one, mul_one]
    exact hM
  have hmain := norm_sub_le_of_torusSpecialUnitaryRelativeAxial_of_blocks
    (Finset.nodup_toList _) (fun ν ↦ Finset.mem_toList.2 (Finset.mem_univ ν))
    hax x μ hp₀ hpW' hδ hn hMW'
  have key (tw tu tv : unitary (Matrix n n ℂ)) :
      ‖(tw : Matrix n n ℂ) - ((tu * tw * tv⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤
        ‖(tu : Matrix n n ℂ) - 1‖ + ‖(tv : Matrix n n ℂ) - 1‖ := by
    have h1 := CStarRing.norm_coe_unitary_mul_sub_mul_le (1 * tw) (tu * tw) 1 tv⁻¹
    have h2 := CStarRing.norm_coe_unitary_mul_sub_mul_le 1 tu tw tw
    rw [mul_one, one_mul, OneMemClass.coe_one, norm_sub_rev (1 : Matrix n n ℂ),
      CStarRing.norm_coe_unitary_inv_sub_one] at h1
    rw [one_mul, sub_self, norm_zero, add_zero, OneMemClass.coe_one,
      norm_sub_rev (1 : Matrix n n ℂ)] at h2
    linarith
  have hmove : ‖(W ⟨x, μ⟩ : Matrix n n ℂ) - W' ⟨x, μ⟩‖ ≤ η₀ + η₁ := by
    have e : Matrix.specialUnitaryGroup.toUnitary (W' ⟨x, μ⟩) =
        Matrix.specialUnitaryGroup.toUnitary (u x) *
          Matrix.specialUnitaryGroup.toUnitary (W ⟨x, μ⟩) *
          (Matrix.specialUnitaryGroup.toUnitary (u (x + Pi.single μ 1)))⁻¹ := by
      dsimp only [W']
      rw [gaugeTransform_apply, map_mul, map_mul, map_inv]
      rfl
    change ‖((Matrix.specialUnitaryGroup.toUnitary (W ⟨x, μ⟩) : unitary (Matrix n n ℂ)) :
      Matrix n n ℂ) - ((Matrix.specialUnitaryGroup.toUnitary (W' ⟨x, μ⟩) :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤ _
    rw [e]
    exact (key _ _ _).trans (add_le_add hf₀ hf₁)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hmove hmain).trans_eq (by ring))

private theorem terminal_curvature_coefficient (D R : ℝ) (hD : 0 ≤ D) (hR : 1 ≤ R) :
    π * (2 * (D + 1) * R) ^ 2 + 2 * (2 * D * R + R + 1) ^ 2 +
      8 * (2 * D * R) ^ 2 ≤ 256 * (D + 1) ^ 3 * R ^ 3 := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hE : (2 * D * R + R + 1) ^ 2 ≤ (2 * (D + 1) * R) ^ 2 := by
    gcongr
    nlinarith only [hR]
  have hDsq : D ^ 2 ≤ (D + 1) ^ 2 := by nlinarith only [hD]
  have hDmul := mul_le_mul_of_nonneg_right hDsq (sq_nonneg R)
  have hpi := mul_le_mul_of_nonneg_right Real.pi_lt_four.le
    (sq_nonneg (2 * (D + 1) * R))
  have h56 : π * (2 * (D + 1) * R) ^ 2 + 2 * (2 * D * R + R + 1) ^ 2 +
      8 * (2 * D * R) ^ 2 ≤ 56 * ((D + 1) ^ 2 * R ^ 2) := by
    nlinarith only [hE, hDmul, hpi]
  have hbase : 0 ≤ (D + 1) ^ 2 * R ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hprod : 1 ≤ (D + 1) * R := by
    nlinarith only [hR, mul_nonneg hD hR0]
  have hm : (D + 1) ^ 2 * R ^ 2 ≤ ((D + 1) ^ 2 * R ^ 2) * ((D + 1) * R) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod hbase
  refine h56.trans ?_
  calc 56 * ((D + 1) ^ 2 * R ^ 2) ≤ 256 * ((D + 1) ^ 2 * R ^ 2) := by
        exact mul_le_mul_of_nonneg_right (by norm_num) hbase
    _ ≤ 256 * (((D + 1) ^ 2 * R ^ 2) * ((D + 1) * R)) :=
        mul_le_mul_of_nonneg_left hm (by norm_num)
    _ = 256 * (D + 1) ^ 3 * R ^ 3 := by ring

/-- A link from a sliced block to a block with internal-link error at most `α` has
error at most `β + (L + d L) α + 256 (d+1)^3 L^3 δ`. No slice condition is imposed
in the second block. This supplies the terminal boundary estimate in the iteration of
Bałaban, CMP 99 (1985), pp. 80–82, 87, Lemma 1 and (1.65), with an explicit safe constant. -/
theorem norm_sub_le_of_barycentric_and_internal_of_blocks {r δ α β : ℝ}
    (hr : r ≤ 1 / 4) (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (x : ι → ZMod (L * N)) (μ : ι)
    (hax : x ∉ Set.range (torusBlockCenter L N) →
      NormedSpace.IsExpBarycenter r (fun Γ : contourFamily (torusBlockOffset L N x) ↦
        ((relativeContourVariable W₀ W x Γ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) 1)
    (hint : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      torusBlockIndex L N l.site = torusBlockIndex L N (x + Pi.single μ 1) →
      torusBlockIndex L N (l.target (Pi.single · 1)) =
        torusBlockIndex L N (x + Pi.single μ 1) → ‖(W l : Matrix n n ℂ) - W₀ l‖ ≤ α)
    (hp₀ : IsPlaquetteBoundOver L N {torusBlockIndex L N x, torusBlockIndex L N x + Pi.single μ 1}
      δ (toUnitaryField W₀))
    (hp : IsPlaquetteBoundOver L N {torusBlockIndex L N x, torusBlockIndex L N x + Pi.single μ 1}
      δ (toUnitaryField W))
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) < 2)
    (hM : ‖(torusSpecialUnitaryBlockAverageMap L N W ⟨torusBlockIndex L N x, μ⟩ :
        Matrix n n ℂ) - torusSpecialUnitaryBlockAverageMap L N W₀ ⟨torusBlockIndex L N x, μ⟩‖
          ≤ β) :
    ‖(W ⟨x, μ⟩ : Matrix n n ℂ) - W₀ ⟨x, μ⟩‖ ≤
      β + (L + Fintype.card ι * L : ℕ) * α +
        256 * (Fintype.card ι + 1 : ℝ) ^ 3 * (L : ℝ) ^ 3 * δ := by
  have hf₀ := norm_relativeAxialFrame_sub_one_le_of_barycentric hr x hax hp₀ hp hδ
    (Set.mem_insert _ _)
  have hf₁ := norm_relativeAxialFrame_sub_one_le_of_internal hα (x + Pi.single μ 1) hint
  have hmain := norm_sub_le_of_relativeAxialFrame_bounds_of_blocks x μ hf₀ hf₁ hp₀ hp hδ hn hM
  have hcoef : π * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 +
      2 * ((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2 +
      8 * ((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 ≤
        256 * (Fintype.card ι + 1 : ℝ) ^ 3 * (L : ℝ) ^ 3 := by
    push_cast
    exact terminal_curvature_coefficient _ _ (Nat.cast_nonneg _) (by exact_mod_cast NeZero.one_le)
  have hdl : ((Fintype.card ι * L : ℕ) : ℝ) ≤ ((L + Fintype.card ι * L : ℕ) : ℝ) := by
    exact_mod_cast (show Fintype.card ι * L ≤ L + Fintype.card ι * L by omega)
  calc ‖(W ⟨x, μ⟩ : Matrix n n ℂ) - W₀ ⟨x, μ⟩‖ ≤ _ := hmain
    _ = β + (Fintype.card ι * L : ℕ) * α +
        (π * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 +
          2 * ((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2 +
          8 * ((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2) * δ := by ring
    _ ≤ β + (Fintype.card ι * L : ℕ) * α +
        (256 * (Fintype.card ι + 1 : ℝ) ^ 3 * (L : ℝ) ^ 3) * δ :=
      by linarith only [mul_le_mul_of_nonneg_right hcoef hδ]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hdl hα]

/-- The terminal estimate with the retained block at the source and the sliced block
at the target. It reads the same full two-block plaquette stencil as the other orientation. -/
theorem norm_sub_le_of_internal_and_barycentric_of_blocks {r δ α β : ℝ}
    (hr : r ≤ 1 / 4) (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (x : ι → ZMod (L * N)) (μ : ι)
    (hint : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      torusBlockIndex L N l.site = torusBlockIndex L N x →
      torusBlockIndex L N (l.target (Pi.single · 1)) = torusBlockIndex L N x →
      ‖(W l : Matrix n n ℂ) - W₀ l‖ ≤ α)
    (hax : x + Pi.single μ 1 ∉ Set.range (torusBlockCenter L N) →
      NormedSpace.IsExpBarycenter r
        (fun Γ : contourFamily (torusBlockOffset L N (x + Pi.single μ 1)) ↦
          ((relativeContourVariable W₀ W (x + Pi.single μ 1) Γ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ)) 1)
    (hp₀ : IsPlaquetteBoundOver L N {torusBlockIndex L N x, torusBlockIndex L N x + Pi.single μ 1}
      δ (toUnitaryField W₀))
    (hp : IsPlaquetteBoundOver L N {torusBlockIndex L N x, torusBlockIndex L N x + Pi.single μ 1}
      δ (toUnitaryField W))
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) < 2)
    (hM : ‖(torusSpecialUnitaryBlockAverageMap L N W ⟨torusBlockIndex L N x, μ⟩ :
        Matrix n n ℂ) - torusSpecialUnitaryBlockAverageMap L N W₀ ⟨torusBlockIndex L N x, μ⟩‖
          ≤ β) :
    ‖(W ⟨x, μ⟩ : Matrix n n ℂ) - W₀ ⟨x, μ⟩‖ ≤
      β + (L + Fintype.card ι * L : ℕ) * α +
        256 * (Fintype.card ι + 1 : ℝ) ^ 3 * (L : ℝ) ^ 3 * δ := by
  have hx : torusBlockIndex L N (x + Pi.single μ 1) ∈
      ({torusBlockIndex L N x, torusBlockIndex L N x + Pi.single μ 1} :
        Set (ι → ZMod N)) := by
    obtain ⟨h₀, h₁⟩ := torusBlockOffset_mem_box (L := L) (N := N) x μ
    rcases lt_or_eq_of_le (show torusBlockOffset L N x μ + 1 ≤ L - (L / 2 : ℕ) by omega) with
      he | he
    · exact Or.inl (torusBlock_add_single_of_lt x μ he).1
    · exact Or.inr (torusBlock_add_single_of_eq x μ he).1
  have hf₀ := norm_relativeAxialFrame_sub_one_le_of_internal hα x hint
  have hf₁ := norm_relativeAxialFrame_sub_one_le_of_barycentric hr (x + Pi.single μ 1)
    hax hp₀ hp hδ hx
  have hmain := norm_sub_le_of_relativeAxialFrame_bounds_of_blocks x μ hf₀ hf₁ hp₀ hp hδ hn hM
  have hcoef : Real.pi * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 +
      2 * ((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2 +
      8 * ((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 ≤
        256 * (Fintype.card ι + 1 : ℝ) ^ 3 * (L : ℝ) ^ 3 := by
    push_cast
    exact terminal_curvature_coefficient _ _ (Nat.cast_nonneg _)
      (by exact_mod_cast NeZero.one_le)
  have hdl : ((Fintype.card ι * L : ℕ) : ℝ) ≤ ((L + Fintype.card ι * L : ℕ) : ℝ) := by
    exact_mod_cast (show Fintype.card ι * L ≤ L + Fintype.card ι * L by omega)
  nlinarith only [hmain, mul_le_mul_of_nonneg_right hcoef hδ,
    mul_le_mul_of_nonneg_right hdl hα]

omit [NeZero L] [NeZero N] in
/-- Exercises: (i) every premise of the terminal sliced-to-retained estimate.
The rank-dependent premise `hn` holds here at `δ = 0`; at positive curvature it is
regime-dependent. This witness imposes no slice condition on the terminal block. -/
theorem barycentric_and_internal_terminal_hypotheses (x : ι → ZMod (L * N)) (μ : ι) :
    (1 / 8 : ℝ) ≤ 1 / 4 ∧ (0 : ℝ) ≤ 0 ∧
    (x ∉ Set.range (torusBlockCenter L N) →
      NormedSpace.IsExpBarycenter (1 / 8 : ℝ)
        (fun Γ : contourFamily (torusBlockOffset L N x) ↦
          ((relativeContourVariable (1 : LatticeLink (ι → ZMod (L * N)) ι →
            Matrix.specialUnitaryGroup n ℂ) 1 x Γ : unitary (Matrix n n ℂ)) : Matrix n n ℂ))
        1) ∧
    (∀ _l : LatticeLink (ι → ZMod (L * N)) ι,
      ‖((1 : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ (0 : ℝ)) ∧
    IsPlaquetteBoundOver L N {torusBlockIndex L N x, torusBlockIndex L N x + Pi.single μ 1}
      0 (toUnitaryField (1 : LatticeLink (ι → ZMod (L * N)) ι →
        Matrix.specialUnitaryGroup n ℂ)) ∧
    (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * 0) < 2 ∧
    ‖(torusSpecialUnitaryBlockAverageMap L N
        (1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
          ⟨torusBlockIndex L N x, μ⟩ : Matrix n n ℂ) -
      (torusSpecialUnitaryBlockAverageMap L N
        (1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
          ⟨torusBlockIndex L N x, μ⟩ : Matrix n n ℂ)‖ ≤ (0 : ℝ) := by
  refine ⟨by norm_num, le_rfl, ?_, ?_, ?_, by norm_num, by simp⟩
  · intro _
    refine ⟨0, fun _ ↦ by norm_num, ?_, by simp⟩
    intro Γ
    simp [relativeContourVariable]
  · intro _l
    simp
  · intro p _
    simp [toUnitaryField, plaquetteHolonomy, squareHolonomy]

end LatticeGauge

/-- info:
'LatticeGauge.norm_relativeAxialFrame_sub_one_le_of_internal' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_relativeAxialFrame_sub_one_le_of_internal

/-- info:
'LatticeGauge.norm_sub_le_of_relativeAxialFrame_bounds_of_blocks' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_sub_le_of_relativeAxialFrame_bounds_of_blocks

/-- info:
'LatticeGauge.norm_sub_le_of_barycentric_and_internal_of_blocks' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_sub_le_of_barycentric_and_internal_of_blocks

/-- info:
'LatticeGauge.barycentric_and_internal_terminal_hypotheses' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.barycentric_and_internal_terminal_hypotheses

/-- info:
'LatticeGauge.norm_sub_le_of_internal_and_barycentric_of_blocks' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_sub_le_of_internal_and_barycentric_of_blocks
