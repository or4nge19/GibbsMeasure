/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The cubical grid of `ℝ^ι` and Lipschitz functions glued along it

The grid of side `a > 0` cuts `ℝ^ι` along the hyperplanes `{x_μ ∈ aℤ}`
(`EuclideanSpace.gridPlanes a`, closed: `isClosed_gridPlanes`) into the closed boxes
`∏_μ [a k_μ, a (k_μ + 1)]` (`EuclideanSpace.gridBox a k`).

* `exists_mem_gridBox_of_forall`: two points such that no hyperplane value `a k` lies strictly
  between their `μ`-coordinates, in any direction `μ`, lie in a common closed box.
* `LipschitzWith.of_gridBox`: **a function that vanishes on the grid hyperplanes and is
  `K`-Lipschitz on every closed box is `K`-Lipschitz**. A segment from `x` to `y` that meets the
  hyperplanes first does so at `z₀` and last at `z₁`; `x, z₀` and `z₁, y` lie in common boxes,
  and `|φ x - φ y| ≤ K (|x - z₀| + |z₁ - y|) ≤ K |x - y|`.

This is the step of [Y] Lemma 3.12 (iii) which shows that the periodisation of a Lipschitz
function supported inside one cell has the same Lipschitz constant.

## References

* [Y] the Yang–Mills Theorem 0 manuscript, §3.6, Lemma 3.12 (iii).
-/

@[expose] public section

open Set Metric
open scoped NNReal

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι]

/-- The hyperplanes `{x_μ ∈ aℤ}` of the cubical grid of side `a`. -/
def gridPlanes (a : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∃ μ, ∃ k : ℤ, x μ = a * k}

/-- The closed box `∏_μ [a k_μ, a (k_μ + 1)]` of the cubical grid of side `a`. -/
def gridBox (a : ℝ) (k : ι → ℤ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ μ, a * k μ ≤ x μ ∧ x μ ≤ a * (k μ + 1)}

theorem isClosed_range_mul_intCast (a : ℝ) : IsClosed (range fun k : ℤ ↦ a * k) := by
  have h := ((isClosedMap_smul₀ a).comp Int.isClosedEmbedding_coe_real.isClosedMap).isClosed_range
  simpa [Function.comp_def, smul_eq_mul] using h

omit [Fintype ι] in
theorem isClosed_gridPlanes [Finite ι] (a : ℝ) :
    IsClosed (gridPlanes a : Set (EuclideanSpace ℝ ι)) := by
  have : (gridPlanes a : Set (EuclideanSpace ℝ ι)) =
      ⋃ μ, (fun x : EuclideanSpace ℝ ι ↦ x μ) ⁻¹' range fun k : ℤ ↦ a * k := by
    ext x
    simp only [gridPlanes, mem_ofPred_eq, mem_iUnion, mem_preimage, mem_range]
    exact exists_congr fun μ ↦ exists_congr fun k ↦ eq_comm
  rw [this]
  exact isClosed_iUnion_of_finite fun μ ↦
    (isClosed_range_mul_intCast a).preimage (EuclideanSpace.proj μ).continuous

/-- **One direction**: if no `a k` lies strictly between `u` and `v`, they lie in a common
interval `[a k, a (k + 1)]`. -/
theorem exists_mem_Icc_of_forall {a : ℝ} (ha : 0 < a) {u v : ℝ}
    (h : ∀ k : ℤ, ¬ (a * k - u) * (a * k - v) < 0) :
    ∃ k : ℤ, (a * k ≤ u ∧ u ≤ a * (k + 1)) ∧ (a * k ≤ v ∧ v ≤ a * (k + 1)) := by
  wlog huv : u ≤ v generalizing u v
  · obtain ⟨k, hu, hv⟩ := this (fun k hk ↦ h k (by linarith [hk])) (le_of_not_ge huv)
    exact ⟨k, hv, hu⟩
  set k := ⌊u / a⌋ with hk
  have h1 : a * k ≤ u := by
    have := Int.floor_le (u / a)
    rw [le_div_iff₀ ha] at this
    linarith
  have h2 : u < a * (k + 1) := by
    have := Int.lt_floor_add_one (u / a)
    rw [div_lt_iff₀ ha] at this
    linarith
  refine ⟨k, ⟨h1, h2.le⟩, h1.trans huv, ?_⟩
  by_contra hv
  push Not at hv
  have := h (k + 1)
  push_cast at this
  exact this (mul_neg_of_pos_of_neg (by linarith) (by linarith))

omit [Fintype ι] in
/-- **Two points with no hyperplane strictly between them lie in a common closed box.** -/
theorem exists_mem_gridBox_of_forall {a : ℝ} (ha : 0 < a) {x y : EuclideanSpace ℝ ι}
    (h : ∀ μ, ∀ k : ℤ, ¬ (a * k - x μ) * (a * k - y μ) < 0) :
    ∃ k : ι → ℤ, x ∈ gridBox a k ∧ y ∈ gridBox a k := by
  choose k hk using fun μ ↦ exists_mem_Icc_of_forall ha (h μ)
  exact ⟨k, fun μ ↦ (hk μ).1, fun μ ↦ (hk μ).2⟩

/-- A point of the segment from `x` to `y` at a hyperplane value strictly between the
`μ`-coordinates of `x` and of the point at time `t₀` comes at a time in `(0, t₀)`. -/
theorem exists_time_of_mul_neg {u w t₀ c : ℝ} (ht₀ : 0 ≤ t₀)
    (h : (c - u) * (c - (u + t₀ * (w - u))) < 0) :
    ∃ t, 0 < t ∧ t < t₀ ∧ u + t * (w - u) = c := by
  have hw : w - u ≠ 0 := by
    rintro hw
    rw [hw, mul_zero, add_zero] at h
    nlinarith [sq_nonneg (c - u)]
  refine ⟨(c - u) / (w - u), ?_, ?_, by field_simp; ring⟩
  · have key : (c - u) / (w - u) * ((c - u) / (w - u) - t₀) * (w - u) ^ 2 < 0 := by
      have e : (c - u) / (w - u) * ((c - u) / (w - u) - t₀) * (w - u) ^ 2 =
          (c - u) * (c - (u + t₀ * (w - u))) := by field_simp; ring
      rw [e]; exact h
    have hsq : 0 < (w - u) ^ 2 := by positivity
    by_contra hneg
    push Not at hneg
    have : 0 ≤ (c - u) / (w - u) * ((c - u) / (w - u) - t₀) :=
      mul_nonneg_of_nonpos_of_nonpos hneg (by linarith)
    nlinarith
  · have e : (c - u) / (w - u) * ((c - u) / (w - u) - t₀) * (w - u) ^ 2 =
        (c - u) * (c - (u + t₀ * (w - u))) := by field_simp; ring
    have hsq : 0 < (w - u) ^ 2 := by positivity
    by_contra hge
    push Not at hge
    have h0 : 0 ≤ (c - u) / (w - u) := ht₀.trans hge
    have : 0 ≤ (c - u) / (w - u) * ((c - u) / (w - u) - t₀) :=
      mul_nonneg h0 (by linarith)
    nlinarith

/-- **A function vanishing on the grid hyperplanes and `K`-Lipschitz on every closed box of the
grid is `K`-Lipschitz.** -/
theorem _root_.LipschitzWith.of_gridBox {F : Type*} [SeminormedAddCommGroup F] {a : ℝ}
    (ha : 0 < a) {K : ℝ≥0} {φ : EuclideanSpace ℝ ι → F} (hzero : ∀ x ∈ gridPlanes a, φ x = 0)
    (hbox : ∀ k, ∀ x ∈ gridBox a k, ∀ y ∈ gridBox a k, dist (φ x) (φ y) ≤ K * dist x y) :
    LipschitzWith K φ := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  set seg : ℝ → EuclideanSpace ℝ ι := fun t ↦ x + t • (y - x) with hseg
  have hsegμ : ∀ t μ, seg t μ = x μ + t * (y μ - x μ) := fun t μ ↦ by
    simp [hseg]
  have hcont : Continuous seg := continuous_const.add (continuous_id.smul continuous_const)
  set S : Set ℝ := Icc 0 1 ∩ seg ⁻¹' gridPlanes a with hS
  have hSc : IsCompact S :=
    isCompact_Icc.inter_right ((isClosed_gridPlanes a).preimage hcont)
  have hdist : ∀ t, dist x (seg t) = |t| * dist x y := fun t ↦ by
    rw [hseg, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      dist_comm, dist_eq_norm]
  rcases S.eq_empty_or_nonempty with hempty | hne
  · -- the segment meets no hyperplane
    obtain ⟨k, hx, hy⟩ := exists_mem_gridBox_of_forall ha (x := x) (y := y) fun μ c hc ↦ by
      have h1 : (a * c - x μ) * (a * c - (x μ + 1 * (y μ - x μ))) < 0 := by
        simpa using hc
      obtain ⟨t, ht0, ht1, ht⟩ := exists_time_of_mul_neg zero_le_one h1
      have : t ∈ S := ⟨⟨ht0.le, ht1.le⟩, μ, c, by rw [hsegμ]; exact ht⟩
      rw [hempty] at this
      exact this
    exact hbox k x hx y hy
  -- the first and the last time on a hyperplane
  set t₀ := sInf S with ht₀
  set t₁ := sSup S with ht₁
  have h₀ : t₀ ∈ S := hSc.sInf_mem hne
  have h₁ : t₁ ∈ S := hSc.sSup_mem hne
  have hbdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
  have hbdd' : BddAbove S := ⟨1, fun t ht ↦ ht.1.2⟩
  have h01 : t₀ ≤ t₁ := csInf_le hbdd h₁
  have hz₀ : φ (seg t₀) = 0 := hzero _ h₀.2
  have hz₁ : φ (seg t₁) = 0 := hzero _ h₁.2
  -- `x` and `seg t₀` lie in a common box
  obtain ⟨k₀, hx₀, hz₀b⟩ := exists_mem_gridBox_of_forall ha (x := x) (y := seg t₀)
    fun μ c hc ↦ by
      rw [hsegμ] at hc
      obtain ⟨t, ht0, ht1, ht⟩ := exists_time_of_mul_neg h₀.1.1 hc
      have hmem : t ∈ S := ⟨⟨ht0.le, (ht1.trans_le h₀.1.2).le⟩, μ, c, by rw [hsegμ]; exact ht⟩
      exact absurd (csInf_le hbdd hmem) (not_le.2 ht1)
  -- `seg t₁` and `y` lie in a common box
  obtain ⟨k₁, hz₁b, hy₁⟩ := exists_mem_gridBox_of_forall ha (x := seg t₁) (y := y)
    fun μ c hc ↦ by
      rw [hsegμ] at hc
      -- reverse the segment: from `y` to `x`
      have hc' : (a * c - y μ) * (a * c - (y μ + (1 - t₁) * (x μ - y μ))) < 0 := by
        have e : y μ + (1 - t₁) * (x μ - y μ) = x μ + t₁ * (y μ - x μ) := by ring
        rw [e, mul_comm]
        exact hc
      obtain ⟨t, ht0, ht1, ht⟩ := exists_time_of_mul_neg (by linarith [h₁.1.2]) hc'
      have hmem : 1 - t ∈ S := ⟨⟨by linarith [h₁.1.1], by linarith⟩, μ, c, by
        rw [hsegμ]; linear_combination ht⟩
      have := le_csSup hbdd' hmem
      linarith
  have e₁ : dist (φ x) (φ (seg t₀)) ≤ K * dist x (seg t₀) := hbox k₀ x hx₀ _ hz₀b
  have e₂ : dist (φ (seg t₁)) (φ y) ≤ K * dist (seg t₁) y := hbox k₁ _ hz₁b y hy₁
  have hd₀ : dist x (seg t₀) = t₀ * dist x y := by rw [hdist, abs_of_nonneg h₀.1.1]
  have hd₁ : dist (seg t₁) y = (1 - t₁) * dist x y := by
    have : dist (seg t₁) y = dist y (seg t₁) := dist_comm _ _
    rw [this, hseg]
    simp only
    rw [dist_eq_norm, show y - (x + t₁ • (y - x)) = (1 - t₁) • (y - x) by
      rw [sub_smul, one_smul]; abel, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [h₁.1.2]), dist_comm, dist_eq_norm]
  calc dist (φ x) (φ y) ≤ dist (φ x) (φ (seg t₀)) + dist (φ (seg t₁)) (φ y) := by
        rw [hz₀, hz₁]
        exact dist_triangle _ _ _
    _ ≤ K * (t₀ * dist x y) + K * ((1 - t₁) * dist x y) := by
        rw [← hd₀, ← hd₁]; exact add_le_add e₁ e₂
    _ ≤ K * dist x y := by
        have hK : (0 : ℝ) ≤ K := K.2
        have hxy : 0 ≤ dist x y := dist_nonneg
        nlinarith [mul_nonneg (sub_nonneg.2 h01) (mul_nonneg hK hxy)]

end EuclideanSpace
