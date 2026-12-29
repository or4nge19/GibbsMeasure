/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Topology.MetricSpace.Contracting.LipschitzOnClosedBall
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Uniform

/-!
# Two-point boundary problems for discrete systems by contraction

* `exists_unique_fixedPoint_of_isClosed`: Banach's fixed point theorem on a nonempty closed
  subset of a complete metric space, with uniqueness among the fixed points in the subset (an
  instance of `LipschitzOnWith.exists_unique_isFixedPt_of_mapsTo`, as is
  `exists_tendsto_iterate_of_isClosed`).
* `exists_unique_backwardForward`: a coupled discrete system on levels `0, …, k`, with one family
  of unknowns `m j ∈ M j` solved **backwards** from `m k = 0`,
  `m j = f j (m (j + 1)) (E j)`, and another `E j ∈ A j` solved **forwards** from `E 0 = 0`,
  `E (j + 1) = g j (m j) (E j)`. If every `f j`, `g j` maps the unit balls into the unit ball and
  is `θ`-Lipschitz for the max of the two distances, `θ < 1`, the boundary problem has exactly
  one solution in the unit balls. Weights are absorbed into the norms of `M j`, `A j`.
* `exists_tendsto_iterate_of_isClosed`: on such a subset the Picard iterates from any of its
  points converge to the fixed point.
* `backwardForwardSolution`: the limit of the Picard iterates of the boundary-problem map from the
  zero sequence (a definition carrying data); `backwardForwardSolution_spec`: under the hypotheses
  of `exists_unique_backwardForward` it is the solution.

This is the form of the tuning of a renormalization flow, masses backwards from a terminal
condition and activities forwards from an initial one.
-/

@[expose] public section

open Set Metric

/-- **Banach's fixed point theorem on a closed subset**: a `θ`-contraction (`θ < 1`) of a nonempty
closed subset of a complete metric space has exactly one fixed point there. -/
theorem exists_unique_fixedPoint_of_isClosed {X : Type*} [MetricSpace X] [CompleteSpace X]
    {s : Set X} (hs : IsClosed s) (hne : s.Nonempty) {F : X → X} (hF : MapsTo F s s) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hlip : ∀ x ∈ s, ∀ y ∈ s, dist (F x) (F y) ≤ θ * dist x y) :
    ∃! x, x ∈ s ∧ F x = x := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨x, hx, hfix, huniq, -, -⟩ :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨θ, hθ0⟩) hlip).exists_unique_isFixedPt_of_mapsTo hθ1
      hs.isComplete hF hx₀
  exact ⟨x, ⟨hx, hfix⟩, fun y hy ↦ huniq y hy.1 hy.2⟩

/-- **Picard iteration on a closed subset**: under the hypotheses of
`exists_unique_fixedPoint_of_isClosed`, the iterates of `F` from a point of `s` converge to a
fixed point of `F` in `s`. -/
theorem exists_tendsto_iterate_of_isClosed {X : Type*} [MetricSpace X] [CompleteSpace X]
    {s : Set X} (hs : IsClosed s) {F : X → X} (hF : MapsTo F s s) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hlip : ∀ x ∈ s, ∀ y ∈ s, dist (F x) (F y) ≤ θ * dist x y) {x₀ : X}
    (hx₀ : x₀ ∈ s) :
    ∃ x ∈ s, F x = x ∧ Filter.Tendsto (fun n ↦ F^[n] x₀) Filter.atTop (nhds x) := by
  obtain ⟨x, hx, hfix, -, -, hlim⟩ :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨θ, hθ0⟩) hlip).exists_unique_isFixedPt_of_mapsTo hθ1
      hs.isComplete hF hx₀
  exact ⟨x, hx, hfix, hlim⟩

section BackwardForward

variable {k : ℕ} {M A : ℕ → Type*} [∀ j, NormedAddCommGroup (M j)] [∀ j, CompleteSpace (M j)]
  [∀ j, NormedAddCommGroup (A j)] [∀ j, CompleteSpace (A j)]

/-- The map whose fixed points solve the backward/forward boundary problem. -/
def backwardForwardMap (f : ∀ j, M (j + 1) → A j → M j) (g : ∀ j, M j → A j → A (j + 1))
    (z : (∀ j : Fin (k + 1), M j) × (∀ j : Fin (k + 1), A j)) :
    (∀ j : Fin (k + 1), M j) × (∀ j : Fin (k + 1), A j) :=
  (Fin.lastCases (motive := fun j ↦ M j) 0 fun i ↦ f i (z.1 i.succ) (z.2 i.castSucc),
    Fin.cases (motive := fun j ↦ A j) 0 fun i ↦ g i (z.1 i.castSucc) (z.2 i.castSucc))

omit [∀ j, CompleteSpace (M j)] [∀ j, CompleteSpace (A j)] in
/-- The unit balls of the boundary problem form a closed set. -/
theorem isClosed_backwardForwardBall :
    IsClosed {z : (∀ j : Fin (k + 1), M j) × (∀ j : Fin (k + 1), A j) |
      ∀ j, ‖z.1 j‖ ≤ 1 ∧ ‖z.2 j‖ ≤ 1} := by
  simp only [Set.ofPred_forall, Set.ofPred_and]
  exact isClosed_iInter fun j ↦
    (isClosed_le (continuous_norm.comp ((continuous_apply j).comp continuous_fst))
      continuous_const).inter
    (isClosed_le (continuous_norm.comp ((continuous_apply j).comp continuous_snd))
      continuous_const)

omit [∀ j, CompleteSpace (M j)] [∀ j, CompleteSpace (A j)] in
/-- The boundary-problem map preserves the unit balls when every `f j`, `g j` does. -/
theorem mapsTo_backwardForwardMap (f : ∀ j, M (j + 1) → A j → M j)
    (g : ∀ j, M j → A j → A (j + 1))
    (hf : ∀ i : Fin k, ∀ m E, ‖m‖ ≤ 1 → ‖E‖ ≤ 1 → ‖f i m E‖ ≤ 1)
    (hg : ∀ i : Fin k, ∀ m E, ‖m‖ ≤ 1 → ‖E‖ ≤ 1 → ‖g i m E‖ ≤ 1) :
    MapsTo (backwardForwardMap (k := k) f g)
      {z | ∀ j, ‖z.1 j‖ ≤ 1 ∧ ‖z.2 j‖ ≤ 1} {z | ∀ j, ‖z.1 j‖ ≤ 1 ∧ ‖z.2 j‖ ≤ 1} :=
  fun z hz j ↦ by
    constructor
    · induction j using Fin.lastCases with
      | last => simp [backwardForwardMap]
      | cast i =>
        simp only [backwardForwardMap, Fin.lastCases_castSucc]
        exact hf i _ _ (hz _).1 (hz _).2
    · induction j using Fin.cases with
      | zero => change ‖(0 : A 0)‖ ≤ 1; simp
      | succ i =>
        simp only [backwardForwardMap, Fin.cases_succ]
        exact hg i _ _ (hz _).1 (hz _).2

omit [∀ j, CompleteSpace (M j)] [∀ j, CompleteSpace (A j)] in
/-- The boundary-problem map is a `θ`-contraction on the unit balls when every `f j`, `g j` is
`θ`-Lipschitz there for the max of the two distances. -/
theorem dist_backwardForwardMap_le (f : ∀ j, M (j + 1) → A j → M j)
    (g : ∀ j, M j → A j → A (j + 1)) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hf' : ∀ i : Fin k, ∀ m m' E E', ‖m‖ ≤ 1 → ‖m'‖ ≤ 1 → ‖E‖ ≤ 1 → ‖E'‖ ≤ 1 →
      ‖f i m E - f i m' E'‖ ≤ θ * max ‖m - m'‖ ‖E - E'‖)
    (hg' : ∀ i : Fin k, ∀ m m' E E', ‖m‖ ≤ 1 → ‖m'‖ ≤ 1 → ‖E‖ ≤ 1 → ‖E'‖ ≤ 1 →
      ‖g i m E - g i m' E'‖ ≤ θ * max ‖m - m'‖ ‖E - E'‖) :
    ∀ z ∈ {z : (∀ j : Fin (k + 1), M j) × (∀ j : Fin (k + 1), A j) |
        ∀ j, ‖z.1 j‖ ≤ 1 ∧ ‖z.2 j‖ ≤ 1},
      ∀ z' ∈ {z : (∀ j : Fin (k + 1), M j) × (∀ j : Fin (k + 1), A j) |
        ∀ j, ‖z.1 j‖ ≤ 1 ∧ ‖z.2 j‖ ≤ 1},
      dist (backwardForwardMap f g z) (backwardForwardMap f g z') ≤ θ * dist z z' := by
  intro z hz z' hz'
  have hm : ∀ j, ‖z.1 j - z'.1 j‖ ≤ ‖z - z'‖ := fun j ↦
    (norm_le_pi_norm (z.1 - z'.1) j).trans (le_max_left _ _)
  have hE : ∀ j, ‖z.2 j - z'.2 j‖ ≤ ‖z - z'‖ := fun j ↦
    (norm_le_pi_norm (z.2 - z'.2) j).trans (le_max_right _ _)
  have hθd : 0 ≤ θ * ‖z - z'‖ := mul_nonneg hθ0 (norm_nonneg _)
  rw [dist_eq_norm, dist_eq_norm]
  refine max_le ((pi_norm_le_iff_of_nonneg hθd).2 fun j ↦ ?_)
    ((pi_norm_le_iff_of_nonneg hθd).2 fun j ↦ ?_)
  · induction j using Fin.lastCases with
    | last => simpa [backwardForwardMap] using hθd
    | cast i =>
      simp only [backwardForwardMap, Prod.fst_sub, Pi.sub_apply, Fin.lastCases_castSucc]
      exact (hf' i _ _ _ _ (hz _).1 (hz' _).1 (hz _).2 (hz' _).2).trans
        (mul_le_mul_of_nonneg_left (max_le (hm _) (hE _)) hθ0)
  · induction j using Fin.cases with
    | zero => change ‖(0 : A 0) - 0‖ ≤ _; simpa using hθd
    | succ i =>
      simp only [backwardForwardMap, Prod.snd_sub, Pi.sub_apply, Fin.cases_succ]
      exact (hg' i _ _ _ _ (hz _).1 (hz' _).1 (hz _).2 (hz' _).2).trans
        (mul_le_mul_of_nonneg_left (max_le (hm _) (hE _)) hθ0)

omit [∀ j, CompleteSpace (M j)] [∀ j, CompleteSpace (A j)] in
/-- The fixed points of the boundary-problem map are the solutions of the boundary problem. -/
theorem backwardForwardMap_eq_self_iff (f : ∀ j, M (j + 1) → A j → M j)
    (g : ∀ j, M j → A j → A (j + 1))
    (z : (∀ j : Fin (k + 1), M j) × (∀ j : Fin (k + 1), A j)) :
    backwardForwardMap f g z = z ↔ z.1 (Fin.last k) = 0 ∧ z.2 0 = 0 ∧
      ∀ i : Fin k, z.1 i.castSucc = f i (z.1 i.succ) (z.2 i.castSucc) ∧
        z.2 i.succ = g i (z.1 i.castSucc) (z.2 i.castSucc) := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    refine ⟨?_, ?_, fun i ↦ ⟨?_, ?_⟩⟩
    · have := congrFun h1 (Fin.last k)
      simpa [backwardForwardMap] using this.symm
    · have := congrFun h2 0
      simpa [backwardForwardMap] using this.symm
    · have := congrFun h1 i.castSucc
      simpa [backwardForwardMap] using this.symm
    · have := congrFun h2 i.succ
      simpa [backwardForwardMap] using this.symm
  · rintro ⟨hl, h0, hi⟩
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · induction j using Fin.lastCases with
      | last => simp [backwardForwardMap, hl]
      | cast i => simp [backwardForwardMap, (hi i).1]
    · induction j using Fin.cases with
      | zero => rw [h0]; rfl
      | succ i => simp [backwardForwardMap, (hi i).2]

/-- **Two-point boundary problem for a backward/forward discrete system.** -/
theorem exists_unique_backwardForward (f : ∀ j, M (j + 1) → A j → M j)
    (g : ∀ j, M j → A j → A (j + 1)) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hf : ∀ i : Fin k, ∀ m E, ‖m‖ ≤ 1 → ‖E‖ ≤ 1 → ‖f i m E‖ ≤ 1)
    (hg : ∀ i : Fin k, ∀ m E, ‖m‖ ≤ 1 → ‖E‖ ≤ 1 → ‖g i m E‖ ≤ 1)
    (hf' : ∀ i : Fin k, ∀ m m' E E', ‖m‖ ≤ 1 → ‖m'‖ ≤ 1 → ‖E‖ ≤ 1 → ‖E'‖ ≤ 1 →
      ‖f i m E - f i m' E'‖ ≤ θ * max ‖m - m'‖ ‖E - E'‖)
    (hg' : ∀ i : Fin k, ∀ m m' E E', ‖m‖ ≤ 1 → ‖m'‖ ≤ 1 → ‖E‖ ≤ 1 → ‖E'‖ ≤ 1 →
      ‖g i m E - g i m' E'‖ ≤ θ * max ‖m - m'‖ ‖E - E'‖) :
    ∃! z : (∀ j : Fin (k + 1), M j) × (∀ j : Fin (k + 1), A j),
      (∀ j, ‖z.1 j‖ ≤ 1 ∧ ‖z.2 j‖ ≤ 1) ∧ z.1 (Fin.last k) = 0 ∧ z.2 0 = 0 ∧
        ∀ i : Fin k, z.1 i.castSucc = f i (z.1 i.succ) (z.2 i.castSucc) ∧
          z.2 i.succ = g i (z.1 i.castSucc) (z.2 i.castSucc) := by
  have hne : Set.Nonempty {z : (∀ j : Fin (k + 1), M j) × (∀ j : Fin (k + 1), A j) |
      ∀ j, ‖z.1 j‖ ≤ 1 ∧ ‖z.2 j‖ ≤ 1} := ⟨0, fun j ↦ by simp⟩
  obtain ⟨z, ⟨hzs, hFz⟩, huniq⟩ := exists_unique_fixedPoint_of_isClosed
    isClosed_backwardForwardBall hne (mapsTo_backwardForwardMap f g hf hg) hθ0
    hθ1 (dist_backwardForwardMap_le f g hθ0 hf' hg')
  exact ⟨z, ⟨hzs, (backwardForwardMap_eq_self_iff f g z).1 hFz⟩,
    fun y ⟨hys, hy⟩ ↦ huniq y ⟨hys, (backwardForwardMap_eq_self_iff f g y).2 hy⟩⟩

omit [∀ j, CompleteSpace (M j)] [∀ j, CompleteSpace (A j)] in
/-- **The solution of the backward/forward boundary problem** as data: the limit of the Picard
iterates of `backwardForwardMap` from the zero sequence. Under the hypotheses of
`exists_unique_backwardForward` it is the unique solution in the unit balls
(`backwardForwardSolution_spec`). -/
noncomputable def backwardForwardSolution (f : ∀ j, M (j + 1) → A j → M j)
    (g : ∀ j, M j → A j → A (j + 1)) :
    (∀ j : Fin (k + 1), M j) × (∀ j : Fin (k + 1), A j) :=
  Filter.limUnder Filter.atTop fun n ↦ (backwardForwardMap f g)^[n] 0

/-- **The defined solution solves the boundary problem** (under the hypotheses of
`exists_unique_backwardForward`; it is therefore the unique solution there): the Picard iterates
from `0` converge to the fixed point (`exists_tendsto_iterate_of_isClosed`). -/
theorem backwardForwardSolution_spec (f : ∀ j, M (j + 1) → A j → M j)
    (g : ∀ j, M j → A j → A (j + 1)) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hf : ∀ i : Fin k, ∀ m E, ‖m‖ ≤ 1 → ‖E‖ ≤ 1 → ‖f i m E‖ ≤ 1)
    (hg : ∀ i : Fin k, ∀ m E, ‖m‖ ≤ 1 → ‖E‖ ≤ 1 → ‖g i m E‖ ≤ 1)
    (hf' : ∀ i : Fin k, ∀ m m' E E', ‖m‖ ≤ 1 → ‖m'‖ ≤ 1 → ‖E‖ ≤ 1 → ‖E'‖ ≤ 1 →
      ‖f i m E - f i m' E'‖ ≤ θ * max ‖m - m'‖ ‖E - E'‖)
    (hg' : ∀ i : Fin k, ∀ m m' E E', ‖m‖ ≤ 1 → ‖m'‖ ≤ 1 → ‖E‖ ≤ 1 → ‖E'‖ ≤ 1 →
      ‖g i m E - g i m' E'‖ ≤ θ * max ‖m - m'‖ ‖E - E'‖) :
    (∀ j : Fin (k + 1), ‖(backwardForwardSolution f g).1 j‖ ≤ 1 ∧
        ‖(backwardForwardSolution f g).2 j‖ ≤ 1) ∧
      (backwardForwardSolution f g).1 (Fin.last k) = 0 ∧
      (backwardForwardSolution f g).2 (0 : Fin (k + 1)) = 0 ∧
      ∀ i : Fin k, (backwardForwardSolution f g).1 i.castSucc =
          f i ((backwardForwardSolution f g).1 i.succ)
            ((backwardForwardSolution f g).2 i.castSucc) ∧
        (backwardForwardSolution f g).2 i.succ =
          g i ((backwardForwardSolution f g).1 i.castSucc)
            ((backwardForwardSolution f g).2 i.castSucc) := by
  have h0 : (0 : (∀ j : Fin (k + 1), M j) × (∀ j : Fin (k + 1), A j)) ∈
      {z : (∀ j : Fin (k + 1), M j) × (∀ j : Fin (k + 1), A j) |
        ∀ j, ‖z.1 j‖ ≤ 1 ∧ ‖z.2 j‖ ≤ 1} := fun j ↦ by simp
  obtain ⟨z, hzs, hFz, hlim⟩ := exists_tendsto_iterate_of_isClosed isClosed_backwardForwardBall
    (mapsTo_backwardForwardMap f g hf hg) hθ0 hθ1 (dist_backwardForwardMap_le f g hθ0 hf' hg') h0
  have hz : backwardForwardSolution f g = z := hlim.limUnder_eq
  rw [hz]
  exact ⟨hzs, (backwardForwardMap_eq_self_iff f g z).1 hFz⟩

end BackwardForward
