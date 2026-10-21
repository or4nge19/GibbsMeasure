/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Uniform

/-!
# Two-point boundary problems for discrete systems by contraction

* `exists_unique_fixedPoint_of_isClosed`: Banach's fixed point theorem on a nonempty closed
  subset of a complete metric space, with uniqueness among the fixed points in the subset.
* `exists_unique_backwardForward`: a coupled discrete system on levels `0, …, k`, with one family
  of unknowns `m j ∈ M j` solved **backwards** from `m k = 0`,
  `m j = f j (m (j + 1)) (E j)`, and another `E j ∈ A j` solved **forwards** from `E 0 = 0`,
  `E (j + 1) = g j (m j) (E j)`. If every `f j`, `g j` maps the unit balls into the unit ball and
  is `θ`-Lipschitz for the max of the two distances, `θ < 1`, the boundary problem has exactly
  one solution in the unit balls. Weights are absorbed into the norms of `M j`, `A j`.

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
  have : CompleteSpace s := hs.completeSpace_coe
  have : Nonempty s := hne.to_subtype
  have hf : ContractingWith ⟨θ, hθ0⟩ (hF.restrict F s s) := by
    refine ⟨hθ1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq]
    exact hlip x x.2 y y.2
  set x := ContractingWith.fixedPoint _ hf
  have hfix : hF.restrict F s s x = x := ContractingWith.fixedPoint_isFixedPt (hf := hf)
  refine ⟨x, ⟨x.2, congrArg Subtype.val hfix⟩, fun y ⟨hy, hFy⟩ ↦ ?_⟩
  have : Function.IsFixedPt (hF.restrict F s s) ⟨y, hy⟩ := Subtype.ext hFy
  exact congrArg Subtype.val (hf.fixedPoint_unique' this hfix)

section BackwardForward

variable {k : ℕ} {M A : ℕ → Type*} [∀ j, NormedAddCommGroup (M j)] [∀ j, CompleteSpace (M j)]
  [∀ j, NormedAddCommGroup (A j)] [∀ j, CompleteSpace (A j)]

/-- The map whose fixed points solve the backward/forward boundary problem. -/
def backwardForwardMap (f : ∀ j, M (j + 1) → A j → M j) (g : ∀ j, M j → A j → A (j + 1))
    (z : (∀ j : Fin (k + 1), M j) × (∀ j : Fin (k + 1), A j)) :
    (∀ j : Fin (k + 1), M j) × (∀ j : Fin (k + 1), A j) :=
  (Fin.lastCases (motive := fun j ↦ M j) 0 fun i ↦ f i (z.1 i.succ) (z.2 i.castSucc),
    Fin.cases (motive := fun j ↦ A j) 0 fun i ↦ g i (z.1 i.castSucc) (z.2 i.castSucc))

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
  set s : Set ((∀ j : Fin (k + 1), M j) × (∀ j : Fin (k + 1), A j)) :=
    {z | ∀ j, ‖z.1 j‖ ≤ 1 ∧ ‖z.2 j‖ ≤ 1}
  have hs : IsClosed s := by
    simp only [s, Set.ofPred_forall, Set.ofPred_and]
    exact isClosed_iInter fun j ↦
      (isClosed_le (continuous_norm.comp ((continuous_apply j).comp continuous_fst))
        continuous_const).inter
      (isClosed_le (continuous_norm.comp ((continuous_apply j).comp continuous_snd))
        continuous_const)
  have hne : s.Nonempty := ⟨0, fun j ↦ by simp⟩
  set F := backwardForwardMap (k := k) f g
  have hF : MapsTo F s s := fun z hz j ↦ by
    constructor
    · induction j using Fin.lastCases with
      | last => simp [F, backwardForwardMap]
      | cast i =>
        simp only [F, backwardForwardMap, Fin.lastCases_castSucc]
        exact hf i _ _ (hz _).1 (hz _).2
    · induction j using Fin.cases with
      | zero => change ‖(0 : A 0)‖ ≤ 1; simp
      | succ i =>
        simp only [F, backwardForwardMap, Fin.cases_succ]
        exact hg i _ _ (hz _).1 (hz _).2
  have hlip : ∀ z ∈ s, ∀ z' ∈ s, dist (F z) (F z') ≤ θ * dist z z' := by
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
      | last => simpa [F, backwardForwardMap] using hθd
      | cast i =>
        simp only [F, backwardForwardMap, Prod.fst_sub, Pi.sub_apply, Fin.lastCases_castSucc]
        exact (hf' i _ _ _ _ (hz _).1 (hz' _).1 (hz _).2 (hz' _).2).trans
          (mul_le_mul_of_nonneg_left (max_le (hm _) (hE _)) hθ0)
    · induction j using Fin.cases with
      | zero => change ‖(0 : A 0) - 0‖ ≤ _; simpa using hθd
      | succ i =>
        simp only [F, backwardForwardMap, Prod.snd_sub, Pi.sub_apply, Fin.cases_succ]
        exact (hg' i _ _ _ _ (hz _).1 (hz' _).1 (hz _).2 (hz' _).2).trans
          (mul_le_mul_of_nonneg_left (max_le (hm _) (hE _)) hθ0)
  -- fixed points of `F` are the solutions of the boundary problem
  have hfix : ∀ z, F z = z ↔ z.1 (Fin.last k) = 0 ∧ z.2 0 = 0 ∧
      ∀ i : Fin k, z.1 i.castSucc = f i (z.1 i.succ) (z.2 i.castSucc) ∧
        z.2 i.succ = g i (z.1 i.castSucc) (z.2 i.castSucc) := by
    intro z
    constructor
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      refine ⟨?_, ?_, fun i ↦ ⟨?_, ?_⟩⟩
      · have := congrFun h1 (Fin.last k)
        simpa [F, backwardForwardMap] using this.symm
      · have := congrFun h2 0
        simpa [F, backwardForwardMap] using this.symm
      · have := congrFun h1 i.castSucc
        simpa [F, backwardForwardMap] using this.symm
      · have := congrFun h2 i.succ
        simpa [F, backwardForwardMap] using this.symm
    · rintro ⟨hl, h0, hi⟩
      refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
      · induction j using Fin.lastCases with
        | last => simp [F, backwardForwardMap, hl]
        | cast i => simp [F, backwardForwardMap, (hi i).1]
      · induction j using Fin.cases with
        | zero => rw [h0]; rfl
        | succ i => simp [F, backwardForwardMap, (hi i).2]
  obtain ⟨z, ⟨hzs, hFz⟩, huniq⟩ := exists_unique_fixedPoint_of_isClosed hs hne hF hθ0 hθ1 hlip
  exact ⟨z, ⟨hzs, (hfix z).1 hFz⟩, fun y ⟨hys, hy⟩ ↦ huniq y ⟨hys, (hfix y).2 hy⟩⟩

end BackwardForward
