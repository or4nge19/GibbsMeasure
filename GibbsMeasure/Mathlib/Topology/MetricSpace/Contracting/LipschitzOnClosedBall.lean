/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Dynamics.FixedPoints.Basic

/-!
# A contraction of a complete set, and of a closed ball

In a metric space, let `f` be `K`-Lipschitz on a complete set `s`, `K < 1`, and map `s` to itself.
Then `f` has exactly one fixed point `x` in `s`, and its iterates from any `x₀ ∈ s` stay in `s`,
converge to `x`, and satisfy `dist (f^[n] x₀) x ≤ K ^ n * dist x₀ x` and the a priori estimate
`dist (f^[n] x₀) x ≤ K ^ n / (1 - K) * dist (f x₀) x₀`
(`LipschitzOnWith.exists_unique_isFixedPt_of_mapsTo`). The closed balls of a complete metric
space are its instances, read at the centre.

In a complete metric space, let `f` be `K`-Lipschitz on the closed ball `closedBall c r`, `K < 1`.
If `f` maps the ball to itself, it has exactly one fixed point `x` there, and its iterates from
the centre stay in the ball with `dist (f^[n] c) x ≤ K ^ n * dist c x` and the a priori estimate
`dist (f^[n] c) x ≤ K ^ n / (1 - K) * dist (f c) c`. The ball is mapped to itself as soon as `f`
moves the centre by at most `(1 - K) r`. This is Banach's fixed point theorem (S. Banach,
Fund. Math. 3 (1922), 133–181) on the complete subtype of the ball: `ContractingWith.fixedPoint`,
`ContractingWith.fixedPoint_unique'` and `ContractingWith.apriori_dist_iterate_fixedPoint_le` of
`Mathlib/Topology/MetricSpace/Contracting.lean`, read at the centre.

* `LipschitzOnWith.exists_unique_isFixedPt_of_mapsTo`: the fixed point of a map of a complete set
  to itself, its uniqueness in the set, the estimates and the convergence of the iterates;
* `LipschitzOnWith.mapsTo_closedBall_of_dist_le`: `dist (f c) c ≤ (1 - K) r` maps the ball to
  itself;
* `LipschitzOnWith.exists_unique_isFixedPt_mem_closedBall_of_mapsTo`: the fixed point of a map of
  the ball to itself, its uniqueness in the ball, and the estimates of the iterates;
* `LipschitzOnWith.exists_unique_isFixedPt_mem_closedBall`: the same under
  `dist (f c) c ≤ (1 - K) r`.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped NNReal

namespace LipschitzOnWith

variable {α : Type*} [MetricSpace α] {f : α → α} {K : ℝ≥0} {c : α} {r : ℝ}

/-- **A Lipschitz map moving the centre little maps the closed ball to itself**: if `f` is
`K`-Lipschitz on `closedBall c r` and `dist (f c) c ≤ (1 - K) r`, then `f` maps `closedBall c r`
to itself. -/
theorem mapsTo_closedBall_of_dist_le (hf : LipschitzOnWith K f (closedBall c r))
    (hc : dist (f c) c ≤ (1 - K) * r) : MapsTo f (closedBall c r) (closedBall c r) := by
  intro x hx
  have hcI : c ∈ closedBall c r := mem_closedBall_self (dist_nonneg.trans (mem_closedBall.1 hx))
  have hfx := hf.dist_le_mul x hx c hcI
  rw [mem_closedBall] at hx ⊢
  calc dist (f x) c ≤ dist (f x) (f c) + dist (f c) c := dist_triangle _ _ _
    _ ≤ K * dist x c + (1 - K) * r := add_le_add hfx hc
    _ ≤ K * r + (1 - K) * r := by gcongr
    _ = r := by ring

/-- **A contraction of a complete set to itself** (Banach's fixed point theorem for a map
Lipschitz on a set): if `f` is `K`-Lipschitz on a complete set `s`, `K < 1`, and maps `s` to
itself, then for every `x₀ ∈ s` the map `f` has exactly one fixed point `x` in `s`, the iterates of
`f` from `x₀` stay in `s`, `dist (f^[n] x₀) x ≤ K ^ n * dist x₀ x`,
`dist (f^[n] x₀) x ≤ K ^ n / (1 - K) * dist (f x₀) x₀`, and they converge to `x`. -/
theorem exists_unique_isFixedPt_of_mapsTo {s : Set α} (hf : LipschitzOnWith K f s) (hK : K < 1)
    (hs : IsComplete s) (hmaps : MapsTo f s s) {x₀ : α} (hx₀ : x₀ ∈ s) :
    ∃ x ∈ s, IsFixedPt f x ∧ (∀ y ∈ s, IsFixedPt f y → y = x) ∧
      (∀ n : ℕ, f^[n] x₀ ∈ s ∧ dist (f^[n] x₀) x ≤ K ^ n * dist x₀ x ∧
        dist (f^[n] x₀) x ≤ K ^ n / (1 - K) * dist (f x₀) x₀) ∧
      Tendsto (fun n ↦ f^[n] x₀) atTop (𝓝 x) := by
  have : CompleteSpace s := hs.completeSpace_coe
  have : Nonempty s := ⟨⟨x₀, hx₀⟩⟩
  have hF : ContractingWith K (hmaps.restrict f s s) := ⟨hK, hf.mapsToRestrict hmaps⟩
  have hfix : hmaps.restrict f s s (ContractingWith.fixedPoint _ hF) =
      ContractingWith.fixedPoint _ hF := ContractingWith.fixedPoint_isFixedPt (hf := hF)
  have hval (n : ℕ) : ((hmaps.restrict f s s)^[n] ⟨x₀, hx₀⟩ : α) = f^[n] x₀ :=
    hmaps.coe_iterate_restrict _ n
  refine ⟨_, (ContractingWith.fixedPoint _ hF).2, congrArg Subtype.val hfix,
    fun y hy hfy ↦ ?_, fun n ↦ ?_, ?_⟩
  · have hft : IsFixedPt (hmaps.restrict f s s) ⟨y, hy⟩ := Subtype.ext hfy
    exact congrArg Subtype.val (hF.fixedPoint_unique' hft hfix)
  · refine ⟨by rw [← hval]; exact ((hmaps.restrict f s s)^[n] ⟨x₀, hx₀⟩).2, ?_, ?_⟩
    · have hFn : (hmaps.restrict f s s)^[n] (ContractingWith.fixedPoint _ hF) =
          ContractingWith.fixedPoint _ hF :=
        (ContractingWith.fixedPoint_isFixedPt (hf := hF)).iterate n
      have h := (hF.toLipschitzWith.iterate n).dist_le_mul ⟨x₀, hx₀⟩
        (ContractingWith.fixedPoint _ hF)
      rw [hFn, Subtype.dist_eq, Subtype.dist_eq, hval, NNReal.coe_pow] at h
      exact h
    · calc dist (f^[n] x₀) ((ContractingWith.fixedPoint _ hF : s) : α)
          = dist ((hmaps.restrict f s s)^[n] ⟨x₀, hx₀⟩) (ContractingWith.fixedPoint _ hF) := by
            rw [Subtype.dist_eq, hval]
        _ ≤ dist (⟨x₀, hx₀⟩ : s) (hmaps.restrict f s s ⟨x₀, hx₀⟩) * K ^ n / (1 - K) :=
            hF.apriori_dist_iterate_fixedPoint_le _ n
        _ = K ^ n / (1 - K) * dist (f x₀) x₀ := by
            rw [Subtype.dist_eq, dist_comm]
            change dist (f x₀) x₀ * K ^ n / (1 - K) = _
            ring
  · exact ((continuous_subtype_val.tendsto _).comp
      (hF.tendsto_iterate_fixedPoint ⟨x₀, hx₀⟩)).congr fun n ↦ hval n

/-- **A contraction of a closed ball to itself**: in a complete metric space, if `f` is
`K`-Lipschitz on `closedBall c r`, `K < 1`, `0 ≤ r`, and `f` maps the ball to itself, then `f`
has exactly one fixed point `x` in the ball, the iterates of `f` from `c` stay in the ball,
`dist (f^[n] c) x ≤ K ^ n * dist c x`, and `dist (f^[n] c) x ≤ K ^ n / (1 - K) * dist (f c) c`. -/
theorem exists_unique_isFixedPt_mem_closedBall_of_mapsTo [CompleteSpace α]
    (hf : LipschitzOnWith K f (closedBall c r)) (hK : K < 1) (hr : 0 ≤ r)
    (hmaps : MapsTo f (closedBall c r) (closedBall c r)) :
    ∃ x ∈ closedBall c r, IsFixedPt f x ∧ (∀ y ∈ closedBall c r, IsFixedPt f y → y = x) ∧
      ∀ n : ℕ, f^[n] c ∈ closedBall c r ∧ dist (f^[n] c) x ≤ K ^ n * dist c x ∧
        dist (f^[n] c) x ≤ K ^ n / (1 - K) * dist (f c) c := by
  obtain ⟨x, hx, hfix, huniq, hiter, -⟩ := hf.exists_unique_isFixedPt_of_mapsTo hK
    isClosed_closedBall.isComplete hmaps (mem_closedBall_self hr)
  exact ⟨x, hx, hfix, huniq, hiter⟩

/-- **A contraction of a closed ball, with the a priori estimate**: in a complete metric space,
if `f` is `K`-Lipschitz on `closedBall c r`, `K < 1`, and `dist (f c) c ≤ (1 - K) r`, then `f`
has exactly one fixed point `x` in the ball, the iterates of `f` from `c` stay in the ball,
`dist (f^[n] c) x ≤ K ^ n * dist c x`, and `dist (f^[n] c) x ≤ K ^ n / (1 - K) * dist (f c) c`. -/
theorem exists_unique_isFixedPt_mem_closedBall [CompleteSpace α]
    (hf : LipschitzOnWith K f (closedBall c r)) (hK : K < 1)
    (hc : dist (f c) c ≤ (1 - K) * r) :
    ∃ x ∈ closedBall c r, IsFixedPt f x ∧ (∀ y ∈ closedBall c r, IsFixedPt f y → y = x) ∧
      ∀ n : ℕ, f^[n] c ∈ closedBall c r ∧ dist (f^[n] c) x ≤ K ^ n * dist c x ∧
        dist (f^[n] c) x ≤ K ^ n / (1 - K) * dist (f c) c := by
  have h1K : 0 < 1 - (K : ℝ) := sub_pos.2 (by exact_mod_cast hK)
  exact hf.exists_unique_isFixedPt_mem_closedBall_of_mapsTo hK
    ((mul_nonneg_iff_of_pos_left h1K).1 (dist_nonneg.trans hc))
    (hf.mapsTo_closedBall_of_dist_le hc)

end LipschitzOnWith
