/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Relative injectivity near a compact sublevel

Limit points need not belong to the set on which we seek injectivity.
-/

@[expose] public section

open Set Filter Topology

variable {X Y α : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
  {g : X → Y} {s k : Set X}

/-- Relative version of `Set.InjOn.exists_mem_nhdsSet`, even when `k` is not contained in `s`. -/
theorem Set.InjOn.exists_mem_nhdsSet_inter (hi : InjOn g k) (hk : IsCompact k)
    (hc : ∀ x ∈ k, ContinuousWithinAt g s x)
    (hl : ∀ x ∈ k, ∃ t ∈ 𝓝 x, InjOn g (s ∩ t)) :
    ∃ t ∈ 𝓝ˢ k, InjOn g (s ∩ t) := by
  have H : ∀ p ∈ k ×ˢ k, ∀ᶠ q in 𝓝 p,
      q.1 ∈ s → q.2 ∈ s → g q.1 = g q.2 → q.1 = q.2 := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rcases eq_or_ne x y with rfl | hne
    · obtain ⟨t, ht, h⟩ := hl x hx
      filter_upwards [prod_mem_nhds ht ht] with q hq u v
      exact h ⟨u, hq.1⟩ ⟨v, hq.2⟩
    · have h : ∀ᶠ q in 𝓝[s ×ˢ s] (x, y), g q.1 ≠ g q.2 :=
        (hc x hx).prodMap (hc y hy) (isClosed_diagonal.isOpen_compl.mem_nhds (hi.ne hx hy hne))
      filter_upwards [eventually_nhdsWithin_iff.mp h] with q hq u v e
      exact (hq ⟨u, v⟩ e).elim
  rw [← eventually_nhdsSet_iff_forall, hk.nhdsSet_prod_eq hk] at H
  obtain ⟨t, ht, h⟩ := eventually_prod_self_iff'.mp H
  exact ⟨t, ht, fun x hx y hy ↦ h x hx.2 y hy.2 hx.1 hy.1⟩

variable [LinearOrder α] {f : X → α} {a c : α}

/-- One compact sublevel above the threshold suffices. -/
theorem LowerSemicontinuousOn.exists_gt_injOn_inter_sublevel
    (hf : LowerSemicontinuousOn f (closure s ∩ {x | f x ≤ c}))
    (hk : IsCompact (closure s ∩ {x | f x ≤ c})) (ha : a < c)
    (hc : ∀ x ∈ closure s, f x ≤ a → ContinuousWithinAt g s x)
    (hi : InjOn g (closure s ∩ {x | f x ≤ a}))
    (hl : ∀ x ∈ closure s, f x ≤ a → ∃ t ∈ 𝓝 x, InjOn g (s ∩ t)) :
    ∃ b > a, InjOn g (s ∩ {x | f x < b}) := by
  have hk' : IsCompact (closure s ∩ {x | f x ≤ a}) := by
    convert hf.isCompact_inter_preimage_Iic hk a using 1
    ext x
    exact ⟨fun h ↦ ⟨⟨h.1, le_trans h.2 ha.le⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  obtain ⟨t, ht, h⟩ := hi.exists_mem_nhdsSet_inter hk' (fun x hx ↦ hc x hx.1 hx.2)
    (fun x hx ↦ hl x hx.1 hx.2)
  obtain ⟨u, hu, hku, hut⟩ := mem_nhdsSet_iff_exists.mp ht
  let d := (closure s ∩ {x | f x ≤ c}) ∩ uᶜ
  have H : ∃ b > a, ∀ x ∈ d, b ≤ f x := by
    rcases d.eq_empty_or_nonempty with he | hn
    · exact ⟨c, ha, by simp [he]⟩
    obtain ⟨x, hx, hm⟩ := (hf.mono inter_subset_left).exists_isMinOn hn
      (hk.inter_right hu.isClosed_compl)
    exact ⟨f x, lt_of_not_ge fun hle ↦ hx.2 (hku ⟨hx.1.1, hle⟩), isMinOn_iff.mp hm⟩
  obtain ⟨b, hb, H⟩ := H
  refine ⟨min b c, lt_min hb ha, h.mono ?_⟩
  rintro x ⟨hx, hx'⟩
  obtain ⟨hxb, hxc⟩ := lt_min_iff.mp hx'
  refine ⟨hx, hut (Classical.byContradiction fun hn ↦ ?_)⟩
  exact hxb.not_ge (H x ⟨⟨subset_closure hx, hxc.le⟩, hn⟩)

/-- The compact-space case for a continuous function. -/
theorem Continuous.exists_gt_injOn_inter_sublevel [CompactSpace X] [TopologicalSpace α]
    [ClosedIicTopology α] [NoMaxOrder α] (hf : Continuous f)
    (hc : ∀ x ∈ closure s, f x ≤ a → ContinuousWithinAt g s x)
    (hi : InjOn g (closure s ∩ {x | f x ≤ a}))
    (hl : ∀ x ∈ closure s, f x ≤ a → ∃ t ∈ 𝓝 x, InjOn g (s ∩ t)) :
    ∃ b > a, InjOn g (s ∩ {x | f x < b}) := by
  obtain ⟨c, h⟩ := exists_gt a
  exact LowerSemicontinuousOn.exists_gt_injOn_inter_sublevel
    (fun _ _ _ hlt ↦ hf.continuousWithinAt (isOpen_Ioi.mem_nhds hlt))
    (isClosed_closure.inter (isClosed_Iic.preimage hf)).isCompact h hc hi hl
