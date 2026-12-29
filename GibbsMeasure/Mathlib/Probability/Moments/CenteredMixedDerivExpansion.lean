/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.Moments.Hermite
public import GibbsMeasure.Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# The centred mixed derivative as a sum of iterated derivatives

`ProbabilityTheory.centeredMixedDeriv m c l f` applies `∂_i^m - c` along the source coordinates
of the list `l`, one after the other, and evaluates at `0`. For `f` smooth on an open box around
`0` and `l` without repetitions it is the sum, over the subsets `T` of the coordinates of `l`, of
`(-c)^{|l| - |T|}` times the iterated derivative of order `m |T|` of `f` at `0` along the word
that repeats `m` times each coordinate of `T`, in the order of `l`.

* `iteratedDeriv_iteratedFDeriv_single_apply`: the `m`-th derivative in `t` at `0` of
  `D^k f (t e_i) (e_{w 1}, …, e_{w k})` is `D^{m + k} f (0) (e_i, …, e_i, e_{w 1}, …, e_{w k})`.
* `ProbabilityTheory.centeredMixedDeriv_eq_sum_powerset`: the expansion.

## Searches

The carrier's `ContDiff.iteratedFDeriv_single_erase` (`Calculus/ContDiff/MixedPartial.lean`) peels
one coordinate off a mixed derivative of a globally smooth map; Mathlib `d13f23b7` has
`iteratedFDeriv_succ_apply_left` and `iteratedDeriv_fun_sum`. No expansion of
`centeredMixedDeriv` (declaration search `centeredMixedDeriv|mixedDeriv` in `GibbsMeasure/`).
-/

@[expose] public section

open Finset Function
open scoped ContDiff Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Derivatives along a coordinate line of an iterated derivative**: for `f` smooth on the box
`|x_j| < R`, the `m`-th derivative at `t = 0` of `D^k f (t e_i) (e_{w 1}, …, e_{w k})` is
`D^{m + k} f (0) (e_i, …, e_i, e_{w 1}, …, e_{w k})`; the words are lists of coordinates. -/
theorem iteratedDeriv_iteratedFDeriv_single_apply {f : (ι → ℝ) → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : ContDiffOn ℝ ∞ f (Set.univ.pi fun _ : ι ↦ Set.Ioo (-R) R)) (i : ι) (m : ℕ)
    (w : List ι) :
    iteratedDeriv m (fun t : ℝ ↦ iteratedFDeriv ℝ w.length f (Pi.single i t)
        (fun k ↦ Pi.single (w.get k) 1)) 0 =
      iteratedFDeriv ℝ (List.replicate m i ++ w).length f 0
        (fun k ↦ Pi.single ((List.replicate m i ++ w).get k) 1) := by
  have hBo : IsOpen (Set.univ.pi fun _ : ι ↦ Set.Ioo (-R) R) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hmem : ∀ t : ℝ, |t| < R →
      (Pi.single i t : ι → ℝ) ∈ Set.univ.pi fun _ : ι ↦ Set.Ioo (-R) R := by
    intro t ht
    refine Set.mem_univ_pi.2 fun j ↦ ?_
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same]
      exact abs_lt.1 ht
    · rw [Pi.single_eq_of_ne hj]
      exact ⟨neg_lt_zero.2 hR, hR⟩
  have hlt : ∀ k : ℕ, (k : ℕ∞ω) < ∞ := fun k ↦ by exact_mod_cast ENat.natCast_lt_top k
  induction m generalizing w with
  | zero =>
    rw [iteratedDeriv_zero]
    exact congrArg (fun x ↦ iteratedFDeriv ℝ w.length f x (fun k ↦ Pi.single (w.get k) 1))
      (Pi.single_zero i)
  | succ m ih =>
    have hcons : (fun k : Fin (i :: w).length ↦ (Pi.single ((i :: w).get k) (1 : ℝ) : ι → ℝ)) =
        Fin.cons (Pi.single i 1) (fun k ↦ Pi.single (w.get k) 1) := by
      funext k
      refine Fin.cases ?_ (fun k ↦ ?_) k
      · rw [Fin.cons_zero]
        rfl
      · rw [Fin.cons_succ]
        rfl
    have hderiv : ∀ t : ℝ, |t| < R → HasDerivAt (fun t : ℝ ↦ iteratedFDeriv ℝ w.length f
        (Pi.single i t) (fun k ↦ Pi.single (w.get k) 1))
        (iteratedFDeriv ℝ (w.length + 1) f (Pi.single i t)
          (Fin.cons (Pi.single i 1) (fun k ↦ Pi.single (w.get k) 1))) t := by
      intro t ht
      have hft : ContDiffAt ℝ ∞ f (Pi.single i t) := hf.contDiffAt (hBo.mem_nhds (hmem t ht))
      have hD : DifferentiableAt ℝ (iteratedFDeriv ℝ w.length f) (Pi.single i t) :=
        hft.differentiableAt_iteratedFDeriv (hlt _)
      have h := (hD.hasFDerivAt.continuousMultilinear_apply_const
        (fun k ↦ (Pi.single (w.get k) (1 : ℝ) : ι → ℝ))).comp_hasDerivAt t
        (hasDerivAt_update (0 : ι → ℝ) i t)
      rw [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
      exact h
    have hev : deriv (fun t : ℝ ↦ iteratedFDeriv ℝ w.length f (Pi.single i t)
        (fun k ↦ Pi.single (w.get k) 1)) =ᶠ[𝓝 0] fun t : ℝ ↦ iteratedFDeriv ℝ (i :: w).length f
          (Pi.single i t) (fun k ↦ Pi.single ((i :: w).get k) 1) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hR] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      rw [hcons]
      exact (hderiv t ht).deriv
    have hl : List.replicate m i ++ i :: w = List.replicate (m + 1) i ++ w := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq m, ih (i :: w), hl]

namespace ProbabilityTheory

/-- **The centred mixed derivative as a sum of iterated derivatives**: for `f` smooth on the box
`|x_j| < R` and a list `l` of source coordinates without repetitions,
`centeredMixedDeriv m c l f = ∑_{T ⊆ l} (-c)^{|l| - |T|} D^{m |T|} f (0) (w_T)`, where the word
`w_T` repeats `m` times each coordinate of `T`, in the order of `l`. -/
theorem centeredMixedDeriv_eq_sum_powerset {f : (ι → ℝ) → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : ContDiffOn ℝ ∞ f (Set.univ.pi fun _ : ι ↦ Set.Ioo (-R) R)) (m : ℕ) (c : ℝ)
    {l : List ι} (hl : l.Nodup) :
    centeredMixedDeriv m c l f = ∑ T ∈ l.toFinset.powerset, (-c) ^ (l.length - T.card) *
      iteratedFDeriv ℝ (l.flatMap fun j ↦ if j ∈ T then List.replicate m j else []).length f 0
        (fun k ↦ Pi.single
          ((l.flatMap fun j ↦ if j ∈ T then List.replicate m j else []).get k) 1) := by
  set B : Set (ι → ℝ) := Set.univ.pi fun _ : ι ↦ Set.Ioo (-R) R with hB
  have hBo : IsOpen B := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hB0 : (0 : ι → ℝ) ∈ B := Set.mem_univ_pi.2 fun _ ↦ ⟨neg_lt_zero.2 hR, hR⟩
  have hle : ∀ k : ℕ, (k : ℕ∞ω) ≤ ∞ := fun k ↦ by exact_mod_cast le_top
  have hle2 : ∀ a b : ℕ, (a : ℕ∞ω) + b ≤ ∞ := fun a b ↦ by exact_mod_cast le_top
  have hword : ∀ (L L' : List ι), L = L' → ∀ (g : (ι → ℝ) → ℝ) (x : ι → ℝ),
      iteratedFDeriv ℝ L.length g x (fun k ↦ Pi.single (L.get k) 1) =
        iteratedFDeriv ℝ L'.length g x (fun k ↦ Pi.single (L'.get k) 1) := by
    rintro L L' rfl g x
    rfl
  suffices H : ∀ l : List ι, l.Nodup → ∀ g : (ι → ℝ) → ℝ, ContDiffOn ℝ ∞ g B →
      centeredMixedDeriv m c l g = ∑ T ∈ l.toFinset.powerset, (-c) ^ (l.length - T.card) *
        iteratedFDeriv ℝ (l.flatMap fun j ↦ if j ∈ T then List.replicate m j else []).length g 0
          (fun k ↦ Pi.single
            ((l.flatMap fun j ↦ if j ∈ T then List.replicate m j else []).get k) 1) from
    H l hl f hf
  intro l
  induction l with
  | nil =>
    intro _ g _
    rw [List.toFinset_nil, Finset.powerset_empty, Finset.sum_singleton, List.length_nil,
      Finset.card_empty, Nat.sub_zero, pow_zero, one_mul]
    rfl
  | cons i l ih =>
    intro hl g hg
    obtain ⟨hil, hl'⟩ := List.nodup_cons.1 hl
    have hil' : i ∉ l.toFinset := fun h ↦ hil (List.mem_toFinset.1 h)
    have hmem : ∀ t : ℝ, |t| < R → (Pi.single i t : ι → ℝ) ∈ B := by
      intro t ht
      refine Set.mem_univ_pi.2 fun j ↦ ?_
      by_cases hj : j = i
      · subst hj
        rw [Pi.single_eq_same]
        exact abs_lt.1 ht
      · rw [Pi.single_eq_of_ne hj]
        exact ⟨neg_lt_zero.2 hR, hR⟩
    -- the projection killing the coordinate `i`
    set π : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
      LinearMap.toContinuousLinearMap (LinearMap.pi fun j ↦ if j = i then 0 else LinearMap.proj j)
      with hπ
    have hπ_apply : ∀ z, π z = update z i 0 := fun z ↦ by
      ext j
      by_cases hj : j = i
      · subst hj
        simp [hπ]
      · simp [hπ, hj]
    have hupd : ∀ (t : ℝ) (z : ι → ℝ), update z i t = π z + Pi.single i t := by
      intro t z
      rw [hπ_apply]
      ext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    -- the letters of the words of `l` are not `i`
    have hne : ∀ (T : Finset ι) (k : Fin (l.flatMap fun j ↦
        if j ∈ T then List.replicate m j else []).length),
        (l.flatMap fun j ↦ if j ∈ T then List.replicate m j else []).get k ≠ i := by
      intro T k hk
      have hk' := List.get_mem (l.flatMap fun j ↦ if j ∈ T then List.replicate m j else []) k
      rw [hk, List.mem_flatMap] at hk'
      obtain ⟨a, ha, hia⟩ := hk'
      split_ifs at hia with haT
      · exact hil ((List.eq_of_mem_replicate hia) ▸ ha)
      · simp at hia
    -- the centred mixed derivative of `z ↦ g (update z i t)`
    have hIH : ∀ t : ℝ, |t| < R → centeredMixedDeriv m c l (fun z ↦ g (update z i t)) =
        ∑ T ∈ l.toFinset.powerset, (-c) ^ (l.length - T.card) *
          iteratedFDeriv ℝ (l.flatMap fun j ↦ if j ∈ T then List.replicate m j else []).length g
            (Pi.single i t) (fun k ↦ Pi.single ((l.flatMap fun j ↦
              if j ∈ T then List.replicate m j else []).get k) 1) := by
      intro t ht
      have hs : IsOpen ((fun y : ι → ℝ ↦ y + Pi.single i t) ⁻¹' B) :=
        hBo.preimage (by fun_prop)
      have hgs : ContDiffOn ℝ ∞ (fun y : ι → ℝ ↦ g (y + Pi.single i t))
          ((fun y : ι → ℝ ↦ y + Pi.single i t) ⁻¹' B) :=
        hg.comp (by fun_prop : ContDiff ℝ ∞ fun y : ι → ℝ ↦ y + Pi.single i t).contDiffOn
          fun y hy ↦ hy
      have hcomp : (fun z ↦ g (update z i t)) = (fun y : ι → ℝ ↦ g (y + Pi.single i t)) ∘ π := by
        funext z
        simp only [comp_apply, hupd]
      have hgt : ContDiffOn ℝ ∞ (fun z ↦ g (update z i t)) B := by
        rw [hcomp]
        refine hgs.comp π.contDiff.contDiffOn fun z hz ↦ ?_
        change π z + Pi.single i t ∈ B
        rw [← hupd]
        refine Set.mem_univ_pi.2 fun j ↦ ?_
        by_cases hj : j = i
        · subst hj
          rw [update_self]
          exact abs_lt.1 ht
        · rw [update_of_ne hj]
          exact Set.mem_univ_pi.1 hz j
      have hπ0 : π 0 ∈ (fun y : ι → ℝ ↦ y + Pi.single i t) ⁻¹' B := by
        change π 0 + Pi.single i t ∈ B
        rw [map_zero, zero_add]
        exact hmem t ht
      rw [ih hl' _ hgt]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      congr 1
      rw [hcomp, π.iteratedFDeriv_comp_right_of_isOpen hs hgs hπ0 (hle _),
        ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_right,
        map_zero, zero_add]
      congr 1
      funext k
      rw [hπ_apply]
      ext j
      by_cases hj : j = i
      · rw [hj, update_self, Pi.single_eq_of_ne (Ne.symm (hne T k))]
      · rw [update_of_ne hj]
    -- smoothness of the summands in `t`
    have hsmooth : ∀ T ∈ l.toFinset.powerset, ContDiffAt ℝ m (fun t : ℝ ↦
        (-c) ^ (l.length - T.card) *
          iteratedFDeriv ℝ (l.flatMap fun j ↦ if j ∈ T then List.replicate m j else []).length g
            (Pi.single i t) (fun k ↦ Pi.single ((l.flatMap fun j ↦
              if j ∈ T then List.replicate m j else []).get k) 1)) 0 := by
      intro T _
      refine contDiffAt_const.mul ?_
      have hg0 : ContDiffAt ℝ ∞ g (Pi.single i (0 : ℝ)) := by
        rw [Pi.single_zero]
        exact hg.contDiffAt (hBo.mem_nhds hB0)
      have h1 := (hg0.iteratedFDeriv_right (m := m)
        (i := (l.flatMap fun j ↦ if j ∈ T then List.replicate m j else []).length)
        (hle2 _ _)).comp (0 : ℝ) ((contDiff_update (m : ℕ∞ω) (0 : ι → ℝ) i).contDiffAt)
      exact ((ContinuousMultilinearMap.apply ℝ _ ℝ (fun k ↦ (Pi.single ((l.flatMap fun j ↦
        if j ∈ T then List.replicate m j else []).get k) (1 : ℝ) : ι → ℝ))).contDiff
          (n := (m : ℕ∞ω)).contDiffAt).comp (0 : ℝ) h1
    have hev : (fun t : ℝ ↦ centeredMixedDeriv m c l (fun z ↦ g (update z i t))) =ᶠ[𝓝 0]
        fun t : ℝ ↦ ∑ T ∈ l.toFinset.powerset, (-c) ^ (l.length - T.card) *
          iteratedFDeriv ℝ (l.flatMap fun j ↦ if j ∈ T then List.replicate m j else []).length g
            (Pi.single i t) (fun k ↦ Pi.single ((l.flatMap fun j ↦
              if j ∈ T then List.replicate m j else []).get k) 1) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hR] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      exact hIH t ht
    have hL : iteratedDeriv m (fun t : ℝ ↦ centeredMixedDeriv m c l
        (fun z ↦ g (update z i t))) 0 = ∑ T ∈ l.toFinset.powerset, (-c) ^ (l.length - T.card) *
          iteratedFDeriv ℝ (List.replicate m i ++
            l.flatMap fun j ↦ if j ∈ T then List.replicate m j else []).length g 0
            (fun k ↦ Pi.single ((List.replicate m i ++
              l.flatMap fun j ↦ if j ∈ T then List.replicate m j else []).get k) 1) := by
      rw [hev.iteratedDeriv_eq m, iteratedDeriv_fun_sum hsmooth]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_iteratedFDeriv_single_apply hR hg i m]
    have h0 : centeredMixedDeriv m c l (fun z ↦ g (update z i 0)) =
        ∑ T ∈ l.toFinset.powerset, (-c) ^ (l.length - T.card) *
          iteratedFDeriv ℝ (l.flatMap fun j ↦ if j ∈ T then List.replicate m j else []).length g
            0 (fun k ↦ Pi.single ((l.flatMap fun j ↦
              if j ∈ T then List.replicate m j else []).get k) 1) := by
      rw [hIH 0 (by rw [abs_zero]; exact hR), Pi.single_zero]
    simp only [centeredMixedDeriv]
    rw [hL, h0, List.toFinset_cons, Finset.sum_powerset_insert hil',
      List.length_cons, add_comm, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hiT : i ∉ T := fun h ↦ hil' (Finset.mem_powerset.1 hT h)
      have hw : ((i :: l).flatMap fun j ↦ if j ∈ insert i T then List.replicate m j else []) =
          List.replicate m i ++ l.flatMap fun j ↦ if j ∈ T then List.replicate m j else [] := by
        have hl2 : (l.flatMap fun j ↦ if j ∈ insert i T then List.replicate m j else []) =
            l.flatMap fun j ↦ if j ∈ T then List.replicate m j else [] := by
          simp only [List.flatMap_def]
          congr 1
          refine List.map_congr_left fun j hj ↦ ?_
          have hji : j ≠ i := fun h ↦ hil (h ▸ hj)
          simp only [Finset.mem_insert, hji, false_or]
        rw [List.flatMap_cons, ite_eq_left (Finset.mem_insert_self i T), hl2]
      rw [hword _ _ hw, Finset.card_insert_of_notMem hiT, Nat.add_sub_add_right]
    · refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hiT : i ∉ T := fun h ↦ hil' (Finset.mem_powerset.1 hT h)
      have hw : ((i :: l).flatMap fun j ↦ if j ∈ T then List.replicate m j else []) =
          l.flatMap fun j ↦ if j ∈ T then List.replicate m j else [] := by
        rw [List.flatMap_cons, ite_eq_right hiT, List.nil_append]
      have hTl : T.card ≤ l.length :=
        (Finset.card_le_card (Finset.mem_powerset.1 hT)).trans
          (List.toFinset_card_of_nodup hl').le
      rw [hword _ _ hw, Nat.sub_add_comm hTl, pow_succ]
      ring

end ProbabilityTheory
