/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Mayer
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Animal

/-!
# The Mayer decomposition of a sum over admissible families

Terms `t : T` carry nonempty supports `sup t` in a graph `H` of blocks; two terms are in contact
when their supports touch (adjacency in `H.overlapGraph.clusterGraph sup`). The carrier's Mayer
expansion `SimpleGraph.prod_one_add_eq_indepPartitionFunction` groups the families of terms by
their connected components. Here the families are restricted by an **admissibility** predicate
`A` and weighted by a **family weight** `W`, both read component by component:

* `A` is local: a family is admissible iff each of its components is;
* `W` is multiplicative over admissible families in no contact: `W (C ∪ D) = W C * W D`,
  `W ∅ = 1`.

Then `∑_{D admissible} W D` is the partition function of the gas of block sets, incompatible when
they touch, with the activities `admissibleActivity A W Y = ∑ W C` over the admissible connected
families `C` with union `Y` (`sum_admissible_eq_indepPartitionFunction`). A product bound on the
weights of the admissible families gives the activity bound
`‖admissibleActivity Y‖ ≤ 2 q c₁ e^{-(κ₁ - 3/2) d Y}` (`norm_admissibleActivity_le`). Under the
Kotecký–Preiss bound `‖admissibleActivity Y‖ ≤ ε e^{-κ size Y}` on connected block sets the sum is
the exponential of the local cluster sums (`sum_admissible_eq_cexp_sum_localClusterSum`), whose
weighted bound is the carrier's `sum_norm_localClusterSum_overlapGraph_mul_exp_le`.

This is the polymer representation of the curly bracket of T. Bałaban, CMP 122 (1989) 355,
(1.72), (1.90)–(1.91), and its exponentiation (1.97)–(1.99) (checked on the original,
pp. 387–390): the terms are the islands `X_j` with their operations `𝐓′_k(X_j)` and the
interaction terms `V(Y)` of the Mayer expansion `exp ∑ V = ∏ (1 + (e^V - 1))`; admissibility
requires the islands of a family to be disjoint and every interaction term to meet one of them;
the weight of a family is the integral, against the island operations, of the product of the
`e^{V(Y)} - 1`, multiplicative over admissible families in no contact because the islands carry
disjoint variables (`LatticeGauge.LargeField.bracketWeight`). The product weights
`W C = ∏_{t ∈ C} f t` with the trivial predicate are the carrier's case
(`admissibleActivity_true_prod`).

## Provenance

The combinatorial core generalises balaban-lean `ed64dadd` `Balaban/Polymer/Decomposition.lean`
(`decomposition`: admissibility predicate, product weights, by Scott Armstrong) to family
weights, on the carrier's components `SimpleGraph.Mayer.component` and fibres
`SimpleGraph.Mayer.fiber`; the fibre induction `Mayer.sum_fiber_admissible` and the activity
bound `norm_admissibleActivity_le` follow the carrier's `Mayer.sum_fiber` and
`Mayer.mayerActivity_mul_exp_neg_le` (ported from the same origin).
-/

@[expose] public section

noncomputable section

open Finset

namespace SimpleGraph

variable {B T : Type*} (H : SimpleGraph B) (sup : T → Finset B)

/-- Two families of terms are **in no contact**: no support of the first touches a support of
the second. -/
def NoContact (C D : Finset T) : Prop :=
  ∀ c ∈ C, ∀ d ∈ D, ¬ ∃ y ∈ sup c, ∃ z ∈ sup d, y = z ∨ H.Adj y z

variable {H sup} in
theorem NoContact.symm {C D : Finset T} (h : NoContact H sup C D) : NoContact H sup D C := by
  rintro d hd c hc ⟨y, hy, z, hz, hyz⟩
  exact h c hc d hd ⟨z, hz, y, hy, hyz.imp Eq.symm Adj.symm⟩

/-- A predicate on families of terms is **component-local** if a family satisfies it iff each of
its components (for contact) does. -/
def IsComponentLocal (A : Finset T → Prop) : Prop :=
  ∀ D, A D ↔ ∀ t ∈ D, A (Mayer.component (H := H) (sup := sup) D t)

variable {H sup} in
/-- The conjunction of component-local predicates is component-local. -/
theorem IsComponentLocal.and {A₁ A₂ : Finset T → Prop} (h₁ : H.IsComponentLocal sup A₁)
    (h₂ : H.IsComponentLocal sup A₂) : H.IsComponentLocal sup fun D ↦ A₁ D ∧ A₂ D := fun D ↦ by
  simp only
  rw [h₁ D, h₂ D]
  exact ⟨fun h t ht ↦ ⟨h.1 t ht, h.2 t ht⟩, fun h ↦ ⟨fun t ht ↦ (h t ht).1, fun t ht ↦ (h t ht).2⟩⟩

namespace Mayer

variable {H sup} [DecidableEq T]

/-- In a union of two families in no contact, the component of a member of the first family is
its component in the first family. -/
theorem component_union_left (hne : ∀ t, (sup t).Nonempty) {C D : Finset T}
    (hCD : NoContact H sup C D) {t : T} (ht : t ∈ C) :
    component (H := H) (sup := sup) (C ∪ D) t = component (H := H) (sup := sup) C t := by
  have hcl : ∀ x ∈ C, ∀ y ∈ C ∪ D, (H.overlapGraph.clusterGraph sup).Adj x y → y ∈ C := by
    intro x hx y hy hxy
    rcases mem_union.1 hy with hy | hy
    · exact hy
    · exact absurd ((overlapGraph_clusterGraph_adj_iff H sup hne).1 hxy).2 (hCD x hx y hy)
  ext s
  rw [mem_component, mem_component]
  constructor
  · rintro ⟨-, hs⟩
    exact reach_stays hcl ht hs
  · rintro ⟨hs, hr⟩
    exact ⟨mem_union_left _ hs, hr.mono subset_union_left⟩

/-- **A local admissibility predicate splits over families in no contact.** -/
theorem admissible_union_iff (hne : ∀ t, (sup t).Nonempty) {A : Finset T → Prop}
    (hA : H.IsComponentLocal sup A) {C D : Finset T}
    (hCD : NoContact H sup C D) : A (C ∪ D) ↔ A C ∧ A D := by
  rw [hA (C ∪ D), hA C, hA D]
  constructor
  · intro h
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [← component_union_left hne hCD ht]
      exact h t (mem_union_left _ ht)
    · rw [← component_union_left hne hCD.symm ht, union_comm]
      exact h t (mem_union_right _ ht)
  · rintro ⟨h₁, h₂⟩ t ht
    rcases mem_union.1 ht with ht | ht
    · rw [component_union_left hne hCD ht]
      exact h₁ t ht
    · rw [union_comm, component_union_left hne hCD.symm ht]
      exact h₂ t ht

end Mayer

variable [DecidableEq B]

/-- **The admissible activity** of a block set `Y`: the sum of the weights `W C` of the admissible
families `C` of terms that are connected for contact and whose supports cover exactly `Y`
(CMP 122 (1989) 355, (1.91)). -/
def admissibleActivity [Fintype T] [DecidableEq T] {R : Type*} [CommSemiring R]
    (A : Finset T → Prop) [DecidablePred A] (W : Finset T → R) (Y : Finset B) : R :=
  open Classical in
  ∑ C ∈ ((univ : Finset (Finset T)).filter (fun C : Finset T =>
      ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected ∧
        C.biUnion sup = Y)).filter A, W C

/-- With the trivial predicate and product weights the admissible activity is the Mayer
activity. -/
theorem admissibleActivity_true_prod [Fintype T] [DecidableEq T] {R : Type*} [CommSemiring R]
    (f : T → R) (Y : Finset B) :
    H.admissibleActivity sup (fun _ ↦ True) (fun C ↦ ∏ t ∈ C, f t) Y =
      H.mayerActivity sup f Y := by
  unfold admissibleActivity mayerActivity
  rw [filter_true_of_mem fun _ _ ↦ trivial]
  congr!


namespace Mayer

variable {H sup} [DecidableEq T]

omit [DecidableEq B] [DecidableEq T] in
/-- A family supported in `Y` and a family supported in the members of `Γ` are in no contact
when `Y` touches no member of `Γ`. -/
theorem noContact_of_subset (C D : Finset T) {Y : Finset B} {Γ : Finset (Finset B)}
    (hC : ∀ t ∈ C, sup t ⊆ Y) (hD : ∀ t ∈ D, ∃ Y' ∈ Γ, sup t ⊆ Y')
    (hY : ∀ Y' ∈ Γ, ¬ ∃ y ∈ Y, ∃ z ∈ Y', y = z ∨ H.Adj y z) : NoContact H sup C D := by
  rintro c hc d hd ⟨y, hy, z, hz, hyz⟩
  obtain ⟨Y', hY', hdY'⟩ := hD d hd
  exact hY Y' hY' ⟨y, hC c hc hy, z, hdY' hz, hyz⟩

/-- **The admissible fibre of a family of pairwise non-touching block sets is a product**: the
admissible families of terms whose components have the unions `Γ` contribute
`∏_{Y ∈ Γ} admissibleActivity Y`. -/
theorem sum_fiber_admissible [Fintype T] (hne : ∀ t, (sup t).Nonempty) {R : Type*}
    [CommSemiring R] {A : Finset T → Prop} [DecidablePred A]
    (hA : H.IsComponentLocal sup A) {W : Finset T → R}
    (hW : ∀ C D, NoContact H sup C D → A C → A D → W (C ∪ D) = W C * W D) (hW0 : W ∅ = 1)
    (Γ : Finset (Finset B))
    (hΓ : ∀ Y ∈ Γ, ∀ Y' ∈ Γ, Y ≠ Y' → ¬ ∃ y ∈ Y, ∃ z ∈ Y', y = z ∨ H.Adj y z) :
    ∑ D ∈ (fiber (H := H) (sup := sup) Γ).filter A, W D =
      ∏ Y ∈ Γ, H.admissibleActivity sup A W Y := by
  classical
  induction Γ using Finset.induction_on with
  | empty =>
    have : fiber (H := H) (sup := sup) (∅ : Finset (Finset B)) = {∅} := by
      ext D
      simp only [mem_fiber, notMem_empty, false_and, exists_false, imp_false, mem_singleton,
        IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨fun h => eq_empty_of_forall_notMem h, fun h => h ▸ fun t ht => by simp at ht⟩
    rw [this, filter_singleton, ite_eq_left ((hA ∅).2 fun t ht => absurd ht (notMem_empty t)),
      sum_singleton, hW0, prod_empty]
  | insert Y Γ hY ih =>
    have hΓ' : ∀ Y₁ ∈ Γ, ∀ Y₂ ∈ Γ, Y₁ ≠ Y₂ → ¬ ∃ y ∈ Y₁, ∃ z ∈ Y₂, y = z ∨ H.Adj y z :=
      fun a ha b hb hab => hΓ a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab
    have hYt : ∀ Y' ∈ Γ, ¬ ∃ y ∈ Y, ∃ z ∈ Y', y = z ∨ H.Adj y z := fun Y' hY' =>
      hΓ Y (mem_insert_self _ _) Y' (mem_insert_of_mem hY') fun h => hY (h ▸ hY')
    have hYd : ∀ Y' ∈ Γ, Disjoint Y Y' := fun Y' hY' =>
      Finset.disjoint_left.2 fun b hb hb' => hYt Y' hY' ⟨b, hb, b, hb', Or.inl rfl⟩
    rw [prod_insert hY, ← ih hΓ']
    unfold admissibleActivity
    rw [sum_mul_sum, ← sum_product']
    symm
    have hD'n : ∀ D' ∈ fiber (H := H) (sup := sup) Γ, ∀ t ∈ D', ¬ sup t ⊆ Y := by
      intro D' hD' t ht hsub
      obtain ⟨Y', hY', hsub'⟩ := (mem_fiber.1 hD').1 t ht
      exact not_subset_of_disjoint (hYd Y' hY').symm (hne t) hsub' hsub
    refine sum_nbij' (fun p => p.1 ∪ p.2) (fun D => (D.filter (fun t => sup t ⊆ Y),
      D.filter (fun t => ¬ sup t ⊆ Y))) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨C, D'⟩ hp
      rw [mem_product] at hp
      obtain ⟨hC, hD'⟩ := hp
      obtain ⟨hC, hCA⟩ := mem_filter.1 hC
      obtain ⟨-, hCc, hCY⟩ := mem_filter.1 hC
      obtain ⟨hD', hD'A⟩ := mem_filter.1 hD'
      have hCsub : ∀ t ∈ C, sup t ⊆ Y := fun t ht => hCY ▸ subset_biUnion_of_mem sup ht
      have hCn : ∀ Y' ∈ Γ, ∀ t ∈ C, ¬ sup t ⊆ Y' := fun Y' hY' t ht =>
        not_subset_of_disjoint (hYd Y' hY') (hne t) (hCsub t ht)
      have hnc := noContact_of_subset C D' hCsub (mem_fiber.1 hD').1 hYt
      rw [mem_filter, mem_fiber]
      refine ⟨⟨fun t ht => ?_, fun Y'' hY'' => ?_⟩, (admissible_union_iff hne hA hnc).2
        ⟨hCA, hD'A⟩⟩
      · rcases mem_union.1 ht with h | h
        · exact ⟨Y, mem_insert_self _ _, hCsub t h⟩
        · obtain ⟨Y', hY', hs⟩ := (mem_fiber.1 hD').1 t h
          exact ⟨Y', mem_insert_of_mem hY', hs⟩
      · rcases mem_insert.1 hY'' with rfl | h
        · rw [filter_union, filter_true_of_mem hCsub,
            filter_false_of_mem (hD'n D' hD'), union_empty]
          exact ⟨hCc, hCY⟩
        · rw [filter_union, filter_false_of_mem (hCn Y'' h), empty_union]
          exact (mem_fiber.1 hD').2 Y'' h
    · intro D hD
      rw [mem_filter, mem_fiber] at hD
      obtain ⟨⟨h1, h2⟩, hDA⟩ := hD
      have hY2 := h2 Y (mem_insert_self _ _)
      have hrest : ∀ t ∈ D.filter (fun t => ¬ sup t ⊆ Y), ∃ Y' ∈ Γ, sup t ⊆ Y' := by
        intro t ht
        rw [mem_filter] at ht
        obtain ⟨Y', hY', hs⟩ := h1 t ht.1
        rcases mem_insert.1 hY' with rfl | h
        · exact absurd hs ht.2
        · exact ⟨Y', h, hs⟩
      have hnc := noContact_of_subset (D.filter (fun t => sup t ⊆ Y))
        (D.filter (fun t => ¬ sup t ⊆ Y)) (fun t ht => (mem_filter.1 ht).2) hrest hYt
      rw [← filter_union_filter_not_eq (fun t => sup t ⊆ Y) D, admissible_union_iff hne hA hnc]
        at hDA
      rw [mem_product]
      refine ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hY2.1, hY2.2⟩, hDA.1⟩,
        mem_filter.2 ⟨?_, hDA.2⟩⟩
      rw [mem_fiber]
      refine ⟨hrest, fun Y' hY' => ?_⟩
      have heq : (D.filter (fun t => ¬ sup t ⊆ Y)).filter (fun t => sup t ⊆ Y') =
          D.filter (fun t => sup t ⊆ Y') := by
        rw [filter_filter]
        refine filter_congr fun t _ => ⟨fun h => h.2, fun hs => ⟨?_, hs⟩⟩
        exact not_subset_of_disjoint (hYd Y' hY').symm (hne t) hs
      rw [heq]
      exact h2 Y' (mem_insert_of_mem hY')
    · rintro ⟨C, D'⟩ hp
      rw [mem_product] at hp
      obtain ⟨hC, hD'⟩ := hp
      obtain ⟨-, -, hCY⟩ := mem_filter.1 (mem_filter.1 hC).1
      have hD' := (mem_filter.1 hD').1
      have hCsub : ∀ t ∈ C, sup t ⊆ Y := fun t ht => hCY ▸ subset_biUnion_of_mem sup ht
      simp only [filter_union, filter_true_of_mem hCsub, filter_false_of_mem (hD'n D' hD'),
        union_empty, Prod.mk.injEq, true_and]
      rw [filter_false_of_mem fun t ht hn => hn (hCsub t ht), filter_true_of_mem (hD'n D' hD'),
        empty_union]
    · intro D _
      exact filter_union_filter_not_eq _ _
    · rintro ⟨C, D'⟩ hp
      rw [mem_product] at hp
      obtain ⟨hC, hD'⟩ := hp
      obtain ⟨hC, hCA⟩ := mem_filter.1 hC
      obtain ⟨-, -, hCY⟩ := mem_filter.1 hC
      obtain ⟨hD', hD'A⟩ := mem_filter.1 hD'
      have hCsub : ∀ t ∈ C, sup t ⊆ Y := fun t ht => hCY ▸ subset_biUnion_of_mem sup ht
      exact (hW C D' (noContact_of_subset C D' hCsub (mem_fiber.1 hD').1 hYt) hCA hD'A).symm

end Mayer

/-- **The activity bound for admissible families** (the mechanism of CMP 122 (1989) 355,
(1.92)–(1.97)): if every admissible family obeys the product bound
`‖W C‖ ≤ ∏_{t ∈ C} ρ t e^{-κ₁ d (sup t)}`, the weights `ρ ≥ 0` through every block sum to at most
`q₀`, `d` is subadditive along connected families up to `c` per added term, `q = q₀ e^{κ₁ c}` has
`q c₁ ≤ 1/2`, and `#Y ≤ c₁ (1 + d Y)`, `d Y ≥ 0`, then
`‖admissibleActivity Y‖ ≤ 2 q c₁ e^{-(κ₁ - 3/2) d Y}`. -/
theorem norm_admissibleActivity_le [Fintype T] [DecidableEq T] (hne : ∀ t, (sup t).Nonempty)
    (d : Finset B → ℝ) {ρ : T → ℝ} (hρ : ∀ t, 0 ≤ ρ t) {κ₁ c q₀ c₁ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hc : 0 ≤ c) (hq₀ : 0 ≤ q₀) (hc₁ : 0 ≤ c₁) {A : Finset T → Prop} [DecidablePred A]
    {W : Finset T → ℂ}
    (hWb : ∀ C, A C → ‖W C‖ ≤ ∏ t ∈ C, (ρ t * Real.exp (-κ₁ * d (sup t))))
    (hG2 : ∀ b, ∑ t with b ∈ sup t, ρ t ≤ q₀)
    (hG3 : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      d (C.biUnion sup) ≤ ∑ t ∈ C, d (sup t) + c * (#C - 1))
    (hq : q₀ * Real.exp (κ₁ * c) * c₁ ≤ 1 / 2) {Y : Finset B} (hd : 0 ≤ d Y)
    (hG1 : (#Y : ℝ) ≤ c₁ * (1 + d Y)) :
    ‖H.admissibleActivity sup A W Y‖ ≤
      2 * (q₀ * Real.exp (κ₁ * c)) * c₁ * Real.exp (-(κ₁ - 3 / 2) * d Y) := by
  classical
  have hr0 : ∀ t, 0 ≤ ρ t * Real.exp (κ₁ * c) := fun t => mul_nonneg (hρ t) (Real.exp_pos _).le
  have hpre : 0 ≤ Real.exp (-κ₁ * d Y) * Real.exp (-κ₁ * c) := by positivity
  have hreal := Mayer.exp_mul_exp_mul_exp_sub_one_le (q := q₀ * Real.exp (κ₁ * c)) (c₁ := c₁)
    (κ₁ := κ₁) (c := c) (D := d Y) (n := #Y) (by positivity) hc₁ hκ₁ hc hd (Nat.cast_nonneg _) hq
    hG1
  unfold admissibleActivity
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun C => Real.exp (-κ₁ * d Y) *
    Real.exp (-κ₁ * c) * ∏ t ∈ C, (ρ t * Real.exp (κ₁ * c))) fun C hC => ?_).trans ?_)
  · obtain ⟨hC, hCA⟩ := mem_filter.1 hC
    obtain ⟨hconn, hCY⟩ := (mem_filter.1 hC).2
    have := Mayer.prod_mul_exp_neg_le d hρ hκ₁ (hG3 C hconn)
    rw [hCY] at this
    exact (hWb C hCA).trans this
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left ?_ hpre).trans hreal
  refine (sum_le_sum_of_subset_of_nonneg (t := ((univ : Finset T).filter
    fun t => sup t ⊆ Y).powerset.erase ∅) (fun C hC => ?_)
    fun _ _ _ => prod_nonneg fun t _ => hr0 t).trans
    ((Mayer.sum_powerset_erase_empty_prod_le _ hr0 _).trans ?_)
  · obtain ⟨hC, -⟩ := mem_filter.1 hC
    obtain ⟨hconn, hCY⟩ := (mem_filter.1 hC).2
    refine mem_erase.2 ⟨fun h0 => ?_, mem_powerset.2 fun t ht => mem_filter.2
      ⟨mem_univ _, hCY ▸ subset_biUnion_of_mem sup ht⟩⟩
    obtain ⟨t, ht⟩ := (Mayer.connected_iff_reach.1 hconn).1
    rw [h0] at ht
    exact notMem_empty t ht
  · have h := Mayer.sum_filter_subset_le hne hr0 (q₀ := q₀ * Real.exp (κ₁ * c))
      (fun b => by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hG2 b) (Real.exp_pos _).le) Y
    linarith [Real.exp_le_exp.mpr h]

/-- **The Mayer decomposition of a sum over admissible families** (CMP 122 (1989) 355,
(1.90)–(1.91)). For terms with nonempty supports, a local admissibility predicate `A` and a family
weight `W` multiplicative over admissible families in no contact with `W ∅ = 1`, the sum of `W`
over the admissible families is the partition function of the gas of block sets, incompatible
when they touch, with the admissible activities, on every finite family `Λ` containing the unions
of the admissible connected families. -/
theorem sum_admissible_eq_indepPartitionFunction [Fintype T] [DecidableEq T] [DecidableRel H.Adj]
    {R : Type*} [CommSemiring R] (hne : ∀ t, (sup t).Nonempty) {A : Finset T → Prop}
    [DecidablePred A] (hA : H.IsComponentLocal sup A)
    {W : Finset T → R} (hW : ∀ C D, NoContact H sup C D → A C → A D → W (C ∪ D) = W C * W D)
    (hW0 : W ∅ = 1) {Λ : Finset (Finset B)}
    (hΛ : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      A C → C.biUnion sup ∈ Λ) :
    ∑ D ∈ univ.filter A, W D =
      H.overlapGraph.indepPartitionFunction (H.admissibleActivity sup A W) Λ := by
  classical
  have hindep : ∀ {Γ : Finset (Finset B)}, H.overlapGraph.IsIndepSet (Γ : Set (Finset B)) →
      ∀ Y ∈ Γ, ∀ Y' ∈ Γ, Y ≠ Y' → ¬ ∃ y ∈ Y, ∃ z ∈ Y', y = z ∨ H.Adj y z :=
    fun hΓ Y hY Y' hY' hYY h => hΓ (mem_coe.2 hY) (mem_coe.2 hY') hYY (overlapGraph_adj.2 ⟨hYY, h⟩)
  unfold indepPartitionFunction
  refine (sum_fiberwise_of_maps_to (g := Mayer.componentUnions (H := H) (sup := sup)) ?_
    _).symm.trans (sum_congr rfl fun Γ hΓ => ?_)
  · intro D hD
    have hDA := (mem_filter.1 hD).2
    rw [mem_filter, mem_powerset]
    refine ⟨fun Y hY => ?_, ?_⟩
    · obtain ⟨t, ht, rfl⟩ := Mayer.mem_componentUnions.1 hY
      exact hΛ _ (Mayer.connected_component ht) ((hA D).1 hDA t ht)
    · intro Y hY Y' hY' hYY hadj
      exact Mayer.not_touch_of_mem_componentUnions hne hY hY' hYY (overlapGraph_adj.1 hadj).2
  · rw [mem_filter] at hΓ
    rw [← Mayer.sum_fiber_admissible hne hA hW hW0 Γ (hindep hΓ.2)]
    refine sum_congr (ext fun D => ?_) fun _ _ => rfl
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h.2 ▸ Mayer.mem_fiber_componentUnions hne D, h.1⟩,
      fun h => ⟨h.2, Mayer.componentUnions_eq_of_mem_fiber hne (hindep hΓ.2) h.1⟩⟩

/-- **The exponentiated bracket** (CMP 122 (1989) 355, (1.97)–(1.99)): under the hypotheses of
`sum_admissible_eq_indepPartitionFunction`, on a family `Λ` of `H`-connected block sets with the
volume bound `#X ≤ c (size X + 1)`, and the activity bound
`‖admissibleActivity X‖ ≤ ε e^{-κ size X}` with `κ ≥ κ₀ + (Δ + 1) c`, `2 ε K₀ e^{(Δ + 1) c} ≤ 1`
(`κ₀ = c (2 log Δ + 1)`, `K₀ = e^{κ₀} / (Δ² (e - 1))`), the sum over the admissible families is
`exp ∑_X 𝐑′(X)`, `𝐑′(X)` the local cluster sums of the admissible activities. -/
theorem sum_admissible_eq_cexp_sum_localClusterSum [Fintype T] [DecidableEq T]
    [DecidableRel H.Adj] [H.LocallyFinite] (hne : ∀ t, (sup t).Nonempty) {A : Finset T → Prop}
    [DecidablePred A] (hA : H.IsComponentLocal sup A)
    {W : Finset T → ℂ} (hW : ∀ C D, NoContact H sup C D → A C → A D → W (C ∪ D) = W C * W D)
    (hW0 : W ∅ = 1) {Λ : Finset (Finset B)}
    (hΛ : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      A C → C.biUnion sup ∈ Λ) {Δ : ℕ} (hΔ₁ : 1 ≤ Δ) (hΔ : ∀ v, H.degree v ≤ Δ)
    (size : Finset B → ℝ) (hsize₀ : ∀ S, 0 ≤ size S)
    (hΛc : ∀ X ∈ Λ, (H.induce (X : Set B)).Connected) {c : ℝ}
    (hvol : ∀ X ∈ Λ, (#X : ℝ) ≤ c * (size X + 1)) {ε κ : ℝ} (hε : 0 ≤ ε)
    (hκ : c * (2 * Real.log Δ + 1) + (Δ + 1) * c ≤ κ)
    (hsmall : ε * (2 * (Real.exp (c * (2 * Real.log Δ + 1)) /
      ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1)))) * Real.exp ((Δ + 1) * c) ≤ 1)
    (hw : ∀ X ∈ Λ, ‖H.admissibleActivity sup A W X‖ ≤ ε * Real.exp (-κ * size X)) :
    ∑ D ∈ univ.filter A, W D = Complex.exp (∑ X ∈ (Λ.biUnion id).powerset,
      H.overlapGraph.localClusterSum id (H.admissibleActivity sup A W) Λ X) := by
  rw [sum_admissible_eq_indepPartitionFunction H sup hne hA hW hW0 hΛ,
    indepPartitionFunction_overlapGraph_eq_exp (size := size) hΔ₁ hΔ hsize₀ hΛc hvol hε hκ hsmall
      hw, tsum_clusterTerm_overlapGraph_eq_sum_localClusterSum (size := size) hΔ₁ hΔ hsize₀ hΛc
      hvol hε hκ hsmall hw]

end SimpleGraph
