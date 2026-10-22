/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Animal
public import GibbsMeasure.Mathlib.Probability.Independence.DependsOn

/-!
# The Mayer expansion over a product of probability measures

Terms `t : T` carry nonempty supports `sup t : Finset B` in a graph `H` of blocks, and weights
`f t`. Two terms are in **contact** when their supports touch: they share a block or contain
`H`-adjacent blocks, i.e. adjacency in `H.overlapGraph.clusterGraph sup`. Expanding
`∏_t (1 + f t) = ∑_{D ⊆ T} ∏_{t ∈ D} f t` and grouping each family `D` into its connected
components gives the partition function of a polymer gas whose polymers are block sets `Y`,
incompatible when they touch (`H.overlapGraph`), with the **Mayer activities**

`H.mayerActivity sup f Y = ∑_{C ⊆ T connected for contact, ⋃_{t ∈ C} sup t = Y} ∏_{t ∈ C} f t`.

* `SimpleGraph.prod_one_add_eq_indepPartitionFunction`: `∏_t (1 + f t) = Z_Λ(mayerActivity)` in
  any commutative semiring, for every finite family `Λ` of block sets containing the unions of
  the connected families;
* `SimpleGraph.integral_prod_one_add_eq_indepPartitionFunction`: for a product `ν = ⨂_b μ_b` of
  probability measures and weights `f t` depending only on the blocks of `sup t`,
  `∫ ∏_t (1 + f t) dν = Z_Λ(Y ↦ ∫ mayerActivity Y dν)` when `∏_t (1 + ‖f t‖)` is integrable
  (the general-weight Mayer expansion); `SimpleGraph.integral_cexp_sum_eq_indepPartitionFunction`
  is the case `f t = e^{V t} - 1` of bounded local terms;
* `SimpleGraph.norm_integral_mayerActivity_le`: the activity bound. If
  `‖∫ ∏_{t ∈ C} f t dν‖ ≤ ∏_{t ∈ C} ρ t e^{-κ₁ d (sup t)}` for every family `C`,
  `∑_{t, b ∈ sup t} ρ t ≤ q₀` for every block `b`, and `d` is subadditive along connected
  families up to `c` per added term, then for `q = q₀ e^{κ₁ c}` with `q c₁ ≤ 1/2` every block set
  `Y` with `d Y ≥ 0` and `#Y ≤ c₁ (1 + d Y)` has
  `‖∫ mayerActivity Y dν‖ ≤ 2 q c₁ e^{-(κ₁ - 3/2) d Y}`;
  `SimpleGraph.norm_integral_prod_cexp_sub_one_le` is the product bound for `f t = e^{V t} - 1`
  with `‖V t‖ ≤ h t ≤ 1`;
* `SimpleGraph.mayerActivity_eq_zero_of_not_connected`: if the supports are `H`-connected, the
  activity vanishes off the `H`-connected block sets
  (`SimpleGraph.connected_induce_biUnion_of_connected_induce`);
* `SimpleGraph.integral_prod_one_add_eq_cexp_of_size`: the activity bound fed into the
  Kotecký–Preiss criterion for polymers with a size
  (`SimpleGraph.indepPartitionFunction_eq_exp_of_size` and its local companions), for polymers
  incompatible when they share a block (`H = ⊥`): `∫ ∏_t (1 + f t) dν = exp L`,
  `L = ∑_Y P(Y)`, `∑_{Y ∋ b} ‖P(Y)‖ e^{κ' d Y} ≤ A e^{-κ' c'}` and `‖L‖ ≤ #(⋃ Λ) A e^{-κ' c'}`;
* `SimpleGraph.integral_prod_one_add_eq_cexp_overlapGraph`: the same for the gas of `H`-connected
  block sets touching when they share a block or contain adjacent blocks (CMP 116 §2), through
  the carrier's `SimpleGraph.indepPartitionFunction_overlapGraph_eq_exp`,
  `SimpleGraph.tsum_clusterTerm_overlapGraph_eq_sum_localClusterSum` and
  `SimpleGraph.sum_norm_localClusterSum_overlapGraph_mul_exp_le`.

* `SimpleGraph.map_prod_one_add_eq_indepPartitionFunction`,
  `SimpleGraph.norm_map_mayerActivity_le`, `SimpleGraph.map_prod_one_add_eq_exp_overlapGraph`:
  **the integrated Mayer expansion with algebra-valued weights**: for weights in a commutative
  semiring `𝔹`, local for a monotone family of subsemirings, and an additive `ℐ : 𝔹 →+ 𝔸` that
  factorizes over independent families of local elements (a product measure, a Gaussian Berezin
  integral over disjoint generators), `ℐ (∏ (1 + f))` is the partition function of the integrated
  activities, these obey the activity bound under a product bound, and for `𝔸` a commutative
  complex Banach algebra the polymer expansion of the connected-set gas follows:
  `ℐ (∏ (1 + f)) = exp ∑_X 𝐄(X)` with the weighted local bound.

The connected components are those of the contact graph induced on `D`; the bridge to chains of
contacts is `SimpleGraph.connected_induce_iff_reflTransGen`. The factorization over the
components uses the independence of functions of disjoint sets of coordinates
(`MeasureTheory.integral_finset_prod_pi_of_dependsOn`).

## Provenance

Ported from scottnarmstrong/balaban-lean `ed64dadd`, `Balaban/Polymer/Mayer.lean`, with the
combinatorial core from `Balaban/Polymer/Decomposition.lean` (`decomposition`, the case of the
trivial admissibility predicate), `isAnimal_iff` from `Balaban/Polymer/Support.lean`,
`mayerGenK_eq_zero_of_not_isAnimal` from `Balaban/Polymer/MayerSupport.lean` and `mayerGen_pe`,
`expm1_dom_prod` from `Balaban/Polymer/MayerPE.lean`. Translation onto the carrier: the origin's
gas `Xi (shareBlock Subtype.val)` on nonempty block sets is `H.overlapGraph.indepPartitionFunction`
on a finite family `Λ` of block sets (with `H = ⊥` this is `shareBlock`); its cluster sum and
local terms are `clusterTerm`, `localClusterSum`; its `pe_size` is
`SimpleGraph.indepPartitionFunction_eq_exp_of_size` and companions; `DepOn S F` is
`DependsOn F S`; the origin's `ConnSet` is connectivity of the induced contact graph. Renamings:
`mayerGenAct` ↦ `mayerActivity` (values in a commutative semiring), `mayerGen_integral_eq` ↦
`integral_prod_one_add_eq_indepPartitionFunction`, `mayer_integral_eq` ↦
`integral_cexp_sum_eq_indepPartitionFunction`, `mayerGen_activity_bound` ↦
`norm_integral_mayerActivity_le` (the weights `mayerRho = 2 H₀ e^{-κ₀ d}` and the entropy
constant `K₀` of the origin are replaced by arbitrary weights `ρ ≥ 0` with entropy sum `q₀`; the
origin is `ρ = 2 H₀ e^{-κ₀ d}`, `q₀ = 2 H₀ K₀`), `mayerGen_pe` ↦
`integral_prod_one_add_eq_cexp_of_size`, `expm1_dom_prod` ↦ `norm_integral_prod_cexp_sub_one_le`
(for any probability measure). The origin's `mayer_activity_bound` and `mayer_pe` (local terms
`‖H t‖ ≤ H₀ e^{-(κ₀ + κ₁) d}`, `H₀ ≤ log 2`) are the instances `f t = e^{H t} - 1`,
`h t = H₀ e^{-(κ₀ + κ₁) d (sup t)}` and are not restated. The integrability hypothesis
`∏_t (1 + ‖f t‖) ∈ L¹` is that of the origin.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory

namespace SimpleGraph

/-! ### Connected induced subgraphs as chains -/

section Chains

variable {V : Type*} {G : SimpleGraph V}

/-- `G` induces a connected graph on `s` iff `s` is nonempty and any two of its vertices are
joined by a chain of `G`-adjacent vertices of `s`. -/
theorem connected_induce_iff_reflTransGen {s : Set V} :
    (G.induce s).Connected ↔ s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s,
      Relation.ReflTransGen (fun a b => a ∈ s ∧ b ∈ s ∧ G.Adj a b) x y := by
  constructor
  · intro hc
    obtain ⟨⟨x, hx⟩⟩ := hc.nonempty
    refine ⟨⟨x, hx⟩, fun x hx y hy => ?_⟩
    have hr := hc.preconnected ⟨x, hx⟩ ⟨y, hy⟩
    rw [reachable_iff_reflTransGen] at hr
    exact Relation.ReflTransGen.lift (fun a : s => (a : V)) (fun a b hab => ⟨a.2, b.2, hab⟩)
      _ _ hr
  · rintro ⟨⟨x₀, hx₀⟩, hp⟩
    have hne : Nonempty s := ⟨⟨x₀, hx₀⟩⟩
    refine (connected_iff _).2 ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_, hne⟩
    have key : ∀ y, Relation.ReflTransGen (fun a b => a ∈ s ∧ b ∈ s ∧ G.Adj a b) a y →
        ∀ hy : y ∈ s, (G.induce s).Reachable ⟨a, ha⟩ ⟨y, hy⟩ := by
      intro y hy
      induction hy with
      | refl => intro _; rfl
      | tail _ hbc ih =>
        intro hc
        exact (ih hbc.1).trans (Adj.reachable (show (G.induce s).Adj ⟨_, hbc.1⟩ ⟨_, hc⟩ from
          hbc.2.2))
    exact key b (hp a ha b hb) hb

end Chains

variable {B T : Type*} (H : SimpleGraph B) (sup : T → Finset B)

/-! ### Contact of terms -/

/-- Two terms with nonempty supports are in contact (adjacent in
`H.overlapGraph.clusterGraph sup`) iff they are distinct and their supports share a block or
contain `H`-adjacent blocks. -/
theorem overlapGraph_clusterGraph_adj_iff (hne : ∀ t, (sup t).Nonempty) {t s : T} :
    (H.overlapGraph.clusterGraph sup).Adj t s ↔
      t ≠ s ∧ ∃ y ∈ sup t, ∃ z ∈ sup s, y = z ∨ H.Adj y z := by
  rw [clusterGraph_adj, overlapGraph_adj]
  refine and_congr_right fun _ => ⟨?_, fun h => ?_⟩
  · rintro (h | ⟨-, h⟩)
    · obtain ⟨y, hy⟩ := hne t
      exact ⟨y, hy, y, h ▸ hy, Or.inl rfl⟩
    · exact h
  · by_cases hts : sup t = sup s
    · exact Or.inl hts
    · exact Or.inr ⟨hts, h⟩

/-! ### Components of a family of terms -/

namespace Mayer

/-- Reachability inside the family `D` along contacts. -/
def Reach (D : Finset T) : T → T → Prop :=
  Relation.ReflTransGen fun x y => x ∈ D ∧ y ∈ D ∧ (H.overlapGraph.clusterGraph sup).Adj x y

variable {H sup}

theorem Reach.single {D : Finset T} {a b : T} (ha : a ∈ D) (hb : b ∈ D)
    (h : (H.overlapGraph.clusterGraph sup).Adj a b) : Reach H sup D a b :=
  Relation.ReflTransGen.single ⟨ha, hb, h⟩

theorem Reach.trans {D : Finset T} {a b c : T} (h : Reach H sup D a b)
    (h' : Reach H sup D b c) : Reach H sup D a c :=
  Relation.ReflTransGen.trans h h'

theorem Reach.symm {D : Finset T} {a b : T} (h : Reach H sup D a b) : Reach H sup D b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact (Reach.single hbc.2.1 hbc.1 hbc.2.2.symm).trans ih

theorem Reach.mono {D D' : Finset T} (hD : D ⊆ D') {a b : T} (h : Reach H sup D a b) :
    Reach H sup D' a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.trans (Reach.single (hD hbc.1) (hD hbc.2.1) hbc.2.2)

/-- A subfamily `D'` closed under contacts with the members of `D` contains everything reachable
in `D` from its members, and reachability stays inside `D'`. -/
theorem reach_stays {D D' : Finset T}
    (hcl : ∀ x ∈ D', ∀ y ∈ D, (H.overlapGraph.clusterGraph sup).Adj x y → y ∈ D') {a b : T}
    (ha : a ∈ D') (h : Reach H sup D a b) : b ∈ D' ∧ Reach H sup D' a b := by
  induction h with
  | refl => exact ⟨ha, Relation.ReflTransGen.refl⟩
  | tail _ hbc ih =>
    have hc := hcl _ ih.1 _ hbc.2.1 hbc.2.2
    exact ⟨hc, ih.2.trans (Reach.single ih.1 hc hbc.2.2)⟩

theorem connected_iff_reach {D : Finset T} :
    ((H.overlapGraph.clusterGraph sup).induce (D : Set T)).Connected ↔
      D.Nonempty ∧ ∀ s ∈ D, ∀ s' ∈ D, Reach H sup D s s' :=
  connected_induce_iff_reflTransGen

/-- Members of `D` whose supports touch reach each other in `D`. -/
theorem reach_of_touch (hne : ∀ t, (sup t).Nonempty) {D : Finset T} {s s' : T} (hs : s ∈ D)
    (hs' : s' ∈ D) (h : ∃ y ∈ sup s, ∃ z ∈ sup s', y = z ∨ H.Adj y z) : Reach H sup D s s' := by
  by_cases hss : s = s'
  · exact hss ▸ Relation.ReflTransGen.refl
  · exact Reach.single hs hs' ((overlapGraph_clusterGraph_adj_iff H sup hne).2 ⟨hss, h⟩)

open Classical in
/-- The component of `t` in the family `D`: the members of `D` reachable from `t` along
contacts. -/
def component (D : Finset T) (t : T) : Finset T := D.filter (Reach H sup D t)

theorem mem_component {D : Finset T} {t s : T} :
    s ∈ component (H := H) (sup := sup) D t ↔ s ∈ D ∧ Reach H sup D t s := by
  classical
  simp [component]

theorem self_mem_component {D : Finset T} {t : T} (ht : t ∈ D) :
    t ∈ component (H := H) (sup := sup) D t :=
  mem_component.2 ⟨ht, Relation.ReflTransGen.refl⟩

theorem component_subset (D : Finset T) (t : T) : component (H := H) (sup := sup) D t ⊆ D :=
  fun _ hs => (mem_component.1 hs).1

theorem component_closed {D : Finset T} {t x y : T}
    (hx : x ∈ component (H := H) (sup := sup) D t) (hy : y ∈ D)
    (hxy : (H.overlapGraph.clusterGraph sup).Adj x y) :
    y ∈ component (H := H) (sup := sup) D t := by
  rw [mem_component] at hx ⊢
  exact ⟨hy, hx.2.trans (Reach.single hx.1 hy hxy)⟩

theorem connected_component {D : Finset T} {t : T} (ht : t ∈ D) :
    ((H.overlapGraph.clusterGraph sup).induce
      (component (H := H) (sup := sup) D t : Set T)).Connected := by
  refine connected_iff_reach.2 ⟨⟨t, self_mem_component ht⟩, fun s hs s' hs' => ?_⟩
  rw [mem_component] at hs hs'
  exact (reach_stays (D' := component (H := H) (sup := sup) D t)
    (fun x hx y hy hxy => component_closed hx hy hxy) (mem_component.2 hs)
    (hs.2.symm.trans hs'.2)).2

theorem component_eq_of_mem {D : Finset T} {t t' : T}
    (h : t' ∈ component (H := H) (sup := sup) D t) :
    component (H := H) (sup := sup) D t' = component (H := H) (sup := sup) D t := by
  rw [mem_component] at h
  ext s
  rw [mem_component, mem_component]
  exact ⟨fun hs => ⟨hs.1, h.2.trans hs.2⟩, fun hs => ⟨hs.1, h.2.symm.trans hs.2⟩⟩

end Mayer

variable [DecidableEq B]

/-- The **Mayer activity** of a block set `Y`: the sum, over the families `C` of terms that are
connected for contact and whose supports cover exactly `Y`, of `∏_{t ∈ C} f t`. -/
def mayerActivity [Fintype T] {R : Type*} [CommSemiring R] (f : T → R) (Y : Finset B) :
    R :=
  open Classical in
  ∑ C ∈ (univ : Finset (Finset T)).filter (fun C : Finset T =>
      ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected ∧ C.biUnion sup = Y),
    ∏ t ∈ C, f t

namespace Mayer

variable {H sup}

/-- The members of the component of `t₀` are exactly the members of `D` supported in the union
of its supports. -/
theorem filter_subset_biUnion_component (hne : ∀ t, (sup t).Nonempty) (D : Finset T) (t₀ : T) :
    D.filter (fun s => sup s ⊆ (component (H := H) (sup := sup) D t₀).biUnion sup) =
      component (H := H) (sup := sup) D t₀ := by
  ext s
  rw [mem_filter]
  constructor
  · rintro ⟨hs, hsub⟩
    obtain ⟨b, hb⟩ := hne s
    obtain ⟨s', hs', hbs'⟩ := mem_biUnion.1 (hsub hb)
    exact (component_eq_of_mem hs').symm ▸ mem_component.2 ⟨hs,
      reach_of_touch hne (component_subset D t₀ hs') hs ⟨b, hbs', b, hb, Or.inl rfl⟩⟩
  · intro hs
    exact ⟨component_subset D t₀ hs, subset_biUnion_of_mem sup hs⟩

/-- The unions of the supports of the components of `D`. -/
def componentUnions (D : Finset T) : Finset (Finset B) :=
  D.image fun t => (component (H := H) (sup := sup) D t).biUnion sup

theorem mem_componentUnions {D : Finset T} {Y : Finset B} :
    Y ∈ componentUnions (H := H) (sup := sup) D ↔
      ∃ t ∈ D, (component (H := H) (sup := sup) D t).biUnion sup = Y :=
  mem_image

/-- The unions of distinct components do not touch. -/
theorem not_touch_of_mem_componentUnions (hne : ∀ t, (sup t).Nonempty) {D : Finset T}
    {Y₁ Y₂ : Finset B} (h₁ : Y₁ ∈ componentUnions (H := H) (sup := sup) D)
    (h₂ : Y₂ ∈ componentUnions (H := H) (sup := sup) D) (hY : Y₁ ≠ Y₂) :
    ¬ ∃ y ∈ Y₁, ∃ z ∈ Y₂, y = z ∨ H.Adj y z := by
  rintro ⟨y, hy, z, hz, hyz⟩
  obtain ⟨t₁, -, rfl⟩ := mem_componentUnions.1 h₁
  obtain ⟨t₂, -, rfl⟩ := mem_componentUnions.1 h₂
  obtain ⟨s₁, hs₁, hys₁⟩ := mem_biUnion.1 hy
  obtain ⟨s₂, hs₂, hzs₂⟩ := mem_biUnion.1 hz
  have hr := reach_of_touch hne (component_subset D t₁ hs₁) (component_subset D t₂ hs₂)
    ⟨y, hys₁, z, hzs₂, hyz⟩
  have h12 : s₂ ∈ component (H := H) (sup := sup) D t₁ :=
    mem_component.2 ⟨component_subset D t₂ hs₂, (mem_component.1 hs₁).2.trans hr⟩
  exact hY (by rw [← component_eq_of_mem h12, component_eq_of_mem hs₂])

open Classical in
/-- The families of terms whose components have the unions `Γ`: every term is supported in a
member of `Γ`, and for each `Y ∈ Γ` the terms supported in `Y` form a connected family with
union `Y`. -/
def fiber [Fintype T] (Γ : Finset (Finset B)) : Finset (Finset T) :=
  (univ : Finset (Finset T)).filter fun D : Finset T => (∀ t ∈ D, ∃ Y ∈ Γ, sup t ⊆ Y) ∧
    ∀ Y ∈ Γ, ((H.overlapGraph.clusterGraph sup).induce
      (D.filter (fun t => sup t ⊆ Y) : Set T)).Connected ∧
        (D.filter fun t => sup t ⊆ Y).biUnion sup = Y

theorem mem_fiber [Fintype T] {Γ : Finset (Finset B)} {D : Finset T} :
    D ∈ fiber (H := H) (sup := sup) Γ ↔ (∀ t ∈ D, ∃ Y ∈ Γ, sup t ⊆ Y) ∧
      ∀ Y ∈ Γ, ((H.overlapGraph.clusterGraph sup).induce
        (D.filter (fun t => sup t ⊆ Y) : Set T)).Connected ∧
          (D.filter fun t => sup t ⊆ Y).biUnion sup = Y := by
  classical
  simp [fiber]

omit [DecidableEq B] in
theorem not_subset_of_disjoint {s Y Y' : Finset B} (hd : Disjoint Y Y') (hne : s.Nonempty)
    (h : s ⊆ Y) : ¬ s ⊆ Y' := fun h' => by
  obtain ⟨b, hb⟩ := hne
  exact Finset.disjoint_left.mp hd (h hb) (h' hb)

/-- **The fiber of a disjoint family of block sets is a product**: the families of terms whose
components have the unions `Γ` contribute `∏_{Y ∈ Γ} mayerActivity Y`. -/
theorem sum_fiber [Fintype T] (hne : ∀ t, (sup t).Nonempty) {R : Type*} [CommSemiring R]
    (f : T → R) (Γ : Finset (Finset B)) (hΓ : ∀ Y ∈ Γ, ∀ Y' ∈ Γ, Y ≠ Y' → Disjoint Y Y') :
    ∑ D ∈ fiber (H := H) (sup := sup) Γ, ∏ t ∈ D, f t = ∏ Y ∈ Γ, H.mayerActivity sup f Y := by
  classical
  induction Γ using Finset.induction_on with
  | empty =>
    have : fiber (H := H) (sup := sup) (∅ : Finset (Finset B)) = {∅} := by
      ext D
      simp only [mem_fiber, notMem_empty, false_and, exists_false, imp_false, mem_singleton,
        IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨fun h => eq_empty_of_forall_notMem h, fun h => h ▸ fun t ht => by simp at ht⟩
    simp [this]
  | insert Y Γ hY ih =>
    have hΓ' : ∀ Y₁ ∈ Γ, ∀ Y₂ ∈ Γ, Y₁ ≠ Y₂ → Disjoint Y₁ Y₂ := fun a ha b hb hab =>
      hΓ a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab
    have hYd : ∀ Y' ∈ Γ, Disjoint Y Y' := fun Y' hY' =>
      hΓ Y (mem_insert_self _ _) Y' (mem_insert_of_mem hY') fun h => hY (h ▸ hY')
    rw [prod_insert hY, ← ih hΓ']
    unfold mayerActivity
    rw [sum_mul_sum, ← sum_product']
    symm
    -- members of a family of the fiber of `Γ` are never supported in `Y`
    have hD'n : ∀ D' ∈ fiber (H := H) (sup := sup) Γ, ∀ t ∈ D', ¬ sup t ⊆ Y := by
      intro D' hD' t ht hsub
      obtain ⟨Y', hY', hsub'⟩ := (mem_fiber.1 hD').1 t ht
      exact not_subset_of_disjoint (hYd Y' hY').symm (hne t) hsub' hsub
    refine sum_nbij' (fun p => p.1 ∪ p.2) (fun D => (D.filter (fun t => sup t ⊆ Y),
      D.filter (fun t => ¬ sup t ⊆ Y))) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨C, D'⟩ hp
      rw [mem_product] at hp
      obtain ⟨hC, hD'⟩ := hp
      rw [mem_filter] at hC
      have hCY : ∀ t ∈ C, sup t ⊆ Y := fun t ht => hC.2.2 ▸ subset_biUnion_of_mem sup ht
      have hCn : ∀ Y' ∈ Γ, ∀ t ∈ C, ¬ sup t ⊆ Y' := fun Y' hY' t ht =>
        not_subset_of_disjoint (hYd Y' hY') (hne t) (hCY t ht)
      rw [mem_fiber]
      refine ⟨fun t ht => ?_, fun Y'' hY'' => ?_⟩
      · rcases mem_union.1 ht with h | h
        · exact ⟨Y, mem_insert_self _ _, hCY t h⟩
        · obtain ⟨Y', hY', hs⟩ := (mem_fiber.1 hD').1 t h
          exact ⟨Y', mem_insert_of_mem hY', hs⟩
      · rcases mem_insert.1 hY'' with rfl | h
        · rw [filter_union, filter_true_of_mem hCY,
            filter_false_of_mem (hD'n D' hD'), union_empty]
          exact ⟨hC.2.1, hC.2.2⟩
        · rw [filter_union, filter_false_of_mem (hCn Y'' h), empty_union]
          exact (mem_fiber.1 hD').2 Y'' h
    · intro D hD
      rw [mem_fiber] at hD
      obtain ⟨h1, h2⟩ := hD
      have hY2 := h2 Y (mem_insert_self _ _)
      rw [mem_product, mem_filter]
      refine ⟨⟨mem_univ _, hY2⟩, ?_⟩
      rw [mem_fiber]
      refine ⟨fun t ht => ?_, fun Y' hY' => ?_⟩
      · rw [mem_filter] at ht
        obtain ⟨Y', hY', hs⟩ := h1 t ht.1
        rcases mem_insert.1 hY' with rfl | h
        · exact absurd hs ht.2
        · exact ⟨Y', h, hs⟩
      · have heq : (D.filter (fun t => ¬ sup t ⊆ Y)).filter (fun t => sup t ⊆ Y') =
            D.filter (fun t => sup t ⊆ Y') := by
          rw [filter_filter]
          refine filter_congr fun t _ => ⟨fun h => h.2, fun hs => ⟨?_, hs⟩⟩
          exact not_subset_of_disjoint (hYd Y' hY').symm (hne t) hs
        rw [heq]
        exact h2 Y' (mem_insert_of_mem hY')
    · rintro ⟨C, D'⟩ hp
      rw [mem_product] at hp
      obtain ⟨hC, hD'⟩ := hp
      rw [mem_filter] at hC
      have hCY : ∀ t ∈ C, sup t ⊆ Y := fun t ht => hC.2.2 ▸ subset_biUnion_of_mem sup ht
      simp only [filter_union, filter_true_of_mem hCY, filter_false_of_mem (hD'n D' hD'),
        union_empty, Prod.mk.injEq, true_and]
      rw [filter_false_of_mem fun t ht hn => hn (hCY t ht), filter_true_of_mem (hD'n D' hD'),
        empty_union]
    · intro D _
      exact filter_union_filter_not_eq _ _
    · rintro ⟨C, D'⟩ hp
      rw [mem_product] at hp
      obtain ⟨hC, hD'⟩ := hp
      rw [mem_filter] at hC
      have hCY : ∀ t ∈ C, sup t ⊆ Y := fun t ht => hC.2.2 ▸ subset_biUnion_of_mem sup ht
      have hdisj : Disjoint C D' :=
        Finset.disjoint_left.mpr fun t htC htD => hD'n D' hD' t htD (hCY t htC)
      exact (prod_union hdisj).symm

/-- Every family lies in the fiber of the unions of its components. -/
theorem mem_fiber_componentUnions [Fintype T] (hne : ∀ t, (sup t).Nonempty) (D : Finset T) :
    D ∈ fiber (H := H) (sup := sup) (componentUnions (H := H) (sup := sup) D) := by
  rw [mem_fiber]
  refine ⟨fun t ht => ⟨_, mem_componentUnions.2 ⟨t, ht, rfl⟩,
    subset_biUnion_of_mem sup (self_mem_component ht)⟩, fun Y hY => ?_⟩
  obtain ⟨t, ht, rfl⟩ := mem_componentUnions.1 hY
  rw [filter_subset_biUnion_component hne]
  exact ⟨connected_component ht, rfl⟩

/-- In the fiber of a family `Γ` of pairwise non-touching block sets, the component of a term
supported in `Y ∈ Γ` is the family of the terms supported in `Y`. -/
theorem component_eq_filter [Fintype T] (hne : ∀ t, (sup t).Nonempty) {Γ : Finset (Finset B)}
    (hΓ : ∀ Y ∈ Γ, ∀ Y' ∈ Γ, Y ≠ Y' → ¬ ∃ y ∈ Y, ∃ z ∈ Y', y = z ∨ H.Adj y z)
    {D : Finset T} (hD : D ∈ fiber (H := H) (sup := sup) Γ) {Y : Finset B} (hY : Y ∈ Γ) {t : T}
    (ht : t ∈ D) (hsub : sup t ⊆ Y) :
    component (H := H) (sup := sup) D t = D.filter fun s => sup s ⊆ Y := by
  obtain ⟨h1, h2⟩ := mem_fiber.1 hD
  have htY : t ∈ D.filter fun s => sup s ⊆ Y := mem_filter.2 ⟨ht, hsub⟩
  ext s
  constructor
  · intro hs
    rw [mem_component] at hs
    refine (reach_stays (D' := D.filter fun s => sup s ⊆ Y) (fun x hx y hy hxy => ?_) htY
      hs.2).1
    rw [mem_filter] at hx ⊢
    refine ⟨hy, ?_⟩
    obtain ⟨Y', hY', hyY'⟩ := h1 y hy
    have : Y = Y' := by
      by_contra hYY
      obtain ⟨-, a, ha, b, hb, hab⟩ := (overlapGraph_clusterGraph_adj_iff H sup hne).1 hxy
      exact hΓ Y hY Y' hY' hYY ⟨a, hx.2 ha, b, hyY' hb, hab⟩
    exact this ▸ hyY'
  · intro hs
    rw [mem_component]
    have hconn := (connected_iff_reach.1 (h2 Y hY).1).2 t htY s hs
    exact ⟨(mem_filter.1 hs).1, Reach.mono (filter_subset _ _) hconn⟩

/-- A family in the fiber of a family `Γ` of pairwise non-touching block sets has the component
unions `Γ`. -/
theorem componentUnions_eq_of_mem_fiber [Fintype T] (hne : ∀ t, (sup t).Nonempty)
    {Γ : Finset (Finset B)}
    (hΓ : ∀ Y ∈ Γ, ∀ Y' ∈ Γ, Y ≠ Y' → ¬ ∃ y ∈ Y, ∃ z ∈ Y', y = z ∨ H.Adj y z)
    {D : Finset T} (hD : D ∈ fiber (H := H) (sup := sup) Γ) :
    componentUnions (H := H) (sup := sup) D = Γ := by
  obtain ⟨h1, h2⟩ := mem_fiber.1 hD
  ext Y
  rw [mem_componentUnions]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨Y', hY', hsub⟩ := h1 t ht
    rw [component_eq_filter hne hΓ hD hY' ht hsub, (h2 Y' hY').2]
    exact hY'
  · intro hY
    obtain ⟨t, ht⟩ := (connected_iff_reach.1 (h2 Y hY).1).1
    rw [mem_filter] at ht
    exact ⟨t, ht.1, by rw [component_eq_filter hne hΓ hD hY ht.1 ht.2]; exact (h2 Y hY).2⟩

end Mayer

/-- **The Mayer expansion**, combinatorial form. For terms with nonempty supports and weights in
a commutative semiring, `∏_t (1 + f t)` is the partition function of the gas of block sets,
incompatible when they touch (`H.overlapGraph`), with the Mayer activities, on every finite family
`Λ` of block sets containing the unions of the connected families of terms. -/
theorem prod_one_add_eq_indepPartitionFunction [Fintype T] [DecidableRel H.Adj] {R : Type*}
    [CommSemiring R] (hne : ∀ t, (sup t).Nonempty) (f : T → R) {Λ : Finset (Finset B)}
    (hΛ : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      C.biUnion sup ∈ Λ) :
    ∏ t, (1 + f t) = H.overlapGraph.indepPartitionFunction (H.mayerActivity sup f) Λ := by
  classical
  have hindep : ∀ {Γ : Finset (Finset B)}, H.overlapGraph.IsIndepSet (Γ : Set (Finset B)) →
      ∀ Y ∈ Γ, ∀ Y' ∈ Γ, Y ≠ Y' → ¬ ∃ y ∈ Y, ∃ z ∈ Y', y = z ∨ H.Adj y z :=
    fun hΓ Y hY Y' hY' hYY h => hΓ (mem_coe.2 hY) (mem_coe.2 hY') hYY (overlapGraph_adj.2 ⟨hYY, h⟩)
  have hdisj : ∀ {Γ : Finset (Finset B)}, H.overlapGraph.IsIndepSet (Γ : Set (Finset B)) →
      ∀ Y ∈ Γ, ∀ Y' ∈ Γ, Y ≠ Y' → Disjoint Y Y' := fun hΓ Y hY Y' hY' hYY =>
    Finset.disjoint_left.2 fun b hb hb' => hindep hΓ Y hY Y' hY' hYY ⟨b, hb, b, hb', Or.inl rfl⟩
  rw [prod_one_add, powerset_univ]
  unfold indepPartitionFunction
  refine (sum_fiberwise_of_maps_to (g := Mayer.componentUnions (H := H) (sup := sup)) ?_
    _).symm.trans (sum_congr rfl fun Γ hΓ => ?_)
  · intro D _
    rw [mem_filter, mem_powerset]
    refine ⟨fun Y hY => ?_, ?_⟩
    · obtain ⟨t, ht, rfl⟩ := Mayer.mem_componentUnions.1 hY
      exact hΛ _ (Mayer.connected_component ht)
    · intro Y hY Y' hY' hYY hadj
      exact Mayer.not_touch_of_mem_componentUnions hne hY hY' hYY (overlapGraph_adj.1 hadj).2
  · rw [mem_filter] at hΓ
    rw [← Mayer.sum_fiber hne f Γ (hdisj hΓ.2)]
    refine sum_congr (ext fun D => ?_) fun _ _ => rfl
    rw [mem_filter]
    exact ⟨fun h => h.2 ▸ Mayer.mem_fiber_componentUnions hne D,
      fun h => ⟨mem_univ _, Mayer.componentUnions_eq_of_mem_fiber hne (hindep hΓ.2) h⟩⟩

omit [DecidableEq B] in
/-- In an independent family of the touching graph, distinct members are disjoint. -/
theorem disjoint_of_isIndepSet_overlapGraph {Γ : Finset (Finset B)}
    (hΓ : H.overlapGraph.IsIndepSet (Γ : Set (Finset B))) :
    ∀ Y ∈ Γ, ∀ Y' ∈ Γ, Y ≠ Y' → Disjoint Y Y' := fun _ hY _ hY' hYY =>
  Finset.disjoint_left.2 fun b hb hb' =>
    hΓ (mem_coe.2 hY) (mem_coe.2 hY') hYY (overlapGraph_adj.2 ⟨hYY, b, hb, b, hb', Or.inl rfl⟩)

variable {H sup}

/-- A family of terms with `H`-connected supports that is connected for contact has an
`H`-connected union. -/
theorem connected_induce_biUnion_of_connected_induce
    (hsup : ∀ t, (H.induce (sup t : Set B)).Connected) {C : Finset T}
    (hC : ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected) :
    (H.induce (C.biUnion sup : Set B)).Connected := by
  classical
  have hc : (H.overlapGraph.clusterGraph fun t : C => sup t).Connected := by
    have h := clusterGraph_comap H.overlapGraph (Function.Embedding.subtype (· ∈ C)) sup
    rw [show (fun t : C => sup t) = sup ∘ Function.Embedding.subtype (· ∈ C) from rfl, ← h]
    exact hC
  have hU : (univ : Finset C).biUnion (fun t => sup t) = C.biUnion sup := by
    ext b
    simp
  rw [← hU]
  exact connected_induce_biUnion_of_connected_clusterGraph (fun t => hsup t) hc

/-- If the supports of the terms are `H`-connected, the Mayer activity vanishes off the
`H`-connected block sets: a connected family of connected supports has a connected union. -/
theorem mayerActivity_eq_zero_of_not_connected [Fintype T] {R : Type*} [CommSemiring R]
    (hsup : ∀ t, (H.induce (sup t : Set B)).Connected) (f : T → R) {Y : Finset B}
    (hY : ¬ (H.induce (Y : Set B)).Connected) : H.mayerActivity sup f Y = 0 := by
  classical
  unfold mayerActivity
  refine sum_eq_zero fun C hC => ?_
  obtain ⟨hconn, rfl⟩ := (mem_filter.1 hC).2
  exact absurd (connected_induce_biUnion_of_connected_induce hsup hconn) hY

/-! ### Integration against a product of probability measures -/

section Integral

/-- `‖mayerActivity Y‖ ≤ ∏_{t, sup t ⊆ Y} (1 + ‖f t‖)`. -/
theorem norm_mayerActivity_le [Fintype T] (f : T → ℂ) (Y : Finset B) :
    ‖H.mayerActivity sup f Y‖ ≤ ∏ t with sup t ⊆ Y, (1 + ‖f t‖) := by
  classical
  unfold mayerActivity
  rw [prod_one_add]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (sum_le_sum fun C _ => le_of_eq (norm_prod _ _))
    (sum_le_sum_of_subset_of_nonneg ?_ fun C _ _ => prod_nonneg fun t _ => norm_nonneg _)
  intro C hC
  rw [mem_filter] at hC
  rw [mem_powerset]
  intro t ht
  rw [mem_filter]
  exact ⟨mem_univ _, hC.2.2 ▸ subset_biUnion_of_mem sup ht⟩

/-- The product of the Mayer activities of pairwise disjoint block sets is dominated by
`∏_t (1 + ‖f t‖)`. -/
theorem norm_prod_mayerActivity_le [Fintype T] (hne : ∀ t, (sup t).Nonempty) (f : T → ℂ)
    (Γ : Finset (Finset B)) (hΓ : ∀ Y ∈ Γ, ∀ Y' ∈ Γ, Y ≠ Y' → Disjoint Y Y') :
    ‖∏ Y ∈ Γ, H.mayerActivity sup f Y‖ ≤ ∏ t, (1 + ‖f t‖) := by
  classical
  rw [norm_prod]
  refine (prod_le_prod₀ (fun Y _ => norm_nonneg _) fun Y _ => norm_mayerActivity_le f Y).trans ?_
  rw [← prod_biUnion]
  · exact prod_le_prod_of_subset_of_one_le₀ (subset_univ _) (fun t _ => by positivity)
      fun t _ _ => le_add_of_nonneg_right (norm_nonneg _)
  · intro Y hY Y' hY' hYY
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht ht'
    rw [mem_filter] at ht ht'
    exact Mayer.not_subset_of_disjoint (hΓ Y hY Y' hY' hYY) (hne t) ht.2 ht'.2

variable {Ω : B → Type*}

/-- The Mayer activity of `Y` depends on the configuration only through the blocks of `Y`. -/
theorem dependsOn_mayerActivity [Fintype T] {f : T → (∀ b, Ω b) → ℂ}
    (hloc : ∀ t, DependsOn (f t) (sup t : Set B)) (Y : Finset B) :
    DependsOn (fun Φ => H.mayerActivity sup (fun t => f t Φ) Y) (Y : Set B) := by
  classical
  intro Φ Φ' hΦ
  unfold mayerActivity
  refine sum_congr rfl fun C hC => prod_congr rfl fun t ht => hloc t fun b hb => hΦ b ?_
  rw [mem_filter] at hC
  exact mem_coe.2 (hC.2.2 ▸ subset_biUnion_of_mem sup ht (mem_coe.1 hb))

theorem measurable_mayerActivity [Fintype T] [∀ b, MeasurableSpace (Ω b)]
    {f : T → (∀ b, Ω b) → ℂ} (hmeas : ∀ t, Measurable (f t)) (Y : Finset B) :
    Measurable fun Φ => H.mayerActivity sup (fun t => f t Φ) Y := by
  classical
  unfold mayerActivity
  exact Finset.measurable_fun_sum _ fun C _ => Finset.measurable_fun_prod _ fun t _ => hmeas t

variable (H) [Fintype B] [Fintype T] [∀ b, MeasurableSpace (Ω b)] (μ : ∀ b, Measure (Ω b))
  [∀ b, IsProbabilityMeasure (μ b)]

/-- **The Mayer expansion with general weights** over a product of probability measures. For
terms with nonempty supports, weights `f t` depending only on the blocks of `sup t` and an
integrable dominating function `∏_t (1 + ‖f t‖)`, the integral of `∏_t (1 + f t)` is the
partition function of the gas of block sets, incompatible when they touch, with the integrated
Mayer activities, on every finite family `Λ` containing the unions of the connected families. -/
theorem integral_prod_one_add_eq_indepPartitionFunction [DecidableRel H.Adj]
    (hne : ∀ t, (sup t).Nonempty) {f : T → (∀ b, Ω b) → ℂ}
    (hloc : ∀ t, DependsOn (f t) (sup t : Set B)) (hmeas : ∀ t, Measurable (f t))
    (hdom : Integrable (fun Φ => ∏ t, (1 + ‖f t Φ‖)) (Measure.pi μ)) {Λ : Finset (Finset B)}
    (hΛ : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      C.biUnion sup ∈ Λ) :
    ∫ Φ, ∏ t, (1 + f t Φ) ∂(Measure.pi μ) = H.overlapGraph.indepPartitionFunction
      (fun Y => ∫ Φ, H.mayerActivity sup (fun t => f t Φ) Y ∂(Measure.pi μ)) Λ := by
  have hpt : ∀ Φ, ∏ t, (1 + f t Φ) =
      H.overlapGraph.indepPartitionFunction (H.mayerActivity sup fun t => f t Φ) Λ :=
    fun Φ => prod_one_add_eq_indepPartitionFunction H sup hne _ hΛ
  simp_rw [hpt]
  unfold indepPartitionFunction
  rw [integral_finsetSum _ fun Γ hΓ => ?_]
  · refine sum_congr rfl fun Γ hΓ => integral_finset_prod_pi_of_dependsOn Γ id _
      (disjoint_of_isIndepSet_overlapGraph H (mem_filter.1 hΓ).2)
      (fun Y _ => dependsOn_mayerActivity hloc Y)
      (fun Y _ => (measurable_mayerActivity hmeas Y).stronglyMeasurable) fun Y _ => ?_
    refine hdom.mono (measurable_mayerActivity hmeas Y).aestronglyMeasurable
      (ae_of_all _ fun Φ => ?_)
    have h := norm_prod_mayerActivity_le (H := H) (sup := sup) hne (fun t => f t Φ) {Y} (by simp)
    rw [prod_singleton] at h
    refine h.trans (le_of_eq ?_)
    rw [Real.norm_of_nonneg (prod_nonneg fun t _ => by positivity)]
  · refine hdom.mono (Finset.measurable_prod _ fun Y _ =>
      measurable_mayerActivity hmeas Y).aestronglyMeasurable (ae_of_all _ fun Φ => ?_)
    refine (norm_prod_mayerActivity_le hne _ Γ
      (disjoint_of_isIndepSet_overlapGraph H (mem_filter.1 hΓ).2)).trans (le_of_eq ?_)
    rw [Real.norm_of_nonneg (prod_nonneg fun t _ => by positivity)]

/-- **The Mayer expansion of `e^{∑ V}`**: for bounded measurable local terms `V t` depending only
on the blocks of `sup t`, `∫ e^{∑_t V t} dν` is the partition function of the gas of block sets
with the integrated Mayer activities of the weights `e^{V t} - 1`. -/
theorem integral_cexp_sum_eq_indepPartitionFunction [DecidableRel H.Adj]
    (hne : ∀ t, (sup t).Nonempty) {V : T → (∀ b, Ω b) → ℂ}
    (hloc : ∀ t, DependsOn (V t) (sup t : Set B)) (hmeas : ∀ t, Measurable (V t))
    (hbdd : ∀ t, ∃ C, ∀ Φ, ‖V t Φ‖ ≤ C) {Λ : Finset (Finset B)}
    (hΛ : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      C.biUnion sup ∈ Λ) :
    ∫ Φ, Complex.exp (∑ t, V t Φ) ∂(Measure.pi μ) = H.overlapGraph.indepPartitionFunction
      (fun Y => ∫ Φ, H.mayerActivity sup (fun t => Complex.exp (V t Φ) - 1) Y ∂(Measure.pi μ))
      Λ := by
  have hf : ∀ Φ, Complex.exp (∑ t, V t Φ) = ∏ t, (1 + (Complex.exp (V t Φ) - 1)) := fun Φ => by
    rw [Complex.exp_sum]
    exact prod_congr rfl fun t _ => by ring
  simp_rw [hf]
  have hm : ∀ t, Measurable fun Φ => Complex.exp (V t Φ) - 1 := fun t =>
    (Complex.measurable_exp.comp (hmeas t)).sub_const 1
  choose C hC using hbdd
  refine integral_prod_one_add_eq_indepPartitionFunction H μ hne
    (fun t _ _ h => by simp only [hloc t h]) hm ?_ hΛ
  refine Integrable.of_bound (C := ∏ t, (1 + (Real.exp (C t) + 1)))
    (Finset.measurable_prod _ fun t _ => measurable_const.add (hm t).norm).aestronglyMeasurable
    (ae_of_all _ fun Φ => ?_)
  rw [Real.norm_of_nonneg (prod_nonneg fun t _ => by positivity)]
  refine prod_le_prod₀ (fun t _ => by positivity) fun t _ => ?_
  gcongr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  gcongr
  exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 (hC t Φ))

end Integral

/-- **The product bound for the weights `e^{V t} - 1`** of small local terms, against any
probability measure: if `‖V t‖ ≤ h t ≤ 1`, then `‖∫ ∏_{t ∈ C} (e^{V t} - 1)‖ ≤ ∏_{t ∈ C} 2 h t`. -/
theorem norm_integral_prod_cexp_sub_one_le {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {V : T → X → ℂ} {h : T → ℝ} (hV : ∀ t x, ‖V t x‖ ≤ h t)
    (h1 : ∀ t, h t ≤ 1) (C : Finset T) :
    ‖∫ x, ∏ t ∈ C, (Complex.exp (V t x) - 1) ∂ν‖ ≤ ∏ t ∈ C, 2 * h t := by
  refine (norm_integral_le_of_norm_le_const (C := ∏ t ∈ C, 2 * h t)
    (ae_of_all _ fun x => ?_)).trans (by simp)
  rw [norm_prod]
  exact prod_le_prod₀ (fun t _ => norm_nonneg _) fun t _ =>
    (Complex.norm_exp_sub_one_le ((hV t x).trans (h1 t))).trans
      (mul_le_mul_of_nonneg_left (hV t x) zero_le_two)

/-! ### The activity bound -/

namespace Mayer

/-- `∑_{∅ ≠ C ⊆ S} ∏_{t ∈ C} r t ≤ e^{∑_{t ∈ S} r t} - 1` for nonnegative `r`. -/
theorem sum_powerset_erase_empty_prod_le {ι : Type*} [DecidableEq ι] (r : ι → ℝ)
    (hr : ∀ t, 0 ≤ r t) (S : Finset ι) :
    ∑ C ∈ S.powerset.erase ∅, ∏ t ∈ C, r t ≤ Real.exp (∑ t ∈ S, r t) - 1 := by
  have h1 : ∏ t ∈ S, (1 + r t) = ∑ C ∈ S.powerset, ∏ t ∈ C, r t := prod_one_add S
  have h2 := add_sum_erase S.powerset (fun C => ∏ t ∈ C, r t) (empty_mem_powerset S)
  have h3 := Real.prod_one_add_le_exp_sum S hr
  simp only [prod_empty] at h2
  linarith

/-- The real inequality closing the activity bound: for `0 ≤ q n ≤ q c₁ (1 + D)`, `q c₁ ≤ 1/2`
and `D ≥ 0`, `e^{-κ₁ D} e^{-κ₁ c} (e^{q n} - 1) ≤ 2 q c₁ e^{-(κ₁ - 3/2) D}`. -/
theorem exp_mul_exp_mul_exp_sub_one_le {q c₁ κ₁ c D n : ℝ} (hq0 : 0 ≤ q) (hc1 : 0 ≤ c₁)
    (hκ1 : 0 ≤ κ₁) (hc : 0 ≤ c) (hD : 0 ≤ D) (hn : 0 ≤ n) (hqc : q * c₁ ≤ 1 / 2)
    (hG1 : n ≤ c₁ * (1 + D)) :
    Real.exp (-κ₁ * D) * Real.exp (-κ₁ * c) * (Real.exp (q * n) - 1) ≤
      2 * q * c₁ * Real.exp (-(κ₁ - 3 / 2) * D) := by
  set x : ℝ := q * n with hx
  have hx0 : 0 ≤ x := mul_nonneg hq0 hn
  have hx1 : x ≤ q * c₁ * (1 + D) := by
    rw [hx, mul_assoc]; exact mul_le_mul_of_nonneg_left hG1 hq0
  have hx2 : q * c₁ * (1 + D) ≤ (1 + D) / 2 := by nlinarith
  have h1 : Real.exp x - 1 ≤ x * Real.exp x := by
    have := Real.add_one_le_exp (-x)
    have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos x]
  have h3 : x * Real.exp x ≤ q * c₁ * (1 + D) * Real.exp ((1 + D) / 2) :=
    mul_le_mul hx1 (Real.exp_le_exp.mpr (hx1.trans hx2)) (Real.exp_pos _).le (by positivity)
  have h4 : 1 + D ≤ Real.exp D := by linarith [Real.add_one_le_exp D]
  have hqc0 : 0 ≤ q * c₁ := mul_nonneg hq0 hc1
  have h5 : q * c₁ * (1 + D) * Real.exp ((1 + D) / 2) ≤
      q * c₁ * (Real.exp D * Real.exp (1 / 2) * Real.exp (D / 2)) := by
    have e1 : Real.exp ((1 + D) / 2) = Real.exp (1 / 2) * Real.exp (D / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1]
    calc q * c₁ * (1 + D) * (Real.exp (1 / 2) * Real.exp (D / 2))
        ≤ q * c₁ * Real.exp D * (Real.exp (1 / 2) * Real.exp (D / 2)) := by gcongr
      _ = q * c₁ * (Real.exp D * Real.exp (1 / 2) * Real.exp (D / 2)) := by ring
  have h6 : Real.exp (1 / 2) ≤ 2 := by
    have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
    have hm : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have h7 : Real.exp (-κ₁ * c) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h8 : Real.exp (q * n) - 1 ≤ q * c₁ * (Real.exp D * Real.exp (1 / 2) * Real.exp (D / 2)) :=
    h1.trans (h3.trans h5)
  have h9 : 0 ≤ Real.exp (q * n) - 1 := by linarith [Real.add_one_le_exp (q * n)]
  calc Real.exp (-κ₁ * D) * Real.exp (-κ₁ * c) * (Real.exp (q * n) - 1)
      ≤ Real.exp (-κ₁ * D) * 1 * (q * c₁ * (Real.exp D * Real.exp (1 / 2) * Real.exp (D / 2))) := by
        gcongr
    _ ≤ Real.exp (-κ₁ * D) * 1 * (q * c₁ * (Real.exp D * 2 * Real.exp (D / 2))) := by gcongr
    _ = 2 * q * c₁ * (Real.exp (-κ₁ * D) * Real.exp D * Real.exp (D / 2)) := by ring
    _ = 2 * q * c₁ * Real.exp (-(κ₁ - 3 / 2) * D) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

/-- Subadditivity of `d` along a family `C`, up to `c` per added term, turns the product of the
weights `ρ t e^{-κ₁ d (sup t)}` into `e^{-κ₁ d(⋃ sup)} e^{-κ₁ c} ∏_{t ∈ C} ρ t e^{κ₁ c}`. -/
theorem prod_mul_exp_neg_le (d : Finset B → ℝ) {ρ : T → ℝ} (hρ : ∀ t, 0 ≤ ρ t) {κ₁ c : ℝ}
    (hκ₁ : 0 ≤ κ₁) {C : Finset T} (hG3 : d (C.biUnion sup) ≤ ∑ t ∈ C, d (sup t) + c * (#C - 1)) :
    ∏ t ∈ C, (ρ t * Real.exp (-κ₁ * d (sup t))) ≤
      Real.exp (-κ₁ * d (C.biUnion sup)) * Real.exp (-κ₁ * c) *
        ∏ t ∈ C, (ρ t * Real.exp (κ₁ * c)) := by
  rw [prod_mul_distrib, prod_mul_distrib, ← Real.exp_sum, prod_const, ← Real.exp_nat_mul]
  have hprod : 0 ≤ ∏ t ∈ C, ρ t := prod_nonneg fun t _ => hρ t
  have hexp : Real.exp (-κ₁ * ∑ t ∈ C, d (sup t)) ≤
      Real.exp (-κ₁ * d (C.biUnion sup)) * Real.exp (-κ₁ * c) *
        Real.exp ((#C : ℝ) * (κ₁ * c)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left hG3 hκ₁
    nlinarith
  calc (∏ t ∈ C, ρ t) * Real.exp (∑ t ∈ C, -κ₁ * d (sup t))
      = (∏ t ∈ C, ρ t) * Real.exp (-κ₁ * ∑ t ∈ C, d (sup t)) := by rw [mul_sum]
    _ ≤ (∏ t ∈ C, ρ t) * (Real.exp (-κ₁ * d (C.biUnion sup)) * Real.exp (-κ₁ * c) *
        Real.exp ((#C : ℝ) * (κ₁ * c))) := mul_le_mul_of_nonneg_left hexp hprod
    _ = _ := by ring

/-- The weights of the terms supported in `Y` sum to at most `q₀ #Y` when, through every block,
the weights sum to at most `q₀`. -/
theorem sum_filter_subset_le [Fintype T] (hne : ∀ t, (sup t).Nonempty) {ρ : T → ℝ}
    (hρ : ∀ t, 0 ≤ ρ t) {q₀ : ℝ} (hG2 : ∀ b, ∑ t with b ∈ sup t, ρ t ≤ q₀) (Y : Finset B) :
    ∑ t with sup t ⊆ Y, ρ t ≤ q₀ * #Y := by
  classical
  have hite : ∀ b t, 0 ≤ if b ∈ sup t then ρ t else 0 := fun b t => by
    split_ifs
    · exact hρ t
    · exact le_rfl
  calc ∑ t with sup t ⊆ Y, ρ t
      ≤ ∑ t with sup t ⊆ Y, ∑ b ∈ Y, (if b ∈ sup t then ρ t else 0) := by
        refine sum_le_sum fun t ht => ?_
        obtain ⟨b, hb⟩ := hne t
        have hbY : b ∈ Y := (mem_filter.1 ht).2 hb
        calc ρ t = (if b ∈ sup t then ρ t else 0) := by simp [hb]
          _ ≤ _ := single_le_sum (f := fun b => if b ∈ sup t then ρ t else 0)
            (fun b _ => hite b t) hbY
    _ = ∑ b ∈ Y, ∑ t with sup t ⊆ Y, (if b ∈ sup t then ρ t else 0) := sum_comm
    _ ≤ ∑ _b ∈ Y, q₀ := by
        refine sum_le_sum fun b _ => ?_
        calc ∑ t with sup t ⊆ Y, (if b ∈ sup t then ρ t else 0)
            ≤ ∑ t, (if b ∈ sup t then ρ t else 0) :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ => hite b t
          _ = ∑ t with b ∈ sup t, ρ t := by rw [sum_filter]
          _ ≤ q₀ := hG2 b
    _ = q₀ * #Y := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- **The combinatorial part of the activity bound**: with `q = q₀ e^{κ₁ c}`, the (real) Mayer
activity of `Y` for the weights `ρ t e^{-κ₁ d (sup t)}` is at most
`e^{-κ₁ d Y} e^{-κ₁ c} (e^{q #Y} - 1)`. -/
theorem mayerActivity_mul_exp_neg_le [Fintype T] (hne : ∀ t, (sup t).Nonempty)
    (d : Finset B → ℝ) {ρ : T → ℝ} (hρ : ∀ t, 0 ≤ ρ t) {κ₁ c q₀ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hG2 : ∀ b, ∑ t with b ∈ sup t, ρ t ≤ q₀)
    (hG3 : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      d (C.biUnion sup) ≤ ∑ t ∈ C, d (sup t) + c * (#C - 1)) (Y : Finset B) :
    H.mayerActivity sup (fun t => ρ t * Real.exp (-κ₁ * d (sup t))) Y ≤
      Real.exp (-κ₁ * d Y) * Real.exp (-κ₁ * c) *
        (Real.exp (q₀ * Real.exp (κ₁ * c) * #Y) - 1) := by
  classical
  have hr0 : ∀ t, 0 ≤ ρ t * Real.exp (κ₁ * c) := fun t => mul_nonneg (hρ t) (Real.exp_pos _).le
  have hpre : 0 ≤ Real.exp (-κ₁ * d Y) * Real.exp (-κ₁ * c) := by positivity
  unfold mayerActivity
  refine (sum_le_sum (g := fun C => Real.exp (-κ₁ * d Y) * Real.exp (-κ₁ * c) *
    ∏ t ∈ C, (ρ t * Real.exp (κ₁ * c))) fun C hC => ?_).trans ?_
  · obtain ⟨hconn, hCY⟩ := (mem_filter.1 hC).2
    have := prod_mul_exp_neg_le d hρ hκ₁ (hG3 C hconn)
    rwa [hCY] at this
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hpre
  refine (sum_le_sum_of_subset_of_nonneg (t := ((univ : Finset T).filter
    fun t => sup t ⊆ Y).powerset.erase ∅) (fun C hC => ?_)
    fun _ _ _ => prod_nonneg fun t _ => hr0 t).trans
    ((sum_powerset_erase_empty_prod_le _ hr0 _).trans ?_)
  · obtain ⟨hconn, hCY⟩ := (mem_filter.1 hC).2
    refine mem_erase.2 ⟨fun h0 => ?_, mem_powerset.2 fun t ht => mem_filter.2
      ⟨mem_univ _, hCY ▸ subset_biUnion_of_mem sup ht⟩⟩
    obtain ⟨t, ht⟩ := (connected_iff_reach.1 hconn).1
    rw [h0] at ht
    exact notMem_empty t ht
  · have h := sum_filter_subset_le hne hr0 (q₀ := q₀ * Real.exp (κ₁ * c))
      (fun b => by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hG2 b) (Real.exp_pos _).le) Y
    linarith [Real.exp_le_exp.mpr h]

end Mayer

/-- **The bound on the integrated Mayer activities**, for general weights. Let the weights obey
the product bound `‖∫ ∏_{t ∈ C} f t dν‖ ≤ ∏_{t ∈ C} ρ t e^{-κ₁ d (sup t)}` for every family `C`
of terms, have an integrable dominating function `∏_t (1 + ‖f t‖)`, let the weights `ρ ≥ 0`
through every block sum to at most `q₀ ≥ 0`, and let `d` be subadditive along connected families,
`d(⋃_{t ∈ C} sup t) ≤ ∑_{t ∈ C} d (sup t) + c (#C - 1)`. Then with `q = q₀ e^{κ₁ c}`,
`q c₁ ≤ 1/2`, every block set `Y` with `d Y ≥ 0` and `#Y ≤ c₁ (1 + d Y)` has
`‖∫ mayerActivity Y dν‖ ≤ 2 q c₁ e^{-(κ₁ - 3/2) d Y}`. -/
theorem norm_integral_mayerActivity_le (H : SimpleGraph B) [Fintype B] [Fintype T] {Ω : B → Type*}
    [∀ b, MeasurableSpace (Ω b)] (μ : ∀ b, Measure (Ω b)) [∀ b, IsProbabilityMeasure (μ b)]
    (hne : ∀ t, (sup t).Nonempty) {f : T → (∀ b, Ω b) → ℂ} (hmeas : ∀ t, Measurable (f t))
    (hdom : Integrable (fun Φ => ∏ t, (1 + ‖f t Φ‖)) (Measure.pi μ)) (d : Finset B → ℝ)
    {ρ : T → ℝ} (hρ : ∀ t, 0 ≤ ρ t) {κ₁ c q₀ c₁ : ℝ} (hκ₁ : 0 ≤ κ₁) (hc : 0 ≤ c)
    (hq₀ : 0 ≤ q₀) (hc₁ : 0 ≤ c₁)
    (hprod : ∀ C : Finset T, ‖∫ Φ, ∏ t ∈ C, f t Φ ∂(Measure.pi μ)‖ ≤
      ∏ t ∈ C, (ρ t * Real.exp (-κ₁ * d (sup t))))
    (hG2 : ∀ b, ∑ t with b ∈ sup t, ρ t ≤ q₀)
    (hG3 : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      d (C.biUnion sup) ≤ ∑ t ∈ C, d (sup t) + c * (#C - 1))
    (hq : q₀ * Real.exp (κ₁ * c) * c₁ ≤ 1 / 2) {Y : Finset B} (hd : 0 ≤ d Y)
    (hG1 : (#Y : ℝ) ≤ c₁ * (1 + d Y)) :
    ‖∫ Φ, H.mayerActivity sup (fun t => f t Φ) Y ∂(Measure.pi μ)‖ ≤
      2 * (q₀ * Real.exp (κ₁ * c)) * c₁ * Real.exp (-(κ₁ - 3 / 2) * d Y) := by
  classical
  have hintC : ∀ C : Finset T, Integrable (fun Φ => ∏ t ∈ C, f t Φ) (Measure.pi μ) := fun C =>
    hdom.mono (Finset.measurable_prod _ fun t _ => hmeas t).aestronglyMeasurable
      (ae_of_all _ fun Φ => by
        rw [norm_prod, Real.norm_of_nonneg (prod_nonneg fun t _ => by positivity)]
        refine (prod_le_prod₀ (fun t _ => norm_nonneg _)
          fun t _ => le_add_of_nonneg_left zero_le_one).trans ?_
        exact prod_le_prod_of_subset_of_one_le₀ (subset_univ _) (fun t _ => by positivity)
          fun t _ _ => le_add_of_nonneg_right (norm_nonneg _))
  have hcomb := Mayer.mayerActivity_mul_exp_neg_le (H := H) hne d hρ hκ₁ hG2 hG3 Y
  have hreal := Mayer.exp_mul_exp_mul_exp_sub_one_le (q := q₀ * Real.exp (κ₁ * c)) (c₁ := c₁)
    (κ₁ := κ₁) (c := c) (D := d Y) (n := #Y) (by positivity) hc₁ hκ₁ hc hd (Nat.cast_nonneg _) hq
    hG1
  unfold mayerActivity at hcomb ⊢
  rw [integral_finsetSum _ fun C _ => hintC C]
  exact (norm_sum_le _ _).trans ((sum_le_sum fun C _ => hprod C).trans (hcomb.trans hreal))

/-- **The Mayer expansion and the polymer expansion for polymers with a size** (polymers
incompatible when they share a block, `H = ⊥`). Let the weights satisfy the hypotheses of
`norm_integral_mayerActivity_le` (rate `κ₁`, entropy `q₀`, subadditivity with `c` along connected
families of terms), let `Λ` be a family of nonempty block sets containing the unions of the
connected families of terms, with `#Y ≤ c₁ (1 + d Y)`, the entropy bound
`∑_{Y ∈ Λ, b ∈ Y} e^{-κ₀ d Y} ≤ K₀` and subadditivity of `d` with `c'` along connected clusters
of `Λ`, and let `κ' + κ₀ + c₁ ≤ κ₁ - 3/2` and `A = 2 q c₁ K₀ e^{c₁ + κ' c'} ≤ 1`,
`q = q₀ e^{κ₁ c}`. Then for the integrated Mayer activities `K`:
`∫ ∏_t (1 + f t) dν = exp L` with `L = ∑ₙ clusterTerm K Λ n`, `L = ∑_Y P(Y)` over the block sets
`Y` covered by `Λ`, `∑_{Y ∋ b} ‖P(Y)‖ e^{κ' d Y} ≤ A e^{-κ' c'}` for every block `b`, and
`‖L‖ ≤ #(⋃ Λ) A e^{-κ' c'}`. -/
theorem integral_prod_one_add_eq_cexp_of_size [Fintype B] [Fintype T] {Ω : B → Type*}
    [∀ b, MeasurableSpace (Ω b)] (μ : ∀ b, Measure (Ω b)) [∀ b, IsProbabilityMeasure (μ b)]
    (hne : ∀ t, (sup t).Nonempty) {f : T → (∀ b, Ω b) → ℂ}
    (hloc : ∀ t, DependsOn (f t) (sup t : Set B)) (hmeas : ∀ t, Measurable (f t))
    (hdom : Integrable (fun Φ => ∏ t, (1 + ‖f t Φ‖)) (Measure.pi μ)) (d : Finset B → ℝ)
    (hd : ∀ Y, 0 ≤ d Y) {ρ : T → ℝ} (hρ : ∀ t, 0 ≤ ρ t) {κ₁ c q₀ c₁ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hc : 0 ≤ c) (hq₀ : 0 ≤ q₀) (hc₁ : 0 ≤ c₁)
    (hprod : ∀ C : Finset T, ‖∫ Φ, ∏ t ∈ C, f t Φ ∂(Measure.pi μ)‖ ≤
      ∏ t ∈ C, (ρ t * Real.exp (-κ₁ * d (sup t))))
    (hG2 : ∀ b, ∑ t with b ∈ sup t, ρ t ≤ q₀)
    (hG3 : ∀ C : Finset T,
      (((⊥ : SimpleGraph B).overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      d (C.biUnion sup) ≤ ∑ t ∈ C, d (sup t) + c * (#C - 1))
    (hq : q₀ * Real.exp (κ₁ * c) * c₁ ≤ 1 / 2) {Λ : Finset (Finset B)}
    (hΛ : ∀ C : Finset T,
      (((⊥ : SimpleGraph B).overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      C.biUnion sup ∈ Λ)
    (hΛne : ∀ Y ∈ Λ, Y.Nonempty) (hG1 : ∀ Y ∈ Λ, (#Y : ℝ) ≤ c₁ * (1 + d Y))
    {κ₀ K₀ κ' c' : ℝ} (hκ' : 0 ≤ κ') (hc' : 0 ≤ c')
    (hG2' : ∀ b : B, ∑ Y ∈ Λ with b ∈ Y, Real.exp (-κ₀ * d Y) ≤ K₀)
    (hG3' : ∀ (n : ℕ) (X : Fin (n + 1) → Finset B), (∀ i, X i ∈ Λ) →
      ((⊥ : SimpleGraph B).overlapGraph.clusterGraph X).Connected →
      d (univ.biUnion X) ≤ ∑ i, d (X i) + c' * n)
    (hκ : κ' + κ₀ + c₁ ≤ κ₁ - 3 / 2)
    (hA : 2 * (q₀ * Real.exp (κ₁ * c)) * c₁ * K₀ * Real.exp (c₁ + κ' * c') ≤ 1) :
    ∫ Φ, ∏ t, (1 + f t Φ) ∂(Measure.pi μ) = Complex.exp (∑' n,
      (⊥ : SimpleGraph B).overlapGraph.clusterTerm (fun Y => ∫ Φ,
        (⊥ : SimpleGraph B).mayerActivity sup (fun t => f t Φ) Y ∂(Measure.pi μ)) Λ n) ∧
    ∑' n, (⊥ : SimpleGraph B).overlapGraph.clusterTerm (fun Y => ∫ Φ,
        (⊥ : SimpleGraph B).mayerActivity sup (fun t => f t Φ) Y ∂(Measure.pi μ)) Λ n =
      ∑ Y ∈ (Λ.biUnion id).powerset, (⊥ : SimpleGraph B).overlapGraph.localClusterSum id
        (fun Y => ∫ Φ, (⊥ : SimpleGraph B).mayerActivity sup (fun t => f t Φ) Y
          ∂(Measure.pi μ)) Λ Y ∧
    (∀ b : B, ∑ Y ∈ (Λ.biUnion id).powerset with b ∈ Y,
      ‖(⊥ : SimpleGraph B).overlapGraph.localClusterSum id (fun Y => ∫ Φ,
        (⊥ : SimpleGraph B).mayerActivity sup (fun t => f t Φ) Y ∂(Measure.pi μ)) Λ Y‖ *
          Real.exp (κ' * d Y) ≤
        2 * (q₀ * Real.exp (κ₁ * c)) * c₁ * K₀ * Real.exp (c₁ + κ' * c') *
          Real.exp (-(κ' * c'))) ∧
    ‖∑' n, (⊥ : SimpleGraph B).overlapGraph.clusterTerm (fun Y => ∫ Φ,
        (⊥ : SimpleGraph B).mayerActivity sup (fun t => f t Φ) Y ∂(Measure.pi μ)) Λ n‖ ≤
      #(Λ.biUnion id) * (2 * (q₀ * Real.exp (κ₁ * c)) * c₁ * K₀ * Real.exp (c₁ + κ' * c') *
        Real.exp (-(κ' * c'))) := by
  classical
  have hw : ∀ Y ∈ Λ, ‖∫ Φ, (⊥ : SimpleGraph B).mayerActivity sup (fun t => f t Φ) Y
      ∂(Measure.pi μ)‖ ≤ 2 * (q₀ * Real.exp (κ₁ * c)) * c₁ *
        Real.exp (-(κ₁ - 3 / 2) * d (id Y)) := fun Y hY =>
    norm_integral_mayerActivity_le ⊥ μ hne hmeas hdom d hρ hκ₁ hc hq₀ hc₁ hprod hG2 hG3 hq
      (hd Y) (hG1 Y hY)
  have hε : 0 ≤ 2 * (q₀ * Real.exp (κ₁ * c)) * c₁ := by positivity
  have hG : ∀ X ∈ Λ, ∀ Y ∈ Λ, (⊥ : SimpleGraph B).overlapGraph.Adj X Y →
      ¬ Disjoint (id X) (id Y) := by
    intro X _ Y _ h
    obtain ⟨-, x, hx, y, hy, hxy⟩ := overlapGraph_adj.1 h
    rcases hxy with rfl | hxy
    · exact Finset.not_disjoint_iff.2 ⟨x, hx, hy⟩
    · exact hxy.elim
  have hZ := integral_prod_one_add_eq_indepPartitionFunction ⊥ μ hne hloc hmeas hdom hΛ
  have hL := tsum_clusterTerm_eq_sum_localClusterSum_of_size (supp := id) (d := d) hΛne hG hε
    hκ' hc' hd hG1 hG2' hκ hA hw
  have hloc' := fun b => sum_norm_localClusterSum_mul_exp_le_of_size_of_forall_mem (supp := id)
    (d := d) hΛne hG hε hκ' hc' hd hG1 hG2' hG3' hκ hA hw b
  refine ⟨hZ.trans (indepPartitionFunction_eq_exp_of_size (supp := id) (d := d) hΛne hG hε hκ'
      hc' hd hG1 hG2' hκ hA hw), hL, hloc', ?_⟩
  rw [hL]
  exact norm_sum_localClusterSum_le_card_mul _ id _ hΛne (fun Y => κ' * d Y)
    (fun Y => mul_nonneg hκ' (hd Y)) fun b _ => hloc' b

/-- **The Mayer expansion of a gas of connected sets** (the polymer gas of CMP 116 §2:
polymers touching when they share a block or contain adjacent blocks). Let the block graph `H`
have degree at most `Δ ≥ 1`, the terms have nonempty `H`-connected supports, and the weights
satisfy the hypotheses of `norm_integral_mayerActivity_le`. Let `Λ` consist of `H`-connected block
sets, contain the unions of the connected families of terms (for instance all `H`-connected block
sets, by `connected_induce_biUnion_of_connected_induce`), satisfy the volume bound
`#Y ≤ c₁ (d Y + 1)` and the composition inequality `d(⋃ D) + c₃ ≤ ∑_{Y ∈ D} (d Y + c₃)` for the
subfamilies `D ⊆ Λ` with connected union (CMP 116 (2.27)). With `κ₀ = c₁ (2 log Δ + 1)`,
`K₀ = e^{κ₀} / (Δ² (e - 1))`, `ε = 2 q c₁`, `q = q₀ e^{κ₁ c}`, if `κ' + κ₀ + (Δ + 1) c₁ ≤ κ₁ - 3/2`
and `ε (2 K₀) e^{(Δ + 1) c₁ + κ' c₃} ≤ 1`, then for the integrated Mayer activities `K`:
`∫ ∏_t (1 + f t) dν = exp L`, `L = ∑ₙ clusterTerm K Λ n = ∑_X 𝐄(X)` (CMP 116 (2.11)–(2.13)) and
`∑_{X ∋ v} ‖𝐄(X)‖ e^{κ' d X} ≤ ε (2 K₀) e^{(Δ + 1) c₁}` for every block `v`
(CMP 116 (2.39)–(2.40)). -/
theorem integral_prod_one_add_eq_cexp_overlapGraph [Fintype B] [Fintype T] [DecidableRel H.Adj]
    {Ω : B → Type*} [∀ b, MeasurableSpace (Ω b)] (μ : ∀ b, Measure (Ω b))
    [∀ b, IsProbabilityMeasure (μ b)] {Δ : ℕ} (hΔ₁ : 1 ≤ Δ) (hΔ : ∀ v, H.degree v ≤ Δ)
    (hne : ∀ t, (sup t).Nonempty) {f : T → (∀ b, Ω b) → ℂ}
    (hloc : ∀ t, DependsOn (f t) (sup t : Set B)) (hmeas : ∀ t, Measurable (f t))
    (hdom : Integrable (fun Φ => ∏ t, (1 + ‖f t Φ‖)) (Measure.pi μ)) (d : Finset B → ℝ)
    (hd : ∀ Y, 0 ≤ d Y) {ρ : T → ℝ} (hρ : ∀ t, 0 ≤ ρ t) {κ₁ c q₀ c₁ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hc : 0 ≤ c) (hq₀ : 0 ≤ q₀) (hc₁ : 0 ≤ c₁)
    (hprod : ∀ C : Finset T, ‖∫ Φ, ∏ t ∈ C, f t Φ ∂(Measure.pi μ)‖ ≤
      ∏ t ∈ C, (ρ t * Real.exp (-κ₁ * d (sup t))))
    (hG2 : ∀ b, ∑ t with b ∈ sup t, ρ t ≤ q₀)
    (hG3 : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      d (C.biUnion sup) ≤ ∑ t ∈ C, d (sup t) + c * (#C - 1))
    (hq : q₀ * Real.exp (κ₁ * c) * c₁ ≤ 1 / 2) {Λ : Finset (Finset B)}
    (hΛ : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      C.biUnion sup ∈ Λ)
    (hΛc : ∀ Y ∈ Λ, (H.induce (Y : Set B)).Connected) (hG1 : ∀ Y ∈ Λ, (#Y : ℝ) ≤ c₁ * (d Y + 1))
    {c₃ κ' : ℝ} (hcomp : ∀ D ⊆ Λ, (H.induce ((D.biUnion id : Finset B) : Set B)).Connected →
      d (D.biUnion id) + c₃ ≤ ∑ Y ∈ D, (d Y + c₃)) (hκ' : 0 ≤ κ') (hc₃ : 0 ≤ c₃)
    (hκ : κ' + c₁ * (2 * Real.log Δ + 1) + (Δ + 1) * c₁ ≤ κ₁ - 3 / 2)
    (hA : 2 * (q₀ * Real.exp (κ₁ * c)) * c₁ *
      (2 * (Real.exp (c₁ * (2 * Real.log Δ + 1)) / ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1)))) *
        Real.exp ((Δ + 1) * c₁ + κ' * c₃) ≤ 1) :
    ∫ Φ, ∏ t, (1 + f t Φ) ∂(Measure.pi μ) = Complex.exp (∑' n, H.overlapGraph.clusterTerm
      (fun Y => ∫ Φ, H.mayerActivity sup (fun t => f t Φ) Y ∂(Measure.pi μ)) Λ n) ∧
    ∑' n, H.overlapGraph.clusterTerm
        (fun Y => ∫ Φ, H.mayerActivity sup (fun t => f t Φ) Y ∂(Measure.pi μ)) Λ n =
      ∑ X ∈ (Λ.biUnion id).powerset, H.overlapGraph.localClusterSum id
        (fun Y => ∫ Φ, H.mayerActivity sup (fun t => f t Φ) Y ∂(Measure.pi μ)) Λ X ∧
    ∀ v : B, ∑ X ∈ (Λ.biUnion id).powerset with v ∈ X,
      ‖H.overlapGraph.localClusterSum id
        (fun Y => ∫ Φ, H.mayerActivity sup (fun t => f t Φ) Y ∂(Measure.pi μ)) Λ X‖ *
          Real.exp (κ' * d X) ≤
        2 * (q₀ * Real.exp (κ₁ * c)) * c₁ *
          (2 * (Real.exp (c₁ * (2 * Real.log Δ + 1)) / ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1)))) *
            Real.exp ((Δ + 1) * c₁) := by
  classical
  have hw : ∀ Y ∈ Λ, ‖∫ Φ, H.mayerActivity sup (fun t => f t Φ) Y ∂(Measure.pi μ)‖ ≤
      2 * (q₀ * Real.exp (κ₁ * c)) * c₁ * Real.exp (-(κ₁ - 3 / 2) * d Y) := fun Y hY =>
    norm_integral_mayerActivity_le H μ hne hmeas hdom d hρ hκ₁ hc hq₀ hc₁ hprod hG2 hG3 hq
      (hd Y) (by linarith [hG1 Y hY])
  have hε : 0 ≤ 2 * (q₀ * Real.exp (κ₁ * c)) * c₁ := by positivity
  have hK₀ : 0 ≤ 2 * (Real.exp (c₁ * (2 * Real.log Δ + 1)) / ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1))) := by
    have : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    positivity
  have hA₀ : 2 * (q₀ * Real.exp (κ₁ * c)) * c₁ *
      (2 * (Real.exp (c₁ * (2 * Real.log Δ + 1)) / ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1)))) *
        Real.exp ((Δ + 1) * c₁) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (mul_nonneg hε hK₀)) hA
    linarith [mul_nonneg hκ' hc₃]
  have hZ := integral_prod_one_add_eq_indepPartitionFunction H μ hne hloc hmeas hdom hΛ
  refine ⟨hZ.trans (indepPartitionFunction_overlapGraph_eq_exp (size := d) hΔ₁ hΔ hd hΛc hG1
      hε (by linarith) hA₀ hw),
    tsum_clusterTerm_overlapGraph_eq_sum_localClusterSum (size := d) hΔ₁ hΔ hd hΛc hG1 hε
      (by linarith) hA₀ hw,
    fun v => sum_norm_localClusterSum_overlapGraph_mul_exp_le (size := d) hΔ₁ hΔ hd hΛc hG1 hcomp
      hε hκ' hc₃ hκ hA hw v⟩

/-! ### Integration by a factorizing additive map, with algebra-valued weights -/

section Factorizing

variable [Fintype T]

/-- **The Mayer activity is local**: if a monotone family `S` of subsemirings contains every
weight `f t` at `sup t`, the Mayer activity of `Y` lies in `S Y`. -/
theorem mayerActivity_mem {R : Type*} [CommSemiring R] {S : Finset B → Subsemiring R}
    (hS : Monotone S) {f : T → R} (hf : ∀ t, f t ∈ S (sup t)) (Y : Finset B) :
    H.mayerActivity sup f Y ∈ S Y := by
  classical
  unfold mayerActivity
  refine Subsemiring.sum_mem _ fun C hC => Subsemiring.prod_mem _ fun t ht => ?_
  obtain ⟨-, hCY⟩ := (mem_filter.1 hC).2
  exact hS (hCY ▸ subset_biUnion_of_mem sup ht) (hf t)

/-- **The Mayer expansion under a factorizing integration** (the integrated Mayer expansion with
algebra-valued weights). Let the weights `f t` lie in a commutative semiring `𝔹`, local in the
sense of a monotone family `S` of subsemirings (`f t ∈ S (sup t)`), and let `ℐ : 𝔹 →+ 𝔸` be
additive and multiplicative on products over independent families of the touching graph of
elements local in their block sets (e.g. integration against a product measure, or a Gaussian
Berezin integral, over disjoint coordinates). Then `ℐ (∏_t (1 + f t))` is the partition function of
the gas of block sets with the integrated Mayer activities `ℐ (mayerActivity Y)`. -/
theorem map_prod_one_add_eq_indepPartitionFunction [DecidableRel H.Adj]
    (hne : ∀ t, (sup t).Nonempty) {𝔹 𝔸 : Type*} [CommSemiring 𝔹] [CommSemiring 𝔸]
    (ℐ : 𝔹 →+ 𝔸) {S : Finset B → Subsemiring 𝔹} (hS : Monotone S) {f : T → 𝔹}
    (hf : ∀ t, f t ∈ S (sup t))
    (hℐ : ∀ Γ : Finset (Finset B), H.overlapGraph.IsIndepSet (Γ : Set (Finset B)) →
      ∀ g : Finset B → 𝔹, (∀ Y ∈ Γ, g Y ∈ S Y) → ℐ (∏ Y ∈ Γ, g Y) = ∏ Y ∈ Γ, ℐ (g Y))
    {Λ : Finset (Finset B)}
    (hΛ : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      C.biUnion sup ∈ Λ) :
    ℐ (∏ t, (1 + f t)) =
      H.overlapGraph.indepPartitionFunction (fun Y => ℐ (H.mayerActivity sup f Y)) Λ := by
  rw [prod_one_add_eq_indepPartitionFunction H sup hne f hΛ]
  unfold indepPartitionFunction
  rw [map_sum]
  exact sum_congr rfl fun Γ hΓ => hℐ Γ (mem_filter.1 hΓ).2 _ fun Y _ => mayerActivity_mem hS hf Y

/-- **The bound on the integrated Mayer activities, under an additive integration**: as
`norm_integral_mayerActivity_le`, for any additive map `ℐ` into a seminormed group obeying the
product bound `‖ℐ (∏_{t ∈ C} f t)‖ ≤ ∏_{t ∈ C} ρ t e^{-κ₁ d (sup t)}`. -/
theorem norm_map_mayerActivity_le (hne : ∀ t, (sup t).Nonempty) {𝔹 𝔸 : Type*}
    [CommSemiring 𝔹] [SeminormedAddCommGroup 𝔸] (ℐ : 𝔹 →+ 𝔸) (f : T → 𝔹)
    (d : Finset B → ℝ) {ρ : T → ℝ} (hρ : ∀ t, 0 ≤ ρ t) {κ₁ c q₀ c₁ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hc : 0 ≤ c) (hq₀ : 0 ≤ q₀) (hc₁ : 0 ≤ c₁)
    (hprod : ∀ C : Finset T, ‖ℐ (∏ t ∈ C, f t)‖ ≤ ∏ t ∈ C, (ρ t * Real.exp (-κ₁ * d (sup t))))
    (hG2 : ∀ b, ∑ t with b ∈ sup t, ρ t ≤ q₀)
    (hG3 : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      d (C.biUnion sup) ≤ ∑ t ∈ C, d (sup t) + c * (#C - 1))
    (hq : q₀ * Real.exp (κ₁ * c) * c₁ ≤ 1 / 2) {Y : Finset B} (hd : 0 ≤ d Y)
    (hG1 : (#Y : ℝ) ≤ c₁ * (1 + d Y)) :
    ‖ℐ (H.mayerActivity sup f Y)‖ ≤
      2 * (q₀ * Real.exp (κ₁ * c)) * c₁ * Real.exp (-(κ₁ - 3 / 2) * d Y) := by
  classical
  have hcomb := Mayer.mayerActivity_mul_exp_neg_le (H := H) hne d hρ hκ₁ hG2 hG3 Y
  have hreal := Mayer.exp_mul_exp_mul_exp_sub_one_le (q := q₀ * Real.exp (κ₁ * c)) (c₁ := c₁)
    (κ₁ := κ₁) (c := c) (D := d Y) (n := #Y) (by positivity) hc₁ hκ₁ hc hd (Nat.cast_nonneg _) hq
    hG1
  unfold mayerActivity at hcomb ⊢
  rw [map_sum]
  exact (norm_sum_le _ _).trans ((sum_le_sum fun C _ => hprod C).trans (hcomb.trans hreal))

/-- **The Mayer and polymer expansions of a gas of connected sets, under a factorizing
integration, with values in a commutative Banach algebra** (CMP 116 §2; NLM1 Proposition 6.1 in
the form `∫ e^{∑ V} = exp ∑ E^#`). Let the weights `f t ∈ 𝔹` be local (`f t ∈ S (sup t)`), let
`ℐ : 𝔹 →+ 𝔸` factorize over independent families of local elements (as in
`map_prod_one_add_eq_indepPartitionFunction`) and obey the product bound of
`norm_map_mayerActivity_le`, and let the block graph and the family `Λ` satisfy the hypotheses of
`integral_prod_one_add_eq_cexp_overlapGraph`. Then for the integrated Mayer activities
`K Y = ℐ (mayerActivity Y)`: `ℐ (∏_t (1 + f t)) = exp L`, `L = ∑ₙ clusterTerm K Λ n = ∑_X 𝐄(X)`,
and `∑_{X ∋ v} ‖𝐄(X)‖ e^{κ' d X} ≤ ε (2 K₀) e^{(Δ + 1) c₁}` for every block `v`. -/
theorem map_prod_one_add_eq_exp_overlapGraph [Fintype B] [DecidableRel H.Adj] {𝔹 𝔸 : Type*}
    [CommSemiring 𝔹] [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]
    (ℐ : 𝔹 →+ 𝔸) {S : Finset B → Subsemiring 𝔹} (hS : Monotone S) {Δ : ℕ} (hΔ₁ : 1 ≤ Δ)
    (hΔ : ∀ v, H.degree v ≤ Δ) (hne : ∀ t, (sup t).Nonempty) {f : T → 𝔹}
    (hf : ∀ t, f t ∈ S (sup t))
    (hℐ : ∀ Γ : Finset (Finset B), H.overlapGraph.IsIndepSet (Γ : Set (Finset B)) →
      ∀ g : Finset B → 𝔹, (∀ Y ∈ Γ, g Y ∈ S Y) → ℐ (∏ Y ∈ Γ, g Y) = ∏ Y ∈ Γ, ℐ (g Y))
    (d : Finset B → ℝ) (hd : ∀ Y, 0 ≤ d Y) {ρ : T → ℝ} (hρ : ∀ t, 0 ≤ ρ t) {κ₁ c q₀ c₁ : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hc : 0 ≤ c) (hq₀ : 0 ≤ q₀) (hc₁ : 0 ≤ c₁)
    (hprod : ∀ C : Finset T, ‖ℐ (∏ t ∈ C, f t)‖ ≤ ∏ t ∈ C, (ρ t * Real.exp (-κ₁ * d (sup t))))
    (hG2 : ∀ b, ∑ t with b ∈ sup t, ρ t ≤ q₀)
    (hG3 : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      d (C.biUnion sup) ≤ ∑ t ∈ C, d (sup t) + c * (#C - 1))
    (hq : q₀ * Real.exp (κ₁ * c) * c₁ ≤ 1 / 2) {Λ : Finset (Finset B)}
    (hΛ : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      C.biUnion sup ∈ Λ)
    (hΛc : ∀ Y ∈ Λ, (H.induce (Y : Set B)).Connected) (hG1 : ∀ Y ∈ Λ, (#Y : ℝ) ≤ c₁ * (d Y + 1))
    {c₃ κ' : ℝ} (hcomp : ∀ D ⊆ Λ, (H.induce ((D.biUnion id : Finset B) : Set B)).Connected →
      d (D.biUnion id) + c₃ ≤ ∑ Y ∈ D, (d Y + c₃)) (hκ' : 0 ≤ κ') (hc₃ : 0 ≤ c₃)
    (hκ : κ' + c₁ * (2 * Real.log Δ + 1) + (Δ + 1) * c₁ ≤ κ₁ - 3 / 2)
    (hA : 2 * (q₀ * Real.exp (κ₁ * c)) * c₁ *
      (2 * (Real.exp (c₁ * (2 * Real.log Δ + 1)) / ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1)))) *
        Real.exp ((Δ + 1) * c₁ + κ' * c₃) ≤ 1) :
    ℐ (∏ t, (1 + f t)) = NormedSpace.exp (∑' n, H.overlapGraph.clusterTerm
      (fun Y => ℐ (H.mayerActivity sup f Y)) Λ n) ∧
    ∑' n, H.overlapGraph.clusterTerm (fun Y => ℐ (H.mayerActivity sup f Y)) Λ n =
      ∑ X ∈ (Λ.biUnion id).powerset, H.overlapGraph.localClusterSum id
        (fun Y => ℐ (H.mayerActivity sup f Y)) Λ X ∧
    ∀ v : B, ∑ X ∈ (Λ.biUnion id).powerset with v ∈ X,
      ‖H.overlapGraph.localClusterSum id (fun Y => ℐ (H.mayerActivity sup f Y)) Λ X‖ *
          Real.exp (κ' * d X) ≤
        2 * (q₀ * Real.exp (κ₁ * c)) * c₁ *
          (2 * (Real.exp (c₁ * (2 * Real.log Δ + 1)) / ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1)))) *
            Real.exp ((Δ + 1) * c₁) := by
  classical
  have hw : ∀ Y ∈ Λ, ‖ℐ (H.mayerActivity sup f Y)‖ ≤
      2 * (q₀ * Real.exp (κ₁ * c)) * c₁ * Real.exp (-(κ₁ - 3 / 2) * d Y) := fun Y hY =>
    norm_map_mayerActivity_le (H := H) hne ℐ f d hρ hκ₁ hc hq₀ hc₁ hprod hG2 hG3 hq (hd Y)
      (by linarith [hG1 Y hY])
  have hε : 0 ≤ 2 * (q₀ * Real.exp (κ₁ * c)) * c₁ := by positivity
  have hK₀ : 0 ≤ 2 * (Real.exp (c₁ * (2 * Real.log Δ + 1)) / ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1))) := by
    have : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    positivity
  have hA₀ : 2 * (q₀ * Real.exp (κ₁ * c)) * c₁ *
      (2 * (Real.exp (c₁ * (2 * Real.log Δ + 1)) / ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1)))) *
        Real.exp ((Δ + 1) * c₁) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (mul_nonneg hε hK₀)) hA
    linarith [mul_nonneg hκ' hc₃]
  have hZ := map_prod_one_add_eq_indepPartitionFunction (H := H) (sup := sup) hne ℐ hS hf hℐ hΛ
  refine ⟨hZ.trans (indepPartitionFunction_overlapGraph_eq_normedSpaceExp (size := d) hΔ₁ hΔ hd
      hΛc hG1 hε (by linarith) hA₀ hw),
    tsum_clusterTerm_overlapGraph_eq_sum_localClusterSum (size := d) hΔ₁ hΔ hd hΛc hG1 hε
      (by linarith) hA₀ hw,
    fun v => sum_norm_localClusterSum_overlapGraph_mul_exp_le (size := d) hΔ₁ hΔ hd hΛc hG1 hcomp
      hε hκ' hc₃ hκ hA hw v⟩

end Factorizing

end SimpleGraph
