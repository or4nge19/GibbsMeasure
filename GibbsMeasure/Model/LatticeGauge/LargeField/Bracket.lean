/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Admissible
public import GibbsMeasure.Mathlib.Probability.Independence.DependsOn

/-!
# The bracket of the large-field operation as a polymer gas

The curly bracket of T. Bałaban's operation `𝐑`, CMP 122 (1989) 355, (1.72) (checked on the
original, p. 379), is a sum over admissible families of large-field islands `X` (first-class
components, each with its integral operation `𝐓′_k(X)`) of `∏ 𝐓′_k(X) exp ∑_Y V(Y)`, the
interaction terms `V(Y)` reading the variables of the islands they meet. Writing every island
operation as its mass times a normalised law, `𝐓′_k(X) = (𝐓′_k(X) 1) μ_X` (CMP 122b (1.103)),
and expanding `exp ∑ V = ∏ (1 + (e^V - 1))` (the Mayer expansion of (1.90)), a family `D` of
islands and interaction terms carries the weight

  `bracketWeight μ τ V D = ∏_{X ∈ D} τ_X · ∫ ∏_{Y ∈ D} (e^{V(Y)} - 1) d(⊗_X μ_X)`,

`τ_X = 𝐓′_k(X) 1`, `μ_X` probability measures on the variables of the islands. When every
interaction term of an admissible family reads only islands of the family, the weight is
multiplicative over admissible families in no contact (`bracketWeight_union`: the islands carry
independent variables, `ProbabilityTheory.indepFun_pi_of_dependsOn`), and the bracket is the
partition function of a polymer gas (`sum_bracketWeight_eq_indepPartitionFunction`, from
`SimpleGraph.sum_admissible_eq_indepPartitionFunction`): CMP 122b (1.90)–(1.91). Its
exponentiation under the activity bound (1.97) is
`SimpleGraph.sum_admissible_eq_cexp_sum_localClusterSum`.

The admissibility of [CA] Def 4.6:def-step-datum, (c1)–(c3), and of the interaction domains
`𝒴(𝔛)` (Def 4.6:def-strips-bracket) is a local predicate of this kind; `isComponentLocal_and`
combines local predicates, and `isComponentLocal_islandsReadInside` gives the two conditions used
here (islands pairwise disjoint, interaction terms reading only islands of the family, each of
which they touch).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

noncomputable section

namespace LatticeGauge.LargeField

variable {Yt Zt : Type*} [Fintype Zt] {Ω : Zt → Type*} [∀ z, MeasurableSpace (Ω z)]
  (μ : ∀ z, Measure (Ω z)) (τ : Zt → ℂ) (V : Yt → (∀ z, Ω z) → ℂ)

/-- **The weight of a family of interaction terms and islands** in the bracket of CMP 122
(1989) 355, (1.72): the product of the island masses `τ_X = 𝐓′_k(X) 1` times the integral of
`∏_Y (e^{V(Y)} - 1)` against the product of the normalised island laws. -/
def bracketWeight (D : Finset (Yt ⊕ Zt)) : ℂ :=
  (∏ z ∈ D.toRight, τ z) * ∫ ω, ∏ y ∈ D.toLeft, (Complex.exp (V y ω) - 1) ∂(Measure.pi μ)

variable [∀ z, IsProbabilityMeasure (μ z)]

@[simp]
theorem bracketWeight_empty : bracketWeight μ τ V ∅ = 1 := by
  have hL : (∅ : Finset (Yt ⊕ Zt)).toLeft = ∅ := eq_empty_of_forall_notMem fun y h ↦
    notMem_empty _ (mem_toLeft.1 h)
  have hR : (∅ : Finset (Yt ⊕ Zt)).toRight = ∅ := eq_empty_of_forall_notMem fun z h ↦
    notMem_empty _ (mem_toRight.1 h)
  simp [bracketWeight, hL, hR]

variable {μ τ V}

omit [Fintype Zt] [∀ z, MeasurableSpace (Ω z)] in
theorem dependsOn_prod_cexp_sub_one {rd : Yt → Finset Zt}
    (hdep : ∀ y, DependsOn (V y) (rd y : Set Zt)) (s : Finset Yt) {S : Finset Zt}
    (hs : ∀ y ∈ s, rd y ⊆ S) :
    DependsOn (fun ω ↦ ∏ y ∈ s, (Complex.exp (V y ω) - 1)) (S : Set Zt) := fun ω ω' h ↦
  prod_congr rfl fun y hy ↦ by
    rw [hdep y fun z hz ↦ h z (hs y hy (mem_coe.1 hz))]

/-- **The bracket weight is multiplicative** over disjoint families whose interaction terms read
only islands of their own family. -/
theorem bracketWeight_union [DecidableEq Yt] [DecidableEq Zt] {rd : Yt → Finset Zt}
    (hV : ∀ y, Measurable (V y)) (hdep : ∀ y, DependsOn (V y) (rd y : Set Zt))
    {C D : Finset (Yt ⊕ Zt)} (hCD : Disjoint C D) (hC : ∀ y ∈ C.toLeft, rd y ⊆ C.toRight)
    (hD : ∀ y ∈ D.toLeft, rd y ⊆ D.toRight) :
    bracketWeight μ τ V (C ∪ D) = bracketWeight μ τ V C * bracketWeight μ τ V D := by
  have hL : Disjoint C.toLeft D.toLeft := disjoint_left.2 fun y hC hD ↦
    disjoint_left.1 hCD (mem_toLeft.1 hC) (mem_toLeft.1 hD)
  have hR : Disjoint C.toRight D.toRight := disjoint_left.2 fun z hC hD ↦
    disjoint_left.1 hCD (mem_toRight.1 hC) (mem_toRight.1 hD)
  have hmeas : ∀ s : Finset Yt, Measurable fun ω ↦ ∏ y ∈ s, (Complex.exp (V y ω) - 1) :=
    fun s ↦ Finset.measurable_prod _ fun y _ ↦
      (Complex.measurable_exp.comp (hV y)).sub measurable_const
  have hind := indepFun_pi_of_dependsOn (μ := μ) hR (hmeas C.toLeft) (hmeas D.toLeft)
    (dependsOn_prod_cexp_sub_one hdep _ hC) (dependsOn_prod_cexp_sub_one hdep _ hD)
  simp only [bracketWeight, toLeft_union, toRight_union, prod_union hL, prod_union hR]
  rw [hind.integral_fun_mul_eq_mul_integral (hmeas _).aestronglyMeasurable
    (hmeas _).aestronglyMeasurable]
  ring

section Gas

variable {B : Type*} [DecidableEq B] (H : SimpleGraph B) (cy : Yt → Finset B) (zs : Zt → Finset B)
  (rd : Yt → Finset Zt)

/-- **Islands disjoint, reads inside**: the islands of the family have pairwise disjoint
supports, and every interaction term of the family reads only islands of the family. -/
def IslandsReadInside (D : Finset (Yt ⊕ Zt)) : Prop :=
  (∀ z ∈ D.toRight, ∀ z' ∈ D.toRight, z ≠ z' → Disjoint (zs z) (zs z')) ∧
    ∀ y ∈ D.toLeft, rd y ⊆ D.toRight

variable {H cy zs rd}

omit [Fintype Zt] in
/-- **`IslandsReadInside` is component-local** when every interaction term touches the islands it
reads. -/
theorem isComponentLocal_islandsReadInside
    (hrd : ∀ y, ∀ z ∈ rd y, ∃ a ∈ cy y, ∃ b ∈ zs z, a = b ∨ H.Adj a b) :
    H.IsComponentLocal (Sum.elim cy zs) (IslandsReadInside zs rd) := by
  intro D
  have hadj : ∀ y, ∀ z ∈ rd y,
      (H.overlapGraph.clusterGraph (Sum.elim cy zs)).Adj (Sum.inl y) (Sum.inr z) := by
    intro y z hz
    rw [SimpleGraph.clusterGraph_adj, SimpleGraph.overlapGraph_adj]
    refine ⟨Sum.inl_ne_inr, ?_⟩
    by_cases h : cy y = zs z
    · exact Or.inl h
    · exact Or.inr ⟨h, hrd y z hz⟩
  constructor
  · rintro ⟨hdisj, hread⟩ t ht
    have hsub := SimpleGraph.Mayer.component_subset (H := H) (sup := Sum.elim cy zs) D t
    refine ⟨fun z hz z' hz' hzz ↦ hdisj z (mem_toRight.2 (hsub (mem_toRight.1 hz))) z'
      (mem_toRight.2 (hsub (mem_toRight.1 hz'))) hzz, fun y hy z hz ↦ ?_⟩
    have hyD : Sum.inl y ∈ D := hsub (mem_toLeft.1 hy)
    exact mem_toRight.2 (SimpleGraph.Mayer.component_closed (mem_toLeft.1 hy)
      (mem_toRight.1 (hread y (mem_toLeft.2 hyD) hz)) (hadj y z hz))
  · intro h
    refine ⟨fun z hz z' hz' hzz ↦ ?_, fun y hy z hz ↦ ?_⟩
    · have hzD := mem_toRight.1 hz
      by_cases hc : Sum.inr z' ∈ SimpleGraph.Mayer.component (H := H)
          (sup := Sum.elim cy zs) D (Sum.inr z)
      · exact (h _ hzD).1 z (mem_toRight.2 (SimpleGraph.Mayer.self_mem_component hzD)) z'
          (mem_toRight.2 hc) hzz
      · refine Finset.disjoint_left.2 fun b hb hb' ↦ hc ?_
        refine SimpleGraph.Mayer.component_closed (SimpleGraph.Mayer.self_mem_component hzD)
          (mem_toRight.1 hz') ?_
        rw [SimpleGraph.clusterGraph_adj, SimpleGraph.overlapGraph_adj]
        refine ⟨fun h' ↦ hzz (Sum.inr_injective h'), ?_⟩
        by_cases he : zs z = zs z'
        · exact Or.inl he
        · exact Or.inr ⟨he, b, hb, b, hb', Or.inl rfl⟩
    · have hyD := mem_toLeft.1 hy
      exact mem_toRight.2 (SimpleGraph.Mayer.component_subset _ _
        (mem_toRight.1 ((h _ hyD).2 y (mem_toLeft.2
          (SimpleGraph.Mayer.self_mem_component hyD)) hz)))

/-- **The bracket of the large-field operation is a polymer gas** (CMP 122 (1989) 355, (1.72),
(1.90)–(1.91)): for a component-local admissibility of families of interaction terms and islands
under which every interaction term reads only islands of its family, the sum of the bracket
weights over the admissible families is the partition function of the gas of block sets,
incompatible when they touch, with the admissible activities of the bracket weights. -/
theorem sum_bracketWeight_eq_indepPartitionFunction [Fintype Yt] [DecidableEq Yt]
    [DecidableEq Zt] [DecidableRel H.Adj]
    (hne : ∀ t, (Sum.elim cy zs t).Nonempty) {A : Finset (Yt ⊕ Zt) → Prop} [DecidablePred A]
    (hA : H.IsComponentLocal (Sum.elim cy zs) A)
    (hAread : ∀ D, A D → ∀ y ∈ D.toLeft, rd y ⊆ D.toRight) (hV : ∀ y, Measurable (V y))
    (hdep : ∀ y, DependsOn (V y) (rd y : Set Zt)) {Λ : Finset (Finset B)}
    (hΛ : ∀ C : Finset (Yt ⊕ Zt),
      ((H.overlapGraph.clusterGraph (Sum.elim cy zs)).induce (C : Set (Yt ⊕ Zt))).Connected →
        A C → C.biUnion (Sum.elim cy zs) ∈ Λ) :
    ∑ D ∈ univ.filter A, bracketWeight μ τ V D =
      H.overlapGraph.indepPartitionFunction
        (H.admissibleActivity (Sum.elim cy zs) A (bracketWeight μ τ V)) Λ := by
  refine H.sum_admissible_eq_indepPartitionFunction (Sum.elim cy zs) hne hA
    (fun C D hCD hC hD ↦ bracketWeight_union hV hdep ?_ (hAread C hC) (hAread D hD))
    (bracketWeight_empty μ τ V) hΛ
  refine Finset.disjoint_left.2 fun t htC htD ↦ ?_
  obtain ⟨b, hb⟩ := hne t
  exact hCD t htC t htD ⟨b, hb, b, hb, Or.inl rfl⟩

end Gas

end LatticeGauge.LargeField
