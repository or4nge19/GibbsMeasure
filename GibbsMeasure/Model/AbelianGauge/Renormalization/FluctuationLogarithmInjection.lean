/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.GaussianImageInjection
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationLogarithm

/-!
# The logarithm comparison from local terms on a common lift

The algebraic local-calculus step of QED3.tex 31a47c5, l.11727–11768 and l.13276–13288:
local terms on different photon coordinate, fermion mode and external generator sets give
transported Mayer activities and connected logarithms. The reference local terms are binders;
they are not specialized to the reference torus's own photon family.

The premise is the local-term identity, before Mayer expansion, together with the transports
of local supports, contact graphs, laws and pairings. There is no Mayer-identification premise.
Only gas members supported in the selected target polymer are transported. The ambient torus
gas may contain other polymers.

This is an ingredient of the photon-family route, narrower than the print's general kernel
systems. The chamber finite-activity identity and its geometric transports are not proved here.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory SimpleGraph ExteriorAlgebra ExteriorAlgebra.WeightedEven

namespace AbelianGauge

section Image

variable {κ κ' I I' L L' B T T' : Type*}
  [Fintype κ] [LinearOrder κ] [Fintype κ'] [LinearOrder κ']
  [Fintype I] [LinearOrder I] [Fintype I'] [LinearOrder I']
  [DecidableEq B] [Fintype T] [Fintype T']
  {w : I → ℝ} {w' : I' → ℝ} (wW wW' : ℝ)
  [Fact (∀ j, 0 < w j)] [Fact (∀ j, 0 < w' j)]
  [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ I))]
  [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW') w' (ofLex q : (κ' ×ₗ Fin 2) ⊕ I'))]
  (ν : κ → ℂˣ) (ν' : κ' → ℂˣ)
  [Fintype L] [Fintype L'] {Ω : L → Type*} {Ω' : L' → Type*}
  [∀ l, TopologicalSpace (Ω l)] [∀ l, CompactSpace (Ω l)]
  [∀ l, MeasurableSpace (Ω l)] [∀ l, BorelSpace (Ω l)] [∀ l, SecondCountableTopology (Ω l)]
  [∀ l, TopologicalSpace (Ω' l)] [∀ l, CompactSpace (Ω' l)]
  [∀ l, MeasurableSpace (Ω' l)] [∀ l, BorelSpace (Ω' l)] [∀ l, SecondCountableTopology (Ω' l)]
  (μ : ∀ l, Measure (Ω l)) (μ' : ∀ l, Measure (Ω' l))
  [∀ l, IsProbabilityMeasure (μ l)] [∀ l, IsProbabilityMeasure (μ' l)]
  {n : ℕ}

/-- The torus logarithm is the image of the common-lift cluster sum when its local terms are
images of the common local terms. This derives the Mayer identification and accommodates
different coordinate and mode sets and a full torus gas. -/
theorem val_fluctuationLogarithm_image_eq_map_of_localTerms
    {H : SimpleGraph B} {sup : T → Finset B} {sup' : T' → Finset (Fin 3 → ZMod n)}
    (e : H.overlapGraph.clusterGraph sup ↪g
      (cubeWallGraph (Fin 3) (ZMod n)).overlapGraph.clusterGraph sup')
    {τ : B → Fin 3 → ZMod n} {Λ : Finset (Finset B)} {Y : Finset B}
    (hτ : Set.InjOn τ ↑(Y ∪ Λ.biUnion id ∪ univ.biUnion sup))
    (hsup : ∀ t, sup' (e t) = (sup t).image τ)
    (hcover : ∀ X ∈ Λ, ∀ t', sup' t' ⊆ X.image τ → t' ∈ Set.range e)
    (hadj : ∀ X ∈ Λ, ∀ X' ∈ Λ,
      (cubeWallGraph (Fin 3) (ZMod n)).overlapGraph.Adj (X.image τ) (X'.image τ) ↔
        H.overlapGraph.Adj X X')
    (Λ' : Finset (Finset (Fin 3 → ZMod n)))
    (hΛ : Λ'.filter (· ⊆ Y.image τ) = Λ.image (fun X ↦ X.image τ))
    (p : (∀ l, Ω' l) → (∀ l, Ω l))
    (hp : MeasurePreserving p (Measure.pi μ') (Measure.pi μ))
    (i : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ' ×ₗ Fin 2 → ℂ))
    (hi : ∀ u v, diagonalGaussianMoment ν' (ι ℂ (i u) * ι ℂ (i v)) =
      diagonalGaussianMoment ν (ι ℂ u * ι ℂ v))
    {g : I → I'} (hg : Function.Injective g) {c : I → ℂ} (hc : ∀ j, ‖c j‖ = 1)
    (hww : ∀ j, w' (g j) = w j)
    (V : T → C((∀ l, Ω l), WeightedEven
      (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod (Pi.basisFun ℂ I)).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (V' : T' → C((∀ l, Ω' l), WeightedEven
      (((Pi.basisFun ℂ (κ' ×ₗ Fin 2)).prod (Pi.basisFun ℂ I')).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW') w' (ofLex q))))
    (hV : ∀ t z, val _ _ (V' (e t) z) =
      ExteriorAlgebra.map (i.prodMap
        (Function.ExtendByZero.linearMap ℂ ℂ g ∘ₗ LinearMap.mulLeft ℂ c))
        (val _ _ (V t (p z)))) :
    val _ _ (fluctuationLogarithm (Pi.basisFun ℂ I') w' wW' ν' μ' sup' V' Λ' (Y.image τ)) =
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ g ∘ₗ LinearMap.mulLeft ℂ c)
        (val _ _ (H.overlapGraph.localClusterSum id
          (fun X ↦ fieldGaussianIntegral (Pi.basisFun ℂ I) w wW ν μ
            (H.mayerActivity sup (fun t ↦ NormedSpace.exp (V t) - 1) X)) Λ Y)) := by
  have hτgas : Set.InjOn τ ↑(Y ∪ Λ.biUnion id) :=
    hτ.mono (by exact_mod_cast subset_union_left)
  have hf : Set.InjOn (fun X : Finset B ↦ X.image τ) (Λ : Set (Finset B)) := by
    intro X hX X' hX' h
    have hs : ∀ Z ∈ Λ, (Z : Set B) ⊆ ↑(Y ∪ Λ.biUnion id) := by
      intro Z hZ
      exact_mod_cast subset_union_right.trans' (subset_biUnion_of_mem id hZ)
    apply coe_inj.1
    apply (hτgas.image_eq_image_iff (hs X hX) (hs X' hX')).1
    rw [← coe_image, ← coe_image]
    exact coe_inj.2 h
  rw [fluctuationLogarithm, ← localClusterSum_filter_subset]
  simp only [id_eq]
  rw [hΛ]
  refine val_localClusterSum_fieldGaussianIntegral_image_of_pair_eq wW wW' ν ν' μ μ' p hp i hi
    hg hc hww hf hadj hτgas (fun _ _ ↦ rfl)
    (fun X ↦ H.mayerActivity sup (fun t ↦ NormedSpace.exp (V t) - 1) X)
    (fun X ↦ (cubeWallGraph (Fin 3) (ZMod n)).mayerActivity sup'
      (fun t ↦ NormedSpace.exp (V' t) - 1) X) ?_
  intro X hX z
  have hτX : Set.InjOn τ ↑(X ∪ univ.biUnion sup) := hτ.mono (by
    apply coe_subset.2
    exact union_subset
      ((subset_biUnion_of_mem id hX).trans
        (subset_union_right.trans subset_union_left)) subset_union_right)
  exact val_mayerActivity_exp_sub_one_apply_eq_map_of_image (Pi.basisFun ℂ I) w
    (Pi.basisFun ℂ I') w' wW wW' e hτX hsup (hcover X hX) p i _ V V' hV z

end Image

end AbelianGauge
