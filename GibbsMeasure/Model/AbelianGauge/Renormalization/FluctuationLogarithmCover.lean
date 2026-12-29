/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverPolymerCorrespondence
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationLogarithmInjection

/-!
# The logarithm of a torus at the reduction of a flat polymer, from the covering polymers

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13276–13288 ("Common lifts preserve the
subpolymers, ... and incompatibility. ... These verify every hypothesis of
lem:rgnl-local-calculus ... The lemma's logarithm clause identifies `E_k^#` on each flat
polymer"), in the cover form: the logarithm comparison from local terms
(`val_fluctuationLogarithm_image_eq_map_of_localTerms`) with its geometric premises discharged
at the wall-connected polymers of the torus (`connectedPolymers n`, as local terms and as gas)
and the wall-connected covering polymers inside a set `X̃` of covering cubes of span below
`n - 1` (`OddCover.exists_embedding_clusterGraph_connectedPolymers`,
`OddCover.overlapGraph_adj_image_latticeProj_iff`,
`OddCover.filter_connectedPolymers_subset_image_latticeProj`).

* `val_fluctuationLogarithm_connectedPolymers_eq_map_cover`: if the local term of the torus at
  the reduction of every covering polymer `t` inside `X̃` is, along a measure-preserving map of
  the coordinates, the image of a covering local term `V t` under a mode map preserving the
  pairings and a signed weight-preserving injection of the external generators, then the
  logarithm of the torus at the reduction of `X̃` is the image of the covering cluster sum of the
  integrated Mayer activities of `exp V - 1` over the covering polymers inside `X̃`.

The covering cluster sum depends on the covering data only, so two tori with the same covering
local terms have logarithms that are images of ONE covering element. The local-term premise is
not discharged here. Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory SimpleGraph ExteriorAlgebra ExteriorAlgebra.WeightedEven

namespace AbelianGauge

open OddCover

section Cover

variable {κ κ' I I' L L' : Type*}
  [Fintype κ] [LinearOrder κ] [Fintype κ'] [LinearOrder κ']
  [Fintype I] [LinearOrder I] [Fintype I'] [LinearOrder I']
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

/-- **The logarithm of a torus at the reduction of `X̃` is the image of the covering cluster
sum** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13276–13288;
`val_fluctuationLogarithm_image_eq_map_of_localTerms` at the polymers `connectedPolymers n` of
the torus `(ℤ/n)³`, with its premises `e`, `hτ`, `hsup`, `hcover`, `hadj`, `hΛ` discharged): let
`X̃` be a finite set of covering cubes with `|x_μ - y_μ| + 1 < n` and `Λ` the set of the
wall-connected sets inside `X̃`. Let `p` carry the product law of the torus coordinates to that
of the covering coordinates, `i` be a mode map preserving the pairings of ordered products of two
generators, `g` an injection of the external generators with signs `c` of norm one and carried
weights. If for every `t ∈ Λ` the local term of the torus at the reduction of `t` at a point `z`
is the image under `i` and the signed injection of the covering local term `V t` at `p z`, then
the logarithm of the torus with the local terms `V'` and the gas `connectedPolymers n`, at the
reduction of `X̃`, is the image under the signed injection of the covering cluster sum, over the
gas `Λ` on the wall graph of `ℤ³`, of the integrated Mayer activities of `exp V - 1`. The Mayer
identification is derived, not assumed. -/
theorem val_fluctuationLogarithm_connectedPolymers_eq_map_cover {n : ℕ} [NeZero n]
    {X : Finset (Fin 3 → ℤ)} (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ a, |x a - y a| + 1 < (n : ℤ))
    {Λ : Finset (Finset (Fin 3 → ℤ))}
    (hΛ : ∀ t, t ∈ Λ ↔
      t ⊆ X ∧ ((cubeWallGraph (Fin 3) ℤ).induce (t : Set (Fin 3 → ℤ))).Connected)
    (p : (∀ l, Ω' l) → (∀ l, Ω l))
    (hp : MeasurePreserving p (Measure.pi μ') (Measure.pi μ))
    (i : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ' ×ₗ Fin 2 → ℂ))
    (hi : ∀ u v, diagonalGaussianMoment ν' (ι ℂ (i u) * ι ℂ (i v)) =
      diagonalGaussianMoment ν (ι ℂ u * ι ℂ v))
    {g : I → I'} (hg : Function.Injective g) {c : I → ℂ} (hc : ∀ j, ‖c j‖ = 1)
    (hww : ∀ j, w' (g j) = w j)
    (V : ↥Λ → C((∀ l, Ω l), WeightedEven
      (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod (Pi.basisFun ℂ I)).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (V' : ↥(connectedPolymers n) → C((∀ l, Ω' l), WeightedEven
      (((Pi.basisFun ℂ (κ' ×ₗ Fin 2)).prod (Pi.basisFun ℂ I')).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW') w' (ofLex q))))
    (hV : ∀ (t : ↥Λ)
      (ht : (t : Finset (Fin 3 → ℤ)).image (latticeProj n) ∈ connectedPolymers n) z,
      val _ _ (V' ⟨_, ht⟩ z) =
        ExteriorAlgebra.map (i.prodMap
          (Function.ExtendByZero.linearMap ℂ ℂ g ∘ₗ LinearMap.mulLeft ℂ c))
          (val _ _ (V t (p z)))) :
    val _ _ (fluctuationLogarithm (Pi.basisFun ℂ I') w' wW' ν' μ'
        (Subtype.val : ↥(connectedPolymers n) → Finset (Fin 3 → ZMod n)) V'
        (connectedPolymers n) (X.image (latticeProj n))) =
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ g ∘ₗ LinearMap.mulLeft ℂ c)
        (val _ _ ((cubeWallGraph (Fin 3) ℤ).overlapGraph.localClusterSum id
          (fun X₀ ↦ fieldGaussianIntegral (Pi.basisFun ℂ I) w wW ν μ
            ((cubeWallGraph (Fin 3) ℤ).mayerActivity
              (Subtype.val : ↥Λ → Finset (Fin 3 → ℤ))
              (fun t ↦ NormedSpace.exp (V t) - 1) X₀)) Λ X)) := by
  obtain ⟨e, he, hcov⟩ := exists_embedding_clusterGraph_connectedPolymers hX hΛ
  have hsub : X ∪ Λ.biUnion id ∪ (univ : Finset ↥Λ).biUnion Subtype.val ⊆ X := by
    refine union_subset (union_subset Subset.rfl ?_) ?_
    · exact biUnion_subset.2 fun t ht ↦ ((hΛ t).1 ht).1
    · exact biUnion_subset.2 fun t _ ↦ ((hΛ t.1).1 t.2).1
  refine val_fluctuationLogarithm_image_eq_map_of_localTerms wW wW' ν ν' μ μ' e
    ((injOn_latticeProj_of_abs_sub_add_one_lt hX).mono (coe_subset.2 hsub)) he hcov
    (fun X₀ hX₀ X₁ hX₁ ↦ overlapGraph_adj_image_latticeProj_iff hX ((hΛ X₀).1 hX₀).1
      ((hΛ X₁).1 hX₁).1)
    (connectedPolymers n) (filter_connectedPolymers_subset_image_latticeProj hX hΛ) p hp i hi
    hg hc hww V V' ?_
  intro t z
  have hm : (t : Finset (Fin 3 → ℤ)).image (latticeProj n) ∈ connectedPolymers n := by
    rw [← he t]
    exact (e t).2
  have het : e t = ⟨_, hm⟩ := Subtype.ext (he t)
  rw [het]
  exact hV t hm z

end Cover

end AbelianGauge
