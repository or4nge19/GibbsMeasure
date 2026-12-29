/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.GaussianImageInjection
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationLogarithm
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverLegs

/-!
# The connected logarithm of an image activity is the image of the logarithm

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison (l.13284–13286: prop:rgnl-cluster-logarithm
gives absolute convergence on both tori and "the lemma's logarithm clause identifies `E_k^#` on
each flat polymer"), with the coefficient-norm isometry of the common lift
(prop:rgcov-common-lifts, l.13070–13088), at generic data: no chamber kernels.

* `val_fluctuationLogarithm_eq_map_of_val_eq`: on one torus, if the local terms `V'` are the
  images of `V` under a signed injection `e_i ↦ c_i e_{g i}` of the external generators (`g`
  injective, `‖c_i‖ = 1`, weights carried), the connected logarithm `E^#` of `V'` is the image of
  that of `V`;
* `val_fluctuationLogarithm_image_eq_map`: the connected logarithm of the torus over a gas
  transported from a covering gas, at the transported support, is the image of the local cluster
  sum of the covering integrated activities, when the torus Mayer activities on the transported
  gas are the images of the covering ones;
* `Extraction.exists_algHom_val_eq_map_coverGenMap_norm_eq`: the covering generator map
  `coverGenMap` (`e_g ↦ σ_N(g) e_{λ_N g}`) induces an isometric algebra map of the weighted even
  algebras of the covering legs over `B` and of the torus legs (prop:rgcov-common-lifts, "preserving
  … coefficient norms"), with `OddCover.norm_latticeFermionSign` and `Extraction.norm_coverGenSign`.

The identification of the torus Mayer activities with the images of covering ones at the chamber
kernels (the localized activity on the two tori along the lift) is not stated here.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory SimpleGraph ExteriorAlgebra ExteriorAlgebra.WeightedEven EuclideanSpace

namespace AbelianGauge

section Logarithm

variable {κ I I' L T : Type*} [Fintype κ] [LinearOrder κ] [Fintype I] [LinearOrder I]
  [Fintype I'] [LinearOrder I'] {w : I → ℝ} {w' : I' → ℝ} (wW : ℝ) [Fact (∀ i, 0 < w i)]
  [Fact (∀ i, 0 < w' i)] [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ I))]
  [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w' (ofLex q : (κ ×ₗ Fin 2) ⊕ I'))]
  (ν : κ → ℂˣ) [Fintype L] {Ω : L → Type*} [∀ l, TopologicalSpace (Ω l)]
  [∀ l, CompactSpace (Ω l)] [∀ l, MeasurableSpace (Ω l)] [∀ l, BorelSpace (Ω l)]
  [∀ l, SecondCountableTopology (Ω l)] (μ : ∀ l, Measure (Ω l)) [∀ l, IsProbabilityMeasure (μ l)]
  {n : ℕ} [Fintype T]

/-- **The connected logarithm of image local terms is the image of the connected logarithm**
(QED3.tex 31a47c5 l.13284–13286 with prop:rgcov-common-lifts l.13070–13088): on the torus
`(ℤ/n)³`, for a signed injection `e_i ↦ c_i e_{g i}` of the external generators (`g` injective,
`‖c_i‖ = 1`, `w' (g i) = w i`) and local terms `V'` whose values are the images of those of `V`
under `id × (e_i ↦ c_i e_{g i})`, `E^#(V')(X)` is the image of `E^#(V)(X)` at every `X` and every
gas `Λ`: the Mayer activities and their field Gaussian integrals are mapped
(`val_mayerActivity_exp_sub_one_apply_eq_map_of_image`,
`val_fieldGaussianIntegral_eq_map_of_pair_eq`, at the identity transport of the supports, the
field points and the modes) and the isometric algebra map commutes with the local cluster sums
(`map_localClusterSum_of_norm_map`). -/
theorem val_fluctuationLogarithm_eq_map_of_val_eq {g : I → I'} (hg : Function.Injective g)
    {c : I → ℂ} (hc : ∀ i, ‖c i‖ = 1) (hww : ∀ i, w' (g i) = w i)
    (sup : T → Finset (Fin 3 → ZMod n))
    (V : T → C((∀ l, Ω l), WeightedEven
      (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod (Pi.basisFun ℂ I)).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (V' : T → C((∀ l, Ω l), WeightedEven
      (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod (Pi.basisFun ℂ I')).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w' (ofLex q))))
    (hV : ∀ t z, val _ _ (V' t z) =
      ExteriorAlgebra.map ((LinearMap.id : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap
        (Function.ExtendByZero.linearMap ℂ ℂ g ∘ₗ LinearMap.mulLeft ℂ c)) (val _ _ (V t z)))
    (Λ : Finset (Finset (Fin 3 → ZMod n))) (X : Finset (Fin 3 → ZMod n)) :
    val _ _ (fluctuationLogarithm (Pi.basisFun ℂ I') w' wW ν μ sup V' Λ X) =
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ g ∘ₗ LinearMap.mulLeft ℂ c)
        (val _ _ (fluctuationLogarithm (Pi.basisFun ℂ I) w wW ν μ sup V Λ X)) := by
  obtain ⟨Φ, hΦ, hΦn⟩ := exists_algHom_val_eq_map_norm_eq (w := w) (w' := w') hg hc hww
  rw [← hΦ]
  refine congrArg (val _ _) ?_
  rw [fluctuationLogarithm, fluctuationLogarithm, map_localClusterSum_of_norm_map _ _ Φ hΦn]
  congr 1
  funext Y
  refine val_injective _ _ ?_
  rw [hΦ]
  refine val_fieldGaussianIntegral_eq_map_of_pair_eq (Pi.basisFun ℂ I) w (Pi.basisFun ℂ I') w'
    wW wW ν ν μ μ id (MeasurePreserving.id _) LinearMap.id (fun _ _ ↦ rfl) _ _ _ fun z ↦ ?_
  have h := val_mayerActivity_exp_sub_one_apply_eq_map_of_image (Pi.basisFun ℂ I) w
    (Pi.basisFun ℂ I') w' wW wW (H := cubeWallGraph (Fin 3) (ZMod n))
    (H' := cubeWallGraph (Fin 3) (ZMod n)) (sup := sup) (sup' := sup)
    SimpleGraph.Embedding.refl (τ := id) (Y := Y) (Set.injOn_id _)
    (fun _ ↦ Finset.image_id.symm) (fun t' _ ↦ ⟨t', rfl⟩) id LinearMap.id _ V V' hV z
  rwa [Finset.image_id] at h

/-- **The connected logarithm over a transported gas is the image of the covering cluster sum**
(QED3.tex 31a47c5 l.13284–13286 with prop:rgcov-common-lifts l.13070–13088): let `f` transport a
covering gas `Λ` (polymers of a graph `G` with supports `supp`) to polymers of the torus
`(ℤ/n)³`, injective on `Λ`, with incompatibility preserved there and supports carried by `τ`
(injective on the blocks of `Y` and of the supports of `Λ`); let the signed injection
`e_i ↦ c_i e_{g i}` map the external generators (`g` injective, `‖c_i‖ = 1`, `w' (g i) = w i`);
and let the torus Mayer activity of `exp V' - 1` at every transported polymer `f x` be, at every
field point, the image of the covering Mayer activity `K x`. Then `E^#(V')` over `f(Λ)` at `τ(Y)`
is the image of the local cluster sum of the covering integrated activities `ℐ K` over `Λ` at
`Y` (`val_localClusterSum_fieldGaussianIntegral_image_of_pair_eq`, at the identity transport of
the field points and the modes). PREMISE, named first: `hK`, the
identification of the Mayer activities on the transported gas. -/
theorem val_fluctuationLogarithm_image_eq_map {g : I → I'} (hg : Function.Injective g)
    {c : I → ℂ} (hc : ∀ i, ‖c i‖ = 1) (hww : ∀ i, w' (g i) = w i)
    (sup : T → Finset (Fin 3 → ZMod n))
    (V' : T → C((∀ l, Ω l), WeightedEven
      (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod (Pi.basisFun ℂ I')).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w' (ofLex q))))
    {α B : Type*} [DecidableEq B] {G : SimpleGraph α} {supp : α → Finset B} {Λ : Finset α}
    {f : α → Finset (Fin 3 → ZMod n)} (hf : Set.InjOn f Λ)
    (hadj : ∀ x ∈ Λ, ∀ y ∈ Λ,
      (cubeWallGraph (Fin 3) (ZMod n)).overlapGraph.Adj (f x) (f y) ↔ G.Adj x y)
    {τ : B → Fin 3 → ZMod n} {Y : Finset B} (hτ : Set.InjOn τ ↑(Y ∪ Λ.biUnion supp))
    (hsupp : ∀ x ∈ Λ, f x = (supp x).image τ)
    (K : α → C((∀ l, Ω l), WeightedEven
      (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod (Pi.basisFun ℂ I)).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (hK : ∀ x ∈ Λ, ∀ z, val _ _ ((cubeWallGraph (Fin 3) (ZMod n)).mayerActivity sup
        (fun t ↦ NormedSpace.exp (V' t) - 1) (f x) z) =
      ExteriorAlgebra.map ((LinearMap.id : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap
        (Function.ExtendByZero.linearMap ℂ ℂ g ∘ₗ LinearMap.mulLeft ℂ c)) (val _ _ (K x z))) :
    val _ _ (fluctuationLogarithm (Pi.basisFun ℂ I') w' wW ν μ sup V' (Λ.image f) (Y.image τ)) =
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ g ∘ₗ LinearMap.mulLeft ℂ c)
        (val _ _ (G.localClusterSum supp
          (fun x ↦ fieldGaussianIntegral (Pi.basisFun ℂ I) w wW ν μ (K x)) Λ Y)) := by
  rw [fluctuationLogarithm]
  exact val_localClusterSum_fieldGaussianIntegral_image_of_pair_eq wW wW ν ν μ μ id
    (MeasurePreserving.id _) LinearMap.id (fun _ _ ↦ rfl) hg hc hww
    (G' := (cubeWallGraph (Fin 3) (ZMod n)).overlapGraph) (supp' := id) hf hadj hτ hsupp K
    (fun Y' ↦ (cubeWallGraph (Fin 3) (ZMod n)).mayerActivity sup
      (fun t ↦ NormedSpace.exp (V' t) - 1) Y') hK

end Logarithm

namespace OddCover

/-- **The antiperiodic signs have norm one**: `σ_N(x) σ_N(x) = 1` (`latticeFermionSign_mul_self`)
and `‖σ_N(x)‖ ≥ 0`. -/
theorem norm_latticeFermionSign {ι : Type*} [Fintype ι] (N : ℕ) (x : ι → ℤ) :
    ‖latticeFermionSign N x‖ = 1 := by
  have h := congrArg (‖·‖) (latticeFermionSign_mul_self N x)
  rw [norm_mul, norm_one] at h
  rcases mul_self_eq_one_iff.1 h with h1 | h1
  · exact h1
  · linarith [norm_nonneg (latticeFermionSign N x)]

end OddCover

namespace Extraction

open OddCover

/-- **The signs of the covering generators have norm one** (`coverGenSign` is an antiperiodic
sign, `OddCover.norm_latticeFermionSign`). -/
theorem norm_coverGenSign {B : Finset (Fin 3 → ℤ)} {sc : ℕ} {s : Type*} (N : ℕ)
    (g : CoverLeg B sc s ×ₗ Fin 2) : ‖coverGenSign N g‖ = 1 := by
  have h : ∀ x : CoverLeg B sc s,
      ‖Sum.elim (fun a ↦ latticeFermionSign N (a.1.1 : Fin 3 → ℤ))
        (fun q ↦ latticeFermionSign N (q.1.1.1.1 : Fin 3 → ℤ)) x‖ = 1 := by
    rintro (a | q) <;> exact norm_latticeFermionSign N _
  exact h (ofLex g).1

/-- **The covering generator map induces an isometric algebra map of the weighted even
algebras** (QED3.tex 31a47c5 prop:rgcov-common-lifts l.13070–13088, the identification of the
covering generators with the torus generators "preserving … coefficient norms"): for a set `B`
of covering sites on which the reduction to `(ℤ/N)³` is injective and positive weights with
`w' (λ_N g) = w g`, `ExteriorAlgebra.map (coverGenMap hB)` restricts to an algebra map `Φ` of the
weighted even algebras with `‖Φ x‖ = ‖x‖` (`coverGenMap` is the signed injection
`e_g ↦ σ_N(g) e_{λ_N g}`, `exists_algHom_val_eq_map_norm_eq`). -/
theorem exists_algHom_val_eq_map_coverGenMap_norm_eq {B : Finset (Fin 3 → ℤ)} {sc N : ℕ}
    [NeZero N] {s : Type*} [Fintype (CoverLeg B sc s ×ₗ Fin 2)]
    [LinearOrder (CoverLeg B sc s ×ₗ Fin 2)] [Fintype (ActivityLeg N sc s ×ₗ Fin 2)]
    [LinearOrder (ActivityLeg N sc s ×ₗ Fin 2)]
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ)))
    {w : CoverLeg B sc s ×ₗ Fin 2 → ℝ} {w' : ActivityLeg N sc s ×ₗ Fin 2 → ℝ}
    [Fact (∀ i, 0 < w i)] [Fact (∀ j, 0 < w' j)] (hww : ∀ i, w' (coverGenProj hB i) = w i) :
    ∃ Φ : WeightedEven (Pi.basisFun ℂ (CoverLeg B sc s ×ₗ Fin 2)) w →ₐ[ℂ]
        WeightedEven (Pi.basisFun ℂ (ActivityLeg N sc s ×ₗ Fin 2)) w',
      (∀ x, val _ _ (Φ x) = ExteriorAlgebra.map (coverGenMap hB) (val _ _ x)) ∧
        ∀ x, ‖Φ x‖ = ‖x‖ :=
  exists_algHom_val_eq_map_norm_eq (coverGenProj_injective hB) (norm_coverGenSign N) hww

end Extraction

end AbelianGauge
