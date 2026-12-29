/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.MayerImage
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianFieldIntegralInjection
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedEvenIsometry

/-!
# Integrated Mayer activities on different coordinate and mode spaces

Local terms may live on different finite coordinate, Gaussian mode and external generator sets.
Their Mayer activities commute with a partial transport of supports and terms and with any
linear substitution of the generators. Field Gaussian integration then commutes with a
measure-preserving coordinate map and a mode substitution preserving Gaussian pairings.
A signed weight-preserving injection of the external generators also commutes with the local
cluster series, by the existing coefficient-norm isometry.

## References

* R. Kotecký and D. Preiss, *Cluster expansion for abstract polymer models*,
  Comm. Math. Phys. 103 (1986), 491–498.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ExteriorAlgebra.WeightedEven

namespace SimpleGraph

section Mayer

variable {κ κ' N N' J J' L L' : Type*}
  [Fintype κ] [LinearOrder κ] [Fintype κ'] [LinearOrder κ']
  [AddCommGroup N] [Module ℂ N] [AddCommGroup N'] [Module ℂ N']
  [Fintype J] [LinearOrder J] [Fintype J'] [LinearOrder J']
  (b : Module.Basis J ℂ N) (w : J → ℝ) (b' : Module.Basis J' ℂ N') (w' : J' → ℝ)
  (wW wW' : ℝ)
  [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ J))]
  [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW') w' (ofLex q : (κ' ×ₗ Fin 2) ⊕ J'))]
  {Ω : L → Type*} {Ω' : L' → Type*}
  [∀ l, TopologicalSpace (Ω l)] [∀ l, CompactSpace (Ω l)]
  [∀ l, TopologicalSpace (Ω' l)] [∀ l, CompactSpace (Ω' l)]

/-- Mayer activities of transported local terms agree at corresponding field points, with
independent mode and coordinate types. Only target terms supported in the selected set need a
preimage under the transport. -/
theorem val_mayerActivity_exp_sub_one_apply_eq_map_of_image
    {B B' T T' : Type*} [DecidableEq B] [DecidableEq B'] [Fintype T] [Fintype T']
    {H : SimpleGraph B} {H' : SimpleGraph B'} {sup : T → Finset B} {sup' : T' → Finset B'}
    (e : H.overlapGraph.clusterGraph sup ↪g H'.overlapGraph.clusterGraph sup')
    {τ : B → B'} {Y : Finset B} (hτ : Set.InjOn τ ↑(Y ∪ univ.biUnion sup))
    (hsup : ∀ t, sup' (e t) = (sup t).image τ)
    (hcover : ∀ t', sup' t' ⊆ Y.image τ → t' ∈ Set.range e)
    (p : (∀ l, Ω' l) → (∀ l, Ω l))
    (i : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ' ×ₗ Fin 2 → ℂ)) (f : N →ₗ[ℂ] N')
    (V : T → C((∀ l, Ω l), ExteriorAlgebra.WeightedEven
      (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (V' : T' → C((∀ l, Ω' l), ExteriorAlgebra.WeightedEven
      (((Pi.basisFun ℂ (κ' ×ₗ Fin 2)).prod b').reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW') w' (ofLex q))))
    (hV : ∀ t z, val _ _ (V' (e t) z) =
      ExteriorAlgebra.map (i.prodMap f) (val _ _ (V t (p z)))) (z : ∀ l, Ω' l) :
    val _ _ (H'.mayerActivity sup' (fun t ↦ NormedSpace.exp (V' t) - 1) (Y.image τ) z) =
      ExteriorAlgebra.map (i.prodMap f)
        (val _ _ (H.mayerActivity sup (fun t ↦ NormedSpace.exp (V t) - 1) Y (p z))) := by
  obtain ⟨Φ, hΦ⟩ := exists_continuousAlgHom_val_eq_map
    (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b).reindex toLex)
    (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))
    (((Pi.basisFun ℂ (κ' ×ₗ Fin 2)).prod b').reindex toLex)
    (fun q ↦ Sum.elim (fun _ ↦ wW') w' (ofLex q)) (i.prodMap f)
  let +nondep : NormedAlgebra ℚ (ExteriorAlgebra.WeightedEven
      (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (ExteriorAlgebra.WeightedEven
      (((Pi.basisFun ℂ (κ' ×ₗ Fin 2)).prod b').reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW') w' (ofLex q))) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ C((∀ l, Ω l), ExteriorAlgebra.WeightedEven
      (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ C((∀ l, Ω' l), ExteriorAlgebra.WeightedEven
      (((Pi.basisFun ℂ (κ' ×ₗ Fin 2)).prod b').reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW') w' (ofLex q))) := .restrictScalars ℚ ℂ _
  have hm : H.mayerActivity sup (fun t ↦ NormedSpace.exp (V t) - 1) Y (p z) =
      H.mayerActivity sup (fun t ↦ NormedSpace.exp (V t (p z)) - 1) Y := by
    have h := map_mayerActivity H sup (ContinuousMap.evalAlgHom ℂ _ (p z))
      (fun t ↦ NormedSpace.exp (V t) - 1) Y
    simp only [ContinuousMap.evalAlgHom_apply] at h
    rw [h]
    refine congrArg (H.mayerActivity sup · Y) (funext fun t ↦ ?_)
    rw [ContinuousMap.sub_apply, ContinuousMap.one_apply]
    exact congrArg (· - 1)
      (NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ _ (p z)) (continuous_eval_const _) (V t))
  have hm' : H'.mayerActivity sup' (fun t ↦ NormedSpace.exp (V' t) - 1) (Y.image τ) z =
      H'.mayerActivity sup' (fun t ↦ NormedSpace.exp (V' t z) - 1) (Y.image τ) := by
    have h := map_mayerActivity H' sup' (ContinuousMap.evalAlgHom ℂ _ z)
      (fun t ↦ NormedSpace.exp (V' t) - 1) (Y.image τ)
    simp only [ContinuousMap.evalAlgHom_apply] at h
    rw [h]
    refine congrArg (H'.mayerActivity sup' · (Y.image τ)) (funext fun t ↦ ?_)
    rw [ContinuousMap.sub_apply, ContinuousMap.one_apply]
    exact congrArg (· - 1)
      (NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ _ z) (continuous_eval_const z) (V' t))
  have hVΦ : ∀ t, V' (e t) z = Φ (V t (p z)) :=
    fun t ↦ val_injective _ _ (by rw [hV, hΦ])
  rw [hm', hm, ← hΦ,
    map_mayerActivity H sup Φ, mayerActivity_image e hτ hsup hcover]
  congr 1
  exact congrArg (H.mayerActivity sup · Y) (funext fun t ↦ by
    rw [hVΦ, map_sub, map_one, NormedSpace.map_exp Φ Φ.continuous])

end Mayer

section Cluster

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

/-- Integrated activities on different finite mode and coordinate spaces have the same local
cluster sums along a signed, weight-preserving external injection, a measure-preserving
coordinate map, and a mode substitution preserving Gaussian pairings. -/
theorem val_localClusterSum_fieldGaussianIntegral_image_of_pair_eq
    (p : (∀ l, Ω' l) → (∀ l, Ω l))
    (hp : MeasurePreserving p (Measure.pi μ') (Measure.pi μ))
    (i : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ' ×ₗ Fin 2 → ℂ))
    (hi : ∀ u v, ExteriorAlgebra.diagonalGaussianMoment ν'
        (ExteriorAlgebra.ι ℂ (i u) * ExteriorAlgebra.ι ℂ (i v)) =
      ExteriorAlgebra.diagonalGaussianMoment ν
        (ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ v))
    {g : I → I'} (hg : Function.Injective g) {c : I → ℂ} (hc : ∀ j, ‖c j‖ = 1)
    (hww : ∀ j, w' (g j) = w j) {α α' B B' : Type*}
    [DecidableEq B] [DecidableEq B'] [DecidableEq α']
    {G : SimpleGraph α} {G' : SimpleGraph α'} {supp : α → Finset B}
    {supp' : α' → Finset B'} {Λ : Finset α} {f : α → α'} (hf : Set.InjOn f Λ)
    (hadj : ∀ x ∈ Λ, ∀ y ∈ Λ, G'.Adj (f x) (f y) ↔ G.Adj x y)
    {τ : B → B'} {Y : Finset B} (hτ : Set.InjOn τ ↑(Y ∪ Λ.biUnion supp))
    (hsupp : ∀ x ∈ Λ, supp' (f x) = (supp x).image τ)
    (K : α → C((∀ l, Ω l), ExteriorAlgebra.WeightedEven
      (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod (Pi.basisFun ℂ I)).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (K' : α' → C((∀ l, Ω' l), ExteriorAlgebra.WeightedEven
      (((Pi.basisFun ℂ (κ' ×ₗ Fin 2)).prod (Pi.basisFun ℂ I')).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW') w' (ofLex q))))
    (hK : ∀ x ∈ Λ, ∀ z, val _ _ (K' (f x) z) =
      ExteriorAlgebra.map (i.prodMap
        (Function.ExtendByZero.linearMap ℂ ℂ g ∘ₗ LinearMap.mulLeft ℂ c))
        (val _ _ (K x (p z)))) :
    val (Pi.basisFun ℂ I') w' (G'.localClusterSum supp'
        (fun x ↦ fieldGaussianIntegral (Pi.basisFun ℂ I') w' wW' ν' μ' (K' x))
        (Λ.image f) (Y.image τ)) =
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ g ∘ₗ LinearMap.mulLeft ℂ c)
        (val (Pi.basisFun ℂ I) w (G.localClusterSum supp
          (fun x ↦ fieldGaussianIntegral (Pi.basisFun ℂ I) w wW ν μ (K x)) Λ Y)) := by
  obtain ⟨Φ, hΦ, hΦn⟩ := exists_algHom_val_eq_map_norm_eq (w := w) (w' := w') hg hc hww
  rw [← hΦ]
  refine congrArg (val _ _) (localClusterSum_image_map Φ hΦn hf hadj hτ hsupp ?_)
  intro x hx
  apply val_injective _ _
  rw [hΦ]
  exact val_fieldGaussianIntegral_eq_map_of_pair_eq (Pi.basisFun ℂ I) w (Pi.basisFun ℂ I') w'
    wW wW' ν ν' μ μ' p hp i hi _ (K x) (K' (f x)) (hK x hx)

end Cluster

end SimpleGraph
