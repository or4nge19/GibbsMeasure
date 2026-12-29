/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianInjection
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianFieldIntegralMap
public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.PiBlocks

/-!
# Field Gaussian integration on different coordinate and mode spaces

The field Gaussian integral commutes with a measure-preserving map of the field coordinates,
a linear substitution preserving the Gaussian mode pairings, and any linear map of external
generators. In particular it commutes with injections of the coordinate and mode sets preserving
the coordinate laws and mode weights. All spaces, bases and positive coefficient weights on the
two sides may differ. No equality of the numbers of coordinates or modes is assumed.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module

namespace ExteriorAlgebra.WeightedEven

section Field

variable {κ κ' N N' I I' L L' : Type*}
  [Fintype κ] [LinearOrder κ] [Fintype κ'] [LinearOrder κ']
  [AddCommGroup N] [Module ℂ N] [AddCommGroup N'] [Module ℂ N']
  [Fintype I] [LinearOrder I] [Fintype I'] [LinearOrder I']
  (b : Basis I ℂ N) (w : I → ℝ) (b' : Basis I' ℂ N') (w' : I' → ℝ) (wW wW' : ℝ)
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

/-- Field Gaussian integration commutes with measure-preserving coordinate maps and
pairing-preserving mode substitutions between different finite spaces. -/
theorem val_fieldGaussianIntegral_eq_map_of_pair_eq
    (p : (∀ l, Ω' l) → (∀ l, Ω l))
    (hp : MeasurePreserving p (Measure.pi μ') (Measure.pi μ))
    (i : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ' ×ₗ Fin 2 → ℂ))
    (hi : ∀ u v, diagonalGaussianMoment ν' (ι ℂ (i u) * ι ℂ (i v)) =
      diagonalGaussianMoment ν (ι ℂ u * ι ℂ v)) (f : N →ₗ[ℂ] N')
    (G : C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (G' : C((∀ l, Ω' l), WeightedEven (((Pi.basisFun ℂ (κ' ×ₗ Fin 2)).prod b').reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW') w' (ofLex q))))
    (hG : ∀ z, val _ _ (G' z) = ExteriorAlgebra.map (i.prodMap f) (val _ _ (G (p z)))) :
    val b' w' (fieldGaussianIntegral b' w' wW' ν' μ' G') =
      ExteriorAlgebra.map f (val b w (fieldGaussianIntegral b w wW ν μ G)) := by
  obtain ⟨T, hT⟩ := exists_continuousAlgHom_val_eq_map b w b' w' f
  have hpt : ∀ z, gaussianIntegral b' w' wW' ν' (G' z) =
      T (gaussianIntegral b w wW ν (G (p z))) := by
    intro z
    apply val_injective b' w'
    rw [hT, val_gaussianIntegral, val_gaussianIntegral, hG]
    exact gaussianPartialIntegral_map_prodMap_of_pair_eq ν ν' i hi f _
  have hcont : Continuous fun z ↦ T (gaussianIntegral b w wW ν (G z)) :=
    T.continuous.comp ((LinearMap.continuous_of_finiteDimensional _).comp G.continuous)
  have hcoord : (∫ z, T (gaussianIntegral b w wW ν (G (p z))) ∂(Measure.pi μ')) =
      ∫ z, T (gaussianIntegral b w wW ν (G z)) ∂(Measure.pi μ) := by
    rw [← hp.map_eq]
    exact (integral_map_of_stronglyMeasurable hp.measurable hcont.stronglyMeasurable).symm
  rw [fieldGaussianIntegral_apply, fieldGaussianIntegral_apply]
  simp_rw [hpt]
  rw [hcoord]
  have hcomm : (∫ z, T (gaussianIntegral b w wW ν (G z)) ∂(Measure.pi μ)) =
      T (∫ z, gaussianIntegral b w wW ν (G z) ∂(Measure.pi μ)) :=
    T.toContinuousLinearMap.integral_comp_comm
      (integrable_gaussianIntegral_comp b w wW ν μ G)
  rw [hcomm, hT]

/-- A mode injection preserving the weights and a measure-preserving coordinate map commute
with the field integral. Unused modes have arbitrary weights and integrate to one. -/
theorem val_fieldGaussianIntegral_eq_map_of_mode_injection
    (p : (∀ l, Ω' l) → (∀ l, Ω l))
    (hp : MeasurePreserving p (Measure.pi μ') (Measure.pi μ))
    {g : κ → κ'} (hg : Function.Injective g) (hν : ∀ t, ν' (g t) = ν t)
    (f : N →ₗ[ℂ] N')
    (G : C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (G' : C((∀ l, Ω' l), WeightedEven (((Pi.basisFun ℂ (κ' ×ₗ Fin 2)).prod b').reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW') w' (ofLex q))))
    (hG : ∀ z, val _ _ (G' z) =
      ExteriorAlgebra.map ((Function.ExtendByZero.linearMap ℂ ℂ (lexMap g)).prodMap f)
        (val _ _ (G (p z)))) :
    val b' w' (fieldGaussianIntegral b' w' wW' ν' μ' G') =
      ExteriorAlgebra.map f (val b w (fieldGaussianIntegral b w wW ν μ G)) :=
  val_fieldGaussianIntegral_eq_map_of_pair_eq b w b' w' wW wW' ν ν' μ μ' p hp _
    (diagonalGaussianMoment_extendByZero_pair hg ν ν' hν) f G G' hG

end Field

section Injection

variable {κ κ' N N' I I' L L' : Type*}
  [Fintype κ] [LinearOrder κ] [Fintype κ'] [LinearOrder κ']
  [AddCommGroup N] [Module ℂ N] [AddCommGroup N'] [Module ℂ N']
  [Fintype I] [LinearOrder I] [Fintype I'] [LinearOrder I']
  (b : Basis I ℂ N) (w : I → ℝ) (b' : Basis I' ℂ N') (w' : I' → ℝ) (wW wW' : ℝ)
  [Fact (∀ j, 0 < w j)] [Fact (∀ j, 0 < w' j)]
  [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ I))]
  [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW') w' (ofLex q : (κ' ×ₗ Fin 2) ⊕ I'))]
  (ν : κ → ℂˣ) (ν' : κ' → ℂˣ)
  [Fintype L] [Fintype L'] {Ω : L' → Type*}
  [∀ l, TopologicalSpace (Ω l)] [∀ l, CompactSpace (Ω l)]
  [∀ l, MeasurableSpace (Ω l)] [∀ l, BorelSpace (Ω l)] [∀ l, SecondCountableTopology (Ω l)]
  (μ : ∀ l, Measure (Ω l)) [∀ l, IsProbabilityMeasure (μ l)]

/-- Field Gaussian integrals on different finite coordinate and mode sets agree along
injections preserving the coordinate laws and mode weights. External generators are transported
by any linear map; in particular this includes signed injections. -/
theorem val_fieldGaussianIntegral_eq_map_of_injections
    {e : L → L'} (he : Function.Injective e)
    {g : κ → κ'} (hg : Function.Injective g) (hν : ∀ t, ν' (g t) = ν t)
    (f : N →ₗ[ℂ] N')
    (G : C((∀ l, Ω (e l)), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (G' : C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ' ×ₗ Fin 2)).prod b').reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW') w' (ofLex q))))
    (hG : ∀ z, val _ _ (G' z) =
      ExteriorAlgebra.map ((Function.ExtendByZero.linearMap ℂ ℂ (lexMap g)).prodMap f)
        (val _ _ (G (fun l ↦ z (e l))))) :
    val b' w' (fieldGaussianIntegral b' w' wW' ν' μ G') =
      ExteriorAlgebra.map f (val b w
        (fieldGaussianIntegral b w wW ν (fun l ↦ μ (e l)) G)) :=
  val_fieldGaussianIntegral_eq_map_of_mode_injection b w b' w' wW wW' ν ν'
    (fun l ↦ μ (e l)) μ (fun z l ↦ z (e l))
    (measurePreserving_pi_restrict_injective μ he) hg hν f G G' hG

end Injection

end ExteriorAlgebra.WeightedEven
