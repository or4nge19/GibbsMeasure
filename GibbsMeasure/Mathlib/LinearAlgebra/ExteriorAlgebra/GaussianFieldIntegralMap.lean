/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianFieldIntegral
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WickComparison

/-!
# Linear maps of the external generators commute with the field Gaussian integral

A linear map `f : M → M'` of the generators induces the algebra map `ExteriorAlgebra.map f`, which
keeps the even part; between the weighted even algebras of two finite bases it is a continuous
algebra map (finite dimension), for any positive weights on either side. Hence it commutes with
the exponential of the Banach algebras (`ExteriorAlgebra.WeightedEven.val_exp_eq_map_val_exp`,
WickComparison) and, when `f` acts on the external generators only, with the Gaussian
integration of the modes (`ExteriorAlgebra.map_gaussianPartialIntegral`) and with the
Bochner integral over the field. This is the step "the evaluation commutes with the integrals"
of the source (QED3.tex 31a47c5 l.12765–12767: "They commute with the finite coefficient
integrals; ev also commutes with Berezin integration, since it fixes `W`", used at l.12812–12814).

* `ExteriorAlgebra.WeightedEven.exists_continuousAlgHom_val_eq_map`: the continuous algebra map
  `WeightedEven b w → WeightedEven b' w'` with `val ∘ T = map f ∘ val`.
* `ExteriorAlgebra.WeightedEven.val_integral_eq_map_val_fieldGaussianIntegral`: for a family `Φ`
  whose values are the Gaussian integrals of `(id × f)_* G`, `val (∫ Φ) = map f (val (ℐ G))`.
* `ExteriorAlgebra.WeightedEven.integral_eq_exp_sum_of_fieldGaussianIntegral_eq`: the logarithm
  identity `ℐ (exp G) = exp ∑ ℰ` evaluated by `f`: `∫ Φ = exp ∑ Ψ` for the evaluated exponent,
  integrand and logarithm.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace ExteriorAlgebra.WeightedEven

section Map

variable {M M' I I' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
  [Fintype I] [LinearOrder I] [Fintype I'] [LinearOrder I']
  (b : Module.Basis I ℂ M) (w : I → ℝ) (b' : Module.Basis I' ℂ M') (w' : I' → ℝ)
  [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < w' i)]

/-- **The exterior map of a linear map of the generators is a continuous algebra map of the
weighted even algebras**: for bases `b`, `b'` with positive weights `w`, `w'` and a linear map
`f`, the restriction of `ExteriorAlgebra.map f` to the even parts (`map_mem_even`) is an algebra
map `WeightedEven b w → WeightedEven b' w'`, continuous since the algebras are finite
dimensional. -/
theorem exists_continuousAlgHom_val_eq_map (f : M →ₗ[ℂ] M') :
    ∃ T : WeightedEven b w →A[ℂ] WeightedEven b' w',
      ∀ x, val b' w' (T x) = ExteriorAlgebra.map f (val b w x) := by
  let T₀ : WeightedEven b w →ₐ[ℂ] WeightedEven b' w' :=
    ((ExteriorAlgebra.map f).comp (val b w)).codRestrict
      (CliffordAlgebra.even (0 : QuadraticForm ℂ M')) fun x ↦ map_mem_even f x.2
  exact ⟨⟨T₀, T₀.toLinearMap.continuous_of_finiteDimensional⟩, fun _ ↦ rfl⟩

end Map

section Field

variable {κ N N' J J' L : Type*} [Fintype κ] [LinearOrder κ] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup N'] [Module ℂ N'] [Fintype J] [LinearOrder J] [Fintype J'] [LinearOrder J']
  (b₂ : Module.Basis J ℂ N) (w : J → ℝ) (b₂' : Module.Basis J' ℂ N') (w' : J' → ℝ) (wW : ℝ)
  [Fact (∀ j, 0 < w j)] [Fact (∀ j, 0 < w' j)]
  [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ J))]
  (ν : κ → ℂˣ) [Fintype L] {Ω : L → Type*} [∀ l, TopologicalSpace (Ω l)]
  [∀ l, CompactSpace (Ω l)] [∀ l, MeasurableSpace (Ω l)] [∀ l, BorelSpace (Ω l)]
  [∀ l, SecondCountableTopology (Ω l)] (μ : ∀ l, Measure (Ω l)) [∀ l, IsProbabilityMeasure (μ l)]

/-- **A linear map of the external generators commutes with the field Gaussian integral**
(QED3.tex 31a47c5 l.12765–12767): if the family `Φ` of weighted even elements of the external
generators `N'` has at every field point the value of the Gaussian integral of the modes of
`(id × f)_* G`, then `∫ Φ d(⊗ μ)` is `map f` of the field Gaussian integral `ℐ G`
(`map_gaussianPartialIntegral` pointwise, then the continuous linear map through the Bochner
integral). The premise `hΦ` characterises `Φ` (`val` is injective); it holds for
`Φ z = T (gaussianIntegral b₂ w wW ν (G z))`, `T` of `exists_continuousAlgHom_val_eq_map`. -/
theorem val_integral_eq_map_val_fieldGaussianIntegral (f : N →ₗ[ℂ] N')
    (G : C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (Φ : (∀ l, Ω l) → WeightedEven b₂' w')
    (hΦ : ∀ z, val b₂' w' (Φ z) = gaussianPartialIntegral ν
      (ExteriorAlgebra.map ((LinearMap.id : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap f)
        (val (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
          (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)) (G z)))) :
    val b₂' w' (∫ z, Φ z ∂(Measure.pi μ)) =
      ExteriorAlgebra.map f (val b₂ w (fieldGaussianIntegral b₂ w wW ν μ G)) := by
  obtain ⟨T, hT⟩ := exists_continuousAlgHom_val_eq_map b₂ w b₂' w' f
  have hΦT : ∀ z, Φ z = T (gaussianIntegral b₂ w wW ν (G z)) := fun z ↦
    val_injective b₂' w' (by rw [hΦ, hT, val_gaussianIntegral, map_gaussianPartialIntegral])
  have h1 : (∫ z, Φ z ∂(Measure.pi μ)) = T (fieldGaussianIntegral b₂ w wW ν μ G) := by
    rw [fieldGaussianIntegral_apply]
    refine (integral_congr_ae (ae_of_all _ hΦT)).trans ?_
    exact T.toContinuousLinearMap.integral_comp_comm
      (integrable_gaussianIntegral_comp b₂ w wW ν μ G)
  rw [h1, hT]

/-- **The evaluated logarithm identity** (QED3.tex 31a47c5 l.12812–12814: "The second equality is
eq:rgnl-log-identity evaluated by ev; its evaluation commutes with the integrals as just noted"):
let `ℐ (exp G) = exp ∑_{X ∈ Pol} ℰ X` be the logarithm identity of the local terms `G` (`hlog`),
and let a linear map `f` of the external generators evaluate it: `x` the evaluated exponent
(`val x = (id × f)_* val G` at every field point, `hx`), `Φ` the Gaussian integral over the
modes of `exp x` (`hΦ`) and `Ψ X` the evaluated `ℰ X` (`hΨ`). Then
`∫ Φ d(⊗ μ) = exp ∑_{X ∈ Pol} Ψ X`: the exponential commutes with the evaluation
(`val_exp_eq_map_val_exp`) and with the evaluation at a field point, and the evaluation with the
integrals (`val_integral_eq_map_val_fieldGaussianIntegral`). The premises `hx`, `hΦ`, `hΨ`
characterise `x`, `Φ`, `Ψ`; `hlog` is the logarithm identity, a transport premise (at the chamber
data it is `AbelianGauge.fieldGaussianIntegral_exp_sum_eq_exp_sum_chamberFluctuationLogarithm`,
itself a reduction on its bound premise `hFb`). No compiled joint instance. -/
theorem integral_eq_exp_sum_of_fieldGaussianIntegral_eq
    [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w' (ofLex q : (κ ×ₗ Fin 2) ⊕ J'))] (f : N →ₗ[ℂ] N')
    (G : C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    {P : Type*} (Pol : Finset P) (ℰ : P → WeightedEven b₂ w)
    (hlog : fieldGaussianIntegral b₂ w wW ν μ (NormedSpace.exp G) =
      NormedSpace.exp (∑ X ∈ Pol, ℰ X))
    (x : (∀ l, Ω l) → WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂').reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w' (ofLex q)))
    (hx : ∀ z, val _ _ (x z) =
      ExteriorAlgebra.map ((LinearMap.id : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap f)
        (val (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
          (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)) (G z)))
    (Φ : (∀ l, Ω l) → WeightedEven b₂' w')
    (hΦ : ∀ z, val b₂' w' (Φ z) = gaussianPartialIntegral ν (val _ _ (NormedSpace.exp (x z))))
    (Ψ : P → WeightedEven b₂' w')
    (hΨ : ∀ X ∈ Pol, val b₂' w' (Ψ X) = ExteriorAlgebra.map f (val b₂ w (ℰ X))) :
    ∫ z, Φ z ∂(Measure.pi μ) = NormedSpace.exp (∑ X ∈ Pol, Ψ X) := by
  let +nondep : NormedAlgebra ℚ (C((∀ l, Ω l), WeightedEven
      (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)))) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex
      toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) := .restrictScalars ℚ ℂ _
  have hev : ∀ z, (NormedSpace.exp G) z = NormedSpace.exp (G z) := fun z ↦
    NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ _ z) (continuous_eval_const z) G
  refine val_injective b₂' w' ?_
  rw [val_integral_eq_map_val_fieldGaussianIntegral b₂ w b₂' w' wW ν μ f (NormedSpace.exp G) Φ
      fun z ↦ by rw [hΦ, hev, val_exp_eq_map_val_exp _ _ _ _ _ (hx z)], hlog]
  exact (val_exp_eq_map_val_exp _ _ _ _ f (by
    rw [map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl hΨ)).symm

end Field

end ExteriorAlgebra.WeightedEven
