/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationFieldSymmetry
public import GibbsMeasure.Model.AbelianGauge.Renormalization.NormalizedCharge

/-!
# The reality of the connected logarithm

[NL1, prop:rgnl-symmetries], eq:rgnl-reality-symmetry (QED3.tex 31a47c5 l.12271–12275): for real
data, `𝐊 E_k^#(Y; -Ā, -𝒞̄) = E_k^#(Y; A, 𝒞)`. The source's argument (l.12286–12299): the
contour functional commutes with the antilinear action, and "Wick pairings are real and invariant
under `W ↦ U W`, `W̄ ↦ (U⁻¹)ᵀ W̄`, so integration commutes with these linear or antilinear
changes. This covers … `𝐊` with `U = ϰ`". This file proves that step at the level of the
fluctuation integral: the reality map is the coefficient conjugation (`mapSemilinear` of `star`,
on the standard bases the conjugation of the coefficients) after a linear substitution, and the
field Gaussian integral intertwines it on the integrand with `𝐊` on the result.

* `ExteriorAlgebra.span_map_inl_mul_map_inr`: the products `map inl a * map inr c` span the
  Grassmann algebra of a product.
* `ExteriorAlgebra.mapSemilinear_map_inl`, `…_map_inr`, `berezinPartial_mapSemilinear`: the partial
  Berezin integral under a semilinear substitution `F` of all generators acting by `f` on the
  integration generators and by `g` on the external ones:
  `∫_P F_* x = det_b (f ∘ b) • g_* ∫_P x` (the semilinear form of `berezinPartial_map_prodMap`).
* `gaussianPartialIntegral_mapSemilinear`, `gaussianPartialIntegral_mapSemilinear_star`: the
  normalized Gaussian partial integral under such a substitution fixing the Gaussian form, at
  weights fixed by the scalar homomorphism; for the coefficient conjugation at real weights,
  `∫ dμ_ν x̄ = conj (∫ dμ_ν x)`.
* `WeightedEven.starEquiv`: the coefficient conjugation of the weighted even algebra, a continuous
  antilinear ring involution.
* `WeightedEven.val_liftContinuous_comp_homeomorph`: the continuous even lift commutes with a
  homeomorphism of the algebra acting on values by an injective map fixing `0` (the antilinear
  form of `val_liftContinuous_comp_map`).
* `mapRingHom_map_fluctuationActivity_eq`, `isRealFamily_fluctuationActivity`: reduction of the
  reality of `E^#` (eq:rgnl-reality-symmetry) to the reality of the local terms under a linear
  substitution `h` of the fluctuation pairs fixing the Gaussian form with `det h = 1`, followed by
  the coefficient conjugation, at real Gaussian weights and a measure-preserving homeomorphism of
  the box variables. The chamber instance (the local terms of NLM1's vertex at `-ζ̄`, the source's
  `U = ϰ`) is `isRealFamily_chamberFluctuationLogarithm` (ChamberFluctuationLogarithmReality).
* `isRealFamily_fluctuationActivity_liftContinuous`, `…_pairMap`: the same at the continuous lifts
  of local terms `F(ζ; t, Φ)` (the form of NLM1's `E_k^#`, `chamberFluctuationLogarithm`), and for
  the contragredient fermion substitution `ψ ↦ P ψ`, `ψ̄ ↦ Q ψ̄`, `Q Pᵀ = 1` (the source's
  `W ↦ U W`, `W̄ ↦ (U⁻¹)ᵀ W̄`) at the unit fluctuation covariance: `E^#` is real when
  `star_* (pairMap P Q × ϰ)_* F(-ζ̄; t, σ Φ) = F(ζ; t, Φ)`.

## References

* [NL1] *The exact nonlinear renormalization step* (QED3.tex at 31a47c5), §RGNL symmetries.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ExteriorAlgebra.WeightedEven

namespace ExteriorAlgebra

section Semilinear

variable {R P N : Type*} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup N] [Module R N]

/-- **The products `map inl a * map inr c` span the Grassmann algebra of a product** (home:
`PartialBerezin`, after `linearMap_ext_map_inl_mul_map_inr`). -/
theorem span_map_inl_mul_map_inr :
    Submodule.span R (Set.range fun ac : ExteriorAlgebra R P × ExteriorAlgebra R N ↦
      map (LinearMap.inl R P N) ac.1 * map (LinearMap.inr R P N) ac.2) = ⊤ := by
  set p := Submodule.span R (Set.range fun ac : ExteriorAlgebra R P × ExteriorAlgebra R N ↦
      map (LinearMap.inl R P N) ac.1 * map (LinearMap.inr R P N) ac.2)
  have h := linearMap_ext_map_inl_mul_map_inr (F := p.mkQ) (G := 0) fun a c ↦ by
    rw [LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨(a, c), rfl⟩
  rw [← Submodule.ker_mkQ p, h, LinearMap.ker_zero]

variable {P' N' : Type*} [AddCommGroup P'] [Module R P'] [AddCommGroup N'] [Module R N']
  {σ : R →+* R}

/-- **A semilinear substitution acting by `f` on the first factor** carries `map inl a` to
`map inl (f_* a)` (home: `PartialBerezin`). -/
theorem mapSemilinear_map_inl {f : P →ₛₗ[σ] P'} {F : P × N →ₛₗ[σ] P' × N'}
    (hF : ∀ p, F (p, 0) = (f p, 0)) (a : ExteriorAlgebra R P) :
    mapSemilinear F (map (LinearMap.inl R P N) a) =
      map (LinearMap.inl R P' N') (mapSemilinear f a) := by
  have key : (mapSemilinear F).comp (map (LinearMap.inl R P N)).toRingHom =
      (map (LinearMap.inl R P' N')).toRingHom.comp (mapSemilinear f) := by
    apply ringHom_ext
    · intro r
      simp
    · intro m
      simp [hF]
  exact DFunLike.congr_fun key a

/-- **A semilinear substitution acting by `g` on the second factor** carries `map inr c` to
`map inr (g_* c)` (home: `PartialBerezin`). -/
theorem mapSemilinear_map_inr {g : N →ₛₗ[σ] N'} {F : P × N →ₛₗ[σ] P' × N'}
    (hF : ∀ n, F (0, n) = (0, g n)) (c : ExteriorAlgebra R N) :
    mapSemilinear F (map (LinearMap.inr R P N) c) =
      map (LinearMap.inr R P' N') (mapSemilinear g c) := by
  have key : (mapSemilinear F).comp (map (LinearMap.inr R P N)).toRingHom =
      (map (LinearMap.inr R P' N')).toRingHom.comp (mapSemilinear g) := by
    apply ringHom_ext
    · intro r
      simp
    · intro m
      simp [hF]
  exact DFunLike.congr_fun key c

variable {I : Type*} [Fintype I] [LinearOrder I] (b : Module.Basis I R P)

/-- **Semilinear substitution of all generators in the partial Berezin integral** (home:
`PartialBerezin`, after `berezinPartial_map_prodMap`; the semilinear form of it): if `F` acts by
`f` on the integration generators and by `g` on the external ones, then
`∫_P F_* x = det_b (f ∘ b) • g_* ∫_P x` (`berezin_mapSemilinear` on the products
`map inl a * map inr c`, which span, `span_map_inl_mul_map_inr`). -/
theorem berezinPartial_mapSemilinear (f : P →ₛₗ[σ] P) (g : N →ₛₗ[σ] N')
    (F : P × N →ₛₗ[σ] P × N') (hF₁ : ∀ p, F (p, 0) = (f p, 0)) (hF₂ : ∀ n, F (0, n) = (0, g n))
    (x : ExteriorAlgebra R (P × N)) :
    berezinPartial b (mapSemilinear F x) =
      b.det (f ∘ b) • mapSemilinear g (berezinPartial b x) := by
  have hx : x ∈ Submodule.span R (Set.range fun ac : ExteriorAlgebra R P × ExteriorAlgebra R N ↦
      map (LinearMap.inl R P N) ac.1 * map (LinearMap.inr R P N) ac.2) := by
    rw [span_map_inl_mul_map_inr]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨a, c⟩, rfl⟩ := hy
    rw [map_mul, mapSemilinear_map_inl hF₁, mapSemilinear_map_inr hF₂,
      berezinPartial_map_inl_mul_map_inr, berezinPartial_map_inl_mul_map_inr,
      berezin_mapSemilinear, mapSemilinear_smul, smul_smul]
  | zero => simp only [map_zero, smul_zero]
  | add y z _ _ hy hz => simp only [map_add, smul_add, hy, hz]
  | smul r y _ hy =>
    rw [mapSemilinear_smul, map_smul, hy, map_smul, mapSemilinear_smul, smul_comm]

end Semilinear

section Gaussian

variable {κ N N' : Type*} [Fintype κ] [LinearOrder κ] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup N'] [Module ℂ N']

/-- **The Gaussian partial integral under a semilinear substitution** (the semilinear form of
`gaussianPartialIntegral_map_prodMap`): if `F` acts by `f` on the pairs and by `g` on the external
generators, `f_*` fixes `∑ₜ νₜ ψ̄ₜ ψₜ` and the scalar homomorphism fixes the weights `νₜ`, then
`∫ dμ_ν F_* x = det (f ∘ e) • g_* ∫ dμ_ν x`. -/
theorem gaussianPartialIntegral_mapSemilinear (ν : κ → ℂˣ) {σ : ℂ →+* ℂ}
    (f : (κ ×ₗ Fin 2 → ℂ) →ₛₗ[σ] (κ ×ₗ Fin 2 → ℂ)) (g : N →ₛₗ[σ] N')
    (F : (κ ×ₗ Fin 2 → ℂ) × N →ₛₗ[σ] (κ ×ₗ Fin 2 → ℂ) × N') (hF₁ : ∀ p, F (p, 0) = (f p, 0))
    (hF₂ : ∀ n, F (0, n) = (0, g n))
    (hf : mapSemilinear f (gaussianForm (Matrix.diagonal fun t ↦ (ν t : ℂ))) =
      gaussianForm (Matrix.diagonal fun t ↦ (ν t : ℂ))) (hν : ∀ t, σ (ν t : ℂ) = ν t)
    (x : ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × N)) :
    gaussianPartialIntegral ν (mapSemilinear F x) =
      (Pi.basisFun ℂ (κ ×ₗ Fin 2)).det (f ∘ Pi.basisFun ℂ (κ ×ₗ Fin 2)) •
        mapSemilinear g (gaussianPartialIntegral ν x) := by
  have hA : IsNilpotent (gaussianForm (Matrix.diagonal fun t ↦ (ν t : ℂ))) :=
    isNilpotent_of_mem_exteriorPower (Pi.basisFun ℂ (κ ×ₗ Fin 2)) two_ne_zero
      (gaussianForm_mem_exteriorPower _)
  have he : mapSemilinear F (map (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) N)
      (IsNilpotent.exp (gaussianForm (Matrix.diagonal fun t ↦ (ν t : ℂ))))) =
      map (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) N')
        (IsNilpotent.exp (gaussianForm (Matrix.diagonal fun t ↦ (ν t : ℂ)))) := by
    rw [mapSemilinear_map_inl hF₁, IsNilpotent.map_exp hA, hf]
  have hc : σ (∏ t, (((ν t)⁻¹ : ℂˣ) : ℂ)) = ∏ t, (((ν t)⁻¹ : ℂˣ) : ℂ) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun t _ ↦ by rw [Units.val_inv_eq_inv_val, map_inv₀, hν]
  rw [gaussianPartialIntegral_apply, gaussianPartialIntegral_apply, ← he, ← map_mul,
    berezinPartial_mapSemilinear _ f g F hF₁ hF₂, mapSemilinear_smul, hc, smul_comm]

/-- **The coefficient conjugation of `I → ℂ` is the change of coefficients along `conj`**:
`mapRingHom conj = mapSemilinear star`. -/
theorem mapRingHom_starRingEnd_eq {I : Type*} :
    (mapRingHom (starRingEnd ℂ) : ExteriorAlgebra ℂ (I → ℂ) →+* ExteriorAlgebra ℂ (I → ℂ)) =
      mapSemilinear (starLinearEquiv ℂ : (I → ℂ) ≃ₗ⋆[ℂ] (I → ℂ)).toLinearMap :=
  congrArg mapSemilinear (LinearMap.ext fun _ ↦ rfl)

/-- **The Gaussian partial integral commutes with the coefficient conjugation at real weights**:
`∫ dμ_ν x̄ = conj (∫ dμ_ν x)` for `ν̄ₜ = νₜ` (`gaussianPartialIntegral_mapSemilinear` at
`f = g = F = star`; `star` fixes the standard generators, so its determinant is one). -/
theorem gaussianPartialIntegral_mapSemilinear_star (ν : κ → ℂˣ) [StarAddMonoid N]
    [StarModule ℂ N] (hν : ∀ t, star (ν t : ℂ) = ν t)
    (x : ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × N)) :
    gaussianPartialIntegral ν (mapSemilinear (starLinearEquiv ℂ :
        ((κ ×ₗ Fin 2 → ℂ) × N) ≃ₗ⋆[ℂ] ((κ ×ₗ Fin 2 → ℂ) × N)).toLinearMap x) =
      mapSemilinear (starLinearEquiv ℂ : N ≃ₗ⋆[ℂ] N).toLinearMap (gaussianPartialIntegral ν x) := by
  have hf : mapSemilinear (starLinearEquiv ℂ : (κ ×ₗ Fin 2 → ℂ) ≃ₗ⋆[ℂ] _).toLinearMap
      (gaussianForm (Matrix.diagonal fun t ↦ (ν t : ℂ))) =
      gaussianForm (Matrix.diagonal fun t ↦ (ν t : ℂ)) := by
    rw [← mapRingHom_starRingEnd_eq, mapRingHom_gaussianForm,
      Matrix.diagonal_map (map_zero _)]
    exact congrArg gaussianForm (congrArg Matrix.diagonal (funext hν))
  have hb : ((starLinearEquiv ℂ : (κ ×ₗ Fin 2 → ℂ) ≃ₗ⋆[ℂ] _).toLinearMap ∘
      Pi.basisFun ℂ (κ ×ₗ Fin 2)) = Pi.basisFun ℂ (κ ×ₗ Fin 2) := by
    funext i j
    simp only [Function.comp_apply, LinearEquiv.coe_coe, starLinearEquiv_apply,
      Pi.basisFun_apply, Pi.star_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [gaussianPartialIntegral_mapSemilinear ν
    (starLinearEquiv ℂ : (κ ×ₗ Fin 2 → ℂ) ≃ₗ⋆[ℂ] _).toLinearMap
    (starLinearEquiv ℂ : N ≃ₗ⋆[ℂ] N).toLinearMap
    (starLinearEquiv ℂ : ((κ ×ₗ Fin 2 → ℂ) × N) ≃ₗ⋆[ℂ] _).toLinearMap
    (fun _ ↦ Prod.ext rfl (star_zero _)) (fun _ ↦ Prod.ext (star_zero _) rfl) hf hν, hb,
    Module.Basis.det_self, one_smul]

end Gaussian

end ExteriorAlgebra

namespace ExteriorAlgebra.WeightedEven

section Star

/-- **An antilinear map of a finite-dimensional complex normed space is continuous** (home:
Mathlib staging, `Topology/Algebra/Module/FiniteDimension`): it is real-linear. -/
theorem continuous_of_starRingEnd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (f : E →ₛₗ[starRingEnd ℂ] E) : Continuous f :=
  LinearMap.continuous_of_finiteDimensional
    ({ toFun := f
       map_add' := f.map_add
       map_smul' := fun r x ↦ by
         rw [RingHom.id_apply, ← Complex.coe_smul, ← Complex.coe_smul, f.map_smulₛₗ,
           Complex.conj_ofReal] } : E →ₗ[ℝ] E)

variable {M I : Type*} [AddCommGroup M] [Module ℂ M] [StarAddMonoid M] [StarModule ℂ M]
  (b : Module.Basis I ℂ M) (w : I → ℝ)

/-- **`star_*` is an involution of the Grassmann algebra.** -/
theorem mapSemilinear_star_mapSemilinear_star (x : ExteriorAlgebra ℂ M) :
    mapSemilinear (starLinearEquiv ℂ : M ≃ₗ⋆[ℂ] M).toLinearMap
      (mapSemilinear (starLinearEquiv ℂ : M ≃ₗ⋆[ℂ] M).toLinearMap x) = x := by
  have h : (mapSemilinear (starLinearEquiv ℂ : M ≃ₗ⋆[ℂ] M).toLinearMap).comp
      (mapSemilinear (starLinearEquiv ℂ : M ≃ₗ⋆[ℂ] M).toLinearMap) = RingHom.id _ := by
    apply ringHom_ext
    · intro r
      simp
    · intro m
      simp
  exact DFunLike.congr_fun h x

variable [Fintype I] [LinearOrder I] [Fact (∀ i, 0 < w i)]

/-- **The coefficient conjugation of the weighted even algebra** (data): `x ↦ star_* x`, the
`mapSemilinear` of `star` on the generators (`mapSemilinear_mem_even`); on a basis of
`star`-fixed generators (the standard bases) it conjugates the coefficients. A continuous
antilinear involution (`continuous_of_starRingEnd`). -/
def starEquiv : WeightedEven b w ≃SL[starRingEnd ℂ] WeightedEven b w :=
  let e : WeightedEven b w ≃ₛₗ[starRingEnd ℂ] WeightedEven b w :=
    { toFun := fun x ↦ ⟨mapSemilinear (starLinearEquiv ℂ : M ≃ₗ⋆[ℂ] M).toLinearMap (val b w x),
        mapSemilinear_mem_even _ (Subtype.property (p := fun y ↦
          y ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ M)) x)⟩
      invFun := fun x ↦ ⟨mapSemilinear (starLinearEquiv ℂ : M ≃ₗ⋆[ℂ] M).toLinearMap (val b w x),
        mapSemilinear_mem_even _ (Subtype.property (p := fun y ↦
          y ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ M)) x)⟩
      map_add' := fun x y ↦ val_injective b w (map_add (mapSemilinear
        (starLinearEquiv ℂ : M ≃ₗ⋆[ℂ] M).toLinearMap) (val b w x) (val b w y))
      map_smul' := fun c x ↦ val_injective b w (mapSemilinear_smul _ c (val b w x))
      left_inv := fun x ↦ val_injective b w (mapSemilinear_star_mapSemilinear_star (val b w x))
      right_inv := fun x ↦ val_injective b w (mapSemilinear_star_mapSemilinear_star (val b w x)) }
  { e with
    continuous_toFun := continuous_of_starRingEnd e.toLinearMap
    continuous_invFun := continuous_of_starRingEnd e.symm.toLinearMap }

theorem val_starEquiv (x : WeightedEven b w) :
    val b w (starEquiv b w x) =
      mapSemilinear (starLinearEquiv ℂ : M ≃ₗ⋆[ℂ] M).toLinearMap (val b w x) :=
  rfl

theorem starEquiv_one : starEquiv b w 1 = 1 :=
  val_injective b w (by rw [val_starEquiv, map_one, map_one])

theorem starEquiv_mul (x y : WeightedEven b w) :
    starEquiv b w (x * y) = starEquiv b w x * starEquiv b w y :=
  val_injective b w (by rw [val_starEquiv, map_mul, map_mul, map_mul, val_starEquiv, val_starEquiv])

omit [StarAddMonoid M] [StarModule ℂ M] in
/-- **The continuous even lift commutes with a homeomorphism of the algebra and of the
parameters** (home: `FluctuationField`, after `val_liftContinuous`; the form of
`val_liftContinuous_comp_map` (ChamberFiniteActivityLatticeSymmetry) for a homeomorphism `Θ` of
the weighted even algebra acting on values by an injective `θ` with `θ 0 = 0`, e.g. the
antilinear `starEquiv ∘ mapAlgEquiv`): if `f' (σ x) = θ (f x)` for every `x`, then
`lift f' (σ x) = θ (lift f x)` in value. -/
theorem val_liftContinuous_comp_homeomorph {X : Type*} [TopologicalSpace X]
    (Θ : WeightedEven b w ≃ₜ WeightedEven b w) {θ : ExteriorAlgebra ℂ M → ExteriorAlgebra ℂ M}
    (hΘ : ∀ x, val b w (Θ x) = θ (val b w x)) (hθ : Function.Injective θ) (hθ0 : θ 0 = 0)
    (σ : X ≃ₜ X) {f f' : X → ExteriorAlgebra ℂ M} (h : ∀ x, f' (σ x) = θ (f x)) (x : X) :
    val b w (liftContinuous b w f' (σ x)) = θ (val b w (liftContinuous b w f x)) := by
  by_cases hf : ∃ G : C(X, WeightedEven b w), ∀ x, val b w (G x) = f x
  · obtain ⟨G, hG⟩ := hf
    have hf' : ∃ G' : C(X, WeightedEven b w), ∀ x, val b w (G' x) = f' x :=
      ⟨⟨fun x ↦ Θ (G (σ.symm x)), Θ.continuous.comp (G.continuous.comp σ.symm.continuous)⟩,
        fun x ↦ by
          change val b w (Θ (G (σ.symm x))) = f' x
          rw [hΘ, hG, ← h, Homeomorph.apply_symm_apply]⟩
    rw [val_liftContinuous_of_exists hf', val_liftContinuous_of_exists ⟨G, hG⟩, h]
  · have hf' : ¬ ∃ G' : C(X, WeightedEven b w), ∀ x, val b w (G' x) = f' x := by
      rintro ⟨G', hG'⟩
      refine hf ⟨⟨fun x ↦ Θ.symm (G' (σ x)),
        Θ.symm.continuous.comp (G'.continuous.comp σ.continuous)⟩, fun x ↦ ?_⟩
      change val b w (Θ.symm (G' (σ x))) = f x
      apply hθ
      rw [← hΘ, Homeomorph.apply_symm_apply, hG', h]
    simp only [liftContinuous, hf, hf', ↓reduceDIte, ContinuousMap.zero_apply, map_zero, hθ0]

end Star

end ExteriorAlgebra.WeightedEven

namespace AbelianGauge

section Reality

open ExteriorAlgebra

variable {κ G L T : Type*} [Fintype κ] [LinearOrder κ] [Fintype G] [LinearOrder G] (w : G → ℝ)
  (wW : ℝ) [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ G))]
  {Ω : L → Type*} [∀ l, TopologicalSpace (Ω l)] (ν : κ → ℂˣ) [Fact (∀ j, 0 < w j)] [Fintype L]
  [∀ l, CompactSpace (Ω l)] [∀ l, MeasurableSpace (Ω l)] [∀ l, BorelSpace (Ω l)]
  [∀ l, SecondCountableTopology (Ω l)] (μ : ∀ l, Measure (Ω l))
  [∀ l, IsProbabilityMeasure (μ l)] {n : ℕ} [Fintype T]

/-- **The reality map passes through the connected logarithm** ([NL1, prop:rgnl-symmetries],
eq:rgnl-reality-symmetry, QED3.tex 31a47c5 l.12271–12275 and l.12286–12299: "integration commutes
with these linear or antilinear changes"; the antilinear form of `map_fluctuationActivity_eq`):
let `h` be a linear automorphism of the fluctuation pairs fixing `∑ₜ νₜ ψ̄ₜ ψₜ` with `det h = 1`
at real weights `ν̄ₜ = νₜ`, `g` one of the old generators and `σ` a measure-preserving
homeomorphism of the box variables. If `star_* (h × g)_* V ζ' t (σ Φ) = V ζ t Φ` for the local
terms with `sup t ⊆ X`, then `𝐊 E^#(X; ζ') = E^#(X; ζ)` for `𝐊 = conj ∘ g_*`: the field Gaussian
integral intertwines `star_* (h × g)_* ∘ σ^*` with `𝐊` (`gaussianPartialIntegral_map_prodMap`,
`gaussianPartialIntegral_mapSemilinear_star`, the Bochner integral commutes with the continuous
antilinear `𝐊`, `ContinuousLinearMap.integral_comp_commSL`), and `fluctuationLogarithm_mapₛₗ`. -/
theorem mapRingHom_map_fluctuationActivity_eq {D : Type*}
    (h : (κ ×ₗ Fin 2 → ℂ) ≃ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (hh : map (h : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _) (gaussianForm (Matrix.diagonal fun t ↦
      (ν t : ℂ))) = gaussianForm (Matrix.diagonal fun t ↦ (ν t : ℂ)))
    (hdet : LinearMap.det (h : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _) = 1) (hν : ∀ t, star (ν t : ℂ) = ν t)
    (g : (G → ℂ) ≃ₗ[ℂ] (G → ℂ)) (σ : (∀ l, Ω l) ≃ₜ (∀ l, Ω l))
    (hσ : MeasurePreserving σ (Measure.pi μ) (Measure.pi μ)) (sup : T → Finset (Fin 3 → ZMod n))
    (V : D → T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod
      (Pi.basisFun ℂ G)).reindex toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (Λ : Finset (Finset (Fin 3 → ZMod n))) (X : Finset (Fin 3 → ZMod n)) {ζ ζ' : D}
    (hV : ∀ t, sup t ⊆ X → ∀ Φ, mapSemilinear (starLinearEquiv ℂ :
        ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ)) ≃ₗ⋆[ℂ] ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ))).toLinearMap
      (map ((h : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap (g : (G → ℂ) →ₗ[ℂ] (G → ℂ)))
        (val _ _ (V ζ' t (σ Φ)))) = val _ _ (V ζ t Φ)) :
    mapRingHom (starRingEnd ℂ) (map (g : (G → ℂ) →ₗ[ℂ] (G → ℂ))
        (fluctuationActivity (Pi.basisFun ℂ G) w wW ν μ sup V Λ X ζ')) =
      fluctuationActivity (Pi.basisFun ℂ G) w wW ν μ sup V Λ X ζ := by
  let Φ : WeightedEven (Pi.basisFun ℂ G) w ≃SL[starRingEnd ℂ] WeightedEven (Pi.basisFun ℂ G) w :=
    (mapAlgEquiv (Pi.basisFun ℂ G) w g).toContinuousLinearEquiv.trans
      (starEquiv (Pi.basisFun ℂ G) w)
  let P := mapAlgEquiv (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod (Pi.basisFun ℂ G)).reindex toLex)
    (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)) (h.prodCongr g)
  let K := starEquiv (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod (Pi.basisFun ℂ G)).reindex toLex)
    (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))
  have hΦ : ∀ x, val _ w (Φ x) =
      mapRingHom (starRingEnd ℂ) (map (g : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (val _ w x)) := fun x ↦ by
    rw [mapRingHom_starRingEnd_eq]
    rfl
  have hmul : ∀ x y, Φ (x * y) = Φ x * Φ y := fun x y ↦
    val_injective _ w (by rw [hΦ, map_mul, map_mul, map_mul, map_mul, hΦ, hΦ])
  have hone : Φ 1 = 1 := val_injective _ w (by rw [hΦ, map_one, map_one, map_one])
  let Ψ : C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod
      (Pi.basisFun ℂ G)).reindex toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) →+*
      C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod
        (Pi.basisFun ℂ G)).reindex toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) :=
    { toFun := fun F ↦ ⟨fun x ↦ K (P (F (σ x))),
        K.continuous.comp (P.continuous.comp (F.continuous.comp σ.continuous))⟩
      map_one' := ContinuousMap.ext fun _ ↦ by
        change K (P 1) = 1
        rw [map_one, starEquiv_one]
      map_mul' := fun F F' ↦ ContinuousMap.ext fun x ↦ by
        change K (P (F (σ x) * F' (σ x))) = K (P (F (σ x))) * K (P (F' (σ x)))
        rw [map_mul, starEquiv_mul]
      map_zero' := ContinuousMap.ext fun _ ↦ by
        change K (P 0) = 0
        rw [map_zero, map_zero]
      map_add' := fun F F' ↦ ContinuousMap.ext fun x ↦ by
        change K (P (F (σ x) + F' (σ x))) = K (P (F (σ x))) + K (P (F' (σ x)))
        rw [map_add, map_add] }
  have hΨ : Continuous Ψ :=
    (ContinuousMap.continuous_postcomp ⟨fun y ↦ K (P y), K.continuous.comp P.continuous⟩).comp
      (ContinuousMap.continuous_precomp ⟨σ, σ.continuous⟩)
  have hpt : ∀ y, gaussianIntegral (Pi.basisFun ℂ G) w wW ν (K (P y)) =
      Φ (gaussianIntegral (Pi.basisFun ℂ G) w wW ν y) := fun y ↦ by
    refine val_injective _ w ?_
    rw [val_gaussianIntegral, hΦ, val_gaussianIntegral]
    change gaussianPartialIntegral ν (mapSemilinear (starLinearEquiv ℂ :
        ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ)) ≃ₗ⋆[ℂ] ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ))).toLinearMap
      (map ((h : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap (g : (G → ℂ) →ₗ[ℂ] (G → ℂ)))
        (val _ _ y))) = _
    rw [gaussianPartialIntegral_mapSemilinear_star ν hν,
      gaussianPartialIntegral_map_prodMap ν _ hh, hdet, one_smul, mapRingHom_starRingEnd_eq]
  have hint : ∀ F, fieldGaussianIntegral (Pi.basisFun ℂ G) w wW ν μ (Ψ F) =
      Φ (fieldGaussianIntegral (Pi.basisFun ℂ G) w wW ν μ F) := fun F ↦ by
    rw [fieldGaussianIntegral_apply, fieldGaussianIntegral_apply]
    change ∫ x, gaussianIntegral (Pi.basisFun ℂ G) w wW ν (K (P (F (σ x)))) ∂(Measure.pi μ) = _
    simp only [hpt]
    refine (ContinuousLinearMap.integral_comp_commSL (by simp)
      (Φ : WeightedEven (Pi.basisFun ℂ G) w →SL[starRingEnd ℂ] WeightedEven (Pi.basisFun ℂ G) w)
      (integrable_gaussianIntegral_comp (Pi.basisFun ℂ G) w wW ν μ
        (F.comp ⟨σ, σ.continuous⟩))).trans ?_
    exact congrArg Φ (hσ.integral_comp σ.measurableEmbedding
      fun y ↦ gaussianIntegral (Pi.basisFun ℂ G) w wW ν (F y))
  rw [fluctuationActivity, fluctuationActivity, ← hΦ,
    ← fluctuationLogarithm_mapₛₗ (Pi.basisFun ℂ G) w wW ν μ Φ hmul hone Ψ hΨ hint sup (V ζ') Λ X]
  exact congrArg _ (fluctuationLogarithm_congr (Pi.basisFun ℂ G) w wW ν μ Λ X fun t ht ↦
    ContinuousMap.ext fun x ↦ val_injective _ _ (hV t ht x))

/-- **Reduction of eq:rgnl-reality-symmetry for `E^#`** ([NL1, prop:rgnl-symmetries], QED3.tex
31a47c5 l.12271–12275) to the reality of the local terms under a linear substitution of the
fluctuation pairs followed by the coefficient conjugation (the source's route, l.12293–12299,
`𝐊` with `U = ϰ`): under the hypotheses of `mapRingHom_map_fluctuationActivity_eq`, if
`star_* (h × ϰ)_* V (-ζ̄) t (σ Φ) = V ζ t Φ` on `dom`, then `E^#` is real for
`𝐊 = conj ∘ map ϰ` on `dom` (`Extraction.IsRealFamily`). The instance at NLM1's local terms
(`V = F`, `chamberFluctuationLogarithm`) is `isRealFamily_chamberFluctuationLogarithm`
(ChamberFluctuationLogarithmReality). -/
theorem isRealFamily_fluctuationActivity {D : Type*} [AddCommGroup D] [StarAddMonoid D]
    (h : (κ ×ₗ Fin 2 → ℂ) ≃ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (hh : map (h : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _) (gaussianForm (Matrix.diagonal fun t ↦
      (ν t : ℂ))) = gaussianForm (Matrix.diagonal fun t ↦ (ν t : ℂ)))
    (hdet : LinearMap.det (h : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _) = 1) (hν : ∀ t, star (ν t : ℂ) = ν t)
    (kr : (G → ℂ) ≃ₗ[ℂ] (G → ℂ)) (σ : (∀ l, Ω l) ≃ₜ (∀ l, Ω l))
    (hσ : MeasurePreserving σ (Measure.pi μ) (Measure.pi μ)) (sup : T → Finset (Fin 3 → ZMod n))
    (V : D → T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod
      (Pi.basisFun ℂ G)).reindex toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (Λ : Finset (Finset (Fin 3 → ZMod n))) {dom : Set D}
    (hV : ∀ ζ ∈ dom, ∀ t Φ, mapSemilinear (starLinearEquiv ℂ :
        ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ)) ≃ₗ⋆[ℂ] ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ))).toLinearMap
      (map ((h : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap (kr : (G → ℂ) →ₗ[ℂ] (G → ℂ)))
        (val _ _ (V (-star ζ) t (σ Φ)))) = val _ _ (V ζ t Φ)) :
    Extraction.IsRealFamily (kr : (G → ℂ) →ₗ[ℂ] (G → ℂ)) dom
      (fluctuationActivity (Pi.basisFun ℂ G) w wW ν μ sup V Λ) :=
  fun X ζ hζ ↦ mapRingHom_map_fluctuationActivity_eq w wW ν μ h hh hdet hν kr σ hσ sup V Λ X
    fun t _ Φ ↦ hV ζ hζ t Φ

/-- **Reality of `E^#` at lifted local terms** (the form of NLM1's `E_k^#`,
`chamberFluctuationLogarithm`: the local terms are continuous lifts of `F(ζ; t, ·)`): under the
hypotheses of `isRealFamily_fluctuationActivity`, if
`star_* (h × ϰ)_* F(-ζ̄; t, σ Φ) = F(ζ; t, Φ)` on `dom`, then `E^#` of the lifts is real for
`𝐊 = conj ∘ map ϰ` on `dom` (`WeightedEven.val_liftContinuous_comp_homeomorph` at
`Θ = starEquiv ∘ mapAlgEquiv (h × ϰ)`, the parameters moved by `σ⁻¹`). -/
theorem isRealFamily_fluctuationActivity_liftContinuous {D : Type*} [AddCommGroup D]
    [StarAddMonoid D] (h : (κ ×ₗ Fin 2 → ℂ) ≃ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (hh : map (h : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _) (gaussianForm (Matrix.diagonal fun t ↦
      (ν t : ℂ))) = gaussianForm (Matrix.diagonal fun t ↦ (ν t : ℂ)))
    (hdet : LinearMap.det (h : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _) = 1) (hν : ∀ t, star (ν t : ℂ) = ν t)
    (kr : (G → ℂ) ≃ₗ[ℂ] (G → ℂ)) (σ : (∀ l, Ω l) ≃ₜ (∀ l, Ω l))
    (hσ : MeasurePreserving σ (Measure.pi μ) (Measure.pi μ)) (sup : T → Finset (Fin 3 → ZMod n))
    (dom : Set D) (F : D → T → (∀ l, Ω l) → ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ)))
    (hF : ∀ ζ ∈ dom, ∀ t Φ, mapSemilinear (starLinearEquiv ℂ :
        ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ)) ≃ₗ⋆[ℂ] ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ))).toLinearMap
      (map ((h : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap (kr : (G → ℂ) →ₗ[ℂ] (G → ℂ)))
        (F (-star ζ) t (σ Φ))) = F ζ t Φ)
    (Λ : Finset (Finset (Fin 3 → ZMod n))) :
    Extraction.IsRealFamily (kr : (G → ℂ) →ₗ[ℂ] (G → ℂ)) dom
      (fluctuationActivity (Pi.basisFun ℂ G) w wW ν μ sup
        (fun ζ t ↦ liftContinuous _ _ (F ζ t)) Λ) := by
  let P := mapAlgEquiv (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod (Pi.basisFun ℂ G)).reindex toLex)
    (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)) (h.prodCongr kr)
  let K := starEquiv (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod (Pi.basisFun ℂ G)).reindex toLex)
    (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))
  let θ : ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ)) →
      ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ)) := fun x ↦
    mapSemilinear (starLinearEquiv ℂ :
        ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ)) ≃ₗ⋆[ℂ] ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ))).toLinearMap
      (map ((h : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap (kr : (G → ℂ) →ₗ[ℂ] (G → ℂ))) x)
  have hinj : Function.Injective θ := by
    intro x y hxy
    have h1 := congrArg (mapSemilinear (starLinearEquiv ℂ :
        ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ)) ≃ₗ⋆[ℂ] ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ))).toLinearMap) hxy
    simp only [θ, mapSemilinear_star_mapSemilinear_star] at h1
    have h2 := congrArg (ExteriorAlgebra.map
      ((h.symm : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ)).prodMap
        (kr.symm : (G → ℂ) →ₗ[ℂ] (G → ℂ)))) h1
    have hc : ((h.symm : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ)).prodMap
        (kr.symm : (G → ℂ) →ₗ[ℂ] (G → ℂ))) ∘ₗ ((h : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap
          (kr : (G → ℂ) →ₗ[ℂ] (G → ℂ))) = LinearMap.id :=
      LinearMap.ext fun v ↦ by simp
    rwa [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ← AlgHom.comp_apply,
      ExteriorAlgebra.map_comp_map, hc, ExteriorAlgebra.map_id, AlgHom.id_apply,
      AlgHom.id_apply] at h2
  refine isRealFamily_fluctuationActivity w wW ν μ h hh hdet hν kr σ hσ sup _ Λ fun ζ hζ t Φ ↦ ?_
  have key := val_liftContinuous_comp_homeomorph _ _
    (P.toContinuousLinearEquiv.trans K).toHomeomorph (θ := θ) (fun _ ↦ rfl) hinj
    (by simp only [θ, map_zero]) σ.symm
    (f := F (-star ζ) t) (f' := F ζ t) (fun x ↦ by
      rw [← hF ζ hζ t (σ.symm x), Homeomorph.apply_symm_apply]) (σ Φ)
  rw [Homeomorph.symm_apply_apply] at key
  exact key.symm

/-- **Reality of `E^#` for a contragredient fermion substitution** (the source's `U = ϰ`:
`W ↦ U W`, `W̄ ↦ (U⁻¹)ᵀ W̄`, QED3.tex 31a47c5 l.12293–12299;
`isRealFamily_fluctuationActivity_liftContinuous` at `h = pairMap P Q` with `Q Pᵀ = 1` and the
unit fluctuation covariance of NLM1's `μ_I`: `map_pairMap_gaussianForm_one_of_mul_transpose`,
`det_pairMap_of_mul_transpose`; the weights `1` are real). -/
theorem isRealFamily_fluctuationActivity_liftContinuous_pairMap {D : Type*} [AddCommGroup D]
    [StarAddMonoid D] (P Q : Matrix κ κ ℂ) (hPQ : Q * P.transpose = 1)
    (kr : (G → ℂ) ≃ₗ[ℂ] (G → ℂ)) (σ : (∀ l, Ω l) ≃ₜ (∀ l, Ω l))
    (hσ : MeasurePreserving σ (Measure.pi μ) (Measure.pi μ)) (sup : T → Finset (Fin 3 → ZMod n))
    (dom : Set D) (F : D → T → (∀ l, Ω l) → ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ)))
    (hF : ∀ ζ ∈ dom, ∀ t Φ, mapSemilinear (starLinearEquiv ℂ :
        ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ)) ≃ₗ⋆[ℂ] ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ))).toLinearMap
      (map ((pairMap P Q).prodMap (kr : (G → ℂ) →ₗ[ℂ] (G → ℂ))) (F (-star ζ) t (σ Φ))) =
        F ζ t Φ)
    (Λ : Finset (Finset (Fin 3 → ZMod n))) :
    Extraction.IsRealFamily (kr : (G → ℂ) →ₗ[ℂ] (G → ℂ)) dom
      (fluctuationActivity (Pi.basisFun ℂ G) w wW (fun _ ↦ 1) μ sup
        (fun ζ t ↦ liftContinuous _ _ (F ζ t)) Λ) := by
  have hdet : LinearMap.det (pairMap P Q) = 1 := det_pairMap_of_mul_transpose hPQ
  have hh : map (pairMap P Q) (gaussianForm (Matrix.diagonal fun t : κ ↦
      (((fun _ ↦ (1 : ℂˣ)) : κ → ℂˣ) t : ℂ))) =
      gaussianForm (Matrix.diagonal fun t : κ ↦ (((fun _ ↦ (1 : ℂˣ)) : κ → ℂˣ) t : ℂ)) := by
    have h1 : (Matrix.diagonal fun t : κ ↦ (((fun _ ↦ (1 : ℂˣ)) : κ → ℂˣ) t : ℂ)) = 1 := by
      simp only [Units.val_one]
      exact Matrix.diagonal_one
    rw [h1]
    exact map_pairMap_gaussianForm_one_of_mul_transpose hPQ
  exact isRealFamily_fluctuationActivity_liftContinuous w wW (fun _ ↦ 1) μ
    ((pairMap P Q).equivOfDetNeZero (by rw [hdet]; exact one_ne_zero)) hh hdet
    (fun _ ↦ by simp) kr σ hσ sup dom F hF Λ

end Reality

end AbelianGauge
