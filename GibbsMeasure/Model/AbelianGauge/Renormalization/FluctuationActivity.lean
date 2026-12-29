/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationSymmetry
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ActivityCharge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ActivityGauge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StepMap
public import GibbsMeasure.Model.ChamberDirac.SymmetrizedDeterminant
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedEvenMap

/-!
# The connected logarithm and the determinant shift as activity families

The step map of [NL1, Theorem A] (`AbelianGauge.Extraction.stepActivity`) takes two activity
families besides `(R𝓔)^nat`: the connected logarithm `E^#(X; 𝒜, 𝒞)` of the fluctuation integral
and the scalar determinant shift `δE^det(X; 𝒜, 𝒞) = E^d(X, 𝒜 + 𝒞) - E^d(X, 𝒞)`. This file states
them as families of the connection pair and transfers the activity requirements of [RN1, §2.2]
(charge conjugation `IsChargeConjugate`, local real-gauge covariance `IsGaugeCovariant`).

**The connected-logarithm activity.**
* `fluctuationLogarithm_congr` (locality): `E^#(X)` depends only on the local terms `V t` with
  `sup t ⊆ X` (`SimpleGraph.localClusterSum_congr`, `SimpleGraph.mayerActivity_congr`).
* `fluctuationActivity`: `E^#(X; ζ) = fluctuationLogarithm (V ζ) X`, read in the exterior algebra,
  for local terms `V ζ` depending on the connection pair `ζ`; `fluctuationActivity_mem_even`.
  NLM1's `E_k^#(m, 𝓔)` is the value at `V ζ = F(ζ)`, the localized fluctuation activity
  `chamberFiniteActivity` as a continuous function of the box variables:
  `chamberFluctuationLogarithm` (`Renormalization/FluctuationField`).
* `ExteriorAlgebra.gaussianPartialIntegral_map_prodMap`: a substitution `h` of the integration
  pairs fixing the Gaussian form passes through the Gaussian partial integral with the factor
  `det h`; `map_fluctuationActivity_eq`: hence `g_* E^#(X; ζ') = E^#(X; ζ)` when `det h = 1`, `σ`
  is a measure-preserving homeomorphism of the box variables and
  `(h × g)_* V ζ' t ∘ σ = V ζ t` for the local terms in `X` (the field Gaussian integral
  intertwines `(h × g)_* ∘ σ^*` with `g_*`).
* `isChargeConjugate_fluctuationActivity`, `isGaugeCovariant_fluctuationActivity`: reductions of
  the charge conjugation and the local real-gauge covariance of `E^#` in [NL1, Proposition 7.1]
  to the covariance of the local terms (`hV`) under such a substitution. The gauge instance at
  `V = F` is owed (AUDIT-2 M3: NLM1 §7's substitutions `h`, `σ`, and the symmetries of the
  weakened rows). For charge conjugation the source does not use this route (no substitution of
  the integration generators intertwines the two fluctuation fields, QED3.tex:12405–12408 at
  31a47c5); its route is `isChargeConjugate_fluctuationActivity_of_integral_exp_sum`
  (FluctuationCharge).
* `Extraction.gaugeSubstEquiv`: the gauge substitution `G_λ` as a linear automorphism, with
  inverse `G_{-λ}`.

**The determinant shift.**
* `isChargeConjugate_determinantShift`: `δE^det` is charge conjugate when `E^d(X, ·)` is even;
  `isChargeConjugate_determinantShift_symmetrizedTerm`: this holds for every family of
  symmetrized terms `E^d(X, ·) = symmetrizedTerm (Ẽ X)` (FBM1's `E^d`, `symmetrizedTerm_neg`).
* `isGaugeCovariant_determinantShift`: `δE^det` is gauge covariant when `E^d(X, ·)` is invariant
  under the real gauges of the bonds `near X`; `symmetrizedTerm_eq_of_gauge` passes that
  invariance from `Ẽ` to its symmetrized term. FBM1's `Ẽ = ChamberDirac.localDeterminantC` is
  invariant under the real gauges of all links (the gauge identity of FBM1 Proposition 6.1,
  `ChamberDirac.localDeterminantC_gauge`, `ChamberDirac.symmetrizedTerm_localDeterminantC_gauge`);
  the local form (local read bonds) is `isGaugeCovariant_determinantShift_localDeterminantC`, from
  the locality `ChamberDirac.localDeterminantC_congr` (W111, carrier batch 48).

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex` of the paper host), §2 (Theorem A,
  `δE^det`), §7 (Proposition 7.1 `prop:rgnl-symmetries`).
* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex`), §2.2.
* FBM1: *Chamber fermion locality and local integration*, Proposition 6.1.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory SimpleGraph ExteriorAlgebra ExteriorAlgebra.WeightedEven
  LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge.Extraction

variable {G S : Type*}

/-- **The gauge substitution as a linear automorphism**: `G_λ`, with inverse `G_{-λ}`. -/
def gaugeSubstEquiv (q : ℝ) (sgn : G → ℤˣ) (site : G → S) (Λ : S → ℝ) :
    (G → ℂ) ≃ₗ[ℂ] (G → ℂ) :=
  LinearEquiv.ofLinearMap (gaugeSubst q sgn site Λ) (gaugeSubst q sgn site (-Λ))
    (LinearMap.ext fun v ↦ funext fun g ↦ by
      simp only [gaugeSubst, monomialSubst, gaugePhase, LinearMap.coe_comp, LinearMap.coe_mk,
        AddHom.coe_mk, Function.comp_apply, Equiv.refl_symm, Equiv.refl_apply, Pi.neg_apply,
        LinearMap.id_apply, ← mul_assoc, ← Complex.exp_add]
      push_cast
      ring_nf
      rw [Complex.exp_zero, one_mul])
    (LinearMap.ext fun v ↦ funext fun g ↦ by
      simp only [gaugeSubst, monomialSubst, gaugePhase, LinearMap.coe_comp, LinearMap.coe_mk,
        AddHom.coe_mk, Function.comp_apply, Equiv.refl_symm, Equiv.refl_apply, Pi.neg_apply,
        LinearMap.id_apply, ← mul_assoc, ← Complex.exp_add]
      push_cast
      ring_nf
      rw [Complex.exp_zero, one_mul])

theorem coe_gaugeSubstEquiv (q : ℝ) (sgn : G → ℤˣ) (site : G → S) (Λ : S → ℝ) :
    (gaugeSubstEquiv q sgn site Λ : (G → ℂ) →ₗ[ℂ] (G → ℂ)) = gaugeSubst q sgn site Λ :=
  rfl

end AbelianGauge.Extraction

namespace ExteriorAlgebra

variable {κ N N' : Type*} [Fintype κ] [LinearOrder κ] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup N'] [Module ℂ N']

/-- **Substitution of the integration generators fixing the Gaussian form**: if a linear map `h`
of the pairs fixes `∑ₜ νₜ ψ̄ₜ ψₜ`, then for a linear map `f` of the external generators,
`∫ dμ_ν (h × f)_* x = det h • f_* ∫ dμ_ν x` (`berezinPartial_map_prodMap`,
`map_gaussianPartialIntegral`). -/
theorem gaussianPartialIntegral_map_prodMap (ν : κ → ℂˣ)
    (h : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (hh : map h (gaussianForm (Matrix.diagonal fun t ↦ (ν t : ℂ))) =
      gaussianForm (Matrix.diagonal fun t ↦ (ν t : ℂ)))
    (f : N →ₗ[ℂ] N') (x : ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × N)) :
    gaussianPartialIntegral ν (map (h.prodMap f) x) =
      LinearMap.det h • map f (gaussianPartialIntegral ν x) := by
  have hA : IsNilpotent (gaussianForm (Matrix.diagonal fun t ↦ (ν t : ℂ))) :=
    isNilpotent_of_mem_exteriorPower (Pi.basisFun ℂ (κ ×ₗ Fin 2)) two_ne_zero
      (gaussianForm_mem_exteriorPower _)
  have hl : h.prodMap (LinearMap.id : N' →ₗ[ℂ] N') ∘ₗ LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) N' =
      LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) N' ∘ₗ h := LinearMap.ext fun _ ↦ by simp
  have hm : map (h.prodMap (LinearMap.id : N' →ₗ[ℂ] N')) (map (LinearMap.inl ℂ
      (κ ×ₗ Fin 2 → ℂ) N') (IsNilpotent.exp (gaussianForm (Matrix.diagonal fun t ↦
        (ν t : ℂ))))) = map (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) N')
      (IsNilpotent.exp (gaussianForm (Matrix.diagonal fun t ↦ (ν t : ℂ)))) := by
    rw [← AlgHom.comp_apply, map_comp_map, hl, ← map_comp_map, AlgHom.comp_apply,
      IsNilpotent.map_exp hA, hh]
  have hsplit : h.prodMap f = h.prodMap (LinearMap.id : N' →ₗ[ℂ] N') ∘ₗ
      (LinearMap.id : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap f := LinearMap.ext fun _ ↦ rfl
  rw [map_gaussianPartialIntegral, hsplit, ← map_comp_map, AlgHom.comp_apply,
    gaussianPartialIntegral_apply, gaussianPartialIntegral_apply, ← hm, ← map_mul,
    berezinPartial_map_prodMap, Module.Basis.det_comp, Module.Basis.det_self, mul_one, smul_comm,
    hm]

end ExteriorAlgebra

namespace AbelianGauge

/-! ### The connected logarithm as an activity family -/

section Logarithm

variable {κ N J L T : Type*} [Fintype κ] [LinearOrder κ] [AddCommGroup N] [Module ℂ N]
  [Fintype J] [LinearOrder J] (b₂ : Module.Basis J ℂ N) (w : J → ℝ) (wW : ℝ)
  [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ J))]
  {Ω : L → Type*} [∀ l, TopologicalSpace (Ω l)] (ν : κ → ℂˣ) [Fact (∀ j, 0 < w j)] [Fintype L]
  [∀ l, CompactSpace (Ω l)] [∀ l, MeasurableSpace (Ω l)] [∀ l, BorelSpace (Ω l)]
  [∀ l, SecondCountableTopology (Ω l)] (μ : ∀ l, Measure (Ω l))
  [∀ l, IsProbabilityMeasure (μ l)] {n : ℕ} [Fintype T]

/-- **Locality of the connected logarithm** ([NL1, eq:rgnl-log-activity]): `E^#(X)` depends only
on the local terms `V t` supported in `X`. -/
theorem fluctuationLogarithm_congr {sup : T → Finset (Fin 3 → ZMod n)}
    {V V' : T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)))}
    (Λ : Finset (Finset (Fin 3 → ZMod n))) (X : Finset (Fin 3 → ZMod n))
    (h : ∀ t, sup t ⊆ X → V t = V' t) :
    fluctuationLogarithm b₂ w wW ν μ sup V Λ X = fluctuationLogarithm b₂ w wW ν μ sup V' Λ X := by
  unfold fluctuationLogarithm
  refine localClusterSum_congr _ _ X fun Y _ hY ↦ ?_
  rw [mayerActivity_congr _ _ Y fun t ht ↦ by rw [h t (ht.trans hY)]]

/-- **The connected-logarithm activity** `E^#(X; ζ)` ([NL1, eq:rgnl-log-activity] and §7): the
connected logarithm of the fluctuation integral at the local terms `V ζ` of the connection pair
`ζ`, read in the exterior algebra. NLM1's `E_k^#(m, 𝓔)` is its value at the localized fluctuation
activity `F`, `chamberFluctuationLogarithm` (`Renormalization/FluctuationField`). -/
def fluctuationActivity {D : Type*} (sup : T → Finset (Fin 3 → ZMod n))
    (V : D → T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex
      toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (Λ : Finset (Finset (Fin 3 → ZMod n))) (X : Finset (Fin 3 → ZMod n)) (ζ : D) :
    ExteriorAlgebra ℂ N :=
  val b₂ w (fluctuationLogarithm b₂ w wW ν μ sup (V ζ) Λ X)

/-- **The connected-logarithm activity is even.** -/
theorem fluctuationActivity_mem_even {D : Type*} (sup : T → Finset (Fin 3 → ZMod n))
    (V : D → T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex
      toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (Λ : Finset (Finset (Fin 3 → ZMod n))) (X : Finset (Fin 3 → ZMod n)) (ζ : D) :
    fluctuationActivity b₂ w wW ν μ sup V Λ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ N) :=
  SetLike.coe_mem (fluctuationLogarithm b₂ w wW ν μ sup (V ζ) Λ X :
    CliffordAlgebra.even (0 : QuadraticForm ℂ N))

/-- **Covariance of the connected-logarithm activity under a substitution of all generators**:
let `h` be a linear automorphism of the fluctuation pairs fixing the Gaussian form
`∑ₜ νₜ ψ̄ₜ ψₜ` with `det h = 1`, `g` one of the old generators, and `σ` a measure-preserving
homeomorphism of the box variables. If `(h × g)_* V ζ' t (σ Φ) = V ζ t Φ` for the local terms
with `sup t ⊆ X`, then `g_* E^#(X; ζ') = E^#(X; ζ)`. The field Gaussian integral intertwines
`(h × g)_* ∘ σ^*` with `g_*` (`gaussianPartialIntegral_map_prodMap`, the box integral commutes
with the continuous linear automorphism `g_*` and is `σ`-invariant). -/
theorem map_fluctuationActivity_eq {D : Type*} (h : (κ ×ₗ Fin 2 → ℂ) ≃ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (hh : map (h : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _) (gaussianForm (Matrix.diagonal fun t ↦
      (ν t : ℂ))) = gaussianForm (Matrix.diagonal fun t ↦ (ν t : ℂ)))
    (hdet : LinearMap.det (h : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _) = 1) (g : N ≃ₗ[ℂ] N)
    (σ : (∀ l, Ω l) ≃ₜ (∀ l, Ω l)) (hσ : MeasurePreserving σ (Measure.pi μ) (Measure.pi μ))
    (sup : T → Finset (Fin 3 → ZMod n))
    (V : D → T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex
      toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (Λ : Finset (Finset (Fin 3 → ZMod n))) (X : Finset (Fin 3 → ZMod n)) {ζ ζ' : D}
    (hV : ∀ t, sup t ⊆ X → ∀ Φ, map ((h : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap (g : N →ₗ[ℂ] N))
      (val _ _ (V ζ' t (σ Φ))) = val _ _ (V ζ t Φ)) :
    map (g : N →ₗ[ℂ] N) (fluctuationActivity b₂ w wW ν μ sup V Λ X ζ') =
      fluctuationActivity b₂ w wW ν μ sup V Λ X ζ := by
  let P := mapAlgEquiv (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
    (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)) (h.prodCongr g)
  let Ψ := ((P.toAlgEquiv.toAlgHom).compLeftContinuous ℂ (α := ∀ l, Ω l) P.continuous).comp
    (ContinuousMap.compRightAlgHom ℂ _ (σ : C(∀ l, Ω l, ∀ l, Ω l)))
  have hP : ∀ x, val _ _ (P x) = map ((h : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap
      (g : N →ₗ[ℂ] N)) (val _ _ x) := fun x ↦ rfl
  have hΨ : Continuous Ψ := (ContinuousMap.continuous_postcomp _).comp
    (ContinuousMap.compRightAlgHom_continuous ℂ _ _)
  have hint : ∀ G, fieldGaussianIntegral b₂ w wW ν μ (Ψ G) =
      mapAlgEquiv b₂ w g (fieldGaussianIntegral b₂ w wW ν μ G) := by
    intro G
    rw [fieldGaussianIntegral_apply, fieldGaussianIntegral_apply,
      ← ContinuousAlgEquiv.toContinuousLinearEquiv_apply,
      ← ContinuousLinearEquiv.integral_comp_comm]
    refine Eq.trans ?_ (hσ.integral_comp σ.measurableEmbedding _)
    congr 1
    funext Φ
    refine val_injective b₂ w ?_
    rw [ContinuousAlgEquiv.toContinuousLinearEquiv_apply, val_mapAlgEquiv, val_gaussianIntegral,
      val_gaussianIntegral]
    change gaussianPartialIntegral ν (val _ _ (P (G (σ Φ)))) = _
    rw [hP, gaussianPartialIntegral_map_prodMap ν _ hh, hdet, one_smul]
  rw [fluctuationActivity, fluctuationActivity, ← val_mapAlgEquiv b₂ w g,
    ← fluctuationLogarithm_map b₂ w wW ν μ _ Ψ hΨ hint sup (V ζ') Λ X]
  exact congrArg _ (fluctuationLogarithm_congr b₂ w wW ν μ Λ X fun t ht ↦
    ContinuousMap.ext fun Φ ↦ val_injective _ _ ((hP _).trans (hV t ht Φ)))

end Logarithm

section Symmetry

variable {κ G L T : Type*} [Fintype κ] [LinearOrder κ] [Fintype G] [LinearOrder G] (w : G → ℝ)
  (wW : ℝ) [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ G))]
  {Ω : L → Type*} [∀ l, TopologicalSpace (Ω l)] (ν : κ → ℂˣ) [Fact (∀ j, 0 < w j)] [Fintype L]
  [∀ l, CompactSpace (Ω l)] [∀ l, MeasurableSpace (Ω l)] [∀ l, BorelSpace (Ω l)]
  [∀ l, SecondCountableTopology (Ω l)] (μ : ∀ l, Measure (Ω l))
  [∀ l, IsProbabilityMeasure (μ l)] {n : ℕ} [Fintype T]

/-- **Reduction of the charge conjugation of `E^#`** ([NL1, prop:rgnl-symmetries]) to the
covariance of the local terms under a substitution of all generators: let `h` be a linear
automorphism of the fluctuation pairs fixing `∑ₜ νₜ ψ̄ₜ ψₜ` with `det h = 1` and `σ` a
measure-preserving homeomorphism of the box variables. If `(h × cg)_* V (-ζ) t (σ Φ) = V ζ t Φ`
on `dom`, then `Cg E^#(X; -ζ) = E^#(X; ζ)` on `dom` (`map_fluctuationActivity_eq`: the field
Gaussian integral intertwines the substitution with `Cg = map cg`). This is not the source's
route at `V = F`: the unbarred and barred fluctuation fields use different factors and no such
`h` is available (QED3.tex:12405–12408 at 31a47c5); the source compares Wick covariances,
`isChargeConjugate_fluctuationActivity_of_integral_exp_sum` (FluctuationCharge). -/
theorem isChargeConjugate_fluctuationActivity {D : Type*} [AddCommGroup D]
    (h : (κ ×ₗ Fin 2 → ℂ) ≃ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (hh : map (h : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _) (gaussianForm (Matrix.diagonal fun t ↦
      (ν t : ℂ))) = gaussianForm (Matrix.diagonal fun t ↦ (ν t : ℂ)))
    (hdet : LinearMap.det (h : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _) = 1)
    (cg : (G → ℂ) ≃ₗ[ℂ] (G → ℂ)) (σ : (∀ l, Ω l) ≃ₜ (∀ l, Ω l))
    (hσ : MeasurePreserving σ (Measure.pi μ) (Measure.pi μ))
    (sup : T → Finset (Fin 3 → ZMod n))
    (V : D → T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod
      (Pi.basisFun ℂ G)).reindex toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (Λ : Finset (Finset (Fin 3 → ZMod n))) {dom : Set D}
    (hV : ∀ ζ ∈ dom, ∀ t Φ, map ((h : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap
      (cg : (G → ℂ) →ₗ[ℂ] (G → ℂ))) (val _ _ (V (-ζ) t (σ Φ))) = val _ _ (V ζ t Φ)) :
    Extraction.IsChargeConjugate (cg : (G → ℂ) →ₗ[ℂ] (G → ℂ)) dom
      (fluctuationActivity (Pi.basisFun ℂ G) w wW ν μ sup V Λ) :=
  fun X ζ hζ ↦ map_fluctuationActivity_eq _ w wW ν μ h hh hdet cg σ hσ sup V Λ X
    fun t _ Φ ↦ hV ζ hζ t Φ

/-- **Reduction of the local real-gauge covariance of `E^#`** ([NL1, prop:rgnl-symmetries]) to
the covariance of the local terms under a substitution of all generators: for every real gauge
`λ`, let `h_λ` be a linear automorphism of the fluctuation pairs fixing `∑ₜ νₜ ψ̄ₜ ψₜ` with
`det h_λ = 1` and `σ_λ` a measure-preserving homeomorphism of the box variables. If the local
terms are covariant, `(h_{λ+λ'} × G_{λ+λ'})_* V p₁ t (σ_{λ+λ'} Φ) = V p t Φ` when
`p₁ = (p.1 - ∇λ, p.2 - ∇λ')` on the bonds `near (sup t)`, then `E^#` is gauge covariant for a
monotone `near` (`map_fluctuationActivity_eq` at `g = G_{λ+λ'}`). The instance at `V = F` is
owed (AUDIT-2 M3). -/
theorem isGaugeCovariant_fluctuationActivity {S ι : Type*} [AddCommGroup S] (e : ι → S) (q : ℝ)
    (sgn : G → ℤˣ) (site : G → S) {near : Finset (Fin 3 → ZMod n) → Set (LatticeLink S ι)}
    (hnear : ∀ Y X, Y ⊆ X → near Y ⊆ near X)
    (dom : Set ((LatticeLink S ι → ℂ) × (LatticeLink S ι → ℂ)))
    (h : (S → ℝ) → (κ ×ₗ Fin 2 → ℂ) ≃ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (hh : ∀ lam, map (h lam : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _) (gaussianForm (Matrix.diagonal fun t ↦
      (ν t : ℂ))) = gaussianForm (Matrix.diagonal fun t ↦ (ν t : ℂ)))
    (hdet : ∀ lam, LinearMap.det (h lam : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _) = 1)
    (σ : (S → ℝ) → (∀ l, Ω l) ≃ₜ (∀ l, Ω l))
    (hσ : ∀ lam, MeasurePreserving (σ lam) (Measure.pi μ) (Measure.pi μ))
    (sup : T → Finset (Fin 3 → ZMod n))
    (V : (LatticeLink S ι → ℂ) × (LatticeLink S ι → ℂ) → T → C((∀ l, Ω l), WeightedEven
      (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod (Pi.basisFun ℂ G)).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (Λ : Finset (Finset (Fin 3 → ZMod n)))
    (hV : ∀ t (lam lam' : S → ℝ), ∀ p ∈ dom, ∀ p₁ ∈ dom,
      (∀ l ∈ near (sup t), p₁.1 l = p.1 l - (gradient e lam l : ℂ)) →
      (∀ l ∈ near (sup t), p₁.2 l = p.2 l - (gradient e lam' l : ℂ)) → ∀ Φ,
      map ((h (lam + lam') : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap
        (Extraction.gaugeSubst q sgn site (lam + lam')))
        (val _ _ (V p₁ t (σ (lam + lam') Φ))) = val _ _ (V p t Φ)) :
    Extraction.IsGaugeCovariant e q sgn site near dom
      (fluctuationActivity (Pi.basisFun ℂ G) w wW ν μ sup V Λ) :=
  fun X lam lam' p hp p₁ hp₁ h₁ h₂ ↦ map_fluctuationActivity_eq _ w wW ν μ (h (lam + lam'))
    (hh _) (hdet _) (Extraction.gaugeSubstEquiv q sgn site (lam + lam')) (σ (lam + lam'))
    (hσ _) sup V Λ X fun t ht Φ ↦ hV t lam lam' p hp p₁ hp₁
      (fun l hl ↦ h₁ l (hnear _ _ ht hl)) (fun l hl ↦ h₂ l (hnear _ _ ht hl)) Φ

end Symmetry

end AbelianGauge

/-! ### The determinant shift -/

namespace AffineSignedPerm

/-- **The symmetrized term inherits a local gauge invariance**: if `Ẽ(a') = Ẽ(a)` whenever
`a' = a - ∇λ` on the bonds `near`, for every real gauge `λ`, the same holds for
`E^d = symmetrizedTerm Ẽ` (the four curves `±a`, `±ā` are moved by the real gauges `±λ`). -/
theorem symmetrizedTerm_eq_of_gauge {S ι : Type*} [AddCommGroup S] (e : ι → S)
    (near : Set (LatticeLink S ι)) {f : (LatticeLink S ι → ℂ) → ℂ}
    (hf : ∀ (lam : S → ℝ) (a a' : LatticeLink S ι → ℂ),
      (∀ l ∈ near, a' l = a l - (gradient e lam l : ℂ)) → f a' = f a)
    (lam : S → ℝ) {a a' : LatticeLink S ι → ℂ}
    (h : ∀ l ∈ near, a' l = a l - (gradient e lam l : ℂ)) :
    symmetrizedTerm f a' = symmetrizedTerm f a := by
  have hn : ∀ l ∈ near, (-a') l = (-a) l - (gradient e (-lam) l : ℂ) := fun l hl ↦ by
    rw [Pi.neg_apply, Pi.neg_apply, h l hl, map_neg, Pi.neg_apply]
    push_cast
    ring
  have hs : ∀ l ∈ near, (star a') l = (star a) l - (gradient e lam l : ℂ) := fun l hl ↦ by
    rw [Pi.star_apply, Pi.star_apply, h l hl, star_sub, Complex.star_def, Complex.conj_ofReal]
  have hns : ∀ l ∈ near, (-star a') l = (-star a) l - (gradient e (-lam) l : ℂ) := fun l hl ↦ by
    rw [Pi.neg_apply, Pi.neg_apply, hs l hl, map_neg, Pi.neg_apply]
    push_cast
    ring
  simp only [symmetrizedTerm]
  rw [hf lam a a' h, hf (-lam) _ _ hn, hf lam _ _ hs, hf (-lam) _ _ hns]

end AffineSignedPerm

namespace AbelianGauge.Extraction

section Determinant

variable {C G : Type*}

/-- **The determinant shift is charge conjugate** ([RN1, §2.2] for `δE^det` of [NL1, §2]) when
the local determinant family is even, `E^d(X, -a) = E^d(X, a)`: the scalar is fixed by `Cg`. -/
theorem isChargeConjugate_determinantShift {A : Type*} [AddCommGroup A]
    (cg : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (dom : Set (A × A)) {Ed : Finset C → A → ℂ}
    (hEd : ∀ X a, Ed X (-a) = Ed X a) :
    IsChargeConjugate cg dom fun X ζ ↦
      algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ)) (determinantShift Ed X ζ) := by
  intro X ζ _
  simp only [AlgHom.commutes, determinantShift, Prod.fst_neg, Prod.snd_neg]
  rw [← neg_add, hEd, hEd]

/-- **The determinant shift of symmetrized terms is charge conjugate**: FBM1's
`E^d(X, ·) = symmetrizedTerm (Ẽ X)` is even (`AffineSignedPerm.symmetrizedTerm_neg`), for every
family `Ẽ`. -/
theorem isChargeConjugate_determinantShift_symmetrizedTerm {E : Type*}
    (cg : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (dom : Set ((E → ℂ) × (E → ℂ)))
    (f : Finset C → (E → ℂ) → ℂ) :
    IsChargeConjugate cg dom fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
      (determinantShift (fun X ↦ AffineSignedPerm.symmetrizedTerm (f X)) X ζ) :=
  isChargeConjugate_determinantShift cg dom fun X a ↦ AffineSignedPerm.symmetrizedTerm_neg (f X) a

/-- **The determinant shift is gauge covariant** ([RN1, §2.2] for `δE^det` of [NL1, §2]) when
`E^d(X, ·)` is invariant under the real gauges of the bonds `near X`: `G_λ` fixes scalars, and the
two arguments `𝒜 + 𝒞`, `𝒞` are moved by the real gauges `λ + λ'`, `λ'`. FBM1's
`Ẽ = ChamberDirac.localDeterminantC` is invariant under the real gauges of all links
(`ChamberDirac.localDeterminantC_gauge`, `ChamberDirac.symmetrizedTerm_localDeterminantC_gauge`);
the local form `hEd` (gauges agreeing near `X` only) follows from the locality of `Ẽ`
(`ChamberDirac.localDeterminantC_congr`) and is
`isGaugeCovariant_determinantShift_localDeterminantC` (W111, carrier batch 48). -/
theorem isGaugeCovariant_determinantShift {S ι : Type*} [AddCommGroup S] (e : ι → S) (q : ℝ)
    (sgn : G → ℤˣ) (site : G → S) (near : Finset C → Set (LatticeLink S ι))
    (dom : Set ((LatticeLink S ι → ℂ) × (LatticeLink S ι → ℂ)))
    {Ed : Finset C → (LatticeLink S ι → ℂ) → ℂ}
    (hEd : ∀ X (lam : S → ℝ) (a a' : LatticeLink S ι → ℂ),
      (∀ l ∈ near X, a' l = a l - (gradient e lam l : ℂ)) → Ed X a' = Ed X a) :
    IsGaugeCovariant e q sgn site near dom fun X ζ ↦
      algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ)) (determinantShift Ed X ζ) := by
  intro X lam lam' p _ p₁ _ h₁ h₂
  simp only [AlgHom.commutes, determinantShift]
  rw [hEd X lam' p.2 p₁.2 h₂, hEd X (lam + lam') (p.1 + p.2) (p₁.1 + p₁.2) fun l hl ↦ ?_]
  rw [Pi.add_apply, Pi.add_apply, h₁ l hl, h₂ l hl, map_add, Pi.add_apply]
  push_cast
  ring

/-- **The determinant shift of symmetrized terms is gauge covariant** when the terms `Ẽ(X, ·)`
are invariant under the real gauges of the bonds `near X` (`symmetrizedTerm_eq_of_gauge`). -/
theorem isGaugeCovariant_determinantShift_symmetrizedTerm {S ι : Type*} [AddCommGroup S]
    (e : ι → S) (q : ℝ) (sgn : G → ℤˣ) (site : G → S) (near : Finset C → Set (LatticeLink S ι))
    (dom : Set ((LatticeLink S ι → ℂ) × (LatticeLink S ι → ℂ)))
    {f : Finset C → (LatticeLink S ι → ℂ) → ℂ}
    (hf : ∀ X (lam : S → ℝ) (a a' : LatticeLink S ι → ℂ),
      (∀ l ∈ near X, a' l = a l - (gradient e lam l : ℂ)) → f X a' = f X a) :
    IsGaugeCovariant e q sgn site near dom fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
      (determinantShift (fun X ↦ AffineSignedPerm.symmetrizedTerm (f X)) X ζ) :=
  isGaugeCovariant_determinantShift e q sgn site near dom fun X lam _ _ h ↦
    AffineSignedPerm.symmetrizedTerm_eq_of_gauge e (near X) (hf X) lam h

end Determinant

end AbelianGauge.Extraction
