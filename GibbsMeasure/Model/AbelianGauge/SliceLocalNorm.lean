/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceWeyl
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConjInvariantForm
public import GibbsMeasure.Mathlib.Data.ZMod.TorusLift

/-!
# The local norm of the slice Weyl algebra

The local Fock space `𝓕_Λ = ℂ^{Finset Λ'}` of modes `λ ∈ Λ'` at sites `x_λ` with integer charges
`c_λ` carries the diagonal gauge unitaries `u(a) e_A = e^{i q ∑_{λ ∈ A} c_λ a(x_λ)} e_A`
(`fockGauge`, unitary by `fockGauge_mem_unitary`) of the real gauge parameters `a` of `ℤᵈ`. With
the link coboundary `d_s a = (d a)|_S` (`linkCoboundary`) the gauge grading of the Fock operators
gives the local algebra `𝔚(S, Λ)` of [LP1, eq:diag-operator-normal-form] (`localWeylAlgebra`): the
span of `e^{i⟨δ, A⟩} (g Υ)(E_S)` on `L²(ℝ^S; 𝓕_Λ)`, `g` a Gaussian symbol and
`u(a) Υ = e^{i⟨δ, d_s a⟩} Υ u(a)`. A nonzero operator of grade `δ` forces integer charges
`d_s* δ ∈ q ℤ^Λ` (`hasIntegerCharge_of_mem_gaugeGrading`), so every element of `𝔚(S, Λ)` has a
presentation with integer charges (`exists_weylPresentation_hasIntegerCharge`).

The quotient realisation `X_Ξ` on the slice space (`sliceRealisation`) is the fibre
`∑ⱼ W δⱼ gⱼ(E_S) ι(Υⱼ)` of any such presentation; it does not depend on the presentation
(`sliceRealisation_eq`, by `weylFibre_slice_eq_of_weylPresentation_eq`), and the realisation of
`α_β X = e^{i⟨β, A⟩} X e^{-i⟨β, A⟩}` is `∑ⱼ W δⱼ gⱼ(E_S - β) ι(Υⱼ)` (`sliceRealisation_conj_eq`,
[LP1, eq:diag-alpha]). The supremum identity holds at every admissible cross-section
(`iSup_norm_sliceRealisation_eq`), and every realisation is bounded by the operator norm
(`norm_sliceRealisation_le`).

The admissible cross-sections form a class of torus types (`SliceCrossSection`: a torus `X`
covered by `ℤᵈ` on which the links are distinct, the period `r` with `r q = 2π`, crossing modes `K`
containing the local ones); the cubic tori `(ℤ/M)^d` of large `M` belong to it
(`SliceCrossSection.ofZMod`, `SliceCrossSection.nonempty`). The local norm
`‖x‖_# = sup_{Ξ, β} ‖(α_β x)_Ξ‖` of [LP1, eq:diag-sharp-norm] is `sliceSharpNorm`, and
[LP1, prop:diag-local-norm] is proved for distinct links and `q > 0`: `‖x‖_# = ‖x‖`
(`sliceSharpNorm_eq`; over any nonempty subclass, `iSup_subtype_norm_sliceRealisation_eq`), every
realisation is bounded by it (`norm_sliceRealisation_le_sliceSharpNorm`), it is the C*-norm of the
star subalgebra `𝔚(S, Λ)` (`sliceSharpNorm_coe`, `sliceSharpNorm_star_mul_self`) and
`‖1‖_# = 1` (`sliceSharpNorm_one`).

The realisation is a unital `*`-homomorphism (`sliceRealisation_mul`, `sliceRealisation_star`,
`sliceRealisation_add`, `sliceRealisation_algebraMap`; bundled at a cross-section as
`SliceCrossSection.realisation : 𝔚(S, Λ) →⋆ₐ[ℂ] 𝓛(H^l)`), and it can be computed from any
presentation with s-finite measures (`sliceRealisation_eq_of_mem`). The heat operator
`e^{-t|E_S|²}` lies in every `𝔚(S, Λ)` (`fourierMultiplier_heatSymbol_mem_localWeylAlgebra`); its
realisation is the heat-kernel integral of the electric translations (`sliceRealisation_heat`),
and the heat-regularised realisation `(e^{-t|E_S|²})_Ξ x_Ξ (e^{-t|E_S|²})_Ξ` is the translation
integral with the densities of the regularised kernels of [LP1, eq:diag-regularized-kernel]
(`sliceRealisation_heat_mul_mul_heat`). The translated realisations `(α_β x)_Ξ` are computed from
any presentation (`sliceRealisation_conj_eq_of_mem`) and are multiplicative
(`sliceRealisation_conj_mul`), so the translated heat-regularised realisation is the fibre at
`-β/2π` of the regularised presentation (`sliceRealisation_conj_heat_mul_mul_heat`); composed with
the heat `e^{-t'|E_{s'} - β'|²}` along a complementary link family it is one translation integral
over all potentials (`sliceRealisation_conj_heat_mul_mul_heat_comp_twistedOp`).

Enlarging the links along `ι_S : S ↪ S'` (extension by zero `linkInclusion`, restriction
`linkRestriction`) and the modes along `ι_Λ : Λ' ↪ Λ''` pushes presentations forward; at one
cross-section of `S'` the pushed-forward fibres are the original fibres
(`weylFibre_slice_linkInclusion`), so the norm is unchanged (`norm_weylPresentation_linkInclusion`).
The enlargement `x ↦ x ⊗ 1` (`weylEnlargement`) is therefore independent of the presentation
(`weylEnlargement_eq`), isometric on `𝔚(S, Λ)` (`norm_weylEnlargement`), and it preserves the local
norm: the clause "unchanged by enlarging `S, Λ`" of [LP1, prop:diag-local-norm] is
`sliceSharpNorm_weylEnlargement`. For modes whose sites and charges restrict along `ι_Λ` the
enlargement maps `𝔚(S, Λ)` into `𝔚(S', Λ'')` (`weylEnlargement_mem`): Gaussian symbols pull back
along the restriction (`IsGaussianSymbol.compContinuous_of_surjective`), the Fock localisation
keeps the gauge grade (`toEuclideanCLM_fockLocalisation_mem_gaugeGrading`), a normal-form term goes
to a normal-form term (`weylEnlargement_W_mul_M`), and the enlargement is additive and homogeneous
on `𝔚(S, Λ)` (`weylEnlargement_add`, `weylEnlargement_smul`). Realising an enlargement agrees
with realising on the original links and modes (`sliceRealisation_weylEnlargement`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §7.1.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain Complex
open scoped InnerProductSpace RealInnerProductSpace

namespace AbelianGauge

section Local

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] {e : ι → X}
  {r : ℝ} {k : ℕ} {S : Type*} [Fintype S] {Λ' : Type*} [LinearOrder Λ'] [Fintype Λ']

/-! ### The gauge grading of the local Fock space -/

section Grading

variable (q : ℝ) (site : Λ' → CubicalCell (ι → ℤ) ι k) (c : Λ' → ℤ)

/-- **The gauge phase** `q ∑_{λ ∈ A} c_λ a(x_λ)` of an occupation `A` of the local modes, for modes
`λ` at the sites `x_λ` with integer charges `c_λ`, at a real gauge parameter `a` of `ℤᵈ`. -/
def fockGaugePhase (a : CubicalCell (ι → ℤ) ι k → ℝ) (A : Finset Λ') : ℝ :=
  q * ∑ l ∈ A, (c l : ℝ) * a (site l)

omit [LinearOrder ι] [Fintype ι] [LinearOrder Λ'] [Fintype Λ'] in
theorem fockGaugePhase_smul (t : ℝ) (a : CubicalCell (ι → ℤ) ι k → ℝ) (A : Finset Λ') :
    fockGaugePhase q site c (t • a) A = t * fockGaugePhase q site c a A := by
  simp only [fockGaugePhase, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **The diagonal gauge unitary** `u(a)` of the local Fock space `𝓕_Λ = ℂ^{Finset Λ'}` with
integer mode charges ([LP1, §7.1]): `u(a) e_A = e^{i q ∑_{λ ∈ A} c_λ a(x_λ)} e_A`. -/
def fockGauge (a : CubicalCell (ι → ℤ) ι k → ℝ) :
    EuclideanSpace ℂ (Finset Λ') →L[ℂ] EuclideanSpace ℂ (Finset Λ') :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun A ↦ cexp (fockGaugePhase q site c a A * I))

omit [LinearOrder ι] [Fintype ι] in
theorem fockGauge_mem_unitary (a : CubicalCell (ι → ℤ) ι k → ℝ) :
    fockGauge q site c a ∈
      unitary (EuclideanSpace ℂ (Finset Λ') →L[ℂ] EuclideanSpace ℂ (Finset Λ')) :=
  Unitary.map_mem Matrix.toEuclideanCLM (Matrix.diagonal_exp_mem_unitaryGroup _)

variable (k) in
/-- **The link coboundary** `d_s a = (d a)|_S` of a real gauge parameter of `ℤᵈ`, read on the
links `s`. -/
def linkCoboundary (s : S → CubicalCell (ι → ℤ) ι (k + 1)) :
    (CubicalCell (ι → ℤ) ι k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ S :=
  linkRead (k + 1) s ∘ₗ coboundaryₗ ℝ (fun i ↦ Pi.single i 1) k

variable (k) in
/-- **The local Weyl algebra** `𝔚(S, Λ)` of [LP1, eq:diag-operator-normal-form]: the span on
`L²(ℝ^S; 𝓕_Λ)` of the normal-form terms `e^{i⟨δ, A⟩} (g Υ)(E_S)`, `g` a Gaussian symbol and `Υ` of
grade `δ` for the gauge unitaries, `u(a) Υ = e^{i⟨δ, d_s a⟩} Υ u(a)` for every real gauge
parameter `a`. -/
def localWeylAlgebra (s : S → CubicalCell (ι → ℤ) ι (k + 1)) :
    StarSubalgebra ℂ (Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))
      →L[ℂ] Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))) :=
  (Lp.weylPair (EuclideanSpace ℝ S) (EuclideanSpace ℂ (Finset Λ'))).subalgebra
    (gaugeGrading (fockGauge q site c) (linkCoboundary k s).toAddMonoidHom)
    fun _ _ hΥ ↦ star_mem_gaugeGrading (fockGauge_mem_unitary q site c) _ hΥ

section Constants

variable {q site c} {s : S → CubicalCell (ι → ℤ) ι (k + 1)}

omit [Fintype ι] in
/-- A diagonal Fock operator has gauge grade zero. -/
theorem toEuclideanCLM_diagonal_mem_gaugeGrading (w : Finset Λ' → ℂ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal w) ∈
      gaugeGrading (fockGauge q site c) (linkCoboundary k s).toAddMonoidHom 0 := by
  intro a
  simp only [inner_zero_left, ofReal_zero, zero_mul, Complex.exp_zero, one_smul,
    fockGauge, ← map_mul, Matrix.diagonal_mul_diagonal]
  congr 2
  ext A
  exact mul_comm _ _

open BoundedContinuousFunction in
omit [Fintype ι] in
/-- A constant Fock coefficient of grade zero belongs to the local Weyl algebra. -/
theorem fourierMultiplier_const_mem_localWeylAlgebra
    {Υ : EuclideanSpace ℂ (Finset Λ') →L[ℂ] EuclideanSpace ℂ (Finset Λ')}
    (hΥ : Υ ∈ gaugeGrading (fockGauge q site c) (linkCoboundary k s).toAddMonoidHom 0) :
    Lp.fourierMultiplierStarAlgHom _ (const (EuclideanSpace ℝ S) Υ) ∈
      localWeylAlgebra k q site c s := by
  have h := WeylPair.W_mul_M_mem_subalgebra
    (Lp.weylPair (EuclideanSpace ℝ S) (EuclideanSpace ℂ (Finset Λ')))
    (hC := fun _ _ h ↦ star_mem_gaugeGrading (fockGauge_mem_unitary q site c) _ h)
    isGaussianSymbol_one hΥ
  simp only [one_smul] at h
  change Lp.weyl _ 0 * Lp.momentum _ (const (EuclideanSpace ℝ S) Υ) ∈ _ at h
  simpa only [localWeylAlgebra, Lp.weyl_zero, one_mul, one_smul, Lp.momentum_const,
    ← Lp.fourierMultiplier_const] using h

omit [LinearOrder ι] [Fintype ι] [Fintype S] in
/-- Opposite gauge parameters give inverse Fock gauge operators. -/
theorem fockGauge_mul_neg (a : CubicalCell (ι → ℤ) ι k → ℝ) :
    fockGauge q site c a * fockGauge q site c (-a) = 1 := by
  have hn (A : Finset Λ') : fockGaugePhase q site c (-a) A =
      -fockGaugePhase q site c a A := by
    simp only [fockGaugePhase, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have hf : (fun A : Finset Λ' ↦ cexp (fockGaugePhase q site c a A * I) *
      cexp (fockGaugePhase q site c (-a) A * I)) = fun _ ↦ 1 := by
    funext A
    rw [hn, ofReal_neg, neg_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  simp only [fockGauge, ← map_mul, Matrix.diagonal_mul_diagonal, hf,
    Matrix.diagonal_one, map_one]

omit [Fintype ι] in
/-- Gauge conjugation of a graded Fock coefficient is its charge character. -/
theorem fockGauge_mul_of_mem_gaugeGrading
    {Υ : EuclideanSpace ℂ (Finset Λ') →L[ℂ] EuclideanSpace ℂ (Finset Λ')}
    {δ : EuclideanSpace ℝ S}
    (hΥ : Υ ∈ gaugeGrading (fockGauge q site c) (linkCoboundary k s).toAddMonoidHom δ)
    (a : CubicalCell (ι → ℤ) ι k → ℝ) :
    fockGauge q site c a * Υ * fockGauge q site c (-a) =
      cexp ((inner ℝ δ (linkCoboundary k s a) : ℝ) * I) • Υ := by
  rw [hΥ a, smul_mul_assoc, mul_assoc, fockGauge_mul_neg, mul_one]
  rfl


end Constants

omit [Fintype ι] in
/-- **A nonzero Fock operator of grade `δ` forces integer charges** `d_s* δ ∈ q ℤ^Λ`
(`HasIntegerCharge`): its nonzero matrix entry `(A, B)` gives
`⟨δ, d_s a⟩ = q ⟨a, z_A - z_B⟩` for every real `a`, an integer multiple of `q` at integer `a`. -/
theorem hasIntegerCharge_of_mem_gaugeGrading {s : S → CubicalCell (ι → ℤ) ι (k + 1)}
    {δ : EuclideanSpace ℝ S} {Υ : EuclideanSpace ℂ (Finset Λ') →L[ℂ] EuclideanSpace ℂ (Finset Λ')}
    (hΥ : Υ ∈ gaugeGrading (fockGauge q site c) (linkCoboundary k s).toAddMonoidHom δ)
    (h0 : Υ ≠ 0) : HasIntegerCharge k q s δ := by
  set M := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Finset Λ')).symm Υ with hM
  obtain ⟨A, B, hAB⟩ : ∃ A B, M A B ≠ 0 := by
    by_contra! h
    refine h0 ?_
    rw [← StarAlgEquiv.apply_symm_apply Matrix.toEuclideanCLM Υ, ← hM, show M = 0 from Matrix.ext h,
      map_zero]
  have hph (a : CubicalCell (ι → ℤ) ι k → ℝ) :
      fockGaugePhase q site c a A - ⟪δ, linkCoboundary k s a⟫ - fockGaugePhase q site c a B =
        0 := by
    have key (b : CubicalCell (ι → ℤ) ι k → ℝ) : cexp ((fockGaugePhase q site c b A -
        ⟪δ, linkCoboundary k s b⟫ - fockGaugePhase q site c b B : ℝ) * I) = 1 := by
      have h := congrArg (fun T ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Finset Λ')).symm T A B)
        (hΥ b)
      simp only [map_mul, map_smul, fockGauge, StarAlgEquiv.symm_apply_apply, ← hM,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
        LinearMap.toAddMonoidHom_coe] at h
      have h' : cexp (fockGaugePhase q site c b A * I) =
          cexp (⟪δ, linkCoboundary k s b⟫ * I) * cexp (fockGaugePhase q site c b B * I) :=
        mul_right_cancel₀ hAB (by rw [h]; ring)
      rw [ofReal_sub, ofReal_sub, sub_mul, sub_mul, Complex.exp_sub, Complex.exp_sub, h',
        mul_div_cancel_left₀ _ (Complex.exp_ne_zero _), div_self (Complex.exp_ne_zero _)]
    by_contra hD
    have h := key ((Real.pi / (fockGaugePhase q site c a A - ⟪δ, linkCoboundary k s a⟫ -
      fockGaugePhase q site c a B)) • a)
    rw [fockGaugePhase_smul, fockGaugePhase_smul, map_smul, real_inner_smul_right, ← mul_sub,
      ← mul_sub, div_mul_cancel₀ _ hD, Complex.exp_pi_mul_I] at h
    norm_num at h
  intro l
  refine ⟨∑ m ∈ A, c m * l (site m) - ∑ m ∈ B, c m * l (site m), ?_⟩
  have hd : linkCoboundary k s (fun b ↦ (l b : ℝ)) =
      linkRead (k + 1) s fun b ↦ ((coboundary (fun i ↦ Pi.single i 1) k l b : ℤ) : ℝ) := by
    simp only [linkCoboundary, LinearMap.comp_apply, coboundaryₗ_apply]
    exact congrArg _ (coboundary_map (Int.castRingHom ℝ) l)
  have h := hph fun b ↦ (l b : ℝ)
  rw [hd] at h
  simp only [fockGaugePhase] at h
  push_cast
  linear_combination -h

omit [Fintype ι] in
/-- **Every element of `𝔚(S, Λ)` has a presentation with integer charges**:
`X = ∑ⱼ e^{i⟨δⱼ, A⟩} gⱼ(E_S) Υⱼ` with `gⱼ = ∫ hⱼ e^{i⟨s, ·⟩} dνⱼ`, `νⱼ` probability measures and
`HasIntegerCharge` at every `δⱼ` (the exponent of a vanishing `Υⱼ` is replaced by `0`). -/
theorem exists_weylPresentation_hasIntegerCharge {s : S → CubicalCell (ι → ℤ) ι (k + 1)}
    {x : Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s) :
    ∃ (n : ℕ) (δ : Fin n → EuclideanSpace ℝ S) (ν : Fin n → Measure (EuclideanSpace ℝ S))
      (h : Fin n → EuclideanSpace ℝ S → ℂ) (Υ : Fin n → Matrix (Finset Λ') (Finset Λ') ℂ),
      (∀ j, IsProbabilityMeasure (ν j)) ∧ (∀ j, Integrable (h j) (ν j)) ∧
      (∀ j, HasIntegerCharge k q s (δ j)) ∧
      x = Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ')) δ ν h
        fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ j) := by
  classical
  obtain ⟨n, δ, ν, h, Υ, hν, hh, hΥ, rfl⟩ := Lp.exists_eq_weylPresentation hx
  refine ⟨n, fun j ↦ if Υ j = 0 then 0 else δ j, ν, h,
    fun j ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Finset Λ')).symm (Υ j), hν, hh, fun j ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with h0
    · exact fun l ↦ ⟨0, by simp⟩
    · exact hasIntegerCharge_of_mem_gaugeGrading q site c (hΥ j) h0
  · simp only [Lp.weylPresentation, StarAlgEquiv.apply_symm_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h0
    · rw [h0, show BoundedContinuousFunction.const (EuclideanSpace ℝ S)
        (0 : EuclideanSpace ℂ (Finset Λ') →L[ℂ] EuclideanSpace ℂ (Finset Λ')) = 0 from rfl,
        Lp.mulL_zero, mul_zero, mul_zero]
    · rfl

end Grading

/-! ### The quotient realisation and the local norm -/

section Realisation

variable {φ : (ι → ℤ) → X} {s : S → CubicalCell (ι → ℤ) ι (k + 1)} {K : Type*} [LinearOrder K]
  [Fintype K] [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)]

variable (e K) in
/-- **The fibre family of a presentation**: `G ξ = ∑ⱼ W δⱼ gⱼ(E_S + 2πξ) ι(Υⱼ)` on the slice space
for a presentation of `x` with probability measures and integer charges. -/
def IsSliceFibreFamily (hr : 0 < r) (φ : (ι → ℤ) → X) (s : S → CubicalCell (ι → ℤ) ι (k + 1))
    (emb : Λ' ↪ K) (q : ℝ)
    (x : Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)))
    (G : EuclideanSpace ℝ S → Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K)) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K))) : Prop :=
  ∃ (n : ℕ) (δ : Fin n → EuclideanSpace ℝ S) (ν : Fin n → Measure (EuclideanSpace ℝ S))
    (h : Fin n → EuclideanSpace ℝ S → ℂ) (Υ : Fin n → Matrix (Finset Λ') (Finset Λ') ℂ),
    (∀ j, IsProbabilityMeasure (ν j)) ∧ (∀ j, Integrable (h j) (ν j)) ∧
    (∀ j, HasIntegerCharge k q s (δ j)) ∧
    x = Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ')) δ ν h
      (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ j)) ∧
    G = Lp.weylFibre (sliceElectric e (Finset K) hr (linkExtension φ s))
      (slicePhase e (Finset K) hr φ s) δ ν h fun j ↦ Lp.fibreMatrix (fockLocalisation K emb (Υ j))

variable (e K) in
/-- **The quotient realisation** `x_Ξ` of [LP1, §7.1] on the slice space: the operator
`∑ⱼ W δⱼ gⱼ(E_S) ι(Υⱼ)` of a presentation of `x` with integer charges (`sliceRealisation_eq`: of
every such presentation). -/
def sliceRealisation (hr : 0 < r) (φ : (ι → ℤ) → X) (s : S → CubicalCell (ι → ℤ) ι (k + 1))
    (emb : Λ' ↪ K) (q : ℝ)
    (x : Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))) :
    Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K)) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K)) :=
  Classical.epsilon (IsSliceFibreFamily e K hr φ s emb q x) 0

variable (emb : Λ' ↪ K)

/-- **Presentation independence of the quotient realisation** ([LP1, §7.1]: "uniqueness of the
normal form makes the representation independent of its presentation"): for every presentation of
`x` with probability measures and integer charges, `x_Ξ = ∑ⱼ W δⱼ gⱼ(E_S) ι(Υⱼ)`. -/
theorem sliceRealisation_eq (hr : 0 < r) (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1)))
    {q : ℝ} (hrq : r * q = 2 * Real.pi) {n : ℕ} {δ : Fin n → EuclideanSpace ℝ S}
    {ν : Fin n → Measure (EuclideanSpace ℝ S)} [∀ j, IsProbabilityMeasure (ν j)]
    {h : Fin n → EuclideanSpace ℝ S → ℂ} (hh : ∀ j, Integrable (h j) (ν j))
    (hδ : ∀ j, HasIntegerCharge k q s (δ j)) (Υ : Fin n → Matrix (Finset Λ') (Finset Λ') ℂ) :
    sliceRealisation e K hr φ s emb q (Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ')) δ ν h
        fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ j)) =
      Lp.weylFibre (sliceElectric e (Finset K) hr (linkExtension φ s))
        (slicePhase e (Finset K) hr φ s) δ ν h
        (fun j ↦ Lp.fibreMatrix (fockLocalisation K emb (Υ j))) 0 := by
  obtain ⟨n', δ', ν', h', Υ', hν', hh', hδ', hx, hG⟩ :=
    Classical.epsilon_spec (p := IsSliceFibreFamily e K hr φ s emb q _)
      ⟨_, n, δ, ν, h, Υ, inferInstance, hh, hδ, rfl, rfl⟩
  rw [sliceRealisation, hG]
  exact weylFibre_slice_eq_of_weylPresentation_eq emb hr hφ hs hrq hδ' hδ hh' hh Υ' Υ hx.symm _

/-- **The realisation of a translated element** ([LP1, eq:diag-alpha] on the quotient):
`(α_β x)_Ξ = ∑ⱼ W δⱼ gⱼ(E_S - β) ι(Υⱼ)` for `α_β x = e^{i⟨β, A⟩} x e^{-i⟨β, A⟩}` and every
presentation of `x` with probability measures and integer charges. -/
theorem sliceRealisation_conj_eq (hr : 0 < r) (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1)))
    {q : ℝ} (hrq : r * q = 2 * Real.pi) {n : ℕ} {δ : Fin n → EuclideanSpace ℝ S}
    {ν : Fin n → Measure (EuclideanSpace ℝ S)} [∀ j, IsProbabilityMeasure (ν j)]
    {h : Fin n → EuclideanSpace ℝ S → ℂ} (hh : ∀ j, Integrable (h j) (ν j))
    (hδ : ∀ j, HasIntegerCharge k q s (δ j)) (Υ : Fin n → Matrix (Finset Λ') (Finset Λ') ℂ)
    (β : EuclideanSpace ℝ S) :
    sliceRealisation e K hr φ s emb q (Lp.weyl (EuclideanSpace ℂ (Finset Λ')) β *
        Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ')) δ ν h
          (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ j)) *
        Lp.weyl (EuclideanSpace ℂ (Finset Λ')) (-β)) =
      Lp.weylFibre (sliceElectric e (Finset K) hr (linkExtension φ s))
        (slicePhase e (Finset K) hr φ s) δ ν h
        (fun j ↦ Lp.fibreMatrix (fockLocalisation K emb (Υ j))) (-(2 * Real.pi)⁻¹ • β) := by
  have hh' (j : Fin n) : Integrable (fun s ↦ h j s * cexp ((-⟪s, β⟫ : ℝ) * I)) (ν j) :=
    (hh j).norm.mono' ((hh j).aestronglyMeasurable.mul (by fun_prop :
      Continuous fun s : EuclideanSpace ℝ S ↦ cexp ((-⟪s, β⟫ : ℝ) * I)).aestronglyMeasurable)
      (ae_of_all _ fun s ↦ le_of_eq (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]))
  rw [Lp.weyl_mul_weylPresentation_mul_weyl_neg hh, sliceRealisation_eq emb hr hφ hs hrq hh' hδ Υ,
    Lp.weylFibre_mul_exp, zero_sub, neg_smul]

/-- **The quotient realisation is multiplicative** ([LP1, §7.1]: the realisation is a
representation): `(x y)_Ξ = x_Ξ y_Ξ` for `x, y ∈ 𝔚(S, Λ)`
(`weylFibre_slice_mul_of_weylPresentation_mul` at three presentations). -/
theorem sliceRealisation_mul (hr : 0 < r) (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1)))
    {q : ℝ} (hrq : r * q = 2 * Real.pi) {site : Λ' → CubicalCell (ι → ℤ) ι k} {c : Λ' → ℤ}
    {x y : Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s) (hy : y ∈ localWeylAlgebra k q site c s) :
    sliceRealisation e K hr φ s emb q (x * y) =
      sliceRealisation e K hr φ s emb q x * sliceRealisation e K hr φ s emb q y := by
  obtain ⟨n₃, δ₃, ν₃, h₃, Υ₃, hν₃, hh₃, hδ₃, h3⟩ :=
    exists_weylPresentation_hasIntegerCharge q site c (mul_mem hx hy)
  obtain ⟨n, δ, ν, h, Υ, hν, hh, hδ, rfl⟩ := exists_weylPresentation_hasIntegerCharge q site c hx
  obtain ⟨n₂, δ₂, ν₂, h₂, Υ₂, hν₂, hh₂, hδ₂, rfl⟩ :=
    exists_weylPresentation_hasIntegerCharge q site c hy
  have e3 := sliceRealisation_eq emb hr hφ hs hrq hh₃ hδ₃ Υ₃
  rw [← h3] at e3
  exact e3.trans ((weylFibre_slice_mul_of_weylPresentation_mul emb hr hφ hs hrq hδ hδ₂ hδ₃ hh hh₂
    hh₃ Υ Υ₂ Υ₃ h3 0).symm.trans (congrArg₂ (· * ·)
      (sliceRealisation_eq emb hr hφ hs hrq hh hδ Υ).symm
      (sliceRealisation_eq emb hr hφ hs hrq hh₂ hδ₂ Υ₂).symm))

/-- **The quotient realisation preserves adjoints** ([LP1, §7.1]): `(x⋆)_Ξ = (x_Ξ)⋆` for
`x ∈ 𝔚(S, Λ)` (`weylFibre_slice_star_of_weylPresentation_star`). -/
theorem sliceRealisation_star (hr : 0 < r) (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1)))
    {q : ℝ} (hrq : r * q = 2 * Real.pi) {site : Λ' → CubicalCell (ι → ℤ) ι k} {c : Λ' → ℤ}
    {x : Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s) :
    sliceRealisation e K hr φ s emb q (star x) = star (sliceRealisation e K hr φ s emb q x) := by
  obtain ⟨n₂, δ₂, ν₂, h₂, Υ₂, hν₂, hh₂, hδ₂, h2⟩ :=
    exists_weylPresentation_hasIntegerCharge q site c (star_mem hx)
  obtain ⟨n, δ, ν, h, Υ, hν, hh, hδ, rfl⟩ := exists_weylPresentation_hasIntegerCharge q site c hx
  have e2 := sliceRealisation_eq emb hr hφ hs hrq hh₂ hδ₂ Υ₂
  rw [← h2] at e2
  exact e2.trans ((weylFibre_slice_star_of_weylPresentation_star emb hr hφ hs hrq hδ hδ₂ hh hh₂ Υ
    Υ₂ h2 0).symm.trans (congrArg star (sliceRealisation_eq emb hr hφ hs hrq hh hδ Υ).symm))

/-- **The quotient realisation is additive**: `(x + y)_Ξ = x_Ξ + y_Ξ` for `x, y ∈ 𝔚(S, Λ)`
(presentation independence against the concatenated presentation). -/
theorem sliceRealisation_add (hr : 0 < r) (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1)))
    {q : ℝ} (hrq : r * q = 2 * Real.pi) {site : Λ' → CubicalCell (ι → ℤ) ι k} {c : Λ' → ℤ}
    {x y : Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s) (hy : y ∈ localWeylAlgebra k q site c s) :
    sliceRealisation e K hr φ s emb q (x + y) =
      sliceRealisation e K hr φ s emb q x + sliceRealisation e K hr φ s emb q y := by
  obtain ⟨n₃, δ₃, ν₃, h₃, Υ₃, hν₃, hh₃, hδ₃, h3⟩ :=
    exists_weylPresentation_hasIntegerCharge q site c (add_mem hx hy)
  obtain ⟨n, δ, ν, h, Υ, hν, hh, hδ, rfl⟩ := exists_weylPresentation_hasIntegerCharge q site c hx
  obtain ⟨n₂, δ₂, ν₂, h₂, Υ₂, hν₂, hh₂, hδ₂, rfl⟩ :=
    exists_weylPresentation_hasIntegerCharge q site c hy
  have : ∀ j, SFinite (Sum.elim ν ν₂ j) :=
    Sum.rec (fun j ↦ inferInstanceAs (SFinite (ν j))) fun j ↦ inferInstanceAs (SFinite (ν₂ j))
  have hX : Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ')) δ₃ ν₃ h₃
      (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ₃ j)) =
      Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ')) (Sum.elim δ δ₂) (Sum.elim ν ν₂)
        (Sum.elim h h₂) fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Sum.elim Υ Υ₂ j) := by
    rw [← h3, Lp.weylPresentation_sumElim]
    rfl
  have e3 := sliceRealisation_eq emb hr hφ hs hrq hh₃ hδ₃ Υ₃
  rw [← h3] at e3
  refine e3.trans ((weylFibre_slice_eq_of_weylPresentation_eq emb hr hφ hs hrq hδ₃
    (Sum.forall.2 ⟨hδ, hδ₂⟩) hh₃ (Sum.forall.2 ⟨hh, hh₂⟩) Υ₃ (Sum.elim Υ Υ₂) hX 0).trans
    ((Lp.weylFibre_sumElim _ _ _ _ _ _ _ _ _ 0).trans (congrArg₂ (· + ·)
      (sliceRealisation_eq emb hr hφ hs hrq hh hδ Υ).symm
      (sliceRealisation_eq emb hr hφ hs hrq hh₂ hδ₂ Υ₂).symm)))

/-- **The quotient realisation is unital and `ℂ`-linear on scalars**:
`(c 1)_Ξ = c 1` (the scalar presentation `Lp.weylPresentation_const`, `fockLocalisation_one`). -/
theorem sliceRealisation_algebraMap (hr : 0 < r) (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1)))
    {q : ℝ} (hrq : r * q = 2 * Real.pi) (z : ℂ) :
    sliceRealisation e K hr φ s emb q (algebraMap ℂ
      (Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
        Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))) z) =
      algebraMap ℂ (Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K)) →L[ℂ]
        Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K))) z := by
  have hδ : ∀ _ : Fin 1, HasIntegerCharge k q s 0 :=
    fun _ ↦ hasIntegerCharge_of_forall_eq_mul_intCast (n := 0) s fun σ ↦ by simp
  have h1 : Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ')) (fun _ : Fin 1 ↦ 0)
      (fun _ ↦ Measure.dirac (0 : EuclideanSpace ℝ S)) (fun _ _ ↦ z)
      (fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix (Finset Λ') (Finset Λ') ℂ)) =
      algebraMap ℂ (Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))
        →L[ℂ] Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))) z := by
    simpa only [map_one] using Lp.weylPresentation_const (V := EuclideanSpace ℝ S)
      (F := EuclideanSpace ℂ (Finset Λ')) z
  refine (congrArg (sliceRealisation e K hr φ s emb q) h1.symm).trans
    ((sliceRealisation_eq emb hr hφ hs hrq (fun _ ↦ integrable_const z) hδ _).trans ?_)
  rw [fockLocalisation_one, Lp.fibreMatrix_one]
  exact (Lp.weylFibre_const (T := sliceElectric e (Finset K) hr (linkExtension φ s))
    (W := slicePhase e (Finset K) hr φ s) (sliceElectric_zero hr) (slicePhase_zero hr) z 1 0).trans
    (mul_one _)

/-- **Every quotient realisation is bounded by the operator norm**: `‖(α_β x)_Ξ‖ ≤ ‖x‖` for
`x ∈ 𝔚(S, Λ)`, `α_β x = e^{i⟨β, A⟩} x e^{-i⟨β, A⟩}`, at each admissible cross-section (the last
clause of [LP1, prop:diag-local-norm] is `norm_sliceRealisation_le_sliceSharpNorm`). -/
theorem norm_sliceRealisation_le (hr : 0 < r) (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1)))
    {q : ℝ} (hrq : r * q = 2 * Real.pi) {site : Λ' → CubicalCell (ι → ℤ) ι k} {c : Λ' → ℤ}
    {x : Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s) (β : EuclideanSpace ℝ S) :
    ‖sliceRealisation e K hr φ s emb q (Lp.weyl (EuclideanSpace ℂ (Finset Λ')) β * x *
      Lp.weyl (EuclideanSpace ℂ (Finset Λ')) (-β))‖ ≤ ‖x‖ := by
  obtain ⟨n, δ, ν, h, Υ, hν, hh, hδ, rfl⟩ := exists_weylPresentation_hasIntegerCharge q site c hx
  rw [sliceRealisation_conj_eq emb hr hφ hs hrq hh hδ Υ β]
  exact norm_weylFibre_slice_le emb hr hφ hs hrq hδ hh Υ _

/-- **The supremum identity at one cross-section, at a presentation**: for a presentation with
probability measures and integer charges, `sup_β ‖(α_β x)_Ξ‖ = ‖x‖`,
`x = ∑ⱼ e^{i⟨δⱼ, A⟩} gⱼ(E) Υⱼ` (`iSup_norm_weylFibre_slice_eq` after `sliceRealisation_conj_eq`). -/
theorem iSup_norm_sliceRealisation_weylPresentation_eq (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1)))
    {q : ℝ} (hrq : r * q = 2 * Real.pi) {n : ℕ} {δ : Fin n → EuclideanSpace ℝ S}
    {ν : Fin n → Measure (EuclideanSpace ℝ S)} [∀ j, IsProbabilityMeasure (ν j)]
    {h : Fin n → EuclideanSpace ℝ S → ℂ} (hh : ∀ j, Integrable (h j) (ν j))
    (hδ : ∀ j, HasIntegerCharge k q s (δ j)) (Υ : Fin n → Matrix (Finset Λ') (Finset Λ') ℂ) :
    ⨆ β, ‖sliceRealisation e K hr φ s emb q (Lp.weyl (EuclideanSpace ℂ (Finset Λ')) β *
      Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ')) δ ν h
        (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ j)) *
      Lp.weyl (EuclideanSpace ℂ (Finset Λ')) (-β))‖ =
      ‖Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ')) δ ν h
        fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ j)‖ := by
  simp_rw [sliceRealisation_conj_eq emb hr hφ hs hrq hh hδ Υ]
  have hc : (-(2 * Real.pi)⁻¹ : ℝ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  refine (Function.Surjective.iSup_comp (f := fun β : EuclideanSpace ℝ S ↦ (-(2 * Real.pi)⁻¹) • β)
    (fun ξ ↦ ⟨(-(2 * Real.pi)⁻¹)⁻¹ • ξ, smul_inv_smul₀ hc ξ⟩) fun ξ ↦
      ‖Lp.weylFibre (sliceElectric e (Finset K) hr (linkExtension φ s))
        (slicePhase e (Finset K) hr φ s) δ ν h
        (fun j ↦ Lp.fibreMatrix (fockLocalisation K emb (Υ j))) ξ‖).trans ?_
  exact iSup_norm_weylFibre_slice_eq emb hr hφ hs hrq hδ hh Υ

/-- **The supremum identity at one cross-section** (stronger than [LP1, prop:diag-local-norm], which
`sliceSharpNorm_eq` derives from it, as in the source's proof): for `x ∈ 𝔚(S, Λ)` and the slice
space of a cross-section (a torus `X` covered by `φ`, links distinct on the torus, local modes
embedded by `emb`, `r q = 2π`), `sup_β ‖(α_β x)_Ξ‖ = ‖x‖_{𝓛(L²(ℝ^S; 𝓕_Λ))}`,
`α_β x = e^{i⟨β, A⟩} x e^{-i⟨β, A⟩}`. -/
theorem iSup_norm_sliceRealisation_eq (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1)))
    {q : ℝ} (hrq : r * q = 2 * Real.pi) {site : Λ' → CubicalCell (ι → ℤ) ι k} {c : Λ' → ℤ}
    {x : Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s) :
    ⨆ β, ‖sliceRealisation e K hr φ s emb q (Lp.weyl (EuclideanSpace ℂ (Finset Λ')) β * x *
      Lp.weyl (EuclideanSpace ℂ (Finset Λ')) (-β))‖ = ‖x‖ := by
  obtain ⟨n, δ, ν, h, Υ, hν, hh, hδ, rfl⟩ := exists_weylPresentation_hasIntegerCharge q site c hx
  exact iSup_norm_sliceRealisation_weylPresentation_eq emb hr hφ hs hrq hh hδ Υ

/-! #### The heat regularisation -/

/-- **The quotient realisation at any presentation**: for `x ∈ 𝔚(S, Λ)` and every presentation of
`x` with s-finite measures, integrable densities and integer charges (not only probability
measures, `sliceRealisation_eq`), `x_Ξ = ∑ⱼ W δⱼ gⱼ(E_S) ι(Υⱼ)`. -/
theorem sliceRealisation_eq_of_mem (hr : 0 < r) (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1)))
    {q : ℝ} (hrq : r * q = 2 * Real.pi) {site : Λ' → CubicalCell (ι → ℤ) ι k} {c : Λ' → ℤ}
    {x : Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s) {J : Type*} [Fintype J]
    {δ : J → EuclideanSpace ℝ S} {ν : J → Measure (EuclideanSpace ℝ S)} [∀ j, SFinite (ν j)]
    {h : J → EuclideanSpace ℝ S → ℂ} (hh : ∀ j, Integrable (h j) (ν j))
    (hδ : ∀ j, HasIntegerCharge k q s (δ j)) (Υ : J → Matrix (Finset Λ') (Finset Λ') ℂ)
    (hX : x = Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ')) δ ν h
      fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ j)) :
    sliceRealisation e K hr φ s emb q x =
      Lp.weylFibre (sliceElectric e (Finset K) hr (linkExtension φ s))
        (slicePhase e (Finset K) hr φ s) δ ν h
        (fun j ↦ Lp.fibreMatrix (fockLocalisation K emb (Υ j))) 0 := by
  obtain ⟨n, δ', ν', h', Υ', hν', hh', hδ', hx'⟩ :=
    exists_weylPresentation_hasIntegerCharge q site c hx
  have e1 := sliceRealisation_eq emb hr hφ hs hrq hh' hδ' Υ'
  rw [← hx'] at e1
  exact e1.trans (weylFibre_slice_eq_of_weylPresentation_eq emb hr hφ hs hrq hδ' hδ hh' hh Υ' Υ
    (hx'.symm.trans hX) 0)

/-- **The realisation of a translated element at any presentation**: for `x ∈ 𝔚(S, Λ)` and every
presentation of `x` with s-finite measures, integrable densities and integer charges (not only
probability measures, `sliceRealisation_conj_eq`), `(α_β x)_Ξ = ∑ⱼ W δⱼ gⱼ(E_S - β) ι(Υⱼ)`. -/
theorem sliceRealisation_conj_eq_of_mem (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1)))
    {q : ℝ} (hrq : r * q = 2 * Real.pi) {site : Λ' → CubicalCell (ι → ℤ) ι k} {c : Λ' → ℤ}
    {x : Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s) {J : Type*} [Fintype J]
    {δ : J → EuclideanSpace ℝ S} {ν : J → Measure (EuclideanSpace ℝ S)} [∀ j, SFinite (ν j)]
    {h : J → EuclideanSpace ℝ S → ℂ} (hh : ∀ j, Integrable (h j) (ν j))
    (hδ : ∀ j, HasIntegerCharge k q s (δ j)) (Υ : J → Matrix (Finset Λ') (Finset Λ') ℂ)
    (hX : x = Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ')) δ ν h
      fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ j)) (β : EuclideanSpace ℝ S) :
    sliceRealisation e K hr φ s emb q (Lp.weyl (EuclideanSpace ℂ (Finset Λ')) β * x *
        Lp.weyl (EuclideanSpace ℂ (Finset Λ')) (-β)) =
      Lp.weylFibre (sliceElectric e (Finset K) hr (linkExtension φ s))
        (slicePhase e (Finset K) hr φ s) δ ν h
        (fun j ↦ Lp.fibreMatrix (fockLocalisation K emb (Υ j))) (-(2 * Real.pi)⁻¹ • β) := by
  obtain ⟨n, δ', ν', h', Υ', hν', hh', hδ', hx'⟩ :=
    exists_weylPresentation_hasIntegerCharge q site c hx
  have e1 := sliceRealisation_conj_eq emb hr hφ hs hrq hh' hδ' Υ' β
  rw [← hx'] at e1
  exact e1.trans (weylFibre_slice_eq_of_weylPresentation_eq emb hr hφ hs hrq hδ' hδ hh' hh Υ' Υ
    (hx'.symm.trans hX) _)

/-- **The translated realisations are multiplicative**: `(α_β x)_Ξ (α_β y)_Ξ = (α_β (x y))_Ξ`
for `x, y ∈ 𝔚(S, Λ)` (`weylFibre_slice_mul_of_weylPresentation_mul` at the fibre `-β/2π`). -/
theorem sliceRealisation_conj_mul (hr : 0 < r) (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1)))
    {q : ℝ} (hrq : r * q = 2 * Real.pi) {site : Λ' → CubicalCell (ι → ℤ) ι k} {c : Λ' → ℤ}
    {x y : Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s) (hy : y ∈ localWeylAlgebra k q site c s)
    (β : EuclideanSpace ℝ S) :
    sliceRealisation e K hr φ s emb q (Lp.weyl (EuclideanSpace ℂ (Finset Λ')) β * x *
        Lp.weyl (EuclideanSpace ℂ (Finset Λ')) (-β)) *
      sliceRealisation e K hr φ s emb q (Lp.weyl (EuclideanSpace ℂ (Finset Λ')) β * y *
        Lp.weyl (EuclideanSpace ℂ (Finset Λ')) (-β)) =
      sliceRealisation e K hr φ s emb q (Lp.weyl (EuclideanSpace ℂ (Finset Λ')) β * (x * y) *
        Lp.weyl (EuclideanSpace ℂ (Finset Λ')) (-β)) := by
  obtain ⟨n₁, δ₁, ν₁, h₁, Υ₁, hν₁, hh₁, hδ₁, h1⟩ :=
    exists_weylPresentation_hasIntegerCharge q site c hx
  obtain ⟨n₂, δ₂, ν₂, h₂, Υ₂, hν₂, hh₂, hδ₂, h2⟩ :=
    exists_weylPresentation_hasIntegerCharge q site c hy
  obtain ⟨n₃, δ₃, ν₃, h₃, Υ₃, hν₃, hh₃, hδ₃, h3⟩ :=
    exists_weylPresentation_hasIntegerCharge q site c (mul_mem hx hy)
  refine (congrArg₂ (· * ·)
    (sliceRealisation_conj_eq_of_mem emb hr hφ hs hrq hx hh₁ hδ₁ Υ₁ h1 β)
    (sliceRealisation_conj_eq_of_mem emb hr hφ hs hrq hy hh₂ hδ₂ Υ₂ h2 β)).trans
      (Eq.trans ?_ (sliceRealisation_conj_eq_of_mem emb hr hφ hs hrq (mul_mem hx hy) hh₃ hδ₃ Υ₃ h3
        β).symm)
  exact weylFibre_slice_mul_of_weylPresentation_mul emb hr hφ hs hrq hδ₁ hδ₂ hδ₃ hh₁ hh₂ hh₃ Υ₁ Υ₂
    Υ₃ (h1 ▸ h2 ▸ h3) _

omit [Fintype ι] in
open BoundedContinuousFunction in
/-- **The heat operator belongs to every local algebra**: `e^{-t|E_S|²} ∈ 𝔚(S, Λ)` (`t ≥ 0`), the
normal-form term of the Gaussian symbol `e^{-t|E|²}`, `δ = 0` and `Υ = 1`. -/
theorem fourierMultiplier_heatSymbol_mem_localWeylAlgebra (q : ℝ)
    (site : Λ' → CubicalCell (ι → ℤ) ι k) (c : Λ' → ℤ) {t : ℝ} (ht : 0 ≤ t) :
    Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ'))
        (Lp.heatSymbol (V := EuclideanSpace ℝ S) (EuclideanSpace ℂ (Finset Λ')) t ht) ∈
      localWeylAlgebra k q site c s := by
  have hpos := (LinearMap.isPositive_id (𝕜 := ℝ) (E := EuclideanSpace ℝ S)).smul_of_nonneg ht
  have h : Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ'))
      (Lp.heatSymbol (V := EuclideanSpace ℝ S) (EuclideanSpace ℂ (Finset Λ')) t ht) =
      (Lp.weylPair (EuclideanSpace ℝ S) (EuclideanSpace ℂ (Finset Λ'))).W 0 *
        (Lp.weylPair (EuclideanSpace ℝ S) (EuclideanSpace ℂ (Finset Λ'))).M
          (gaussian (t • LinearMap.id) hpos 0 0 • const (EuclideanSpace ℝ S) 1) := by
    change _ = Lp.weyl _ 0 * Lp.momentum _ _
    rw [Lp.weyl_zero, one_mul, Lp.momentum_gaussian_smul_const_one ht]
  rw [h]
  exact (Lp.weylPair (EuclideanSpace ℝ S) (EuclideanSpace ℂ (Finset Λ'))).W_mul_M_mem_subalgebra _
    (isGaussianSymbol_gaussian _ hpos 0 0) SetLike.GradedOne.one_mem

open BoundedContinuousFunction in
/-- **The electric heat on the slice space**: for `t > 0`,
`(e^{-t|E_S|²})_Ξ = ∫ k_t(-u) e^{i⟨u, E_S⟩} du`, `k_t = gaussianKernel (tI) 0` the heat kernel of
`ℝ^S` and `e^{i⟨u, E_S⟩}` the electric translations along the links. -/
theorem sliceRealisation_heat [DecidableEq S] (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1)))
    {q : ℝ} (hrq : r * q = 2 * Real.pi) {t : ℝ} (ht : 0 < t) :
    sliceRealisation e K hr φ s emb q (Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ'))
        (Lp.heatSymbol (V := EuclideanSpace ℝ S) (EuclideanSpace ℂ (Finset Λ')) t ht.le)) =
      Lp.twistedOp volume (fun u : EuclideanSpace ℝ S ↦ Matrix.gaussianKernel (t • 1) 0 (-u).ofLp)
        (sliceElectric e (Finset K) hr (linkExtension φ s)) 0 := by
  have hpos := (LinearMap.isPositive_id (𝕜 := ℝ) (E := EuclideanSpace ℝ S)).smul_of_nonneg ht.le
  obtain ⟨ν₀, h, hν₀, hh₀, hgh₀⟩ := (isGaussianSymbol_gaussian _ hpos 0 0).exists_eq_integral
  -- a family, so that the instance problems `∀ j, _ (ν j)` stay dependent
  obtain ⟨ν, rfl⟩ : ∃ ν : Fin 1 → Measure (EuclideanSpace ℝ S), ν 0 = ν₀ := ⟨fun _ ↦ ν₀, rfl⟩
  have hν : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦ Subsingleton.elim j 0 ▸ hν₀
  have hh : ∀ j, Integrable h (ν j) := fun j ↦ Subsingleton.elim j 0 ▸ hh₀
  have hgh : ∀ (j : Fin 1) ξ, gaussian _ hpos 0 0 ξ =
      ∫ u, h u * cexp (⟪u, ξ⟫ * I) ∂ν j := fun j ↦ Subsingleton.elim j 0 ▸ hgh₀
  have h0 : HasIntegerCharge k q s 0 := fun l ↦ ⟨0, by simp⟩
  have hk : Integrable fun u : EuclideanSpace ℝ S ↦ Matrix.gaussianKernel (t • 1) 0 (-u).ofLp :=
    (EuclideanSpace.integrable_gaussianKernel (Matrix.PosDef.one.smul ht) 0).comp_neg
  have hP : Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ')) (fun _ : Fin 1 ↦ 0) ν
      (fun _ ↦ h) (fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix (Finset Λ') _ ℂ)) =
      Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ'))
        (Lp.heatSymbol (V := EuclideanSpace ℝ S) (EuclideanSpace ℂ (Finset Λ')) t ht.le) := by
    rw [Lp.weylPresentation_eq_sum_weyl_mul_momentum _ hh (g := fun _ ↦ gaussian _ hpos 0 0) hgh,
      Fin.sum_univ_one, Lp.weyl_zero, one_mul, map_one, Lp.momentum_gaussian_smul_const_one ht.le]
  have hP' : Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ')) (fun _ : Fin 1 ↦ 0)
      (fun _ ↦ volume) (fun _ u ↦ Matrix.gaussianKernel (t • 1) 0 (-u).ofLp)
      (fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix (Finset Λ') _ ℂ)) =
      Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ'))
        (Lp.heatSymbol (V := EuclideanSpace ℝ S) (EuclideanSpace ℂ (Finset Λ')) t ht.le) := by
    rw [map_one]
    exact Lp.weylPresentation_heat ht
  have e1 := sliceRealisation_eq emb hr hφ hs hrq hh (fun _ ↦ h0) (fun _ ↦ 1)
  have e2 := weylFibre_slice_eq_of_weylPresentation_eq (ν' := fun _ ↦ volume) emb hr hφ hs hrq
      (fun _ ↦ h0) (fun _ ↦ h0) hh (fun _ ↦ hk) _ _ (hP.trans hP'.symm) 0
  refine (congrArg (sliceRealisation e K hr φ s emb q) hP.symm).trans (e1.trans (e2.trans ?_))
  simp only [Lp.weylFibre, Fin.sum_univ_one, slicePhase_zero, fockLocalisation_one,
    Lp.fibreMatrix_one]
  exact (ContinuousLinearMap.id_comp _).trans (ContinuousLinearMap.comp_id _)


open scoped BoundedContinuousFunction in
/-- **The heat-regularised realisation**: for `t > 0` and `x ∈ 𝔚(S, Λ)` written as a sum of
normal-form terms `x = ∑ⱼ e^{i⟨δⱼ, A⟩} aⱼ e^{-⟨E, Qⱼ E⟩ + ⟨λⱼ, E⟩} Υⱼ` with `Qⱼ ≥ 0` and integer
charges, `(e^{-t|E_S|²})_Ξ x_Ξ (e^{-t|E_S|²})_Ξ = ∑ⱼ W δⱼ (∫ κⱼ(u) e^{i⟨u, E_S⟩} du) ι(Υⱼ)`,
`κⱼ = regularizedDensity t Qⱼ λⱼ aⱼ δⱼ`: a translation integral along the links with the density
of the regularised kernel `k(A', A) = ∑ⱼ e^{i⟨δⱼ, A'⟩} κⱼ(A - A') Υⱼ` of
[LP1, eq:diag-regularized-kernel] on `L²(ℝ^S; 𝓕_Λ)`
(`MeasureTheory.Lp.heat_mul_sum_mul_heat_eq_weylPresentation`,
`MeasureTheory.Lp.regularizedKernel_eq`). -/
theorem sliceRealisation_heat_mul_mul_heat [DecidableEq S] (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1)))
    {q : ℝ} (hrq : r * q = 2 * Real.pi) {site : Λ' → CubicalCell (ι → ℤ) ι k} {c : Λ' → ℤ}
    {t : ℝ} (ht : 0 < t) {J : Type*} [Fintype J] {Q : J → Matrix S S ℝ}
    (hQ : ∀ j, (Q j).PosSemidef) (lam : J → S → ℂ) (a : J → ℂ) (δ : J → EuclideanSpace ℝ S)
    (Υ : J → Matrix (Finset Λ') (Finset Λ') ℂ)
    {u : J → EuclideanSpace ℝ S →ᵇ
      (EuclideanSpace ℂ (Finset Λ') →L[ℂ] EuclideanSpace ℂ (Finset Λ'))}
    (hu : ∀ j ξ, u j ξ =
      (a j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) • Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ j))
    (hδ : ∀ j, HasIntegerCharge k q s (δ j))
    (hx : ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j) ∈
      localWeylAlgebra k q site c s) :
    sliceRealisation e K hr φ s emb q (Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ'))
        (Lp.heatSymbol (V := EuclideanSpace ℝ S) (EuclideanSpace ℂ (Finset Λ')) t ht.le)) *
      sliceRealisation e K hr φ s emb q
        (∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j)) *
      sliceRealisation e K hr φ s emb q
        (Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ'))
          (Lp.heatSymbol (V := EuclideanSpace ℝ S) (EuclideanSpace ℂ (Finset Λ')) t ht.le)) =
      Lp.weylFibre (sliceElectric e (Finset K) hr (linkExtension φ s))
        (slicePhase e (Finset K) hr φ s) δ (fun _ ↦ volume)
        (fun j ↦ Lp.regularizedDensity t (Q j) (lam j) (a j) (δ j))
        (fun j ↦ Lp.fibreMatrix (fockLocalisation K emb (Υ j))) 0 := by
  have hheat := fourierMultiplier_heatSymbol_mem_localWeylAlgebra (s := s) q site c ht.le
  rw [← sliceRealisation_mul emb hr hφ hs hrq hheat hx,
    ← sliceRealisation_mul emb hr hφ hs hrq (mul_mem hheat hx) hheat]
  exact sliceRealisation_eq_of_mem emb hr hφ hs hrq (mul_mem (mul_mem hheat hx) hheat)
    (fun j ↦ Lp.integrable_regularizedDensity ht (hQ j) _ _ _) hδ Υ
    (Lp.heat_mul_sum_mul_heat_eq_weylPresentation ht hQ lam a δ _ hu)

open BoundedContinuousFunction in
/-- **The translated heat-regularised realisation** ([LP1, proof of
prop:diag-coordinate-insertions]: the kernel `e^{i⟨β, A' - A⟩} k(A', A)` is the operator
`e^{-t|E - β|²} (α_β x) e^{-t|E - β|²}`): for `t > 0`, `x ∈ 𝔚(S, Λ)` a sum of normal-form terms
as in `sliceRealisation_heat_mul_mul_heat` and `α_β y = e^{i⟨β, A⟩} y e^{-i⟨β, A⟩}`,
`(α_β e^{-t|E_S|²})_Ξ (α_β x)_Ξ (α_β e^{-t|E_S|²})_Ξ = ∑ⱼ W δⱼ g_{κⱼ}(E_S - β) ι(Υⱼ)`: the fibre
at `-β/2π` of the regularised presentation, `κⱼ = regularizedDensity t Qⱼ λⱼ aⱼ δⱼ`. -/
theorem sliceRealisation_conj_heat_mul_mul_heat [DecidableEq S] (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1)))
    {q : ℝ} (hrq : r * q = 2 * Real.pi) {site : Λ' → CubicalCell (ι → ℤ) ι k} {c : Λ' → ℤ}
    {t : ℝ} (ht : 0 < t) {J : Type*} [Fintype J] {Q : J → Matrix S S ℝ}
    (hQ : ∀ j, (Q j).PosSemidef) (lam : J → S → ℂ) (a : J → ℂ) (δ : J → EuclideanSpace ℝ S)
    (Υ : J → Matrix (Finset Λ') (Finset Λ') ℂ)
    {u : J → EuclideanSpace ℝ S →ᵇ
      (EuclideanSpace ℂ (Finset Λ') →L[ℂ] EuclideanSpace ℂ (Finset Λ'))}
    (hu : ∀ j ξ, u j ξ =
      (a j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) • Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ j))
    (hδ : ∀ j, HasIntegerCharge k q s (δ j))
    (hx : ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j) ∈
      localWeylAlgebra k q site c s)
    (β : EuclideanSpace ℝ S) :
    sliceRealisation e K hr φ s emb q (Lp.weyl (EuclideanSpace ℂ (Finset Λ')) β *
        Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ')) (Lp.heatSymbol
          (V := EuclideanSpace ℝ S) (EuclideanSpace ℂ (Finset Λ')) t ht.le) *
        Lp.weyl (EuclideanSpace ℂ (Finset Λ')) (-β)) *
      sliceRealisation e K hr φ s emb q (Lp.weyl (EuclideanSpace ℂ (Finset Λ')) β *
        (∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j)) *
        Lp.weyl (EuclideanSpace ℂ (Finset Λ')) (-β)) *
      sliceRealisation e K hr φ s emb q (Lp.weyl (EuclideanSpace ℂ (Finset Λ')) β *
        Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ')) (Lp.heatSymbol
          (V := EuclideanSpace ℝ S) (EuclideanSpace ℂ (Finset Λ')) t ht.le) *
        Lp.weyl (EuclideanSpace ℂ (Finset Λ')) (-β)) =
      Lp.weylFibre (sliceElectric e (Finset K) hr (linkExtension φ s))
        (slicePhase e (Finset K) hr φ s) δ (fun _ ↦ volume)
        (fun j ↦ Lp.regularizedDensity t (Q j) (lam j) (a j) (δ j))
        (fun j ↦ Lp.fibreMatrix (fockLocalisation K emb (Υ j))) (-(2 * Real.pi)⁻¹ • β) := by
  have hheat := fourierMultiplier_heatSymbol_mem_localWeylAlgebra (s := s) q site c ht.le
  refine (congrArg (· * _) (sliceRealisation_conj_mul emb hr hφ hs hrq hheat hx β)).trans
    ((sliceRealisation_conj_mul emb hr hφ hs hrq (mul_mem hheat hx) hheat β).trans ?_)
  exact sliceRealisation_conj_eq_of_mem emb hr hφ hs hrq (mul_mem (mul_mem hheat hx) hheat)
    (fun j ↦ Lp.integrable_regularizedDensity ht (hQ j) _ _ _) hδ Υ
    (Lp.heat_mul_sum_mul_heat_eq_weylPresentation ht hQ lam a δ _ hu) β

open BoundedContinuousFunction in
/-- **The translated heat-regularised realisation times the complementary heat is a translation
integral over all potentials** (the electric part of `K_{β,S}^{1/2} B K_{β,S}^{1/2}` in
[LP1, eq:diag-mixed-trace], before `P_G`): for link families `s, s'` partitioning the cells of the
torus (`hg`), `t, t' > 0` and `x` as in `sliceRealisation_conj_heat_mul_mul_heat`,
`(α_β e^{-t|E_S|²})_Ξ (α_β x)_Ξ (α_β e^{-t|E_S|²})_Ξ e^{-t'|E_{s'} - β'|²} =
∑ⱼ W δⱼ ι(Υⱼ) (∫ Hⱼ(A) τ_{[A]} dA)`, with
`Hⱼ(A) = κⱼ(A_s) 𝐞⟪A_s, -β/2π⟫ k_{t'}(-A_{s'}) 𝐞⟪A_{s'}, -β'/2π⟫`, `A_s` the reading of `A`
along `s` (`linkRead`), `κⱼ = regularizedDensity t Qⱼ λⱼ aⱼ δⱼ` and `k_{t'}` the heat kernel
(`weylFibre_comp_twistedOp_linkExtension`). -/
theorem sliceRealisation_conj_heat_mul_mul_heat_comp_twistedOp [DecidableEq S] (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i) {S' : Type*} [Fintype S'] [DecidableEq S']
    {s' : S' → CubicalCell (ι → ℤ) ι (k + 1)}
    (hg : Function.Bijective (Sum.elim (fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ :
      CubicalCell X ι (k + 1))) fun σ' ↦ ⟨φ (s' σ').site, (s' σ').dirs⟩))
    {q : ℝ} (hrq : r * q = 2 * Real.pi) {site : Λ' → CubicalCell (ι → ℤ) ι k} {c : Λ' → ℤ}
    {t : ℝ} (ht : 0 < t) {J : Type*} [Fintype J] {Q : J → Matrix S S ℝ}
    (hQ : ∀ j, (Q j).PosSemidef) (lam : J → S → ℂ) (a : J → ℂ) (δ : J → EuclideanSpace ℝ S)
    (Υ : J → Matrix (Finset Λ') (Finset Λ') ℂ)
    {u : J → EuclideanSpace ℝ S →ᵇ
      (EuclideanSpace ℂ (Finset Λ') →L[ℂ] EuclideanSpace ℂ (Finset Λ'))}
    (hu : ∀ j ξ, u j ξ =
      (a j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) • Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ j))
    (hδ : ∀ j, HasIntegerCharge k q s (δ j))
    (hx : ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j) ∈
      localWeylAlgebra k q site c s)
    (β : EuclideanSpace ℝ S) {t' : ℝ} (ht' : 0 < t') (β' : EuclideanSpace ℝ S') :
    (sliceRealisation e K hr φ s emb q (Lp.weyl (EuclideanSpace ℂ (Finset Λ')) β *
        Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ')) (Lp.heatSymbol
          (V := EuclideanSpace ℝ S) (EuclideanSpace ℂ (Finset Λ')) t ht.le) *
        Lp.weyl (EuclideanSpace ℂ (Finset Λ')) (-β)) *
      sliceRealisation e K hr φ s emb q (Lp.weyl (EuclideanSpace ℂ (Finset Λ')) β *
        (∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j)) *
        Lp.weyl (EuclideanSpace ℂ (Finset Λ')) (-β)) *
      sliceRealisation e K hr φ s emb q (Lp.weyl (EuclideanSpace ℂ (Finset Λ')) β *
        Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ')) (Lp.heatSymbol
          (V := EuclideanSpace ℝ S) (EuclideanSpace ℂ (Finset Λ')) t ht.le) *
        Lp.weyl (EuclideanSpace ℂ (Finset Λ')) (-β))) ∘L
      Lp.twistedOp volume (fun v : EuclideanSpace ℝ S' ↦ Matrix.gaussianKernel (t' • 1) 0 (-v).ofLp)
        (sliceElectric e (Finset K) hr (linkExtension φ s')) (-(2 * Real.pi)⁻¹ • β') =
    ∑ j, slicePhase e (Finset K) hr φ s (δ j) ∘L Lp.fibreMatrix (fockLocalisation K emb (Υ j)) ∘L
      ContinuousLinearMap.weakIntegral volume (fun A ↦
        (Lp.regularizedDensity t (Q j) (lam j) (a j) (δ j)
            (linkRead (k + 1) s fun b ↦ A ⟨φ b.site, b.dirs⟩) *
          ((Real.fourierChar ⟪linkRead (k + 1) s fun b ↦ A ⟨φ b.site, b.dirs⟩,
            -(2 * Real.pi)⁻¹ • β⟫ : Circle) : ℂ) *
          (Matrix.gaussianKernel (t' • 1) 0
              (-(linkRead (k + 1) s' fun b ↦ A ⟨φ b.site, b.dirs⟩)).ofLp *
            ((Real.fourierChar ⟪linkRead (k + 1) s' fun b ↦ A ⟨φ b.site, b.dirs⟩,
              -(2 * Real.pi)⁻¹ • β'⟫ : Circle) : ℂ))) •
        (sliceTranslation (Finset K) hr (realShift e r (k + 1) A) :
          Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K)) →L[ℂ]
            Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K)))) := by
  have hd (σ : S) (σ' : S') : (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1)) ≠
      ⟨φ (s' σ').site, (s' σ').dirs⟩ := fun h ↦ Sum.inl_ne_inr (hg.1 h)
  have hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1)) :=
    fun σ τ h ↦ Sum.inl_injective (hg.1 h)
  have hs' : Function.Injective fun σ' ↦
      (⟨φ (s' σ').site, (s' σ').dirs⟩ : CubicalCell X ι (k + 1)) :=
    fun σ τ h ↦ Sum.inr_injective (hg.1 h)
  have hk' : Integrable fun v : EuclideanSpace ℝ S' ↦ Matrix.gaussianKernel (t' • 1) 0 (-v).ofLp :=
    (EuclideanSpace.integrable_gaussianKernel (Matrix.PosDef.one.smul ht') 0).comp_neg
  refine (congrArg (· ∘L _) (sliceRealisation_conj_heat_mul_mul_heat emb hr hφ hs hrq ht hQ lam a
    δ Υ hu hδ hx β)).trans ?_
  refine weylFibre_comp_twistedOp_linkExtension hr hg δ
    (fun j ↦ Lp.integrable_regularizedDensity ht (hQ j) _ _ _) _ hk' _ _ fun j t₁ t₂ ↦ ?_
  beta_reduce
  rw [linkRead_linkExtension_add hs hd, add_comm (linkExtension φ s t₁),
    linkRead_linkExtension_add hs' fun σ' σ h ↦ hd σ σ' h.symm]

end Realisation

/-! ### Enlarging the links -/

section Enlargement

variable {S' : Type*} [Fintype S'] (ιS : S ↪ S')

/-- **The extension by zero** `ℝ^S → ℝ^{S'}` along an inclusion of link sets. -/
def linkInclusion : EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ S' :=
  LinearMap.toContinuousLinearMap ((WithLp.linearEquiv 2 ℝ (S' → ℝ)).symm.toLinearMap ∘ₗ
    Function.ExtendByZero.linearMap ℝ ℝ ιS ∘ₗ (WithLp.linearEquiv 2 ℝ (S → ℝ)).toLinearMap)

/-- **The restriction** `ℝ^{S'} → ℝ^S` along an inclusion of link sets. -/
def linkRestriction : EuclideanSpace ℝ S' →L[ℝ] EuclideanSpace ℝ S :=
  LinearMap.toContinuousLinearMap ((WithLp.linearEquiv 2 ℝ (S → ℝ)).symm.toLinearMap ∘ₗ
    LinearMap.funLeft ℝ ℝ ιS ∘ₗ (WithLp.linearEquiv 2 ℝ (S' → ℝ)).toLinearMap)

theorem linkRestriction_apply (v : EuclideanSpace ℝ S') (σ : S) :
    linkRestriction ιS v σ = v (ιS σ) :=
  rfl

theorem linkInclusion_apply (t : EuclideanSpace ℝ S) (σ : S) :
    linkInclusion ιS t (ιS σ) = t σ :=
  ιS.injective.extend_apply _ _ σ

theorem linkInclusion_apply_of_notMem (t : EuclideanSpace ℝ S) {σ' : S'}
    (h : σ' ∉ Set.range ιS) : linkInclusion ιS t σ' = 0 :=
  Function.extend_apply' _ _ σ' fun ⟨σ, hσ⟩ ↦ h ⟨σ, hσ⟩

theorem linkRestriction_linkInclusion (t : EuclideanSpace ℝ S) :
    linkRestriction ιS (linkInclusion ιS t) = t := by
  ext σ
  rw [linkRestriction_apply, linkInclusion_apply]

/-- A sum over `S'` of a multiple of an extension by zero is the sum over `S`. -/
theorem sum_linkInclusion_mul {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (t : EuclideanSpace ℝ S) (g : S' → M) :
    ∑ σ', linkInclusion ιS t σ' • g σ' = ∑ σ, t σ • g (ιS σ) :=
  (Fintype.sum_of_injective ιS ιS.injective _ _
    (fun σ' h ↦ by rw [linkInclusion_apply_of_notMem ιS t h, zero_smul])
    fun σ ↦ by rw [linkInclusion_apply]).symm

theorem inner_linkInclusion (t : EuclideanSpace ℝ S) (v : EuclideanSpace ℝ S') :
    ⟪linkInclusion ιS t, v⟫ = ⟪t, linkRestriction ιS v⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, linkRestriction_apply]
  simpa only [smul_eq_mul, mul_comm] using sum_linkInclusion_mul ιS t fun σ' ↦ v σ'

theorem measurableEmbedding_linkInclusion : MeasurableEmbedding (linkInclusion ιS) :=
  (LinearMap.isClosedEmbedding_of_injective
    (f := (linkInclusion ιS : EuclideanSpace ℝ S →ₗ[ℝ] EuclideanSpace ℝ S'))
    (LinearMap.ker_eq_bot.2 fun a b h ↦ by
      rw [← linkRestriction_linkInclusion ιS a, ← linkRestriction_linkInclusion ιS b]
      exact congrArg _ h)).measurableEmbedding

variable {s : S → CubicalCell (ι → ℤ) ι (k + 1)} {s' : S' → CubicalCell (ι → ℤ) ι (k + 1)}

omit [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] in
theorem linkRestriction_linkRead (hss : ∀ σ, s' (ιS σ) = s σ)
    (A : CubicalCell (ι → ℤ) ι (k + 1) → ℝ) :
    linkRestriction ιS (linkRead (k + 1) s' A) = linkRead (k + 1) s A := by
  ext σ
  rw [linkRestriction_apply]
  simp [linkRead, hss]

omit [AddCommGroup X] [Fintype X] [Fintype ι] in
/-- **Integer charges survive the extension by zero.** -/
theorem hasIntegerCharge_linkInclusion (hss : ∀ σ, s' (ιS σ) = s σ) {q : ℝ}
    {δ : EuclideanSpace ℝ S} (hδ : HasIntegerCharge k q s δ) :
    HasIntegerCharge k q s' (linkInclusion ιS δ) := fun l ↦ by
  obtain ⟨m, hm⟩ := hδ l
  exact ⟨m, by rw [inner_linkInclusion, linkRestriction_linkRead ιS hss, hm]⟩

omit [AddCommGroup X] [Fintype X] [Fintype ι] in
open scoped Classical in
/-- **The extension by zero commutes with enlarging the links**: `L_{s'} ∘ ι_S = L_s`. -/
theorem linkExtension_linkInclusion (hss : ∀ σ, s' (ιS σ) = s σ) (φ : (ι → ℤ) → X)
    (t : EuclideanSpace ℝ S) : linkExtension φ s' (linkInclusion ιS t) = linkExtension φ s t := by
  have key (u : EuclideanSpace ℝ S) : linkExtension φ s u =
      ∑ σ, u σ • Pi.single (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1)) (1 : ℝ) := by
    rw [linkExtension, LinearMap.sum_apply]
    rfl
  have key' (u : EuclideanSpace ℝ S') : linkExtension φ s' u =
      ∑ σ, u σ • Pi.single (⟨φ (s' σ).site, (s' σ).dirs⟩ : CubicalCell X ι (k + 1)) (1 : ℝ) := by
    rw [linkExtension, LinearMap.sum_apply]
    rfl
  rw [key, key', sum_linkInclusion_mul ιS t]
  simp only [hss]

variable {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I] [Finite I]

omit [MeasurableSingletonClass I] in
/-- **The electric translations along an enlarged link set** restrict to the original ones. -/
theorem sliceElectric_linkInclusion (hr : 0 < r) (hss : ∀ σ, s' (ιS σ) = s σ)
    (φ : (ι → ℤ) → X) (t : EuclideanSpace ℝ S) :
    sliceElectric e I hr (linkExtension φ s') (linkInclusion ιS t) =
      sliceElectric e I hr (linkExtension φ s) t := by
  simp only [sliceElectric, linkExtension_linkInclusion ιS hss]

omit [MeasurableSingletonClass I] [Finite I] in
/-- **The quotient phase of an extended exponent** is the phase of the exponent. -/
theorem slicePhase_linkInclusion (hr : 0 < r) (hss : ∀ σ, s' (ιS σ) = s σ)
    (φ : (ι → ℤ) → X) (δ : EuclideanSpace ℝ S) :
    slicePhase e I hr φ s' (linkInclusion ιS δ) = slicePhase e I hr φ s δ := by
  have h : slicePhaseFun e I (r := r) φ s' (linkInclusion ιS δ) =
      slicePhaseFun e I φ s δ := funext fun p ↦ by
    simp only [slicePhaseFun, inner_linkInclusion, linkRestriction_linkRead ιS hss]
  simp only [slicePhase, h]

/-- **The slice fibres of an enlarged presentation** are the fibres of the presentation, read at
the restricted frequency: pushing `(δ, ν, h)` forward along the extension by zero `ι_S`. -/
theorem weylFibre_slice_linkInclusion (hr : 0 < r) (hss : ∀ σ, s' (ιS σ) = s σ)
    (φ : (ι → ℤ) → X) {J : Type*} [Fintype J] {δ : J → EuclideanSpace ℝ S}
    {ν : J → Measure (EuclideanSpace ℝ S)} {h : J → EuclideanSpace ℝ S → ℂ}
    (ρ : J → Lp ℂ 2 (sliceMeasure e r (k + 1) I) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r (k + 1) I)) (hh : ∀ j, Integrable (h j) (ν j))
    (ξ : EuclideanSpace ℝ S') :
    Lp.weylFibre (sliceElectric e I hr (linkExtension φ s'))
        (slicePhase e I hr φ s') (fun j ↦ linkInclusion ιS (δ j))
        (fun j ↦ (ν j).map (linkInclusion ιS)) (fun j ↦ h j ∘ linkRestriction ιS) ρ ξ =
      Lp.weylFibre (sliceElectric e I hr (linkExtension φ s))
        (slicePhase e I hr φ s) δ ν h ρ (linkRestriction ιS ξ) := by
  rw [Lp.weylFibre_map ρ (measurableEmbedding_linkInclusion ιS) (linkRestriction_linkInclusion ιS)
    (inner_linkInclusion ιS) hh (norm_sliceElectric_le hr)
    (stronglyMeasurable_inner_sliceElectric hr) ξ]
  have hT : (sliceElectric e I hr (linkExtension φ s') ∘ linkInclusion ιS) =
      sliceElectric e I hr (linkExtension φ s) :=
    funext (sliceElectric_linkInclusion ιS hr hss φ)
  have hW : (slicePhase e I hr φ s' ∘ linkInclusion ιS) = slicePhase e I hr φ s :=
    funext (slicePhase_linkInclusion ιS hr hss φ)
  rw [hT, hW]

end Enlargement

/-! ### The enlarged algebra -/

section EnlargedGrading

open ExteriorAlgebra

variable {S' : Type*} [Fintype S'] (ιS : S ↪ S') {Λ'' : Type*} [LinearOrder Λ''] [Fintype Λ'']
  (ιΛ : Λ' ↪ Λ'') {s : S → CubicalCell (ι → ℤ) ι (k + 1)} {s' : S' → CubicalCell (ι → ℤ) ι (k + 1)}
  {site : Λ' → CubicalCell (ι → ℤ) ι k} {c : Λ' → ℤ} {site'' : Λ'' → CubicalCell (ι → ℤ) ι k}
  {c'' : Λ'' → ℤ}

omit [LinearOrder ι] [Fintype ι] [LinearOrder Λ'] [Fintype Λ''] in
/-- **The gauge phase of a split occupation** `ι_Λ(A) ∪ B`, `B` outside `ι_Λ(Λ')`, for modes
whose sites and charges restrict along `ι_Λ`. -/
theorem fockGaugePhase_map_union (q : ℝ) (hsite : ∀ l, site'' (ιΛ l) = site l)
    (hc : ∀ l, c'' (ιΛ l) = c l) (a : CubicalCell (ι → ℤ) ι k → ℝ) (A : Finset Λ')
    {B : Finset Λ''} (hB : Disjoint B (Finset.univ.map ιΛ)) :
    fockGaugePhase q site'' c'' a (A.map ιΛ ∪ B) =
      fockGaugePhase q site c a A + fockGaugePhase q site'' c'' a B := by
  have hd : Disjoint (A.map ιΛ) B :=
    hB.symm.mono_left (Finset.map_subset_map.2 (Finset.subset_univ A))
  simp only [fockGaugePhase, Finset.sum_union hd, Finset.sum_map, hsite, hc, mul_add]

omit [Fintype ι] in
/-- **The Fock localisation keeps the gauge grade**: a local Fock operator of grade `δ` localises
along `ι_Λ` to an operator of grade `ι_S δ` for the enlarged links and modes. -/
theorem toEuclideanCLM_fockLocalisation_mem_gaugeGrading (hss : ∀ σ, s' (ιS σ) = s σ)
    (hsite : ∀ l, site'' (ιΛ l) = site l) (hc : ∀ l, c'' (ιΛ l) = c l) {q : ℝ}
    {δ : EuclideanSpace ℝ S} {M : Matrix (Finset Λ') (Finset Λ') ℂ}
    (hM : Matrix.toEuclideanCLM (𝕜 := ℂ) M ∈
      gaugeGrading (fockGauge q site c) (linkCoboundary k s).toAddMonoidHom δ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (fockLocalisation Λ'' ιΛ M) ∈
      gaugeGrading (fockGauge q site'' c'') (linkCoboundary k s').toAddMonoidHom
        (linkInclusion ιS δ) := by
  intro a
  have he : ⟪linkInclusion ιS δ, linkCoboundary k s' a⟫ = ⟪δ, linkCoboundary k s a⟫ := by
    rw [inner_linkInclusion]
    simp only [linkCoboundary, LinearMap.comp_apply]
    rw [linkRestriction_linkRead ιS hss]
  have hent (A B : Finset Λ') : cexp (fockGaugePhase q site c a A * I) * M A B =
      cexp (⟪δ, linkCoboundary k s a⟫ * I) * (M A B * cexp (fockGaugePhase q site c a B * I)) := by
    have h := congrArg (fun T ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Finset Λ')).symm T A B)
      (hM a)
    simpa only [map_mul, map_smul, fockGauge, StarAlgEquiv.symm_apply_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
      LinearMap.toAddMonoidHom_coe] using h
  have key : Matrix.diagonal (fun A ↦ cexp (fockGaugePhase q site'' c'' a A * I)) *
      fockLocalisation Λ'' ιΛ M = cexp (⟪δ, linkCoboundary k s a⟫ * I) •
        (fockLocalisation Λ'' ιΛ M *
          Matrix.diagonal fun A ↦ cexp (fockGaugePhase q site'' c'' a A * I)) := by
    ext S T
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    obtain ⟨A, hA⟩ := exists_eq_map_union_sdiff ιΛ S
    obtain ⟨A', hA'⟩ := exists_eq_map_union_sdiff ιΛ T
    have hb : Disjoint (S \ Finset.univ.map ιΛ) (Finset.univ.map ιΛ) := Finset.sdiff_disjoint
    have hb' : Disjoint (T \ Finset.univ.map ιΛ) (Finset.univ.map ιΛ) := Finset.sdiff_disjoint
    generalize S \ Finset.univ.map ιΛ = b at hA hb
    generalize T \ Finset.univ.map ιΛ = b' at hA' hb'
    subst hA hA'
    rw [fockLocalisation_map_union ιΛ M hb hb' A A']
    by_cases hbb : b = b'
    · subst hbb
      rw [Matrix.one_apply_eq, fockGaugePhase_map_union ιΛ q hsite hc a A hb,
        fockGaugePhase_map_union ιΛ q hsite hc a A' hb, ofReal_add, ofReal_add, add_mul, add_mul,
        Complex.exp_add, Complex.exp_add]
      linear_combination (reorderSign (A.map ιΛ) b * invSign ιΛ A *
        (reorderSign (A'.map ιΛ) b * invSign ιΛ A') *
        cexp (fockGaugePhase q site'' c'' a b * I)) * hent A A'
    · rw [Matrix.one_apply_ne hbb]
      ring
  simp only [fockGauge, LinearMap.toAddMonoidHom_coe, he]
  rw [← map_mul, ← map_mul, ← map_smul, key]

end EnlargedGrading

end Local

universe u v w w'

section CrossSection

variable (ι : Type u) [LinearOrder ι] (k : ℕ) {S : Type w}
  (s : S → CubicalCell (ι → ℤ) ι (k + 1)) (Λ' : Type v) (q : ℝ)

/-- **An admissible cross-section** of the links `s` and the local modes `Λ'` at charge `q`
([LP1, eq:diag-sharp-norm]): a torus `X` with generators `e`, covered by `φ : ℤᵈ → X`
(`φ (x + eᵢ) = φ x + e i`), on which the links are distinct, the period `r` with `r q = 2π`, and the
crossing modes `K` into which the local modes embed. -/
structure SliceCrossSection where
  /-- The torus. -/
  X : Type u
  [addCommGroup : AddCommGroup X]
  [fintype : Fintype X]
  /-- The generators of the torus. -/
  e : ι → X
  /-- The covering of the torus by `ℤᵈ`. -/
  φ : (ι → ℤ) → X
  map_add_single : ∀ x i, φ (x + Pi.single i 1) = φ x + e i
  injective_link :
    Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1))
  /-- The period `r_q = 2π / q`. -/
  r : ℝ
  pos : 0 < r
  mul_charge : r * q = 2 * Real.pi
  /-- The crossing modes. -/
  K : Type v
  [linearOrder : LinearOrder K]
  [fintypeK : Fintype K]
  [measurableSpace : MeasurableSpace (Finset K)]
  [measurableSingletonClass : MeasurableSingletonClass (Finset K)]
  /-- The embedding of the local modes into the crossing modes. -/
  emb : Λ' ↪ K

attribute [instance] SliceCrossSection.addCommGroup SliceCrossSection.fintype
  SliceCrossSection.linearOrder SliceCrossSection.fintypeK SliceCrossSection.measurableSpace
  SliceCrossSection.measurableSingletonClass

variable {ι k s Λ' q}

/-- **The cubic cross-section** `(ℤ/M)^d` of links with distinct reductions mod `M`: generators
`eᵢ`, the reduction `ℤᵈ → (ℤ/M)^d`, period `2π / q`, crossing modes `Λ'`. -/
def SliceCrossSection.ofZMod [Fintype ι] [Fintype Λ'] [LinearOrder Λ'] (M : ℕ) [NeZero M]
    (hq : 0 < q)
    (hM : Function.Injective fun σ ↦
      (⟨ZMod.torusCast M (s σ).site, (s σ).dirs⟩ : CubicalCell (ι → ZMod M) ι (k + 1))) :
    SliceCrossSection ι k s Λ' q where
  X := ι → ZMod M
  e i := Pi.single i 1
  φ := ZMod.torusCast M
  map_add_single x i := by rw [map_add, ZMod.torusCast_single]
  injective_link := hM
  r := 2 * Real.pi / q
  pos := div_pos Real.two_pi_pos hq
  mul_charge := div_mul_cancel₀ _ hq.ne'
  K := Λ'
  emb := Function.Embedding.refl Λ'

omit [LinearOrder ι] in
/-- **Distinct links have distinct reductions mod a large `M`.** -/
theorem exists_injective_torusCast [Finite ι] [Finite S] (hs : Function.Injective s) :
    ∃ M : ℕ, 0 < M ∧ Function.Injective fun σ ↦
      (⟨ZMod.torusCast M (s σ).site, (s σ).dirs⟩ : CubicalCell (ι → ZMod M) ι (k + 1)) := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite S
  set M := 1 + ∑ σ, ∑ σ', ∑ i, ((s σ).site i - (s σ').site i).natAbs with hM
  refine ⟨M, by omega, fun σ σ' h ↦ hs ?_⟩
  simp only [CubicalCell.mk.injEq] at h
  refine CubicalCell.ext (funext fun i ↦ ?_) h.2
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun h.1 i)
  have h1 : ((s σ').site i - (s σ).site i).natAbs ≤
      ∑ j, ((s σ').site j - (s σ).site j).natAbs :=
    Finset.single_le_sum (f := fun j ↦ ((s σ').site j - (s σ).site j).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have h2 : ∑ j, ((s σ').site j - (s σ).site j).natAbs ≤
      ∑ τ, ∑ j, ((s σ').site j - (s τ).site j).natAbs :=
    Finset.single_le_sum (f := fun τ ↦ ∑ j, ((s σ').site j - (s τ).site j).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ σ)
  have h3 : ∑ τ, ∑ j, ((s σ').site j - (s τ).site j).natAbs ≤
      ∑ τ', ∑ τ, ∑ j, ((s τ').site j - (s τ).site j).natAbs :=
    Finset.single_le_sum (f := fun τ' ↦ ∑ τ, ∑ j, ((s τ').site j - (s τ).site j).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ σ')
  have hlt : ((s σ').site i - (s σ).site i).natAbs < (M : ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    omega
  linarith [Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hlt]

/-- **Admissible cross-sections exist** for distinct links at positive charge: the cubic torus
`(ℤ/M)^d` of a large `M` (`SliceCrossSection.ofZMod`). -/
theorem SliceCrossSection.nonempty [Finite ι] [Finite S] [Finite Λ'] [LinearOrder Λ']
    (hs : Function.Injective s) (hq : 0 < q) : Nonempty (SliceCrossSection ι k s Λ' q) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite Λ'
  obtain ⟨M, hM, h⟩ := exists_injective_torusCast (k := k) hs
  have : NeZero M := ⟨hM.ne'⟩
  exact ⟨.ofZMod M hq h⟩

end CrossSection

section SharpNorm

variable {ι : Type u} [LinearOrder ι] [Fintype ι] {k : ℕ} {q : ℝ} {S : Type w} [Fintype S]
  {s : S → CubicalCell (ι → ℤ) ι (k + 1)} {Λ' : Type v} [LinearOrder Λ'] [Fintype Λ']

variable (k q s) in
/-- **The local norm** `‖x‖_# = sup_{Ξ, β} ‖(α_β x)_Ξ‖` of [LP1, eq:diag-sharp-norm]: the supremum
of the quotient realisations (`sliceRealisation`) of `α_β x = e^{i⟨β, A⟩} x e^{-i⟨β, A⟩}` over the
admissible cross-sections `Ξ` (`SliceCrossSection`) and all `β ∈ ℝ^S`. -/
def sliceSharpNorm
    (x : Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))) : ℝ :=
  ⨆ (Ξ : SliceCrossSection ι k s Λ' q) (β : EuclideanSpace ℝ S),
    ‖sliceRealisation Ξ.e Ξ.K Ξ.pos Ξ.φ s Ξ.emb q (Lp.weyl (EuclideanSpace ℂ (Finset Λ')) β * x *
      Lp.weyl (EuclideanSpace ℂ (Finset Λ')) (-β))‖

/-- **The local norm is the operator norm** once an admissible cross-section exists: every
cross-section gives `sup_β ‖(α_β x)_Ξ‖ = ‖x‖` (`iSup_norm_sliceRealisation_eq`). -/
theorem sliceSharpNorm_eq_of_nonempty [Nonempty (SliceCrossSection ι k s Λ' q)]
    {site : Λ' → CubicalCell (ι → ℤ) ι k} {c : Λ' → ℤ}
    {x : Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s) : sliceSharpNorm k q s x = ‖x‖ :=
  (iSup_congr fun Ξ : SliceCrossSection ι k s Λ' q ↦ iSup_norm_sliceRealisation_eq Ξ.emb Ξ.pos
    Ξ.map_add_single Ξ.injective_link Ξ.mul_charge hx).trans ciSup_const

/-- **The local norm of a presentation** with probability measures and integer charges is its
operator norm, once an admissible cross-section exists. -/
theorem sliceSharpNorm_weylPresentation_eq [Nonempty (SliceCrossSection ι k s Λ' q)] {n : ℕ}
    {δ : Fin n → EuclideanSpace ℝ S} {ν : Fin n → Measure (EuclideanSpace ℝ S)}
    [∀ j, IsProbabilityMeasure (ν j)] {h : Fin n → EuclideanSpace ℝ S → ℂ}
    (hh : ∀ j, Integrable (h j) (ν j)) (hδ : ∀ j, HasIntegerCharge k q s (δ j))
    (Υ : Fin n → Matrix (Finset Λ') (Finset Λ') ℂ) :
    sliceSharpNorm k q s (Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ')) δ ν h
        fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ j)) =
      ‖Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ')) δ ν h
        fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ j)‖ :=
  (iSup_congr fun Ξ : SliceCrossSection ι k s Λ' q ↦
    iSup_norm_sliceRealisation_weylPresentation_eq Ξ.emb Ξ.pos Ξ.map_add_single Ξ.injective_link
      Ξ.mul_charge hh hδ Υ).trans ciSup_const

/-- **The local norm does not depend on the class of cross-sections**: over any nonempty class `P`
of admissible cross-sections (for instance the cubic cross-sections `SliceCrossSection.ofZMod`
containing the support hull), `sup_{Ξ ∈ P, β} ‖(α_β x)_Ξ‖ = ‖x‖`. -/
theorem iSup_subtype_norm_sliceRealisation_eq {P : SliceCrossSection ι k s Λ' q → Prop}
    (hP : ∃ Ξ, P Ξ) {site : Λ' → CubicalCell (ι → ℤ) ι k} {c : Λ' → ℤ}
    {x : Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s) :
    ⨆ (Ξ : {Ξ // P Ξ}) (β : EuclideanSpace ℝ S),
      ‖sliceRealisation Ξ.1.e Ξ.1.K Ξ.1.pos Ξ.1.φ s Ξ.1.emb q
        (Lp.weyl (EuclideanSpace ℂ (Finset Λ')) β * x *
          Lp.weyl (EuclideanSpace ℂ (Finset Λ')) (-β))‖ = ‖x‖ :=
  have : Nonempty {Ξ // P Ξ} := hP.elim fun Ξ h ↦ ⟨⟨Ξ, h⟩⟩
  (iSup_congr fun Ξ : {Ξ // P Ξ} ↦ iSup_norm_sliceRealisation_eq Ξ.1.emb Ξ.1.pos
    Ξ.1.map_add_single Ξ.1.injective_link Ξ.1.mul_charge hx).trans ciSup_const

/-- **[LP1, prop:diag-local-norm]**, the supremum identity: for distinct links, `q > 0` and
`x ∈ 𝔚(S, Λ)`, `‖x‖_# = ‖x‖_{𝓛(L²(ℝ^S; 𝓕_Λ))}`. -/
theorem sliceSharpNorm_eq (hs : Function.Injective s) (hq : 0 < q)
    {site : Λ' → CubicalCell (ι → ℤ) ι k} {c : Λ' → ℤ}
    {x : Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s) : sliceSharpNorm k q s x = ‖x‖ :=
  have := SliceCrossSection.nonempty (Λ' := Λ') (k := k) hs hq
  sliceSharpNorm_eq_of_nonempty hx

/-- **Every quotient realisation is bounded by the local norm** (the last clause of
[LP1, prop:diag-local-norm]): `‖(α_β x)_Ξ‖ ≤ ‖x‖_#` for `x ∈ 𝔚(S, Λ)`, every admissible
cross-section `Ξ` and every `β`. -/
theorem norm_sliceRealisation_le_sliceSharpNorm {site : Λ' → CubicalCell (ι → ℤ) ι k} {c : Λ' → ℤ}
    {x : Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s) (Ξ : SliceCrossSection ι k s Λ' q)
    (β : EuclideanSpace ℝ S) :
    ‖sliceRealisation Ξ.e Ξ.K Ξ.pos Ξ.φ s Ξ.emb q (Lp.weyl (EuclideanSpace ℂ (Finset Λ')) β * x *
      Lp.weyl (EuclideanSpace ℂ (Finset Λ')) (-β))‖ ≤ sliceSharpNorm k q s x := by
  have : Nonempty (SliceCrossSection ι k s Λ' q) := ⟨Ξ⟩
  rw [sliceSharpNorm_eq_of_nonempty hx]
  exact norm_sliceRealisation_le Ξ.emb Ξ.pos Ξ.map_add_single Ξ.injective_link Ξ.mul_charge hx β

/-- **`‖·‖_#` is the C*-norm of `𝔚(S, Λ)`** ([LP1, prop:diag-local-norm]): on the star subalgebra
`𝔚(S, Λ)` of `𝓛(L²(ℝ^S; 𝓕_Λ))`, a C*-algebra (`StarSubalgebra.to_cstarRing`), `‖x‖_#` is the
norm. -/
theorem sliceSharpNorm_coe (hs : Function.Injective s) (hq : 0 < q)
    {site : Λ' → CubicalCell (ι → ℤ) ι k} {c : Λ' → ℤ} (x : localWeylAlgebra k q site c s) :
    sliceSharpNorm k q s (x : Lp (EuclideanSpace ℂ (Finset Λ')) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
        Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))) = ‖x‖ :=
  sliceSharpNorm_eq hs hq x.2

/-- **The C*-identity for `‖·‖_#`** ([LP1, prop:diag-local-norm]):
`‖x⋆ x‖_# = ‖x‖_# ‖x‖_#` on `𝔚(S, Λ)`. -/
theorem sliceSharpNorm_star_mul_self (hs : Function.Injective s) (hq : 0 < q)
    {site : Λ' → CubicalCell (ι → ℤ) ι k} {c : Λ' → ℤ}
    {x : Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s) :
    sliceSharpNorm k q s (star x * x) = sliceSharpNorm k q s x * sliceSharpNorm k q s x := by
  rw [sliceSharpNorm_eq hs hq (mul_mem (star_mem hx) hx), sliceSharpNorm_eq hs hq hx,
    CStarRing.norm_star_mul_self]

/-- **`‖1‖_# = 1`** ([LP1, prop:diag-local-norm]). -/
theorem sliceSharpNorm_one (hs : Function.Injective s) (hq : 0 < q)
    (site : Λ' → CubicalCell (ι → ℤ) ι k) (c : Λ' → ℤ) :
    sliceSharpNorm k q s
      (1 : Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
        Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))) = 1 := by
  rw [sliceSharpNorm_eq hs hq (one_mem (localWeylAlgebra k q site c s))]
  have hb := measurableSet_ball (x := (0 : EuclideanSpace ℝ S)) (ε := 1)
  have hfin : volume (Metric.ball (0 : EuclideanSpace ℝ S) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hpos : volume (Metric.ball (0 : EuclideanSpace ℝ S) 1) ≠ 0 :=
    (Metric.measure_ball_pos _ _ one_pos).ne'
  have : Nontrivial
      (Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))) := by
    refine nontrivial_of_ne (indicatorConstLp 2 hb hfin
      (EuclideanSpace.single (∅ : Finset Λ') (1 : ℂ))) 0 fun h ↦ ?_
    have h' := congrArg norm h
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, PiLp.norm_single,
      norm_one, one_mul, norm_zero] at h'
    exact (Real.rpow_pos_of_pos (ENNReal.toReal_pos hpos hfin) _).ne' h'
  exact norm_one

end SharpNorm

section RealisationHom

variable {ι : Type u} [LinearOrder ι] [Fintype ι] {k : ℕ} {q : ℝ} {S : Type w} [Fintype S]
  {s : S → CubicalCell (ι → ℤ) ι (k + 1)} {Λ' : Type v} [LinearOrder Λ'] [Fintype Λ']

/-- **The quotient realisation at a cross-section is a unital `*`-homomorphism**
`𝔚(S, Λ) → 𝓛(H^l)`, `x ↦ x_Ξ` ([LP1, §7.1]: "the same formulas define `X_Ξ`"):
`sliceRealisation_mul`, `sliceRealisation_star`, `sliceRealisation_add`,
`sliceRealisation_algebraMap`. -/
def SliceCrossSection.realisation (Ξ : SliceCrossSection ι k s Λ' q)
    (site : Λ' → CubicalCell (ι → ℤ) ι k) (c : Λ' → ℤ) :
    localWeylAlgebra k q site c s →⋆ₐ[ℂ]
      (Lp ℂ 2 (sliceMeasure Ξ.e Ξ.r (k + 1) (Finset Ξ.K)) →L[ℂ]
        Lp ℂ 2 (sliceMeasure Ξ.e Ξ.r (k + 1) (Finset Ξ.K))) where
  toFun x := sliceRealisation Ξ.e Ξ.K Ξ.pos Ξ.φ s Ξ.emb q x
  map_one' := (congrArg (sliceRealisation Ξ.e Ξ.K Ξ.pos Ξ.φ s Ξ.emb q) (map_one (algebraMap ℂ
      (Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
        Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))))).symm).trans
    ((sliceRealisation_algebraMap Ξ.emb Ξ.pos Ξ.map_add_single Ξ.injective_link Ξ.mul_charge
      1).trans (map_one _))
  map_mul' x y := sliceRealisation_mul Ξ.emb Ξ.pos Ξ.map_add_single Ξ.injective_link
    Ξ.mul_charge x.2 y.2
  map_zero' := (congrArg (sliceRealisation Ξ.e Ξ.K Ξ.pos Ξ.φ s Ξ.emb q) (map_zero (algebraMap ℂ
      (Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
        Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))))).symm).trans
    ((sliceRealisation_algebraMap Ξ.emb Ξ.pos Ξ.map_add_single Ξ.injective_link Ξ.mul_charge
      0).trans (map_zero _))
  map_add' x y := sliceRealisation_add Ξ.emb Ξ.pos Ξ.map_add_single Ξ.injective_link
    Ξ.mul_charge x.2 y.2
  commutes' z := sliceRealisation_algebraMap Ξ.emb Ξ.pos Ξ.map_add_single Ξ.injective_link
    Ξ.mul_charge z
  map_star' x := sliceRealisation_star Ξ.emb Ξ.pos Ξ.map_add_single Ξ.injective_link
    Ξ.mul_charge x.2

theorem SliceCrossSection.realisation_apply (Ξ : SliceCrossSection ι k s Λ' q)
    (site : Λ' → CubicalCell (ι → ℤ) ι k) (c : Λ' → ℤ) (x : localWeylAlgebra k q site c s) :
    Ξ.realisation site c x = sliceRealisation Ξ.e Ξ.K Ξ.pos Ξ.φ s Ξ.emb q x :=
  rfl

end RealisationHom

section EnlargedNorm

variable {ι : Type u} [LinearOrder ι] [Finite ι] {k : ℕ} {q : ℝ} {S : Type w} [Fintype S]
  {S' : Type w'} [Fintype S'] {s : S → CubicalCell (ι → ℤ) ι (k + 1)}
  {s' : S' → CubicalCell (ι → ℤ) ι (k + 1)} {Λ' : Type*} [LinearOrder Λ'] [Fintype Λ']
  {Λ'' : Type v} [LinearOrder Λ''] [Fintype Λ'']

/-- **The norm is unchanged by enlarging `S, Λ`** ([LP1, prop:diag-local-norm], at a
presentation): for links `s = s' ∘ ι_S` and modes `ι_Λ : Λ' ↪ Λ''`, the presentation pushed forward
along the extension by zero of the exponents and symbols and the Fock localisation of the matrices
has the same norm on `L²(ℝ^{S'}; 𝓕_{Λ''})` as on `L²(ℝ^S; 𝓕_Λ)`. Both are the supremum of the
fibres at one cross-section of `s'` (`iSup_norm_weylFibre_slice_eq`), and the fibres agree
(`weylFibre_slice_linkInclusion`, `fockLocalisation_refl`). -/
theorem norm_weylPresentation_linkInclusion (hs' : Function.Injective s') (hq : 0 < q)
    (ιS : S ↪ S') (hss : ∀ σ, s' (ιS σ) = s σ) (ιΛ : Λ' ↪ Λ'') {J : Type*} [Fintype J]
    {δ : J → EuclideanSpace ℝ S} {ν : J → Measure (EuclideanSpace ℝ S)} [∀ j, SFinite (ν j)]
    {h : J → EuclideanSpace ℝ S → ℂ} (hh : ∀ j, Integrable (h j) (ν j))
    (hδ : ∀ j, HasIntegerCharge k q s (δ j)) (Υ : J → Matrix (Finset Λ') (Finset Λ') ℂ) :
    ‖Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ'')) (fun j ↦ linkInclusion ιS (δ j))
        (fun j ↦ (ν j).map (linkInclusion ιS)) (fun j ↦ h j ∘ linkRestriction ιS)
        (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (fockLocalisation Λ'' ιΛ (Υ j)))‖ =
      ‖Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ')) δ ν h
        fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ j)‖ := by
  have := Fintype.ofFinite ι
  obtain ⟨Ξ⟩ := SliceCrossSection.nonempty (Λ' := Λ'') (k := k) hs' hq
  have hs : Function.Injective fun σ ↦ (⟨Ξ.φ (s σ).site, (s σ).dirs⟩ : CubicalCell Ξ.X ι (k + 1)) :=
    fun a b hab ↦ ιS.injective (Ξ.injective_link (by simpa only [hss] using hab))
  have hh' (j : J) : Integrable (h j ∘ linkRestriction ιS) ((ν j).map (linkInclusion ιS)) := by
    rw [(measurableEmbedding_linkInclusion ιS).integrable_map_iff]
    simpa only [Function.comp_def, linkRestriction_linkInclusion] using hh j
  have hfib (ξ : EuclideanSpace ℝ S') :
      Lp.weylFibre (sliceElectric Ξ.e (Finset Λ'') Ξ.pos (linkExtension Ξ.φ s'))
        (slicePhase Ξ.e (Finset Λ'') Ξ.pos Ξ.φ s') (fun j ↦ linkInclusion ιS (δ j))
        (fun j ↦ (ν j).map (linkInclusion ιS)) (fun j ↦ h j ∘ linkRestriction ιS)
        (fun j ↦ Lp.fibreMatrix (fockLocalisation Λ'' (Function.Embedding.refl Λ'')
          (fockLocalisation Λ'' ιΛ (Υ j)))) ξ =
      Lp.weylFibre (sliceElectric Ξ.e (Finset Λ'') Ξ.pos (linkExtension Ξ.φ s))
        (slicePhase Ξ.e (Finset Λ'') Ξ.pos Ξ.φ s) δ ν h
        (fun j ↦ Lp.fibreMatrix (fockLocalisation Λ'' ιΛ (Υ j))) (linkRestriction ιS ξ) := by
    simp only [fockLocalisation_refl]
    exact weylFibre_slice_linkInclusion ιS Ξ.pos hss Ξ.φ _ hh ξ
  refine (iSup_norm_weylFibre_slice_eq (K := Λ'') (Function.Embedding.refl Λ'') Ξ.pos
    Ξ.map_add_single Ξ.injective_link Ξ.mul_charge
    (fun j ↦ hasIntegerCharge_linkInclusion ιS hss (hδ j)) hh' _).symm.trans
    (((iSup_congr fun ξ ↦ congrArg norm (hfib ξ)).trans ?_).trans
      (iSup_norm_weylFibre_slice_eq (K := Λ'') ιΛ Ξ.pos Ξ.map_add_single hs Ξ.mul_charge hδ hh Υ))
  exact Function.Surjective.iSup_comp (α := ℝ) (f := linkRestriction ιS)
    (fun ξ ↦ ⟨linkInclusion ιS ξ, linkRestriction_linkInclusion ιS ξ⟩) fun ξ ↦
      ‖Lp.weylFibre (sliceElectric Ξ.e (Finset Λ'') Ξ.pos (linkExtension Ξ.φ s))
        (slicePhase Ξ.e (Finset Λ'') Ξ.pos Ξ.φ s) δ ν h
        (fun j ↦ Lp.fibreMatrix (fockLocalisation Λ'' ιΛ (Υ j))) ξ‖

variable (k q s) in
/-- **The enlargements of an operator**: `y` is the push-forward, along the extension by zero `ι_S`
of the exponents and symbols and the Fock localisation `ι_Λ` of the matrices, of a presentation of
`x` with probability measures and integer charges. -/
def IsWeylEnlargement (ιS : S ↪ S') (ιΛ : Λ' ↪ Λ'')
    (x : Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)))
    (y : Lp (EuclideanSpace ℂ (Finset Λ'')) 2 (volume : Measure (EuclideanSpace ℝ S')) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ'')) 2 (volume : Measure (EuclideanSpace ℝ S'))) : Prop :=
  ∃ (n : ℕ) (δ : Fin n → EuclideanSpace ℝ S) (ν : Fin n → Measure (EuclideanSpace ℝ S))
    (h : Fin n → EuclideanSpace ℝ S → ℂ) (Υ : Fin n → Matrix (Finset Λ') (Finset Λ') ℂ),
    (∀ j, IsProbabilityMeasure (ν j)) ∧ (∀ j, Integrable (h j) (ν j)) ∧
    (∀ j, HasIntegerCharge k q s (δ j)) ∧
    x = Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ')) δ ν h
      (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ j)) ∧
    y = Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ'')) (fun j ↦ linkInclusion ιS (δ j))
      (fun j ↦ (ν j).map (linkInclusion ιS)) (fun j ↦ h j ∘ linkRestriction ιS)
      (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (fockLocalisation Λ'' ιΛ (Υ j)))

variable (k q s) in
/-- **The enlargement** `x ↦ x ⊗ 1` from `L²(ℝ^S; 𝓕_Λ)` to `L²(ℝ^{S'}; 𝓕_{Λ''})` of [LP1, proof
of prop:diag-local-norm] ("enlarging `S` tensors with an identity on the additional `L²` factor;
enlarging `Λ` uses the same isometric Fock inclusion"): the push-forward of any presentation
(`weylEnlargement_eq`). -/
def weylEnlargement (ιS : S ↪ S') (ιΛ : Λ' ↪ Λ'')
    (x : Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))) :
    Lp (EuclideanSpace ℂ (Finset Λ'')) 2 (volume : Measure (EuclideanSpace ℝ S')) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ'')) 2 (volume : Measure (EuclideanSpace ℝ S')) :=
  Classical.epsilon (IsWeylEnlargement k q s ιS ιΛ x)

/-- **The enlargement does not depend on the presentation**: for every presentation of `x` with
probability measures and integer charges it is the pushed-forward presentation (the difference of
two pushed-forward presentations has the norm of the difference of the presentations,
`norm_weylPresentation_linkInclusion`). -/
theorem weylEnlargement_eq (hs' : Function.Injective s') (hq : 0 < q) (ιS : S ↪ S')
    (hss : ∀ σ, s' (ιS σ) = s σ) (ιΛ : Λ' ↪ Λ'') {n : ℕ} {δ : Fin n → EuclideanSpace ℝ S}
    {ν : Fin n → Measure (EuclideanSpace ℝ S)} [∀ j, IsProbabilityMeasure (ν j)]
    {h : Fin n → EuclideanSpace ℝ S → ℂ} (hh : ∀ j, Integrable (h j) (ν j))
    (hδ : ∀ j, HasIntegerCharge k q s (δ j)) (Υ : Fin n → Matrix (Finset Λ') (Finset Λ') ℂ) :
    weylEnlargement k q s ιS ιΛ (Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ')) δ ν h
        fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ j)) =
      Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ'')) (fun j ↦ linkInclusion ιS (δ j))
        (fun j ↦ (ν j).map (linkInclusion ιS)) (fun j ↦ h j ∘ linkRestriction ιS)
        (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (fockLocalisation Λ'' ιΛ (Υ j))) := by
  obtain ⟨n₀, δ₀, ν₀, h₀, Υ₀, hν₀, hh₀, hδ₀, hx₀, hy₀⟩ :=
    Classical.epsilon_spec (p := IsWeylEnlargement k q s ιS ιΛ _)
      ⟨_, n, δ, ν, h, Υ, inferInstance, hh, hδ, rfl, rfl⟩
  have : ∀ j, SFinite (Sum.elim ν₀ ν j) :=
    Sum.rec (fun j ↦ inferInstanceAs (SFinite (ν₀ j))) fun j ↦ inferInstanceAs (SFinite (ν j))
  have key := norm_weylPresentation_linkInclusion hs' hq ιS hss ιΛ (δ := Sum.elim δ₀ δ)
    (ν := Sum.elim ν₀ ν) (h := Sum.elim h₀ h) (Sum.forall.2 ⟨hh₀, hh⟩) (Sum.forall.2 ⟨hδ₀, hδ⟩)
    (Sum.elim Υ₀ fun j ↦ -Υ j)
  have eδ : (fun j ↦ linkInclusion ιS (Sum.elim δ₀ δ j)) =
      Sum.elim (fun j ↦ linkInclusion ιS (δ₀ j)) fun j ↦ linkInclusion ιS (δ j) :=
    funext fun j ↦ by cases j <;> rfl
  have eν : (fun j ↦ (Sum.elim ν₀ ν j).map (linkInclusion ιS)) =
      Sum.elim (fun j ↦ (ν₀ j).map (linkInclusion ιS)) fun j ↦ (ν j).map (linkInclusion ιS) :=
    funext fun j ↦ by cases j <;> rfl
  have eh : (fun j ↦ Sum.elim h₀ h j ∘ linkRestriction ιS) =
      Sum.elim (fun j ↦ h₀ j ∘ linkRestriction ιS) fun j ↦ h j ∘ linkRestriction ιS :=
    funext fun j ↦ by cases j <;> rfl
  have eΥ : (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ)
      (fockLocalisation Λ'' ιΛ (Sum.elim Υ₀ (fun j ↦ -Υ j) j))) =
      Sum.elim (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (fockLocalisation Λ'' ιΛ (Υ₀ j)))
        fun j ↦ -Matrix.toEuclideanCLM (𝕜 := ℂ) (fockLocalisation Λ'' ιΛ (Υ j)) :=
    funext fun j ↦ by
      cases j with
      | inl j => rfl
      | inr j => simp only [Sum.elim_inr, fockLocalisation_neg, map_neg]
  have eΥ' : (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Sum.elim Υ₀ (fun j ↦ -Υ j) j)) =
      Sum.elim (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ₀ j))
        fun j ↦ -Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ j) :=
    funext fun j ↦ by
      cases j with
      | inl j => rfl
      | inr j => simp only [Sum.elim_inr, map_neg]
  rw [eδ, eν, eh, eΥ, eΥ', Lp.weylPresentation_sumElim, Lp.weylPresentation_sumElim,
    Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Lp.weylPresentation_neg, Lp.weylPresentation_neg, ← hx₀, add_neg_cancel, _root_.norm_zero,
    norm_eq_zero, ← sub_eq_add_neg, sub_eq_zero] at key
  exact hy₀.trans key

/-- **The enlargement is isometric on `𝔚(S, Λ)`**: `‖x ⊗ 1‖ = ‖x‖`. -/
theorem norm_weylEnlargement (hs' : Function.Injective s') (hq : 0 < q) (ιS : S ↪ S')
    (hss : ∀ σ, s' (ιS σ) = s σ) (ιΛ : Λ' ↪ Λ'') {site : Λ' → CubicalCell (ι → ℤ) ι k}
    {c : Λ' → ℤ}
    {x : Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s) : ‖weylEnlargement k q s ιS ιΛ x‖ = ‖x‖ := by
  obtain ⟨n, δ, ν, h, Υ, hν, hh, hδ, rfl⟩ := exists_weylPresentation_hasIntegerCharge q site c hx
  exact (congrArg norm (weylEnlargement_eq hs' hq ιS hss ιΛ hh hδ Υ)).trans
    (norm_weylPresentation_linkInclusion hs' hq ιS hss ιΛ hh hδ Υ)

end EnlargedNorm

section EnlargedAlgebra

open BoundedContinuousFunction

variable {ι : Type u} [LinearOrder ι] [Finite ι] {k : ℕ} {q : ℝ} {S : Type w} [Fintype S]
  {S' : Type w'} [Fintype S'] {s : S → CubicalCell (ι → ℤ) ι (k + 1)}
  {s' : S' → CubicalCell (ι → ℤ) ι (k + 1)} {Λ' : Type*} [LinearOrder Λ'] [Fintype Λ']
  {Λ'' : Type v} [LinearOrder Λ''] [Fintype Λ''] {site : Λ' → CubicalCell (ι → ℤ) ι k}
  {c : Λ' → ℤ}

/-- **The enlargement is additive** on `𝔚(S, Λ)`. -/
theorem weylEnlargement_add (hs' : Function.Injective s') (hq : 0 < q) (ιS : S ↪ S')
    (hss : ∀ σ, s' (ιS σ) = s σ) (ιΛ : Λ' ↪ Λ'')
    {x y : Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s) (hy : y ∈ localWeylAlgebra k q site c s) :
    weylEnlargement k q s ιS ιΛ (x + y) =
      weylEnlargement k q s ιS ιΛ x + weylEnlargement k q s ιS ιΛ y := by
  obtain ⟨n, δ, ν, h, Υ, hν, hh, hδ, rfl⟩ := exists_weylPresentation_hasIntegerCharge q site c hx
  obtain ⟨m, δ', ν', h', Υ', hν', hh', hδ', rfl⟩ :=
    exists_weylPresentation_hasIntegerCharge q site c hy
  have hνa : ∀ j, IsProbabilityMeasure (Fin.append ν ν' j) :=
    Fin.addCases (by simpa using hν) (by simpa using hν')
  have hΥ : (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Fin.append Υ Υ' j)) =
      Fin.append (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ j))
        fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ' j) :=
    funext fun j ↦ Fin.addCases (fun i ↦ by simp) (fun i ↦ by simp) j
  have e := weylEnlargement_eq hs' hq ιS hss ιΛ (δ := Fin.append δ δ') (ν := Fin.append ν ν')
    (h := Fin.append h h')
    (Fin.addCases (by simpa using hh) (by simpa using hh'))
    (Fin.addCases (by simpa using hδ) (by simpa using hδ')) (Fin.append Υ Υ')
  rw [hΥ, Lp.weylPresentation_append] at e
  rw [e, weylEnlargement_eq hs' hq ιS hss ιΛ hh hδ Υ,
    weylEnlargement_eq hs' hq ιS hss ιΛ hh' hδ' Υ', ← Lp.weylPresentation_append]
  congr 1
  all_goals
    funext j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j <;> simp

/-- **The enlargement is homogeneous** on `𝔚(S, Λ)`. -/
theorem weylEnlargement_smul (hs' : Function.Injective s') (hq : 0 < q) (ιS : S ↪ S')
    (hss : ∀ σ, s' (ιS σ) = s σ) (ιΛ : Λ' ↪ Λ'') (z : ℂ)
    {x : Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s) :
    weylEnlargement k q s ιS ιΛ (z • x) = z • weylEnlargement k q s ιS ιΛ x := by
  obtain ⟨n, δ, ν, h, Υ, hν, hh, hδ, rfl⟩ := exists_weylPresentation_hasIntegerCharge q site c hx
  have e := weylEnlargement_eq hs' hq ιS hss ιΛ hh hδ fun j ↦ z • Υ j
  simp only [map_smul, fockLocalisation_smul, Lp.weylPresentation_smul] at e
  rw [e, weylEnlargement_eq hs' hq ιS hss ιΛ hh hδ Υ]

variable {site'' : Λ'' → CubicalCell (ι → ℤ) ι k} {c'' : Λ'' → ℤ}

/-- **The enlargement of a normal-form term** `e^{i⟨δ, A⟩} (g Υ)(E_S)` with integer charges is the
normal-form term `e^{i⟨ι_S δ, A⟩} ((g ∘ π) ι_Λ(Υ))(E_{S'})`. -/
theorem weylEnlargement_W_mul_M (hs' : Function.Injective s') (hq : 0 < q) (ιS : S ↪ S')
    (hss : ∀ σ, s' (ιS σ) = s σ) (ιΛ : Λ' ↪ Λ'') {δ : EuclideanSpace ℝ S}
    {g : EuclideanSpace ℝ S →ᵇ ℂ} (hg : IsGaussianSymbol g) (hδ : HasIntegerCharge k q s δ)
    (M : Matrix (Finset Λ') (Finset Λ') ℂ) :
    weylEnlargement k q s ιS ιΛ
        ((Lp.weylPair (EuclideanSpace ℝ S) (EuclideanSpace ℂ (Finset Λ'))).W δ *
          (Lp.weylPair (EuclideanSpace ℝ S) (EuclideanSpace ℂ (Finset Λ'))).M
            (g • const (EuclideanSpace ℝ S) (Matrix.toEuclideanCLM (𝕜 := ℂ) M))) =
      (Lp.weylPair (EuclideanSpace ℝ S') (EuclideanSpace ℂ (Finset Λ''))).W (linkInclusion ιS δ) *
        (Lp.weylPair (EuclideanSpace ℝ S') (EuclideanSpace ℂ (Finset Λ''))).M
          (g.compContinuous ⟨linkRestriction ιS, (linkRestriction ιS).continuous⟩ •
            const (EuclideanSpace ℝ S')
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (fockLocalisation Λ'' ιΛ M))) := by
  obtain ⟨ν, h, hν, hh, hgh⟩ := hg.exists_eq_integral
  have hh' : Integrable (h ∘ linkRestriction ιS) (ν.map (linkInclusion ιS)) := by
    rw [(measurableEmbedding_linkInclusion ιS).integrable_map_iff]
    simpa only [Function.comp_def, linkRestriction_linkInclusion] using hh
  have hg' (ξ : EuclideanSpace ℝ S') :
      g.compContinuous ⟨linkRestriction ιS, (linkRestriction ιS).continuous⟩ ξ =
        ∫ s, (h ∘ linkRestriction ιS) s * cexp (⟪s, ξ⟫ * I) ∂(ν.map (linkInclusion ιS)) := by
    rw [compContinuous_apply, ContinuousMap.coe_mk, hgh,
      (measurableEmbedding_linkInclusion ιS).integral_map]
    simp only [Function.comp_apply, linkRestriction_linkInclusion, inner_linkInclusion]
  have hν₁ : SFinite ν := inferInstance
  have hν₂ : SFinite (ν.map (linkInclusion ιS)) := inferInstance
  have : ∀ _ : Fin 1, SFinite ν := fun _ ↦ hν₁
  have : ∀ _ : Fin 1, SFinite (ν.map (linkInclusion ιS)) := fun _ ↦ hν₂
  have e0 := Lp.weylPresentation_eq_sum_weyl_mul_momentum (EuclideanSpace ℂ (Finset Λ'))
    (δ := fun _ : Fin 1 ↦ δ) (ν := fun _ ↦ ν) (h := fun _ ↦ h)
    (Υ := fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) M) (fun _ ↦ hh) (g := fun _ ↦ g) (fun _ ↦ hgh)
  have e1 := weylEnlargement_eq hs' hq ιS hss ιΛ (n := 1) (δ := fun _ ↦ δ) (ν := fun _ ↦ ν)
    (h := fun _ ↦ h) (fun _ ↦ hh) (fun _ ↦ hδ) fun _ ↦ M
  have e2 := Lp.weylPresentation_eq_sum_weyl_mul_momentum (EuclideanSpace ℂ (Finset Λ''))
    (δ := fun _ : Fin 1 ↦ linkInclusion ιS δ) (ν := fun _ ↦ ν.map (linkInclusion ιS))
    (h := fun _ ↦ h ∘ linkRestriction ιS)
    (Υ := fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (fockLocalisation Λ'' ιΛ M)) (fun _ ↦ hh')
    (g := fun _ ↦ g.compContinuous ⟨linkRestriction ιS, (linkRestriction ιS).continuous⟩)
    (fun _ ↦ hg')
  rw [Fin.sum_univ_one] at e0 e2
  exact (congrArg (weylEnlargement k q s ιS ιΛ) e0.symm).trans (e1.trans e2)

/-- **The enlargement maps `𝔚(S, Λ)` into `𝔚(S', Λ'')`** (the embedding of [LP1, proof of
prop:diag-local-norm]) for modes whose sites and charges restrict along `ι_Λ`: a normal-form term
`e^{i⟨δ, A⟩} (g Υ)(E_S)` goes to `e^{i⟨ι_S δ, A⟩} ((g ∘ π) ι_Λ(Υ))(E_{S'})`
(`weylEnlargement_W_mul_M`), a normal-form term of `𝔚(S', Λ'')`
(`IsGaussianSymbol.compContinuous_of_surjective`,
`toEuclideanCLM_fockLocalisation_mem_gaugeGrading`), and the enlargement is linear. -/
theorem weylEnlargement_mem (hs' : Function.Injective s') (hq : 0 < q) (ιS : S ↪ S')
    (hss : ∀ σ, s' (ιS σ) = s σ) (ιΛ : Λ' ↪ Λ'') (hsite : ∀ l, site'' (ιΛ l) = site l)
    (hc : ∀ l, c'' (ιΛ l) = c l)
    {x : Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s) :
    weylEnlargement k q s ιS ιΛ x ∈ localWeylAlgebra k q site'' c'' s' := by
  refine WeylPair.subalgebra_induction _
    (p := fun x ↦ weylEnlargement k q s ιS ιΛ x ∈ localWeylAlgebra k q site'' c'' s')
    (fun δ g Υ hg hΥ hδ0 ↦ ?_) (fun y hy z hz ihy ihz ↦ ?_) (fun a y hy ihy ↦ ?_) hx
  · obtain ⟨M, rfl⟩ : ∃ M : Matrix (Finset Λ') (Finset Λ') ℂ,
        Matrix.toEuclideanCLM (𝕜 := ℂ) M = Υ := ⟨_, StarAlgEquiv.apply_symm_apply _ Υ⟩
    have hδ : HasIntegerCharge k q s δ := by
      by_cases h0 : M = 0
      · rw [hδ0 (by rw [h0, map_zero])]
        exact fun l ↦ ⟨0, by simp⟩
      · exact hasIntegerCharge_of_mem_gaugeGrading q site c hΥ
          ((map_ne_zero_iff _ (Matrix.toEuclideanCLM (𝕜 := ℂ)).injective).2 h0)
    rw [weylEnlargement_W_mul_M hs' hq ιS hss ιΛ hg hδ M]
    exact WeylPair.W_mul_M_mem_subalgebra _ _
      (hg.compContinuous_of_surjective fun t ↦ ⟨_, linkRestriction_linkInclusion ιS t⟩)
      (toEuclideanCLM_fockLocalisation_mem_gaugeGrading ιS ιΛ hss hsite hc hΥ)
  · rw [weylEnlargement_add hs' hq ιS hss ιΛ hy hz]
    exact add_mem ihy ihz
  · rw [weylEnlargement_smul hs' hq ιS hss ιΛ a hy]
    exact SMulMemClass.smul_mem a ihy

end EnlargedAlgebra

section EnlargedSharpNorm

variable {ι : Type u} [LinearOrder ι] [Fintype ι] {k : ℕ} {q : ℝ} {S : Type w} [Fintype S]
  {S' : Type w'} [Fintype S'] {s : S → CubicalCell (ι → ℤ) ι (k + 1)}
  {s' : S' → CubicalCell (ι → ℤ) ι (k + 1)} {Λ' : Type*} [LinearOrder Λ'] [Fintype Λ']
  {Λ'' : Type v} [LinearOrder Λ''] [Fintype Λ'']

/-- **The norm is unchanged by enlarging `S, Λ`** ([LP1, prop:diag-local-norm], second sentence, at
the enlargement `x ↦ x ⊗ 1`, `weylEnlargement`): for links `s = s' ∘ ι_S` (distinct), modes
`ι_Λ : Λ' ↪ Λ''`, `q > 0` and `x ∈ 𝔚(S, Λ)`, the local norm of the enlargement at `(S', Λ'')` is
the local norm of `x` at `(S, Λ)`; the enlargement lies in `𝔚(S', Λ'')` when the sites and charges
of the modes restrict along `ι_Λ` (`weylEnlargement_mem`). -/
theorem sliceSharpNorm_weylEnlargement (hs' : Function.Injective s') (hq : 0 < q) (ιS : S ↪ S')
    (hss : ∀ σ, s' (ιS σ) = s σ) (ιΛ : Λ' ↪ Λ'') {site : Λ' → CubicalCell (ι → ℤ) ι k}
    {c : Λ' → ℤ}
    {x : Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s) :
    sliceSharpNorm k q s' (weylEnlargement k q s ιS ιΛ x) = sliceSharpNorm k q s x := by
  have hs : Function.Injective s := fun a b hab ↦ ιS.injective (hs' (by rw [hss, hss, hab]))
  have := SliceCrossSection.nonempty (Λ' := Λ'') (k := k) hs' hq
  refine Eq.trans ?_ (sliceSharpNorm_eq hs hq hx).symm
  obtain ⟨n, δ, ν, h, Υ, hν, hh, hδ, rfl⟩ := exists_weylPresentation_hasIntegerCharge q site c hx
  have hh' (j : Fin n) : Integrable (h j ∘ linkRestriction ιS) ((ν j).map (linkInclusion ιS)) := by
    rw [(measurableEmbedding_linkInclusion ιS).integrable_map_iff]
    simpa only [Function.comp_def, linkRestriction_linkInclusion] using hh j
  exact (congrArg (sliceSharpNorm k q s') (weylEnlargement_eq hs' hq ιS hss ιΛ hh hδ Υ)).trans
    ((sliceSharpNorm_weylPresentation_eq hh' (fun j ↦ hasIntegerCharge_linkInclusion ιS hss (hδ j))
      _).trans (norm_weylPresentation_linkInclusion hs' hq ιS hss ιΛ hh hδ Υ))

end EnlargedSharpNorm

section EnlargementRealisation

variable {ι X Λ K S S' : Type*} [LinearOrder ι] [Fintype ι]
  [AddCommGroup X] [Fintype X] [LinearOrder Λ] [Fintype Λ]
  [LinearOrder K] [Fintype K] [Fintype S] [Fintype S']
  [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)]
  {k : ℕ} {r q : ℝ} {e : ι → X} {φ : (ι → ℤ) → X}
  {s : S → CubicalCell (ι → ℤ) ι (k + 1)}
  {s' : S' → CubicalCell (ι → ℤ) ι (k + 1)}
  {site : Λ → CubicalCell (ι → ℤ) ι k} {c : Λ → ℤ}

/-- The quotient realisation is unchanged by extending the links and localising the modes.
The fibres of the enlarged presentation restrict to the original fibres, including at zero. -/
theorem sliceRealisation_weylEnlargement (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs' : Function.Injective fun σ ↦
      (⟨φ (s' σ).site, (s' σ).dirs⟩ : CubicalCell X ι (k + 1)))
    (hrq : r * q = 2 * Real.pi) (ιS : S ↪ S')
    (hss : ∀ σ, s' (ιS σ) = s σ) (emb : Λ ↪ K)
    {x : Lp (EuclideanSpace ℂ (Finset Λ)) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ)) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s) :
    sliceRealisation e K hr φ s' (Function.Embedding.refl K) q
        (weylEnlargement k q s ιS emb x) =
      sliceRealisation e K hr φ s emb q x := by
  have hq : 0 < q := pos_of_mul_pos_right (hrq.symm ▸ Real.two_pi_pos) hr.le
  have hs₀ : Function.Injective s' := fun a b hab ↦
    hs' (congrArg (fun z : CubicalCell (ι → ℤ) ι (k + 1) ↦
      (⟨φ z.site, z.dirs⟩ : CubicalCell X ι (k + 1))) hab)
  have hs : Function.Injective fun σ ↦
      (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1)) :=
    fun a b hab ↦ ιS.injective (hs' (by simpa only [hss] using hab))
  obtain ⟨n, δ, ν, h, Υ, hν, hh, hδ, hxp⟩ :=
    exists_weylPresentation_hasIntegerCharge q site c hx
  have hh' (j : Fin n) : Integrable (h j ∘ linkRestriction ιS)
      ((ν j).map (linkInclusion ιS)) := by
    rw [(measurableEmbedding_linkInclusion ιS).integrable_map_iff]
    simpa only [Function.comp_def, linkRestriction_linkInclusion] using hh j
  rw [hxp, weylEnlargement_eq hs₀ hq ιS hss emb hh hδ Υ]
  refine (sliceRealisation_eq (Function.Embedding.refl K) hr hφ hs' hrq hh'
    (fun j ↦ hasIntegerCharge_linkInclusion ιS hss (hδ j))
    (fun j ↦ fockLocalisation K emb (Υ j))).trans ?_
  simp only [fockLocalisation_refl]
  refine (weylFibre_slice_linkInclusion ιS hr hss φ _ hh 0).trans ?_
  simp only [map_zero]
  exact (sliceRealisation_eq emb hr hφ hs hrq hh hδ Υ).symm

end EnlargementRealisation

end AbelianGauge
