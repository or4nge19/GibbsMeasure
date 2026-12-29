/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceConvolution
public import GibbsMeasure.Model.AbelianGauge.ConfigurationLift
public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.ScalarMultiplication
public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.ProdCount
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CutLocalization
public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylRealization

/-!
# The electric translations of a slice space

On the slice space `H^l = L²(G × I)`, `G = Configuration e r k`, a linear map
`L : V → C^k(ℝ)` (for the local algebra `𝔚(S, Λ)` of [LP1, §7.1]: the extension by zero of the
potentials on the links `S`, `V = ℝ^S`) gives the **electric translations**
`e^{i⟨t, E_S⟩} Φ(c, i) = Φ(c + [L t], i)` (`sliceElectric`). They form a weakly measurable group
of contractions (`sliceElectric_add`, `sliceElectric_zero`, `norm_sliceElectric_le`,
`stronglyMeasurable_inner_sliceElectric`) on a separable space (`secondCountableTopology_slice`):
the electric group `T` of the quotient realisation `MeasureTheory.Lp.weylFibre` of
[LP1, §7.1, prop:diag-local-norm] on `H^l`.

For links `s : S → C_{k+1}(ℤᵈ)` and a covering `φ : ℤᵈ → X`, the **quotient phases**
`W δ = e^{i⟨δ, A^♭|_S⟩}` (`slicePhase`) multiply by the phase of the canonical measurable lift
`A^♭ = boxRepLift φ` (`isLiftOn_boxRepLift`, `measurable_boxRepLift`). They form a weakly
measurable group of contractions (`slicePhase_add`, `slicePhase_zero`, `norm_slicePhase_le`,
`stronglyMeasurable_inner_slicePhase`). At an exponent with integer charges (`HasIntegerCharge`,
`r q = 2π`) the phase is gauge invariant, hence read at any lift, on `ℤᵈ` or on a box containing
the links (`exp_inner_linkRead_boxRepLift_eq_liftRead`,
`exp_inner_linkRead_boxRepLift_eq_of_isLiftOn_boxCells`, the box Poincaré argument of [LP1, §7.1]),
and `(T, W)` is a covariant pair: `e^{i⟨t, E_S⟩} W δ = e^{i⟨δ, t⟩} W δ e^{i⟨t, E_S⟩}`
(`sliceElectric_comp_slicePhase`). For any field `L`, not only one translating the links `s` by
`t`, the phase of the translation is `e^{i⟨δ, (L t ∘ φ)|_S⟩}`
(`exp_inner_linkRead_boxRepLift_add_realShift`, `sliceElectric_comp_slicePhase_linkRead`).

The Fock operators act on the mode index `I = Finset K` (the crossing Fock space) through the
localisation `fockLocalisation emb Υ = fockMap emb Υ ⊗_Λ 1`, a matrix on the fibres
(`MeasureTheory.Lp.fibreMatrix`); matrices on the modes commute with the electric translations
and the quotient phases (`sliceElectric_comp_fibreMatrix`, `slicePhase_comp_fibreMatrix`). For a
unit vector `e₀` of `L²(G)`, `fockEmbedding K emb e₀` embeds the local Fock space isometrically
(`norm_fockEmbedding`) and intertwines `Υ` with its localisation
(`fockEmbedding_comp_toEuclideanCLM`): the isometry `J` of `iSup_norm_weylFibre_eq`; such a
vector exists (`exists_norm_eq_one_configuration`). For a Hilbert basis `u` of `L²(G)`
(`exists_countable_hilbertBasis_configuration`), the Fock coefficients `fockCoeff K emb u` are a
Parseval family (`hasSum_norm_fockCoeff_sq`) with `P ι(Υ) = Υ P` (`fockCoeff_comp_fibreMatrix`).

The extension by zero `linkExtension φ s` translates the potentials on links distinct on the torus
(`linkRead_linkExtension`, witness `injective_cell_of_injOn`). For link families `s, s'`
partitioning the cells of the torus (`bijective_sum_elim_linkCompl` builds `s'` from `s`),
`(t, t') ↦ L_s t + L_{s'} t'` is a measure-preserving equivalence onto the potentials
(`exists_measurableEquiv_linkExtension_add`, read back by `linkRead_linkExtension_add`), so the
electric twisted integrals along `s` and `s'` are one translation integral
(`twistedOp_linkExtension_comp_eq_weakIntegral`); twisted integrals off the links of `δ` commute
with `W δ` and with the Fock matrices (`twistedOp_sliceElectric_comp_slicePhase`,
`twistedOp_sliceElectric_comp_fibreMatrix`), and a fibre times one of them is
`∑ⱼ W δⱼ Mⱼ (∫ Hⱼ τ)` (`weylFibre_comp_twistedOp_linkExtension`); after the gauge projection this
operator has an explicit kernel
(`hasL2Kernel_sum_slicePhase_fibreMatrix_weakIntegral_sliceGaugeProjection`). With these objects
`iSup_norm_weylFibre_slice_eq` is the slice instance of `MeasureTheory.Lp.iSup_norm_weylFibre_eq`,
`norm_weylFibre_slice_le` bounds every fibre, and `weylFibre_slice_eq_of_weylPresentation_eq` is
presentation independence: two presentations with integer charges of the same operator have the same
fibres; `weylFibre_slice_mul_of_weylPresentation_mul` and
`weylFibre_slice_star_of_weylPresentation_star` make the fibres a `*`-representation, and the Fock
localisation is unital (`fockLocalisation_one`), linear (`fockLocalisation_smul`) and trivial along
the identity (`fockLocalisation_refl`). The realisation on `𝔚(S, Λ)`, its local norm and
[LP1, prop:diag-local-norm] are `AbelianGauge.sliceRealisation`, `AbelianGauge.sliceSharpNorm` and
`AbelianGauge.sliceSharpNorm_eq` (`SliceLocalNorm`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §5.1 (the real slice quotient `H^l`), §7.1 (the realisation `X_Ξ`).
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace ComplexConjugate Complex

namespace AbelianGauge

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] {e : ι → X}
  {r : ℝ} {k : ℕ} {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I] [Finite I]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **The slice space is separable.** -/
theorem secondCountableTopology_slice (hr : 0 < r) :
    SecondCountableTopology (Lp ℂ 2 (sliceMeasure e r k I)) := by
  have := countablyGenerated_configuration (e := e) (k := k) hr.ne'
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have : MeasurableSpace.CountablyGenerated (Configuration e r k × I) := inferInstance
  have := sigmaFinite_sliceMeasure (e := e) (k := k) (I := I) hr
  have : MeasureTheory.IsSeparable (sliceMeasure e r k I) := inferInstance
  exact MeasureTheory.Lp.SecondCountableTopology

variable (e I) in
/-- **The electric translation** `e^{i⟨t, E_S⟩} Φ(c, i) = Φ(c + [L t], i)` of the slice space. -/
def sliceElectric (hr : 0 < r) (L : V →ₗ[ℝ] CubicalCell X ι k → ℝ) (t : V) :
    Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I) :=
  (sliceTranslation I hr (realShift e r k (L t)) : _)

variable {L : V →ₗ[ℝ] CubicalCell X ι k → ℝ}

omit [MeasurableSingletonClass I] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem sliceElectric_add (hr : 0 < r) (a b : V) :
    sliceElectric e I hr L (a + b) = sliceElectric e I hr L a ∘L sliceElectric e I hr L b := by
  simp only [sliceElectric, map_add]
  exact (sliceTranslation_comp hr _ _).symm

omit [MeasurableSingletonClass I] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem sliceElectric_zero (hr : 0 < r) : sliceElectric e I hr L 0 = 1 := by
  simp only [sliceElectric, map_zero, sliceTranslation_zero, OneMemClass.coe_one]

omit [MeasurableSingletonClass I] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem norm_sliceElectric_le (hr : 0 < r) (t : V) : ‖sliceElectric e I hr L t‖ ≤ 1 :=
  norm_sliceTranslation_le hr _

omit [MeasurableSingletonClass I] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem coeFn_sliceElectric (hr : 0 < r) (t : V) (f : Lp ℂ 2 (sliceMeasure e r k I)) :
    (sliceElectric e I hr L t f : Configuration e r k × I → ℂ) =ᵐ[sliceMeasure e r k I]
      fun p ↦ f (p.1 + realShift e r k (L t), p.2) :=
  coeFn_sliceTranslation hr _ f

omit [MeasurableSingletonClass I] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The matrix coefficients of an electric translation. -/
theorem inner_sliceElectric (hr : 0 < r) (φ ψ : Lp ℂ 2 (sliceMeasure e r k I)) (t : V) :
    ⟪φ, sliceElectric e I hr L t ψ⟫_ℂ =
      ∫ p, conj (φ p) * ψ (p.1 + realShift e r k (L t), p.2) ∂(sliceMeasure e r k I) :=
  inner_sliceTranslation hr φ ψ _

/-- **The electric translations are weakly measurable**: the translations are
(`stronglyMeasurable_inner_sliceTranslation`), and `t ↦ [L t]` is measurable. -/
theorem stronglyMeasurable_inner_sliceElectric (hr : 0 < r)
    (φ ψ : Lp ℂ 2 (sliceMeasure e r k I)) :
    StronglyMeasurable fun t : V ↦ ⟪φ, sliceElectric e I hr L t ψ⟫_ℂ :=
  (stronglyMeasurable_inner_sliceTranslation hr φ ψ).comp_measurable
    (measurable_realShift.comp (LinearMap.continuous_of_finiteDimensional L).measurable)

/-- **Twisted electric integrals along two fields compose** to one translation integral over the
product of the parameter spaces: `g(E_L + 2πξ) g'(E_{L'} + 2πξ')`, `g = ∫ h e^{i⟨t, ·⟩} dν`, is
`∫ h(t) 𝐞⟪t, ξ⟫ h'(t') 𝐞⟪t', ξ'⟫ e^{i⟨L t + L' t', E⟩} d(ν × ν')(t, t')`. -/
theorem twistedOp_sliceElectric_comp (hr : 0 < r) {V' : Type*}
    [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] [MeasurableSpace V']
    [BorelSpace V'] {L' : V' →ₗ[ℝ] CubicalCell X ι k → ℝ} {ν : Measure V} {ν' : Measure V'}
    [SFinite ν] [SFinite ν'] {h : V → ℂ} {h' : V' → ℂ} (hh : Integrable h ν)
    (hh' : Integrable h' ν') (ξ : V) (ξ' : V') :
    Lp.twistedOp ν h (sliceElectric e I hr L) ξ ∘L
        Lp.twistedOp ν' h' (sliceElectric e I hr L') ξ' =
      ContinuousLinearMap.weakIntegral (ν.prod ν') fun t ↦
        (h t.1 * ((Real.fourierChar ⟪t.1, ξ⟫ : Circle) : ℂ) *
          (h' t.2 * ((Real.fourierChar ⟪t.2, ξ'⟫ : Circle) : ℂ))) •
          (sliceTranslation I hr (realShift e r k (L t.1 + L' t.2)) :
            Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I)) := by
  have hm : Measurable fun t : V ↦ realShift e r k (L t) :=
    measurable_realShift.comp (LinearMap.continuous_of_finiteDimensional L).measurable
  have hm' : Measurable fun t : V' ↦ realShift e r k (L' t) :=
    measurable_realShift.comp (LinearMap.continuous_of_finiteDimensional L').measurable
  have hi : Integrable (fun t ↦ h t * ((Real.fourierChar ⟪t, ξ⟫ : Circle) : ℂ)) ν :=
    hh.norm.mono' (hh.aestronglyMeasurable.mul (by fun_prop : Continuous fun t : V ↦
      ((Real.fourierChar ⟪t, ξ⟫ : Circle) : ℂ)).aestronglyMeasurable)
      (ae_of_all _ fun t ↦ le_of_eq (by rw [norm_mul, Circle.norm_coe, mul_one]))
  have hi' : Integrable (fun t ↦ h' t * ((Real.fourierChar ⟪t, ξ'⟫ : Circle) : ℂ)) ν' :=
    hh'.norm.mono' (hh'.aestronglyMeasurable.mul (by fun_prop : Continuous fun t : V' ↦
      ((Real.fourierChar ⟪t, ξ'⟫ : Circle) : ℂ)).aestronglyMeasurable)
      (ae_of_all _ fun t ↦ le_of_eq (by rw [norm_mul, Circle.norm_coe, mul_one]))
  simp only [Lp.twistedOp, sliceElectric]
  rw [weakIntegral_smul_sliceTranslation_comp hr hm hm' hi hi']
  simp only [map_add]

/-! ### The quotient phases -/

section Phase

variable {S : Type*} [Fintype S]

variable (e r k) in
/-- **The canonical measurable lift** of a configuration to `ℤᵈ` along a covering `φ`: for the
box representative `(A, z)` of `c` (`boxRep`), the cochain `A ∘ φ + r m`, `m` an integer
primitive of the closed cochain `z ∘ φ` (the Poincaré lemma on `ℤᵈ`). It is a lift of `c` on
`ℤᵈ` (`isLiftOn_boxRepLift`), measurable in `c` (`measurable_boxRepLift`): the Borel
representative `A^♭` of the proof of [LP1, prop:diag-local-norm]. -/
def boxRepLift (φ : (ι → ℤ) → X) (c : Configuration e r k) : CubicalCell (ι → ℤ) ι k → ℝ :=
  fun b ↦ (boxRep e r k c).1 ⟨φ b.site, b.dirs⟩ + r * (Classical.epsilon (fun m :
    CubicalCell (ι → ℤ) ι k → ℤ ↦ coboundary (fun i ↦ Pi.single i 1) k m =
      fun σ ↦ ((boxRep e r k c).2 : CubicalCell X ι (k + 1) → ℤ) ⟨φ σ.site, σ.dirs⟩) b : ℝ)

omit [Fintype X] in
/-- **The canonical lift is a lift** of the configuration on `ℤᵈ`. -/
theorem isLiftOn_boxRepLift {φ : (ι → ℤ) → X} (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (c : Configuration e r k) : IsLiftOn φ c univ univ (boxRepLift e r k φ c) := by
  have hc := mk_boxRep (e := e) (r := r) (k := k) c
  unfold boxRepLift
  generalize boxRep e r k c = p at hc ⊢
  subst hc
  obtain ⟨A, z⟩ := p
  have hz : coboundary (fun i ↦ Pi.single i 1) (k + 1)
      (fun σ : CubicalCell (ι → ℤ) ι (k + 1) ↦
        (z : CubicalCell X ι (k + 1) → ℤ) ⟨φ σ.site, σ.dirs⟩) = 0 := by
    rw [coboundary_comp hφ, mem_cocycles_iff.1 z.2]
    rfl
  have hm := Classical.epsilon_spec (exists_coboundary_eq hz)
  set m := Classical.epsilon fun m : CubicalCell (ι → ℤ) ι k → ℤ ↦
    coboundary (fun i ↦ Pi.single i 1) k m =
      fun σ ↦ (z : CubicalCell X ι (k + 1) → ℤ) ⟨φ σ.site, σ.dirs⟩
  refine ⟨fun b _ ↦ ?_, fun σ _ ↦ ?_⟩
  · rw [phase_mk, AddCircle.coe_add, coe_mul_intCast_eq_zero, add_zero]
  · have h1 := coboundary_comp (R := ℝ) (k := k) hφ A
    have h2 := coboundary_mul_intCast (e := fun i ↦ (Pi.single i 1 : ι → ℤ)) (r := r) m
    have hsplit : (fun b : CubicalCell (ι → ℤ) ι k ↦ A ⟨φ b.site, b.dirs⟩ + r * m b) =
        (fun b ↦ A ⟨φ b.site, b.dirs⟩) + fun b ↦ r * m b := rfl
    rw [hsplit, map_add, Pi.add_apply, h1, h2, hm, fieldStrength_mk, Pi.add_apply]

omit [Fintype X] in
/-- **The canonical lift is measurable.** -/
theorem measurable_boxRepLift [Finite X] (hr : r ≠ 0) (φ : (ι → ℤ) → X) :
    Measurable (boxRepLift e r k φ) := by
  have hb := measurable_boxRep (e := e) (k := k) hr
  refine measurable_pi_iff.2 fun b ↦ ?_
  exact ((measurable_pi_apply _).comp (measurable_fst.comp hb)).add (measurable_const.mul
    ((measurable_of_countable (fun z : cocycles ℤ e (k + 1) ↦ ((Classical.epsilon (fun m :
      CubicalCell (ι → ℤ) ι k → ℤ ↦ coboundary (fun i ↦ Pi.single i 1) k m =
        fun σ ↦ (z : CubicalCell X ι (k + 1) → ℤ) ⟨φ σ.site, σ.dirs⟩) b : ℤ) : ℝ))).comp
      (measurable_snd.comp hb)))

variable (k) in
/-- **The reading of the links** `s : S → C_k(ℤᵈ)` of a real cochain of `ℤᵈ`, a vector of
`ℝ^S`: the restriction `A|_S` of [LP1, §7.1]. -/
def linkRead (s : S → CubicalCell (ι → ℤ) ι k) :
    (CubicalCell (ι → ℤ) ι k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ S :=
  (WithLp.linearEquiv 2 ℝ (S → ℝ)).symm.toLinearMap ∘ₗ LinearMap.funLeft ℝ ℝ s

omit [LinearOrder ι] [Fintype ι] in
theorem inner_linkRead (s : S → CubicalCell (ι → ℤ) ι k) (δ : EuclideanSpace ℝ S)
    (Â : CubicalCell (ι → ℤ) ι k → ℝ) : ⟪δ, linkRead k s Â⟫ = ∑ σ, δ σ * Â (s σ) := by
  simp [linkRead, PiLp.inner_apply, mul_comm]

omit [Fintype X] in
/-- **A lift of a translated configuration**: if `Â` lifts `c` on `ℤᵈ`, then `Â + x ∘ φ` lifts
`c + [x]`. -/
theorem IsLiftOn.add_realShift {φ : (ι → ℤ) → X} (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    {c : Configuration e r k} {Â : CubicalCell (ι → ℤ) ι k → ℝ} (h : IsLiftOn φ c univ univ Â)
    (x : CubicalCell X ι k → ℝ) :
    IsLiftOn φ (c + realShift e r k x) univ univ (Â + fun b ↦ x ⟨φ b.site, b.dirs⟩) := by
  refine ⟨fun b _ ↦ ?_, fun σ _ ↦ ?_⟩
  · rw [map_add, Pi.add_apply, Pi.add_apply, AddCircle.coe_add, h.1 b (mem_univ b),
      realShift_apply, phase_mk]
  · rw [map_add, Pi.add_apply, h.2 σ (mem_univ σ), coboundary_comp hφ, map_add, Pi.add_apply,
      fieldStrength_realShift]

variable (k) in
/-- **An exponent with integer charges**: `⟨δ, d λ⟩ ∈ q ℤ` for every integer gauge parameter `λ`
of `ℤᵈ`, the condition `d* δ = q z(δ)` with `z(δ)` integer of [LP1, §7.1] (paired with `λ`). -/
def HasIntegerCharge (q : ℝ) (s : S → CubicalCell (ι → ℤ) ι (k + 1)) (δ : EuclideanSpace ℝ S) :
    Prop :=
  ∀ l : CubicalCell (ι → ℤ) ι k → ℤ, ∃ m : ℤ,
    ⟪δ, linkRead (k + 1) s fun b ↦ ((coboundary (fun i ↦ Pi.single i 1) k l b : ℤ) : ℝ)⟫ = q * m

omit [Fintype X] [Fintype ι] in
/-- **Exponents in `q ℤ^S` have integer charges** (`HasIntegerCharge` is not vacuous). -/
theorem hasIntegerCharge_of_forall_eq_mul_intCast {q : ℝ} (s : S → CubicalCell (ι → ℤ) ι (k + 1))
    {δ : EuclideanSpace ℝ S} {n : S → ℤ} (hn : ∀ σ, δ σ = q * n σ) :
    HasIntegerCharge k q s δ := fun l ↦
  ⟨∑ σ, n σ * coboundary (fun i ↦ Pi.single i 1) k l (s σ), by
    rw [inner_linkRead]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [hn σ]; ring⟩

omit [Fintype X] [Fintype ι] in
/-- **The phase of an exponent with integer charges is gauge invariant**: if `r q = 2π`, then
`e^{i⟨δ, (Â + r d λ)|_S⟩} = e^{i⟨δ, Â|_S⟩}`. -/
theorem exp_inner_linkRead_add_mul_coboundary {q : ℝ} (hrq : r * q = 2 * Real.pi)
    {s : S → CubicalCell (ι → ℤ) ι (k + 1)} {δ : EuclideanSpace ℝ S}
    (hδ : HasIntegerCharge k q s δ)
    (Â : CubicalCell (ι → ℤ) ι (k + 1) → ℝ) (l : CubicalCell (ι → ℤ) ι k → ℤ) :
    cexp (⟪δ, linkRead (k + 1) s (Â + fun b ↦ r * coboundary (fun i ↦ Pi.single i 1) k l b)⟫ *
      Complex.I) = cexp (⟪δ, linkRead (k + 1) s Â⟫ * Complex.I) := by
  obtain ⟨m, hm⟩ := hδ l
  have h : (fun b ↦ r * ((coboundary (fun i ↦ Pi.single i 1) k l b : ℤ) : ℝ)) =
      r • fun b ↦ ((coboundary (fun i ↦ Pi.single i 1) k l b : ℤ) : ℝ) := rfl
  rw [map_add, inner_add_right, h, map_smul, real_inner_smul_right, hm, ← mul_assoc, hrq,
    Complex.ofReal_add, add_mul, Complex.exp_add]
  convert mul_one _
  push_cast
  rw [show (2 * Real.pi * m : ℂ) * Complex.I = m * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

omit [Fintype X] in
/-- **The phase of an admissible exponent is well defined on the quotient** ([LP1, §7.1]): at the
canonical lift it is the reading `liftRead` of the gauge invariant function `e^{i⟨δ, ·|_S⟩}`,
its value at any lift on `ℤᵈ`. -/
theorem exp_inner_linkRead_boxRepLift_eq_liftRead (hr : r ≠ 0) {φ : (ι → ℤ) → X}
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i) {q : ℝ} (hrq : r * q = 2 * Real.pi)
    {s : S → CubicalCell (ι → ℤ) ι (k + 1)} {δ : EuclideanSpace ℝ S}
    (hδ : HasIntegerCharge k q s δ)
    (c : Configuration e r (k + 1)) :
    cexp (⟪δ, linkRead (k + 1) s (boxRepLift e r (k + 1) φ c)⟫ * Complex.I) =
      liftRead φ (fun Â ↦ cexp (⟪δ, linkRead (k + 1) s Â⟫ * Complex.I)) c :=
  (liftRead_eq (G := fun Â ↦ cexp (⟪δ, linkRead (k + 1) s Â⟫ * Complex.I)) hr
    (exp_inner_linkRead_add_mul_coboundary hrq hδ) (isLiftOn_boxRepLift hφ c)).symm

omit [Fintype X] in
open CubicalCell in
/-- **The phase of an admissible exponent is read at any lift on a box containing `S`** (the box
Poincaré argument of [LP1, §7.1]: on the box an integer closed cochain is an integer
coboundary). -/
theorem exp_inner_linkRead_boxRepLift_eq_of_isLiftOn_boxCells (hr : r ≠ 0) {φ : (ι → ℤ) → X}
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i) {q : ℝ} (hrq : r * q = 2 * Real.pi)
    {s : S → CubicalCell (ι → ℤ) ι 1} {δ : EuclideanSpace ℝ S}
    (hδ : HasIntegerCharge 0 q s δ)
    {lo hi : ι → ℤ} (hs : ∀ σ, s σ ∈ boxCells coordFrame lo hi 1) {c : Configuration e r 1}
    {Ã : CubicalCell (ι → ℤ) ι 1 → ℝ}
    (hÃ : IsLiftOn φ c (boxCells coordFrame lo hi 1) (boxCells coordFrame lo hi 2) Ã) :
    cexp (⟪δ, linkRead 1 s (boxRepLift e r 1 φ c)⟫ * Complex.I) =
      cexp (⟪δ, linkRead 1 s Ã⟫ * Complex.I) := by
  rw [exp_inner_linkRead_boxRepLift_eq_liftRead (k := 0) hr hφ hrq hδ c]
  refine liftRead_eq_of_isLiftOn_boxCells hr hφ (exp_inner_linkRead_add_mul_coboundary hrq hδ)
    (fun Â Â' h ↦ ?_) hÃ
  rw [inner_linkRead, inner_linkRead, Finset.sum_congr rfl fun σ _ ↦ by rw [h _ (hs σ)]]

omit [Fintype X] in
/-- **The phase is covariant under the real translations** at an admissible exponent:
`e^{i⟨δ, A^♭(c + [u])|_S⟩} = e^{i⟨δ, (u ∘ φ)|_S⟩} e^{i⟨δ, A^♭(c)|_S⟩}` for every real potential
`u` on the torus: both `A^♭(c + [u])` and `A^♭(c) + u ∘ φ` lift `c + [u]`, so they differ by
`r d λ`. -/
theorem exp_inner_linkRead_boxRepLift_add_realShift (hr : r ≠ 0) {φ : (ι → ℤ) → X}
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i) {q : ℝ} (hrq : r * q = 2 * Real.pi)
    {s : S → CubicalCell (ι → ℤ) ι (k + 1)} {δ : EuclideanSpace ℝ S}
    (hδ : HasIntegerCharge k q s δ) (c : Configuration e r (k + 1))
    (u : CubicalCell X ι (k + 1) → ℝ) :
    cexp (⟪δ, linkRead (k + 1) s
        (boxRepLift e r (k + 1) φ (c + realShift e r (k + 1) u))⟫ * Complex.I) =
      cexp (⟪δ, linkRead (k + 1) s (fun b ↦ u ⟨φ b.site, b.dirs⟩)⟫ * Complex.I) *
        cexp (⟪δ, linkRead (k + 1) s (boxRepLift e r (k + 1) φ c)⟫ * Complex.I) := by
  obtain ⟨l, hl⟩ := ((isLiftOn_boxRepLift hφ c).add_realShift hφ u).exists_eq_add_mul_coboundary
    hr (isLiftOn_boxRepLift hφ (c + realShift e r (k + 1) u))
  rw [hl, exp_inner_linkRead_add_mul_coboundary hrq hδ, map_add, inner_add_right,
    Complex.ofReal_add, add_mul, Complex.exp_add, mul_comm]

omit [Fintype X] in
/-- **The phase is covariant under the electric translations** at an admissible exponent: if the
field `L` translates the potentials on the links `s` by `t`, then
`e^{i⟨δ, A^♭(c + [L t])|_S⟩} = e^{i⟨δ, t⟩} e^{i⟨δ, A^♭(c)|_S⟩}`
(`exp_inner_linkRead_boxRepLift_add_realShift` at `u = L t`). -/
theorem exp_inner_linkRead_boxRepLift_add (hr : r ≠ 0) {φ : (ι → ℤ) → X}
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i) {q : ℝ} (hrq : r * q = 2 * Real.pi)
    {s : S → CubicalCell (ι → ℤ) ι (k + 1)} {δ : EuclideanSpace ℝ S}
    (hδ : HasIntegerCharge k q s δ)
    {L : EuclideanSpace ℝ S →ₗ[ℝ] CubicalCell X ι (k + 1) → ℝ}
    (hL : ∀ t, linkRead (k + 1) s (fun b ↦ L t ⟨φ b.site, b.dirs⟩) = t)
    (c : Configuration e r (k + 1)) (t : EuclideanSpace ℝ S) :
    cexp (⟪δ, linkRead (k + 1) s
        (boxRepLift e r (k + 1) φ (c + realShift e r (k + 1) (L t)))⟫ * Complex.I) =
      cexp (⟪δ, t⟫ * Complex.I) *
        cexp (⟪δ, linkRead (k + 1) s (boxRepLift e r (k + 1) φ c)⟫ * Complex.I) := by
  rw [exp_inner_linkRead_boxRepLift_add_realShift hr hφ hrq hδ c (L t), hL]

open scoped Classical in
/-- **The extension by zero** of `t ∈ ℝ^S` along the links `s` to a potential on the torus,
`L t = ∑_σ t_σ 1_{[s σ]}`, `[b] = (φ(b.site), b.dirs)`: the field of the electric translations
`e^{i⟨t, E_S⟩}` of [LP1, §7.1]. It translates the potentials on the links by `t` when they are
distinct on the torus (`linkRead_linkExtension`). -/
def linkExtension (φ : (ι → ℤ) → X) (s : S → CubicalCell (ι → ℤ) ι k) :
    EuclideanSpace ℝ S →ₗ[ℝ] CubicalCell X ι k → ℝ :=
  ∑ σ, (EuclideanSpace.proj (𝕜 := ℝ) σ : EuclideanSpace ℝ S →ₗ[ℝ] ℝ).smulRight
    (Pi.single (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι k) 1)

omit [AddCommGroup X] [Fintype X] [Fintype ι] in
/-- **The extension by zero translates the potentials on the links by `t`**, for links that are
distinct on the torus. -/
theorem linkRead_linkExtension {φ : (ι → ℤ) → X} {s : S → CubicalCell (ι → ℤ) ι k}
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι k))
    (t : EuclideanSpace ℝ S) :
    linkRead k s (fun b ↦ linkExtension φ s t ⟨φ b.site, b.dirs⟩) = t := by
  classical
  ext σ
  have key (x : S) : (φ (s σ).site = φ (s x).site ∧ (s σ).dirs = (s x).dirs) ↔ σ = x :=
    ⟨fun h ↦ hs (by simp only [CubicalCell.mk.injEq]; exact h), fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
  simp [linkRead, linkExtension, Pi.single_apply, key]

omit [AddCommGroup X] [Fintype X] [Fintype ι] in
open scoped Classical in
/-- **The extension by zero at a cell** is the sum of the parameters of the links over it. -/
theorem linkExtension_apply (φ : (ι → ℤ) → X) (s : S → CubicalCell (ι → ℤ) ι k)
    (t : EuclideanSpace ℝ S) (b : CubicalCell X ι k) :
    linkExtension φ s t b = ∑ σ, if b = ⟨φ (s σ).site, (s σ).dirs⟩ then t σ else 0 := by
  simp [linkExtension, Pi.single_apply]

omit [AddCommGroup X] [Fintype X] [Fintype ι] in
/-- **Reading an extension along its own family**: for links `s` distinct on the torus and
disjoint from the links `s'` (`hd`), reading `L_s t + L_{s'} t'` along `s` (`linkRead`) returns
`t`. -/
theorem linkRead_linkExtension_add {S' : Type*} [Fintype S'] {φ : (ι → ℤ) → X}
    {s : S → CubicalCell (ι → ℤ) ι k} {s' : S' → CubicalCell (ι → ℤ) ι k}
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι k))
    (hd : ∀ σ σ', (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι k) ≠
      ⟨φ (s' σ').site, (s' σ').dirs⟩) (t : EuclideanSpace ℝ S) (t' : EuclideanSpace ℝ S') :
    linkRead k s (fun b ↦ (linkExtension φ s t + linkExtension φ s' t') ⟨φ b.site, b.dirs⟩) =
      t := by
  classical
  have h0 : linkRead k s (fun b ↦ linkExtension φ s' t' ⟨φ b.site, b.dirs⟩) = 0 := by
    ext σ
    change linkExtension φ s' t' ⟨φ (s σ).site, (s σ).dirs⟩ = 0
    rw [linkExtension_apply]
    exact Finset.sum_eq_zero fun σ' _ ↦ ite_eq_right (hd σ σ')
  have hsplit : (fun b : CubicalCell (ι → ℤ) ι k ↦
      (linkExtension φ s t + linkExtension φ s' t') ⟨φ b.site, b.dirs⟩) =
      (fun b ↦ linkExtension φ s t ⟨φ b.site, b.dirs⟩) +
        fun b ↦ linkExtension φ s' t' ⟨φ b.site, b.dirs⟩ := rfl
  rw [hsplit, map_add, linkRead_linkExtension hs, h0, add_zero]

omit [AddCommGroup X] [LinearOrder ι] in
/-- **Complementary readings split the square sum**: for link families `s, s'` partitioning the
cells of the torus, `∑_σ (A_s)_σ² + ∑_σ' (A_{s'})_σ'² = ∑_b A_b²`. -/
theorem sum_sq_linkRead_add_sum_sq_linkRead {S' : Type*} [Fintype S'] {φ : (ι → ℤ) → X}
    {s : S → CubicalCell (ι → ℤ) ι k} {s' : S' → CubicalCell (ι → ℤ) ι k}
    (hg : Function.Bijective (Sum.elim (fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι k))
      fun σ' ↦ ⟨φ (s' σ').site, (s' σ').dirs⟩)) (A : CubicalCell X ι k → ℝ) :
    ∑ σ, linkRead k s (fun b ↦ A ⟨φ b.site, b.dirs⟩) σ ^ 2 +
      ∑ σ', linkRead k s' (fun b ↦ A ⟨φ b.site, b.dirs⟩) σ' ^ 2 = ∑ b, A b ^ 2 := by
  rw [← (Equiv.ofBijective _ hg).sum_comp (fun b ↦ A b ^ 2), Fintype.sum_sum_type]
  rfl

omit [AddCommGroup X] in
/-- **Complementary link families parametrise the potentials**: if every cell of the torus is
`[s σ]` or `[s' σ']` for exactly one index (`hg`), then `(t, t') ↦ L_s t + L_{s'} t'`
(`linkExtension`) is a measurable equivalence carrying Lebesgue measure to Lebesgue measure. -/
theorem exists_measurableEquiv_linkExtension_add {S' : Type*} [Fintype S'] {φ : (ι → ℤ) → X}
    {s : S → CubicalCell (ι → ℤ) ι k} {s' : S' → CubicalCell (ι → ℤ) ι k}
    (hg : Function.Bijective (Sum.elim (fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι k))
      fun σ' ↦ ⟨φ (s' σ').site, (s' σ').dirs⟩)) :
    ∃ E : (EuclideanSpace ℝ S × EuclideanSpace ℝ S') ≃ᵐ (CubicalCell X ι k → ℝ),
      MeasurePreserving E volume volume ∧
        ∀ t, E t = linkExtension φ s t.1 + linkExtension φ s' t.2 := by
  classical
  set g := Equiv.ofBijective _ hg
  refine ⟨((MeasurableEquiv.prodCongr (MeasurableEquiv.toLp 2 (S → ℝ)).symm
      (MeasurableEquiv.toLp 2 (S' → ℝ)).symm).trans
        (MeasurableEquiv.sumPiEquivProdPi fun _ : S ⊕ S' ↦ ℝ).symm).trans
      (MeasurableEquiv.piCongrLeft (fun _ : CubicalCell X ι k ↦ ℝ) g), ?_, fun t ↦ ?_⟩
  · exact (measurePreserving_piCongrLeft (fun _ : CubicalCell X ι k ↦ (volume : Measure ℝ))
      g).comp ((measurePreserving_sumPiEquivProdPi_symm fun _ : S ⊕ S' ↦
        (volume : Measure ℝ)).comp ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
          S).prod (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp S')))
  refine Eq.symm (funext fun b ↦ ?_)
  obtain ⟨x, rfl⟩ := g.surjective b
  rw [MeasurableEquiv.coe_trans, MeasurableEquiv.coe_trans, Function.comp_apply,
    Function.comp_apply, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply,
    Pi.add_apply, linkExtension_apply, linkExtension_apply]
  rcases x with σ | σ'
  · have h1 (τ : S) : g (.inl σ) = ⟨φ (s τ).site, (s τ).dirs⟩ ↔ σ = τ :=
      (g.injective.eq_iff (a := .inl σ) (b := .inl τ)).trans Sum.inl.inj_iff
    have h2 (τ : S') : g (.inl σ) = ⟨φ (s' τ).site, (s' τ).dirs⟩ ↔ False :=
      ⟨fun h ↦ Sum.inl_ne_inr (g.injective (a₁ := .inl σ) (a₂ := .inr τ) h), False.elim⟩
    simp only [h1, h2, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ite_false,
      Finset.sum_const_zero, add_zero]
    rfl
  · have h1 (τ : S) : g (.inr σ') = ⟨φ (s τ).site, (s τ).dirs⟩ ↔ False :=
      ⟨fun h ↦ Sum.inr_ne_inl (g.injective (a₁ := .inr σ') (a₂ := .inl τ) h), False.elim⟩
    have h2 (τ : S') : g (.inr σ') = ⟨φ (s' τ).site, (s' τ).dirs⟩ ↔ σ' = τ :=
      (g.injective.eq_iff (a := .inr σ') (b := .inr τ)).trans Sum.inr.inj_iff
    simp only [h1, h2, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ite_false,
      Finset.sum_const_zero, zero_add]
    rfl

omit [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] [Fintype S] in
/-- **The complementary link family** of a family `s` of links distinct on the torus: the cells
not of the form `[s σ]`, lifted along a surjective covering `φ` (`Function.surjInv`). With `s` it
partitions the cells of the torus (the hypothesis of `exists_measurableEquiv_linkExtension_add`). -/
theorem bijective_sum_elim_linkCompl {φ : (ι → ℤ) → X} (hφs : Function.Surjective φ)
    {s : S → CubicalCell (ι → ℤ) ι k}
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι k)) :
    Function.Bijective (Sum.elim (fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι k))
      fun b : {b : CubicalCell X ι k // b ∉ Set.range fun σ ↦
        (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι k)} ↦
          (⟨φ (Function.surjInv hφs b.1.site), b.1.dirs⟩ : CubicalCell X ι k)) := by
  have hb (b : CubicalCell X ι k) :
      (⟨φ (Function.surjInv hφs b.site), b.dirs⟩ : CubicalCell X ι k) = b := by
    rw [Function.surjInv_eq hφs]
  refine ⟨fun x y hxy ↦ ?_, fun c ↦ ?_⟩
  · rcases x with σ | b <;> rcases y with τ | b' <;>
      simp only [Sum.elim_inl, Sum.elim_inr, hb] at hxy
    · exact congrArg Sum.inl (hs hxy)
    · exact absurd ⟨σ, hxy⟩ b'.2
    · exact absurd ⟨τ, hxy.symm⟩ b.2
    · exact congrArg Sum.inr (Subtype.ext hxy)
  · by_cases hc : c ∈ Set.range fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι k)
    · obtain ⟨σ, rfl⟩ := hc
      exact ⟨.inl σ, rfl⟩
    · exact ⟨.inr ⟨c, hc⟩, hb c⟩

/-- **Electric twisted integrals along complementary link families are one translation integral
over the potentials**: for link families `s, s'` partitioning the cells of the torus and a density
`H` of the potentials with `H(L_s t + L_{s'} t') = h(t) 𝐞⟪t, ξ⟫ h'(t') 𝐞⟪t', ξ'⟫`,
`g(E_s + 2πξ) g'(E_{s'} + 2πξ') = ∫ H(u) e^{i⟨u, E⟩} du`, `g = ∫ h e^{i⟨t, ·⟩} dt`. -/
theorem twistedOp_linkExtension_comp_eq_weakIntegral (hr : 0 < r) {S' : Type*} [Fintype S']
    {φ : (ι → ℤ) → X} {s : S → CubicalCell (ι → ℤ) ι k} {s' : S' → CubicalCell (ι → ℤ) ι k}
    (hg : Function.Bijective (Sum.elim (fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι k))
      fun σ' ↦ ⟨φ (s' σ').site, (s' σ').dirs⟩))
    {h : EuclideanSpace ℝ S → ℂ} {h' : EuclideanSpace ℝ S' → ℂ} (hh : Integrable h)
    (hh' : Integrable h') (ξ : EuclideanSpace ℝ S) (ξ' : EuclideanSpace ℝ S')
    {H : (CubicalCell X ι k → ℝ) → ℂ}
    (hH : ∀ t t', H (linkExtension φ s t + linkExtension φ s' t') =
      h t * ((Real.fourierChar ⟪t, ξ⟫ : Circle) : ℂ) *
        (h' t' * ((Real.fourierChar ⟪t', ξ'⟫ : Circle) : ℂ))) :
    Lp.twistedOp volume h (sliceElectric e I hr (linkExtension φ s)) ξ ∘L
        Lp.twistedOp volume h' (sliceElectric e I hr (linkExtension φ s')) ξ' =
      ContinuousLinearMap.weakIntegral volume fun u ↦ H u •
        (sliceTranslation I hr (realShift e r k u) :
          Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I)) := by
  classical
  have := Fintype.ofFinite I
  obtain ⟨E, hE, hEt⟩ := exists_measurableEquiv_linkExtension_add hg
  have hi : Integrable (fun t ↦ h t * ((Real.fourierChar ⟪t, ξ⟫ : Circle) : ℂ)) :=
    hh.norm.mono' (hh.aestronglyMeasurable.mul (by fun_prop : Continuous fun t ↦
      ((Real.fourierChar ⟪t, ξ⟫ : Circle) : ℂ)).aestronglyMeasurable)
      (ae_of_all _ fun t ↦ le_of_eq (by rw [norm_mul, Circle.norm_coe, mul_one]))
  have hi' : Integrable (fun t ↦ h' t * ((Real.fourierChar ⟪t, ξ'⟫ : Circle) : ℂ)) :=
    hh'.norm.mono' (hh'.aestronglyMeasurable.mul (by fun_prop : Continuous fun t ↦
      ((Real.fourierChar ⟪t, ξ'⟫ : Circle) : ℂ)).aestronglyMeasurable)
      (ae_of_all _ fun t ↦ le_of_eq (by rw [norm_mul, Circle.norm_coe, mul_one]))
  have hHE : H ∘ E = fun t ↦ h t.1 * ((Real.fourierChar ⟪t.1, ξ⟫ : Circle) : ℂ) *
      (h' t.2 * ((Real.fourierChar ⟪t.2, ξ'⟫ : Circle) : ℂ)) :=
    funext fun t ↦ by rw [Function.comp_apply, hEt, hH]
  have hHi : Integrable H := (hE.integrable_comp_emb E.measurableEmbedding).1
    (hHE ▸ hi.mul_prod hi')
  have hHi' : Integrable H (Measure.map E volume) := by
    rw [hE.map_eq]
    exact hHi
  have hA := weakIntegrable_fibreMatrix_diagonal_sliceTranslation (I := I) hr
    (measurable_realShift (e := e) (r := r) (k := k)) fun _ ↦ hHi'
  simp only [Lp.fibreMatrix_diagonal_const_comp] at hA
  have hmap := congrArg (fun μ ↦ ContinuousLinearMap.weakIntegral μ fun u ↦ H u •
    (sliceTranslation I hr (realShift e r k u) :
      Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I))) hE.map_eq
  have h1 : Lp.twistedOp volume h (sliceElectric e I hr (linkExtension φ s)) ξ ∘L
      Lp.twistedOp volume h' (sliceElectric e I hr (linkExtension φ s')) ξ' =
        ContinuousLinearMap.weakIntegral ((volume : Measure (EuclideanSpace ℝ S)).prod
          (volume : Measure (EuclideanSpace ℝ S'))) fun t ↦
          (h t.1 * ((Real.fourierChar ⟪t.1, ξ⟫ : Circle) : ℂ) *
            (h' t.2 * ((Real.fourierChar ⟪t.2, ξ'⟫ : Circle) : ℂ))) •
            (sliceTranslation I hr (realShift e r k
              (linkExtension φ s t.1 + linkExtension φ s' t.2)) :
              Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I)) :=
    twistedOp_sliceElectric_comp hr hh hh' ξ ξ'
  have h2 := ContinuousLinearMap.weakIntegral_map hE.measurable.aemeasurable hA
  refine h1.trans ?_
  have hG : (fun t : EuclideanSpace ℝ S × EuclideanSpace ℝ S' ↦
      (h t.1 * ((Real.fourierChar ⟪t.1, ξ⟫ : Circle) : ℂ) *
        (h' t.2 * ((Real.fourierChar ⟪t.2, ξ'⟫ : Circle) : ℂ))) •
        (sliceTranslation I hr (realShift e r k (linkExtension φ s t.1 + linkExtension φ s' t.2)) :
          Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I))) =
      fun t ↦ H (E t) • (sliceTranslation I hr (realShift e r k (E t)) :
          Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I)) :=
    funext fun t ↦ congrArg₂ (fun (c : ℂ) (x : Configuration e r k) ↦ c •
      (sliceTranslation I hr x : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
        Lp ℂ 2 (sliceMeasure e r k I))) (by rw [hEt, hH]) (by rw [hEt])
  exact Eq.trans (congrArg (fun A : EuclideanSpace ℝ S × EuclideanSpace ℝ S' →
      Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I) ↦
        ContinuousLinearMap.weakIntegral ((volume : Measure (EuclideanSpace ℝ S)).prod
          (volume : Measure (EuclideanSpace ℝ S'))) A) hG) (h2.symm.trans hmap)

omit [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] [Fintype S] in
/-- **Links with distinct sites on the torus are distinct on the torus**: the hypothesis of
`linkRead_linkExtension` holds when `φ` is injective on the sites of distinct links. -/
theorem injective_cell_of_injOn {φ : (ι → ℤ) → X} {s : S → CubicalCell (ι → ℤ) ι k}
    (hs : Function.Injective s) (hφ : Set.InjOn φ (Set.range fun σ ↦ (s σ).site)) :
    Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι k) := by
  intro σ σ' h
  simp only [CubicalCell.mk.injEq] at h
  have h1 : (s σ).site = (s σ').site := hφ ⟨σ, rfl⟩ ⟨σ', rfl⟩ h.1
  refine hs ?_
  cases hσ : s σ
  cases hσ' : s σ'
  simp_all

end Phase

/-! ### The quotient phase operators -/

section PhaseOperator

variable {S : Type*} [Fintype S]

variable (e I) in
/-- **The quotient phase** `e^{i⟨δ, A^♭|_S⟩}` on the slice `G × I`, `A^♭ = boxRepLift φ` the
canonical measurable lift. -/
def slicePhaseFun (φ : (ι → ℤ) → X) (s : S → CubicalCell (ι → ℤ) ι (k + 1))
    (δ : EuclideanSpace ℝ S) (p : Configuration e r (k + 1) × I) : ℂ :=
  cexp (⟪δ, linkRead (k + 1) s (boxRepLift e r (k + 1) φ p.1)⟫ * Complex.I)

omit [Fintype X] [MeasurableSpace I] [MeasurableSingletonClass I] [Finite I] in
theorem norm_slicePhaseFun (φ : (ι → ℤ) → X) (s : S → CubicalCell (ι → ℤ) ι (k + 1))
    (δ : EuclideanSpace ℝ S) (p : Configuration e r (k + 1) × I) :
    ‖slicePhaseFun e I φ s δ p‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

omit [Fintype X] [MeasurableSingletonClass I] [Finite I] in
/-- **The quotient phase is jointly measurable** in the exponent and the configuration. -/
theorem measurable_slicePhaseFun_uncurry [Finite X] (hr : r ≠ 0) (φ : (ι → ℤ) → X)
    (s : S → CubicalCell (ι → ℤ) ι (k + 1)) :
    Measurable (Function.uncurry (slicePhaseFun e I (r := r) φ s)) := by
  have h : Measurable fun q : EuclideanSpace ℝ S × (Configuration e r (k + 1) × I) ↦
      ⟪q.1, linkRead (k + 1) s (boxRepLift e r (k + 1) φ q.2.1)⟫ := by
    simp_rw [inner_linkRead]
    exact Finset.measurable_sum _ fun σ _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) σ).continuous.measurable.comp measurable_fst).mul
        ((measurable_pi_apply (s σ)).comp ((measurable_boxRepLift hr φ).comp
          (measurable_fst.comp measurable_snd)))
  exact ((Complex.measurable_ofReal.comp h).mul_const _).cexp

omit [Fintype X] [MeasurableSingletonClass I] [Finite I] in
theorem measurable_slicePhaseFun [Finite X] (hr : r ≠ 0) (φ : (ι → ℤ) → X)
    (s : S → CubicalCell (ι → ℤ) ι (k + 1)) (δ : EuclideanSpace ℝ S) :
    Measurable (slicePhaseFun e I (r := r) φ s δ) :=
  (measurable_slicePhaseFun_uncurry hr φ s).of_uncurry_left

omit [Fintype X] [MeasurableSingletonClass I] [Finite I] in
theorem memLp_top_slicePhaseFun [Finite X] (hr : r ≠ 0) (φ : (ι → ℤ) → X)
    (s : S → CubicalCell (ι → ℤ) ι (k + 1)) (δ : EuclideanSpace ℝ S)
    (μ : Measure (Configuration e r (k + 1) × I)) : MemLp (slicePhaseFun e I φ s δ) ∞ μ :=
  Lp.memLp_top_of_norm_le (measurable_slicePhaseFun hr φ s δ).aestronglyMeasurable
    fun p ↦ (norm_slicePhaseFun φ s δ p).le

variable (e I) in
/-- **The quotient phase operator** `W δ = e^{i⟨δ, A^♭|_S⟩}` of the slice space, for every `δ`;
at an exponent with integer charges it is the phase of [LP1, §7.1], independent of the lift
(`exp_inner_linkRead_boxRepLift_eq_liftRead`). -/
def slicePhase (hr : 0 < r) (φ : (ι → ℤ) → X) (s : S → CubicalCell (ι → ℤ) ι (k + 1))
    (δ : EuclideanSpace ℝ S) :
    Lp ℂ 2 (sliceMeasure e r (k + 1) I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r (k + 1) I) :=
  Lp.mulOfMemLpTop 2 _ (slicePhaseFun e I φ s δ) (memLp_top_slicePhaseFun hr.ne' φ s δ _)

variable {φ : (ι → ℤ) → X} {s : S → CubicalCell (ι → ℤ) ι (k + 1)}

omit [MeasurableSingletonClass I] [Finite I] in
theorem coeFn_slicePhase (hr : 0 < r) (δ : EuclideanSpace ℝ S)
    (f : Lp ℂ 2 (sliceMeasure e r (k + 1) I)) :
    (slicePhase e I hr φ s δ f : Configuration e r (k + 1) × I → ℂ) =ᵐ[sliceMeasure e r (k + 1) I]
      fun p ↦ slicePhaseFun e I φ s δ p * f p :=
  Lp.coeFn_mulOfMemLpTop _ _ f

omit [MeasurableSingletonClass I] [Finite I] in
theorem slicePhase_add (hr : 0 < r) (a b : EuclideanSpace ℝ S) :
    slicePhase e I hr φ s (a + b) = slicePhase e I hr φ s a ∘L slicePhase e I hr φ s b :=
  (Lp.mulOfMemLpTop_comp _ _ _ (ae_of_all _ fun p ↦ by
    simp only [slicePhaseFun, inner_add_left, Complex.ofReal_add, add_mul,
      Complex.exp_add])).symm

omit [MeasurableSingletonClass I] [Finite I] in
theorem slicePhase_zero (hr : 0 < r) : slicePhase e I hr φ s 0 = 1 :=
  Lp.mulOfMemLpTop_eq_one _ (ae_of_all _ fun p ↦ by simp [slicePhaseFun])

omit [MeasurableSingletonClass I] [Finite I] in
theorem norm_slicePhase_le (hr : 0 < r) (δ : EuclideanSpace ℝ S) :
    ‖slicePhase e I hr φ s δ‖ ≤ 1 :=
  Lp.norm_mulOfMemLpTop_le _ zero_le_one (ae_of_all _ fun p ↦ (norm_slicePhaseFun φ s δ p).le)

/-- **The quotient phases are weakly measurable**: Fubini for the jointly measurable integrand
`(δ, p) ↦ conj (Φ p) e^{i⟨δ, A^♭|_S⟩} Ψ p`. -/
theorem stronglyMeasurable_inner_slicePhase (hr : 0 < r)
    (Φ Ψ : Lp ℂ 2 (sliceMeasure e r (k + 1) I)) :
    StronglyMeasurable fun δ : EuclideanSpace ℝ S ↦ ⟪Φ, slicePhase e I hr φ s δ Ψ⟫_ℂ := by
  have := sigmaFinite_sliceMeasure (e := e) (k := k + 1) (I := I) hr
  set Φ' := (Lp.aestronglyMeasurable Φ).mk Φ
  set Ψ' := (Lp.aestronglyMeasurable Ψ).mk Ψ
  have hF : StronglyMeasurable (Function.uncurry fun (δ : EuclideanSpace ℝ S)
      (p : Configuration e r (k + 1) × I) ↦ conj (Φ' p) * (slicePhaseFun e I φ s δ p * Ψ' p)) :=
    ((Lp.aestronglyMeasurable Φ).stronglyMeasurable_mk.comp_measurable measurable_snd).star.mul
      ((measurable_slicePhaseFun_uncurry hr.ne' φ s).stronglyMeasurable.mul
        ((Lp.aestronglyMeasurable Ψ).stronglyMeasurable_mk.comp_measurable measurable_snd))
  have he : (fun δ : EuclideanSpace ℝ S ↦ ⟪Φ, slicePhase e I hr φ s δ Ψ⟫_ℂ) =
      fun δ ↦ ∫ p, conj (Φ' p) * (slicePhaseFun e I φ s δ p * Ψ' p)
        ∂(sliceMeasure e r (k + 1) I) := by
    funext δ
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.aestronglyMeasurable Φ).ae_eq_mk, (Lp.aestronglyMeasurable Ψ).ae_eq_mk,
      coeFn_slicePhase hr δ Ψ] with p h₁ h₂ h₃
    rw [RCLike.inner_apply', h₃, h₁, h₂]
  rw [he]
  exact hF.integral_prod_right

omit [MeasurableSingletonClass I] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- **The electric translations and the quotient phases are a covariant pair** at an exponent
with integer charges, for every field `L`: if `r q = 2π`, then
`e^{i⟨t, E_S⟩} W δ = e^{i⟨δ, (L t ∘ φ)|_S⟩} W δ e^{i⟨t, E_S⟩}`. -/
theorem sliceElectric_comp_slicePhase_linkRead (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i) {q : ℝ} (hrq : r * q = 2 * Real.pi)
    {δ : EuclideanSpace ℝ S} (hδ : HasIntegerCharge k q s δ)
    (L : V →ₗ[ℝ] CubicalCell X ι (k + 1) → ℝ) (t : V) :
    sliceElectric e I hr L t ∘L slicePhase e I hr φ s δ =
      cexp (⟪δ, linkRead (k + 1) s (fun b ↦ L t ⟨φ b.site, b.dirs⟩)⟫ * Complex.I) •
        (slicePhase e I hr φ s δ ∘L sliceElectric e I hr L t) := by
  ext f : 1
  refine Lp.ext ?_
  rw [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hmp := measurePreserving_sliceShift (I := I) hr (realShift e r (k + 1) (L t))
  filter_upwards [coeFn_sliceElectric hr t (slicePhase e I hr φ s δ f),
    hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_slicePhase hr δ f),
    Lp.coeFn_smul (cexp (⟪δ, linkRead (k + 1) s (fun b ↦ L t ⟨φ b.site, b.dirs⟩)⟫ * Complex.I))
      (slicePhase e I hr φ s δ (sliceElectric e I hr L t f)),
    coeFn_slicePhase hr δ (sliceElectric e I hr L t f), coeFn_sliceElectric hr t f]
    with p h₁ h₂ h₃ h₄ h₅
  simp only [Function.comp_apply] at h₂
  rw [h₁, h₂, h₃, Pi.smul_apply, h₄, h₅, smul_eq_mul, slicePhaseFun, slicePhaseFun,
    exp_inner_linkRead_boxRepLift_add_realShift hr.ne' hφ hrq hδ]
  ring

omit [MeasurableSingletonClass I] in
/-- **The electric translations and the quotient phases are a covariant pair** at an exponent
with integer charges ([LP1, §7.1]: "the local Weyl formulas remain valid on the quotient"): if
`r q = 2π` and `L` translates the potentials on the links `s` by `t`, then
`e^{i⟨t, E_S⟩} W δ = e^{i⟨δ, t⟩} W δ e^{i⟨t, E_S⟩}` (`sliceElectric_comp_slicePhase_linkRead`). -/
theorem sliceElectric_comp_slicePhase (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i) {q : ℝ} (hrq : r * q = 2 * Real.pi)
    {δ : EuclideanSpace ℝ S} (hδ : HasIntegerCharge k q s δ)
    {L : EuclideanSpace ℝ S →ₗ[ℝ] CubicalCell X ι (k + 1) → ℝ}
    (hL : ∀ t, linkRead (k + 1) s (fun b ↦ L t ⟨φ b.site, b.dirs⟩) = t)
    (t : EuclideanSpace ℝ S) :
    sliceElectric e I hr L t ∘L slicePhase e I hr φ s δ =
      cexp (⟪δ, t⟫ * Complex.I) • (slicePhase e I hr φ s δ ∘L sliceElectric e I hr L t) := by
  refine (sliceElectric_comp_slicePhase_linkRead hr hφ hrq hδ L t).trans ?_
  exact congrArg (· • (slicePhase e I hr φ s δ ∘L sliceElectric e I hr L t)) (by rw [hL])

/-- **Electric functions off the links commute with the phases on the links**: if the field `L`
vanishes on the links `[s σ]` (`hL`), the twisted integral `g(E_L + 2πξ)` commutes with every
phase `W δ` with integer charges on `s` (`sliceElectric_comp_slicePhase_linkRead` with the trivial
phase). -/
theorem twistedOp_sliceElectric_comp_slicePhase (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i) {q : ℝ} (hrq : r * q = 2 * Real.pi)
    {δ : EuclideanSpace ℝ S} (hδ : HasIntegerCharge k q s δ)
    {L : V →ₗ[ℝ] CubicalCell X ι (k + 1) → ℝ}
    (hL : ∀ t, linkRead (k + 1) s (fun b ↦ L t ⟨φ b.site, b.dirs⟩) = 0) {ν : Measure V}
    {h : V → ℂ} (hh : Integrable h ν) (ξ : V) :
    Lp.twistedOp ν h (sliceElectric e I hr L) ξ ∘L slicePhase e I hr φ s δ =
      slicePhase e I hr φ s δ ∘L Lp.twistedOp ν h (sliceElectric e I hr L) ξ := by
  refine Lp.twistedOp_comp_eq_comp_twistedOp hh (norm_sliceElectric_le hr)
    (stronglyMeasurable_inner_sliceElectric hr) (fun t ↦ ?_) ξ
  have h1 : cexp (⟪δ, linkRead (k + 1) s (fun b ↦ L t ⟨φ b.site, b.dirs⟩)⟫ * Complex.I) = 1 := by
    rw [hL, inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  exact (sliceElectric_comp_slicePhase_linkRead hr hφ hrq hδ L t).trans
    ((congrArg (· • (slicePhase e I hr φ s δ ∘L sliceElectric e I hr L t)) h1).trans
      (one_smul ℂ _))

end PhaseOperator

/-! ### The Fock localisation -/

section FockLocalisation

variable {K : Type*} [LinearOrder K] [Fintype K] [MeasurableSpace (Finset K)]
  [MeasurableSingletonClass (Finset K)]

variable (K) in
/-- **The Fock localisation** of a matrix `Υ` on the subsets of the local modes `Λ'` into the
crossing Fock space over `K` along `emb : Λ' ↪ K`: the tensor inclusion with the reordering sign
`fockMap emb Υ ⊗_Λ 1`, `Λ = emb(Λ')` ([LP1, §7.1]). It acts on the slice space as a matrix on the
fibres (`MeasureTheory.Lp.fibreMatrix`). -/
def fockLocalisation {Λ' : Type*} [LinearOrder Λ'] [Fintype Λ'] (emb : Λ' ↪ K)
    (Υ : Matrix (Finset Λ') (Finset Λ') ℂ) : Matrix (Finset K) (Finset K) ℂ :=
  ExteriorAlgebra.fockTensor (Finset.univ.map emb) (ExteriorAlgebra.fockMap emb Υ) 1

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [LinearOrder K] in
/-- **A matrix on the modes commutes with the electric translations.** -/
theorem sliceElectric_comp_fibreMatrix (hr : 0 < r) {L : V →ₗ[ℝ] CubicalCell X ι k → ℝ} (t : V)
    (M : Matrix (Finset K) (Finset K) ℂ) :
    sliceElectric e (Finset K) hr L t ∘L Lp.fibreMatrix M =
      Lp.fibreMatrix M ∘L sliceElectric e (Finset K) hr L t :=
  sliceTranslation_comp_fibreMatrix hr _ M

omit [LinearOrder K] in
/-- **A matrix on the modes commutes with the electric twisted integrals** `g(E_L + 2πξ)`. -/
theorem twistedOp_sliceElectric_comp_fibreMatrix (hr : 0 < r)
    {L : V →ₗ[ℝ] CubicalCell X ι k → ℝ} {ν : Measure V} {h : V → ℂ} (hh : Integrable h ν) (ξ : V)
    (M : Matrix (Finset K) (Finset K) ℂ) :
    Lp.twistedOp ν h (sliceElectric e (Finset K) hr L) ξ ∘L Lp.fibreMatrix M =
      Lp.fibreMatrix M ∘L Lp.twistedOp ν h (sliceElectric e (Finset K) hr L) ξ :=
  Lp.twistedOp_comp_eq_comp_twistedOp hh (norm_sliceElectric_le hr)
    (stronglyMeasurable_inner_sliceElectric hr) (fun t ↦ sliceElectric_comp_fibreMatrix hr t M) ξ

variable {S : Type*} [Fintype S] {φ : (ι → ℤ) → X} {s : S → CubicalCell (ι → ℤ) ι (k + 1)}

omit [LinearOrder K] in
/-- **A matrix on the modes commutes with the quotient phases.** -/
theorem slicePhase_comp_fibreMatrix (hr : 0 < r) (δ : EuclideanSpace ℝ S)
    (M : Matrix (Finset K) (Finset K) ℂ) :
    slicePhase e (Finset K) hr φ s δ ∘L Lp.fibreMatrix M =
      Lp.fibreMatrix M ∘L slicePhase e (Finset K) hr φ s δ := by
  have := sigmaFinite_volume_configuration (e := e) (k := k + 1) hr
  ext f : 1
  refine Lp.ext ?_
  have hW : ∀ᵐ c ∂(volume : Measure (Configuration e r (k + 1))), ∀ j,
      slicePhase e (Finset K) hr φ s δ f (c, j) =
        slicePhaseFun e (Finset K) φ s δ (c, j) * f (c, j) :=
    ae_all_iff.2 (ae_prod_count_iff.1 (coeFn_slicePhase hr δ f))
  filter_upwards [coeFn_slicePhase hr δ (Lp.fibreMatrix M f), Lp.coeFn_fibreMatrix M f,
    Lp.coeFn_fibreMatrix M (slicePhase e (Finset K) hr φ s δ f),
    Measure.quasiMeasurePreserving_fst.ae hW] with q h1 h2 h3 h4
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1, h2, h3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h4 j, smul_eq_mul, smul_eq_mul]
  simp only [slicePhaseFun]
  ring

omit [LinearOrder K] in
/-- **A fibre times an electric twisted integral along the complementary links is a sum of
translation integrals over all potentials**: for link families `s, s'` partitioning the cells of
the torus and densities `Hⱼ` with `Hⱼ(L_s t + L_{s'} t') = κⱼ(t) 𝐞⟪t, ξ⟫ h'(t') 𝐞⟪t', ξ'⟫`,
`(∑ⱼ W δⱼ gⱼ(E_s + 2πξ) Mⱼ) g'(E_{s'} + 2πξ') = ∑ⱼ W δⱼ Mⱼ (∫ Hⱼ(u) e^{i⟨u, E⟩} du)`
(`twistedOp_linkExtension_comp_eq_weakIntegral`; the twisted integrals commute with the
matrices). -/
theorem weylFibre_comp_twistedOp_linkExtension (hr : 0 < r) {S' : Type*} [Fintype S']
    {s' : S' → CubicalCell (ι → ℤ) ι (k + 1)}
    (hg : Function.Bijective (Sum.elim (fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ :
      CubicalCell X ι (k + 1))) fun σ' ↦ ⟨φ (s' σ').site, (s' σ').dirs⟩))
    {J : Type*} [Fintype J] (δ : J → EuclideanSpace ℝ S) {κ : J → EuclideanSpace ℝ S → ℂ}
    (hκ : ∀ j, Integrable (κ j)) (M : J → Matrix (Finset K) (Finset K) ℂ)
    {h' : EuclideanSpace ℝ S' → ℂ} (hh' : Integrable h') (ξ : EuclideanSpace ℝ S)
    (ξ' : EuclideanSpace ℝ S') {H : J → (CubicalCell X ι (k + 1) → ℝ) → ℂ}
    (hH : ∀ j t t', H j (linkExtension φ s t + linkExtension φ s' t') =
      κ j t * ((Real.fourierChar ⟪t, ξ⟫ : Circle) : ℂ) *
        (h' t' * ((Real.fourierChar ⟪t', ξ'⟫ : Circle) : ℂ))) :
    Lp.weylFibre (sliceElectric e (Finset K) hr (linkExtension φ s))
        (slicePhase e (Finset K) hr φ s) δ (fun _ ↦ volume) κ
        (fun j ↦ Lp.fibreMatrix (M j)) ξ ∘L
      Lp.twistedOp volume h' (sliceElectric e (Finset K) hr (linkExtension φ s')) ξ' =
    ∑ j, slicePhase e (Finset K) hr φ s (δ j) ∘L Lp.fibreMatrix (M j) ∘L
      ContinuousLinearMap.weakIntegral volume (fun u ↦ H j u •
        (sliceTranslation (Finset K) hr (realShift e r (k + 1) u) :
          Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K)) →L[ℂ]
            Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K)))) := by
  refine (Lp.weylFibre_comp _ _ _ ξ fun j ↦
    (twistedOp_sliceElectric_comp_fibreMatrix hr hh' ξ' (M j)).symm).trans
    (Finset.sum_congr rfl fun j _ ↦ congrArg (slicePhase e (Finset K) hr φ s (δ j) ∘L ·) ?_)
  refine Eq.trans ?_ (congrArg (Lp.fibreMatrix (M j) ∘L ·)
    (twistedOp_linkExtension_comp_eq_weakIntegral hr hg (hκ j) hh' ξ ξ' (hH j)))
  refine (ContinuousLinearMap.comp_assoc _ _ _).trans ((congrArg (_ ∘L ·)
    (twistedOp_sliceElectric_comp_fibreMatrix hr hh' ξ' (M j))).trans ?_)
  exact (ContinuousLinearMap.comp_assoc _ _ _).symm.trans ((congrArg (· ∘L _)
    (twistedOp_sliceElectric_comp_fibreMatrix hr (hκ j) ξ (M j))).trans
      (ContinuousLinearMap.comp_assoc _ _ _))

/-- **The kernel of a sum of phases, Fock matrices and translation integrals after the gauge
projection**: for densities `Hⱼ` of the potentials, measurable and integrable with bounded fibre
densities, `(∑ⱼ W δⱼ ι(Mⱼ) ∫ Hⱼ(u) τ_{[u]} du) P_G` has the kernel
`((c, i), (c', i')) ↦ ∑ⱼ e^{i⟨δⱼ, A^♭(c)|_S⟩} (Mⱼ)_{i i'} gaugeAverage ζ_{i'} (Hⱼ^♯(-·)) (c - c')`
(`hasL2Kernel_weakIntegral_smul_sliceTranslation_comp_sliceGaugeProjection`, then the Fock matrix
and the phase on the left): the operators of `weylFibre_comp_twistedOp_linkExtension` after `P_G`,
the electric part of `K_{β,S}^{1/2} B K_{β,S}^{1/2}` in [LP1, eq:diag-mixed-trace]. -/
theorem hasL2Kernel_sum_slicePhase_fibreMatrix_weakIntegral_sliceGaugeProjection (hr : 0 < r)
    {J : Type*} [Fintype J] (δ : J → EuclideanSpace ℝ S)
    (M : J → Matrix (Finset K) (Finset K) ℂ) (ζ : Finset K → CubicalCell X ι k → ℤ)
    {H : J → (CubicalCell X ι (k + 1) → ℝ) → ℂ} (hH : ∀ j, Measurable (H j))
    (hint : ∀ j, ∫⁻ x, ‖H j x‖ₑ ≠ ∞) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hfd : ∀ j c, fibreDensity e r (k + 1) (fun x ↦ ‖H j x‖ₑ) c ≤ C) :
    HasL2Kernel ((∑ j, slicePhase e (Finset K) hr φ s (δ j) ∘L Lp.fibreMatrix (M j) ∘L
        ContinuousLinearMap.weakIntegral volume (fun u ↦ H j u •
          (sliceTranslation (Finset K) hr (realShift e r (k + 1) u) :
            Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K)) →L[ℂ]
              Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K))))) ∘L
        sliceGaugeProjection e r k (Finset K) hr ζ)
      fun p ↦ ∑ j, slicePhaseFun e (Finset K) φ s (δ j) p.1 * M j p.1.2 p.2.2 *
        gaugeAverage e r k (ζ p.2.2) (fun x ↦ cfibreDensity e r (k + 1) (H j) (-x))
          (p.1.1 - p.2.1) := by
  have := sigmaFinite_volume_configuration (e := e) (k := k + 1) hr
  have := measurableAdd₂_configuration (e := e) (k := k + 1) hr
  have := measurableNeg_configuration (e := e) (k := k + 1) hr
  have hrow (j : J) (q : Configuration e r (k + 1) × Finset K) :=
    memLp_sliceConvolutionKernel_row hr
      (fun i ↦ memLp_gaugeAverage_cfibreDensity hr (ζ i) (hH j) (hint j) hC (hfd j)) q
  have hj (j : J) := ((hasL2Kernel_weakIntegral_smul_sliceTranslation_comp_sliceGaugeProjection hr
    ζ (hH j) (hint j) hC (hfd j)).fibreMatrix_comp (ae_of_all _ (hrow j)) (M j)).mul_left
      (coeFn_slicePhase (φ := φ) (s := s) hr (δ j))
  refine HasL2Kernel.congr_op (ContinuousLinearMap.finsetSum_comp _ _).symm
    (HasL2Kernel.congr_kernel (funext fun p ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
      (HasL2Kernel.finsetSum Finset.univ (fun j _ ↦ hj j) fun j _ ↦ ae_of_all _ fun q ↦ ?_))
  · simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_assoc]
  · dsimp only
    have h1 (l : Finset K) : MemLp (fun x : Configuration e r (k + 1) × Finset K ↦ M j q.2 l *
        if l = x.2 then gaugeAverage e r k (ζ l) (fun x ↦ cfibreDensity e r (k + 1) (H j) (-x))
          (q.1 - x.1) else 0) 2 (sliceMeasure e r (k + 1) (Finset K)) :=
      (hrow j (q.1, l)).const_mul (M j q.2 l)
    exact (memLp_finsetSum Finset.univ fun l _ ↦ h1 l).const_mul _

section Embedding

open ExteriorAlgebra

variable {Λ' : Type*} [LinearOrder Λ'] [Fintype Λ'] (emb : Λ' ↪ K)

omit [Fintype K] [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)] in
/-- **The Fock localisation at two local occupations**: the relabelled entry,
`ι(Υ)(emb(a), emb(a')) = invSign a · invSign a' · Υ a a'`. -/
theorem fockLocalisation_map_map (Υ : Matrix (Finset Λ') (Finset Λ') ℂ) (a a' : Finset Λ') :
    fockLocalisation K emb Υ (a.map emb) (a'.map emb) =
      invSign emb a * invSign emb a' * Υ a a' := by
  have h (b : Finset Λ') : b.map emb ∩ Finset.univ.map emb = b.map emb :=
    Finset.inter_eq_left.2 (Finset.map_subset_map.2 (Finset.subset_univ b))
  have h' (b : Finset Λ') : b.map emb \ Finset.univ.map emb = ∅ :=
    Finset.sdiff_eq_empty_iff_subset.2 (Finset.map_subset_map.2 (Finset.subset_univ b))
  simp only [fockLocalisation, fockTensor, Matrix.of_apply]
  rw [h, h, h' a, h' a', reorderSign_empty_right, reorderSign_empty_right, Matrix.one_apply_eq,
    fockMap_map_map]
  ring

omit [Fintype K] [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)] in
/-- **The Fock localisation vanishes from a local occupation to a nonlocal one.** -/
theorem fockLocalisation_eq_zero_of_not_subset (Υ : Matrix (Finset Λ') (Finset Λ') ℂ)
    {s : Finset K} (hs : ¬s ⊆ Finset.univ.map emb) (a : Finset Λ') :
    fockLocalisation K emb Υ s (a.map emb) = 0 := by
  have h' : a.map emb \ Finset.univ.map emb = ∅ :=
    Finset.sdiff_eq_empty_iff_subset.2 (Finset.map_subset_map.2 (Finset.subset_univ a))
  have hne : s \ Finset.univ.map emb ≠ ∅ := fun h ↦ hs (Finset.sdiff_eq_empty_iff_subset.1 h)
  simp only [fockLocalisation, fockTensor, Matrix.of_apply]
  rw [h', Matrix.one_apply_ne hne, mul_zero, mul_zero]

omit [Fintype K] [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)]
  [LinearOrder Λ'] in
theorem map_union_inter_univ_map {b : Finset K} (hb : Disjoint b (Finset.univ.map emb))
    (a : Finset Λ') : (a.map emb ∪ b) ∩ Finset.univ.map emb = a.map emb := by
  rw [Finset.union_inter_distrib_right,
    Finset.inter_eq_left.2 (Finset.map_subset_map.2 (Finset.subset_univ a)),
    Finset.disjoint_iff_inter_eq_empty.1 hb, Finset.union_empty]

omit [Fintype K] [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)]
  [LinearOrder Λ'] in
theorem map_union_sdiff_univ_map {b : Finset K} (hb : Disjoint b (Finset.univ.map emb))
    (a : Finset Λ') : (a.map emb ∪ b) \ Finset.univ.map emb = b := by
  rw [Finset.union_sdiff_distrib,
    Finset.sdiff_eq_empty_iff_subset.2 (Finset.map_subset_map.2 (Finset.subset_univ a)),
    Finset.sdiff_eq_self_of_disjoint hb, Finset.empty_union]

omit [Fintype K] [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)]
  [LinearOrder Λ'] in
/-- **Every set of modes splits along `Λ = emb(Λ')`**: `s = emb(a) ∪ (s \ Λ)`. -/
theorem exists_eq_map_union_sdiff (s : Finset K) :
    ∃ a : Finset Λ', s = a.map emb ∪ s \ Finset.univ.map emb := by
  obtain ⟨a, -, ha⟩ := Finset.subset_map_iff.1
    (Finset.inter_subset_right : s ∩ Finset.univ.map emb ⊆ Finset.univ.map emb)
  exact ⟨a, by rw [← ha, Finset.union_comm, Finset.sdiff_union_inter]⟩

omit [Fintype K] [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)]
  [LinearOrder Λ'] in
theorem injective_map_union {b : Finset K} (hb : Disjoint b (Finset.univ.map emb)) :
    Function.Injective fun a : Finset Λ' ↦ a.map emb ∪ b := fun a a' h ↦ by
  have h' := congrArg (· ∩ Finset.univ.map emb) h
  simp only [map_union_inter_univ_map emb hb] at h'
  exact Finset.map_injective emb h'

omit [Fintype K] [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)] in
/-- **The Fock localisation in the split `emb(a) ∪ b`**, `b` outside `Λ`:
`ι(Υ)(emb(a) ∪ b, emb(a') ∪ b') = ε(a, b) ε(a', b') Υ a a' δ_{b b'}`,
`ε(a, b) = r(emb(a), b) invSign a`. -/
theorem fockLocalisation_map_union (Υ : Matrix (Finset Λ') (Finset Λ') ℂ) {b b' : Finset K}
    (hb : Disjoint b (Finset.univ.map emb)) (hb' : Disjoint b' (Finset.univ.map emb))
    (a a' : Finset Λ') :
    fockLocalisation K emb Υ (a.map emb ∪ b) (a'.map emb ∪ b') =
      reorderSign (a.map emb) b * invSign emb a * (reorderSign (a'.map emb) b' * invSign emb a') *
        Υ a a' * (1 : Matrix (Finset K) (Finset K) ℂ) b b' := by
  simp only [fockLocalisation, fockTensor, Matrix.of_apply]
  rw [map_union_inter_univ_map emb hb, map_union_inter_univ_map emb hb',
    map_union_sdiff_univ_map emb hb, map_union_sdiff_univ_map emb hb', fockMap_map_map]
  ring

omit [Fintype K] [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)] in
/-- **The Fock localisation preserves the modes outside `Λ`.** -/
theorem fockLocalisation_map_union_eq_zero (Υ : Matrix (Finset Λ') (Finset Λ') ℂ)
    {b : Finset K} (hb : Disjoint b (Finset.univ.map emb)) (a : Finset Λ') {s : Finset K}
    (hs : s \ Finset.univ.map emb ≠ b) : fockLocalisation K emb Υ (a.map emb ∪ b) s = 0 := by
  simp only [fockLocalisation, fockTensor, Matrix.of_apply]
  rw [map_union_sdiff_univ_map emb hb, Matrix.one_apply_ne (Ne.symm hs), mul_zero, mul_zero]

omit [Fintype K] [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)] in
/-- **The Fock localisation is unital**: `ι(1) = 1`. -/
theorem fockLocalisation_one : fockLocalisation K emb 1 = 1 := by
  ext s t
  obtain ⟨a, ha⟩ := exists_eq_map_union_sdiff emb s
  obtain ⟨a', ha'⟩ := exists_eq_map_union_sdiff emb t
  have hb : Disjoint (s \ Finset.univ.map emb) (Finset.univ.map emb) := Finset.sdiff_disjoint
  have hb' : Disjoint (t \ Finset.univ.map emb) (Finset.univ.map emb) := Finset.sdiff_disjoint
  generalize s \ Finset.univ.map emb = b at ha hb
  generalize t \ Finset.univ.map emb = b' at ha' hb'
  subst ha ha'
  rw [fockLocalisation_map_union emb 1 hb hb' a a']
  by_cases hab : a = a'
  · subst hab
    by_cases hbb : b = b'
    · subst hbb
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq, Matrix.one_apply_eq]
      linear_combination (reorderSign (a.map emb) b * reorderSign (a.map emb) b : ℂ) *
          invSign_mul_self (R := ℂ) emb a + reorderSign_mul_self (R := ℂ) (a.map emb) b
    · rw [Matrix.one_apply_ne hbb, mul_zero, Matrix.one_apply_ne fun h ↦ hbb ?_]
      have h' := congrArg (· \ Finset.univ.map emb) h
      simpa only [map_union_sdiff_univ_map emb hb, map_union_sdiff_univ_map emb hb'] using h'
  · rw [Matrix.one_apply_ne hab, mul_zero, zero_mul, Matrix.one_apply_ne fun h ↦ hab ?_]
    have h' := congrArg (· ∩ Finset.univ.map emb) h
    simp only [map_union_inter_univ_map emb hb, map_union_inter_univ_map emb hb'] at h'
    exact Finset.map_injective emb h'

omit [Fintype K] [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)] in
/-- **The Fock localisation is linear**: `ι(z Υ) = z ι(Υ)`. -/
theorem fockLocalisation_smul (z : ℂ) (Υ : Matrix (Finset Λ') (Finset Λ') ℂ) :
    fockLocalisation K emb (z • Υ) = z • fockLocalisation K emb Υ := by
  ext s t
  obtain ⟨a, ha⟩ := exists_eq_map_union_sdiff emb s
  obtain ⟨a', ha'⟩ := exists_eq_map_union_sdiff emb t
  have hb : Disjoint (s \ Finset.univ.map emb) (Finset.univ.map emb) := Finset.sdiff_disjoint
  have hb' : Disjoint (t \ Finset.univ.map emb) (Finset.univ.map emb) := Finset.sdiff_disjoint
  generalize s \ Finset.univ.map emb = b at ha hb
  generalize t \ Finset.univ.map emb = b' at ha' hb'
  subst ha ha'
  rw [Matrix.smul_apply, fockLocalisation_map_union emb _ hb hb' a a',
    fockLocalisation_map_union emb _ hb hb' a a', Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

omit [Fintype K] [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)] in
theorem fockLocalisation_neg (Υ : Matrix (Finset Λ') (Finset Λ') ℂ) :
    fockLocalisation K emb (-Υ) = -fockLocalisation K emb Υ := by
  rw [← neg_one_smul ℂ Υ, fockLocalisation_smul, neg_one_smul]

omit [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)] in
/-- **The Fock localisation along the identity** is the identity: `ι_id(M) = M`. -/
theorem fockLocalisation_refl (M : Matrix (Finset K) (Finset K) ℂ) :
    fockLocalisation K (Function.Embedding.refl K) M = M := by
  ext s t
  have h2 (b : Finset K) : b \ Finset.univ = ∅ :=
    Finset.sdiff_eq_empty_iff_subset.2 (Finset.subset_univ b)
  have h3 (b : Finset K) : invSign (R := ℂ) (Function.Embedding.refl K) b = 1 := by
    refine Finset.prod_eq_one fun x _ ↦ ?_
    rw [Finset.filter_false_of_mem fun y _ h ↦ (lt_asymm h.1 h.2), Finset.card_empty, pow_zero]
  have h4 := fockMap_map_map (R := ℂ) (Function.Embedding.refl K) M s t
  rw [Finset.map_refl, Finset.map_refl, h3, h3, one_mul, one_mul] at h4
  change reorderSign (R := ℂ) (s ∩ Finset.univ.map (Function.Embedding.refl K))
      (s \ Finset.univ.map (Function.Embedding.refl K)) *
    reorderSign (t ∩ Finset.univ.map (Function.Embedding.refl K))
      (t \ Finset.univ.map (Function.Embedding.refl K)) *
    (fockMap (Function.Embedding.refl K) M (s ∩ Finset.univ.map (Function.Embedding.refl K))
      (t ∩ Finset.univ.map (Function.Embedding.refl K)) *
      (1 : Matrix (Finset K) (Finset K) ℂ) (s \ Finset.univ.map (Function.Embedding.refl K))
        (t \ Finset.univ.map (Function.Embedding.refl K))) = M s t
  rw [Finset.map_refl, Finset.inter_univ, Finset.inter_univ, h2, h2, reorderSign_empty_right,
    reorderSign_empty_right, h4, Matrix.one_apply_eq, one_mul, one_mul, mul_one]

variable (e₀ : Lp ℂ 2 (volume : Measure (Configuration e r k)))

variable (K) in
/-- **The local Fock space in the slice space**: `J w = ∑ₐ invSign a · w a · e₀ ⊗ δ_{emb(a)}`, for a
vector `e₀` of `L²(G)`; an isometry intertwining the local Fock operators with their localisations
when `‖e₀‖ = 1` (`norm_fockEmbedding`, `fockEmbedding_comp`). -/
def fockEmbedding :
    EuclideanSpace ℂ (Finset Λ') →L[ℂ] Lp ℂ 2 (sliceMeasure e r k (Finset K)) :=
  ∑ a, (invSign emb a : ℂ) • (EuclideanSpace.proj a).smulRight (Lp.ofFibre ℂ (a.map emb) e₀)

theorem fibre_fockEmbedding_map (w : EuclideanSpace ℂ (Finset Λ')) (a : Finset Λ') :
    Lp.fibre ℂ (a.map emb) (fockEmbedding K emb e₀ w) = (invSign emb a * w a) • e₀ := by
  simp [fockEmbedding, Lp.fibre_ofFibre, (Finset.map_injective emb).eq_iff, mul_smul]

theorem fibre_fockEmbedding_eq_zero (w : EuclideanSpace ℂ (Finset Λ')) {s : Finset K}
    (hs : ∀ a : Finset Λ', s ≠ a.map emb) : Lp.fibre ℂ s (fockEmbedding K emb e₀ w) = 0 := by
  simp [fockEmbedding, Lp.fibre_ofFibre, hs]

omit [Fintype K] [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)]
  [Fintype Λ'] in
theorem norm_invSign (a : Finset Λ') : ‖(invSign emb a : ℂ)‖ = 1 := by
  simp [invSign]

/-- **The local Fock space embeds isometrically** along a unit vector `e₀`. -/
theorem norm_fockEmbedding {e₀ : Lp ℂ 2 (volume : Measure (Configuration e r k))} (he₀ : ‖e₀‖ = 1)
    (w : EuclideanSpace ℂ (Finset Λ')) : ‖fockEmbedding K emb e₀ w‖ = ‖w‖ := by
  have h2 : ‖fockEmbedding K emb e₀ w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [Lp.norm_sq_eq_sum_norm_fibre_sq (𝕜 := ℂ), EuclideanSpace.norm_sq_eq]
    refine (Fintype.sum_of_injective (fun a : Finset Λ' ↦ a.map emb) (Finset.map_injective emb)
      (fun a : Finset Λ' ↦ ‖w a‖ ^ 2)
      (fun t : Finset K ↦ ‖Lp.fibre ℂ t (fockEmbedding K emb e₀ w)‖ ^ 2)
      (fun t ht ↦ by rw [fibre_fockEmbedding_eq_zero emb e₀ w fun a h ↦ ht ⟨a, h.symm⟩,
        norm_zero, zero_pow two_ne_zero]) fun a ↦ ?_).symm
    rw [fibre_fockEmbedding_map, norm_smul, he₀, mul_one, norm_mul, norm_invSign, one_mul]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- **The embedding intertwines the local Fock operators with their localisations**:
`J Υ = ι(Υ) J`. -/
theorem fockEmbedding_comp_toEuclideanCLM (Υ : Matrix (Finset Λ') (Finset Λ') ℂ) :
    fockEmbedding K emb e₀ ∘L Matrix.toEuclideanCLM (𝕜 := ℂ) Υ =
      Lp.fibreMatrix (fockLocalisation K emb Υ) ∘L fockEmbedding K emb e₀ := by
  ext1 w
  refine Lp.ext_fibre (𝕜 := ℂ) fun s ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Lp.fibre_fibreMatrix]
  by_cases hs : s ⊆ Finset.univ.map emb
  · obtain ⟨a, -, rfl⟩ := Finset.subset_map_iff.1 hs
    rw [fibre_fockEmbedding_map, ← Fintype.sum_of_injective (fun a' : Finset Λ' ↦ a'.map emb)
      (Finset.map_injective emb)
      (fun a' : Finset Λ' ↦ fockLocalisation K emb Υ (a.map emb) (a'.map emb) •
        Lp.fibre ℂ (a'.map emb) (fockEmbedding K emb e₀ w))
      (fun t : Finset K ↦
        fockLocalisation K emb Υ (a.map emb) t • Lp.fibre ℂ t (fockEmbedding K emb e₀ w))
      (fun t ht ↦ by
          rw [fibre_fockEmbedding_eq_zero emb e₀ w fun a' h ↦ ht ⟨a', h.symm⟩, smul_zero])
      fun _ ↦ rfl]
    simp only [fibre_fockEmbedding_map, fockLocalisation_map_map, smul_smul, ← Finset.sum_smul]
    congr 1
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    linear_combination (-(invSign emb a * Υ a a' * w a')) * invSign_mul_self (R := ℂ) emb a'
  · rw [fibre_fockEmbedding_eq_zero emb e₀ _ fun a h ↦ hs (by
      rw [h]; exact Finset.map_subset_map.2 (Finset.subset_univ a))]
    refine (Finset.sum_eq_zero fun t _ ↦ ?_).symm
    by_cases ht : ∃ a' : Finset Λ', t = a'.map emb
    · obtain ⟨a', rfl⟩ := ht
      rw [fockLocalisation_eq_zero_of_not_subset emb Υ hs, zero_smul]
    · rw [fibre_fockEmbedding_eq_zero emb e₀ w fun a' h ↦ ht ⟨a', h⟩, smul_zero]

omit [LinearOrder K] [Fintype K] [MeasurableSpace (Finset K)]
  [MeasurableSingletonClass (Finset K)] in
/-- **`L²(G)` has a unit vector**: `G` has positive volume (the box `[0, r)^{k-cells}` at the
zero cocycle) and is σ-finite. -/
theorem exists_norm_eq_one_configuration (hr : 0 < r) :
    ∃ e₀ : Lp ℂ 2 (volume : Measure (Configuration e r k)), ‖e₀‖ = 1 := by
  have := sigmaFinite_volume_configuration (e := e) (k := k) hr
  have hpos : 0 < (volume : Measure (Configuration e r k)) univ := by
    rw [volume_eq, Measure.map_apply measurable_mk MeasurableSet.univ, preimage_univ,
      ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_pi_Ico]
    refine ENNReal.mul_pos (Finset.prod_ne_zero_iff.2 fun _ _ ↦ by simpa using hr) ?_
    exact (Measure.count_ne_zero_iff.2 univ_nonempty)
  obtain ⟨t, ht, -, ht0, htop⟩ := Measure.exists_subset_measure_lt_top MeasurableSet.univ hpos
  set f := indicatorConstLp 2 ht htop.ne (1 : ℂ)
  have hf : f ≠ 0 := fun h0 ↦ by
    have h : ‖f‖ = ‖(1 : ℂ)‖ * volume.real t ^ (1 / (2 : ℝ≥0∞).toReal) :=
      norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top
    rw [h0, norm_zero, norm_one, one_mul] at h
    exact (Real.rpow_pos_of_pos (ENNReal.toReal_pos ht0.ne' htop.ne) _).ne' h.symm
  exact ⟨(‖f‖⁻¹ : ℂ) • f, norm_smul_inv_norm hf⟩

omit [LinearOrder K] [Fintype K] [MeasurableSpace (Finset K)]
  [MeasurableSingletonClass (Finset K)] in
/-- **`L²(G)` has a countable Hilbert basis.** -/
theorem exists_countable_hilbertBasis_configuration (hr : 0 < r) :
    ∃ (w : Set (Lp ℂ 2 (volume : Measure (Configuration e r k)))) (_ : Countable w),
      Nonempty (HilbertBasis w ℂ (Lp ℂ 2 (volume : Measure (Configuration e r k)))) := by
  have := countablyGenerated_configuration (e := e) (k := k) hr.ne'
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have := sigmaFinite_volume_configuration (e := e) (k := k) hr
  have : MeasureTheory.IsSeparable (volume : Measure (Configuration e r k)) := inferInstance
  have : SecondCountableTopology (Lp ℂ 2 (volume : Measure (Configuration e r k))) :=
    MeasureTheory.Lp.SecondCountableTopology
  exact exists_countable_hilbertBasis ℂ _

variable {N : Type*} (u : HilbertBasis N ℂ (Lp ℂ 2 (volume : Measure (Configuration e r k))))

variable (K) in
/-- **The Fock coefficients of the slice space**: for modes `b` outside `Λ = emb(Λ')` and a basis
vector `uₙ` of `L²(G)`, `P_{b,n} v = (a ↦ ε(a, b) ⟪uₙ, v(·, emb(a) ∪ b)⟫)`,
`ε(a, b) = invSign a · r(emb(a), b)`, and `0` if `b` meets `Λ`: a Parseval family
(`hasSum_norm_fockCoeff_sq`) intertwining the localisations with the local Fock operators
(`fockCoeff_comp_fibreMatrix`), the family `P` of `iSup_norm_weylFibre_eq`. -/
def fockCoeff (b : Finset K) (n : N) :
    Lp ℂ 2 (sliceMeasure e r k (Finset K)) →L[ℂ] EuclideanSpace ℂ (Finset Λ') :=
  if Disjoint b (Finset.univ.map emb) then
    ∑ a, ((invSign emb a * reorderSign (a.map emb) b : ℂ) •
      (innerSL ℂ (u n) ∘L Lp.fibre ℂ (a.map emb ∪ b))).smulRight (EuclideanSpace.single a 1)
  else 0

theorem fockCoeff_apply {b : Finset K} (hb : Disjoint b (Finset.univ.map emb)) (n : N)
    (v : Lp ℂ 2 (sliceMeasure e r k (Finset K))) (a : Finset Λ') :
    fockCoeff K emb u b n v a =
      invSign emb a * reorderSign (a.map emb) b * ⟪u n, Lp.fibre ℂ (a.map emb ∪ b) v⟫_ℂ := by
  simp [fockCoeff, hb, Pi.single_apply]

theorem fockCoeff_of_not_disjoint {b : Finset K} (hb : ¬Disjoint b (Finset.univ.map emb))
    (n : N) : fockCoeff K emb u b n = 0 := by
  simp [fockCoeff, hb]

omit [Fintype K] [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)] in
theorem norm_reorderSign (s t : Finset K) : ‖(reorderSign s t : ℂ)‖ = 1 := by
  simp [reorderSign]

theorem norm_fockCoeff_sq {b : Finset K} (hb : Disjoint b (Finset.univ.map emb)) (n : N)
    (v : Lp ℂ 2 (sliceMeasure e r k (Finset K))) :
    ‖fockCoeff K emb u b n v‖ ^ 2 =
      ∑ a : Finset Λ', ‖⟪u n, Lp.fibre ℂ (a.map emb ∪ b) v⟫_ℂ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [fockCoeff_apply emb u hb, norm_mul, norm_mul, norm_invSign, norm_reorderSign, one_mul,
    one_mul]

/-- **The Fock coefficients are a Parseval family**: `∑_{b, n} ‖P_{b,n} v‖² = ‖v‖²`. -/
theorem hasSum_norm_fockCoeff_sq (v : Lp ℂ 2 (sliceMeasure e r k (Finset K))) :
    HasSum (fun p : Finset K × N ↦ ‖fockCoeff K emb u p.1 p.2 v‖ ^ 2) (‖v‖ ^ 2) := by
  have hu (x : Lp ℂ 2 (volume : Measure (Configuration e r k))) :
      HasSum (fun n ↦ ‖⟪u n, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
    have h := (u.hasSum_inner_mul_inner x x).mapL (RCLike.reCLM (K := ℂ))
    have h1 : (fun n ↦ RCLike.reCLM (K := ℂ) (⟪x, u n⟫_ℂ * ⟪u n, x⟫_ℂ)) =
        fun n ↦ ‖⟪u n, x⟫_ℂ‖ ^ 2 := by
      funext n
      rw [RCLike.reCLM_apply, ← inner_conj_symm x (u n), RCLike.conj_mul]
      norm_cast
    rwa [h1, RCLike.reCLM_apply, inner_self_eq_norm_sq] at h
  have hb (b : Finset K) : HasSum (fun n ↦ ‖fockCoeff K emb u b n v‖ ^ 2)
      (if Disjoint b (Finset.univ.map emb) then
        ∑ a : Finset Λ', ‖Lp.fibre ℂ (a.map emb ∪ b) v‖ ^ 2 else 0) := by
    split_ifs with hbd
    · simp_rw [norm_fockCoeff_sq emb u hbd]
      exact hasSum_sum fun a _ ↦ hu _
    · simp_rw [fockCoeff_of_not_disjoint emb u hbd]
      simp
  have htot : ∑ b, (if Disjoint b (Finset.univ.map emb) then
      ∑ a : Finset Λ', ‖Lp.fibre ℂ (a.map emb ∪ b) v‖ ^ 2 else 0) = ‖v‖ ^ 2 := by
    rw [Lp.norm_sq_eq_sum_norm_fibre_sq (𝕜 := ℂ)]
    have hsplit : ∑ s : Finset K, ‖Lp.fibre ℂ s v‖ ^ 2 = ∑ b : Finset K, ∑ s : Finset K,
        if s \ Finset.univ.map emb = b then ‖Lp.fibre ℂ s v‖ ^ 2 else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [Finset.sum_ite_eq]; simp
    rw [hsplit]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs with hbd
    · refine Fintype.sum_of_injective (fun a : Finset Λ' ↦ a.map emb ∪ b)
        (injective_map_union emb hbd) (fun a : Finset Λ' ↦ ‖Lp.fibre ℂ (a.map emb ∪ b) v‖ ^ 2)
        (fun s : Finset K ↦ if s \ Finset.univ.map emb = b then ‖Lp.fibre ℂ s v‖ ^ 2 else 0)
        (fun s hs ↦ ite_eq_right fun h ↦ hs ?_) fun a ↦ by
          rw [ite_eq_left (map_union_sdiff_univ_map emb hbd a)]
      obtain ⟨a, ha⟩ := exists_eq_map_union_sdiff emb s
      rw [h] at ha
      exact ⟨a, ha.symm⟩
    · exact (Finset.sum_eq_zero fun s _ ↦ ite_eq_right fun h ↦ hbd (by
        rw [← h]; exact Finset.sdiff_disjoint)).symm
  rw [← htot]
  have key : ∀ (g : Finset K × N → ℝ) (G : Finset K → ℝ),
      (∀ b, HasSum (fun n ↦ g (b, n)) (G b)) → HasSum g (∑ b, G b) := by
    intro g G hg
    have hsplit : g = fun p ↦ ∑ b, if p.1 = b then g p else 0 := by
      funext p
      simp
    rw [hsplit]
    refine hasSum_sum fun b _ ↦ ?_
    refine ((Prod.mk_right_injective b).hasSum_iff fun p hp ↦
      ite_eq_right fun h ↦ hp ⟨p.2, by rw [← h]⟩).1 ?_
    simpa [Function.comp_def] using hg b
  exact key _ _ hb

/-- **The Fock coefficients intertwine the localisations with the local Fock operators**:
`P_{b,n} ι(Υ) = Υ P_{b,n}`. -/
theorem fockCoeff_comp_fibreMatrix (Υ : Matrix (Finset Λ') (Finset Λ') ℂ) (b : Finset K)
    (n : N) :
    fockCoeff K emb u b n ∘L Lp.fibreMatrix (fockLocalisation K emb Υ) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) Υ ∘L fockCoeff K emb u b n := by
  by_cases hb : Disjoint b (Finset.univ.map emb)
  swap
  · rw [fockCoeff_of_not_disjoint emb u hb, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero]
  ext1 v
  ext a
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, fockCoeff_apply emb u hb,
    Lp.fibre_fibreMatrix, inner_sum]
  simp only [inner_smul_right, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    fockCoeff_apply emb u hb]
  rw [← Fintype.sum_of_injective (fun a' : Finset Λ' ↦ a'.map emb ∪ b) (injective_map_union emb hb)
      (fun a' : Finset Λ' ↦ fockLocalisation K emb Υ (a.map emb ∪ b) (a'.map emb ∪ b) *
        ⟪u n, Lp.fibre ℂ (a'.map emb ∪ b) v⟫_ℂ)
      (fun s : Finset K ↦ fockLocalisation K emb Υ (a.map emb ∪ b) s * ⟪u n, Lp.fibre ℂ s v⟫_ℂ)
      (fun s hs ↦ by
        rw [fockLocalisation_map_union_eq_zero emb Υ hb a fun h ↦ hs ?_, zero_mul]
        obtain ⟨a', ha'⟩ := exists_eq_map_union_sdiff emb s
        rw [h] at ha'
        exact ⟨a', ha'.symm⟩)
      fun _ ↦ rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [fockLocalisation_map_union emb Υ hb hb, Matrix.one_apply_eq]
  linear_combination (Υ a a' * ⟪u n, Lp.fibre ℂ (a'.map emb ∪ b) v⟫_ℂ * invSign emb a' *
      reorderSign (a'.map emb) b * reorderSign (a.map emb) b * reorderSign (a.map emb) b) *
      invSign_mul_self (R := ℂ) emb a +
    (Υ a a' * ⟪u n, Lp.fibre ℂ (a'.map emb ∪ b) v⟫_ℂ * invSign emb a' *
      reorderSign (a'.map emb) b) * reorderSign_mul_self (R := ℂ) (a.map emb) b

end Embedding

end FockLocalisation

/-! ### The slice instance of the Fell absorption -/

section SliceInstance

variable {S : Type*} [Fintype S] {φ : (ι → ℤ) → X} {s : S → CubicalCell (ι → ℤ) ι (k + 1)}
  {K : Type*} [LinearOrder K] [Fintype K] [MeasurableSpace (Finset K)]
  [MeasurableSingletonClass (Finset K)] {Λ' : Type*} [LinearOrder Λ'] [Fintype Λ']
  (emb : Λ' ↪ K) {J : Type*} [Fintype J] {δ : J → EuclideanSpace ℝ S}
  {ν : J → Measure (EuclideanSpace ℝ S)} [∀ j, SFinite (ν j)] {h : J → EuclideanSpace ℝ S → ℂ}

/-- **The slice instance of the Fell absorption** `iSup_norm_weylFibre_eq` (the reduction of
[LP1, prop:diag-local-norm] to the realisation on `𝔚(S, Λ)`): on the slice space
`H^l = L²(G × Finset K)`, with the electric translations along the extension by zero
(`linkExtension`), the quotient phases and the Fock localisation along `emb`, for exponents with
integer charges (`r q = 2π`) and links distinct on the torus,
`sup_ξ ‖∑ⱼ W δⱼ gⱼ(E_S + 2πξ) ι(Υⱼ)‖ = ‖∑ⱼ e^{i⟨δⱼ, A⟩} (gⱼ Υⱼ)(E)‖` on `L²(ℝ^S; 𝓕_Λ)`. -/
theorem iSup_norm_weylFibre_slice_eq (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1)))
    {q : ℝ} (hrq : r * q = 2 * Real.pi) (hδ : ∀ j, HasIntegerCharge k q s (δ j))
    (hh : ∀ j, Integrable (h j) (ν j)) (Υ : J → Matrix (Finset Λ') (Finset Λ') ℂ) :
    ⨆ ξ, ‖Lp.weylFibre (sliceElectric e (Finset K) hr (linkExtension φ s))
        (slicePhase e (Finset K) hr φ s) δ ν h
        (fun j ↦ Lp.fibreMatrix (fockLocalisation K emb (Υ j))) ξ‖ =
      ‖Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ')) δ ν h
        fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ j)‖ := by
  have := secondCountableTopology_slice (e := e) (k := k + 1) (I := Finset K) hr
  obtain ⟨e₀, he₀⟩ := exists_norm_eq_one_configuration (e := e) (k := k + 1) hr
  obtain ⟨w, hw, ⟨u⟩⟩ := exists_countable_hilbertBasis_configuration (e := e) (k := k + 1) hr
  exact Lp.iSup_norm_weylFibre_eq (sliceElectric_add hr) (sliceElectric_zero hr)
    (stronglyMeasurable_inner_sliceElectric hr) (norm_sliceElectric_le hr) (slicePhase_add hr)
    (slicePhase_zero hr) (stronglyMeasurable_inner_slicePhase hr) (norm_slicePhase_le hr)
    (fun j t ↦ sliceElectric_comp_slicePhase hr hφ hrq (hδ j) (linkRead_linkExtension hs) t) hh
    (fun j t ↦ sliceElectric_comp_fibreMatrix hr t _)
    (fun j a ↦ slicePhase_comp_fibreMatrix hr a _) (hasSum_norm_fockCoeff_sq emb u)
    (fun p j ↦ fockCoeff_comp_fibreMatrix emb u (Υ j) p.1 p.2) (norm_fockEmbedding emb he₀)
    fun j ↦ fockEmbedding_comp_toEuclideanCLM emb e₀ (Υ j)

/-- **Every fibre of the slice realisation is bounded by the local norm**
(`MeasureTheory.Lp.norm_weylFibre_le` at the slice objects):
`‖∑ⱼ W δⱼ gⱼ(E_S + 2πξ) ι(Υⱼ)‖ ≤ ‖∑ⱼ e^{i⟨δⱼ, A⟩} (gⱼ Υⱼ)(E)‖`. -/
theorem norm_weylFibre_slice_le (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1)))
    {q : ℝ} (hrq : r * q = 2 * Real.pi) (hδ : ∀ j, HasIntegerCharge k q s (δ j))
    (hh : ∀ j, Integrable (h j) (ν j)) (Υ : J → Matrix (Finset Λ') (Finset Λ') ℂ)
    (ξ : EuclideanSpace ℝ S) :
    ‖Lp.weylFibre (sliceElectric e (Finset K) hr (linkExtension φ s))
        (slicePhase e (Finset K) hr φ s) δ ν h
        (fun j ↦ Lp.fibreMatrix (fockLocalisation K emb (Υ j))) ξ‖ ≤
      ‖Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ')) δ ν h
        fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ j)‖ := by
  have := secondCountableTopology_slice (e := e) (k := k + 1) (I := Finset K) hr
  obtain ⟨w, hw, ⟨u⟩⟩ := exists_countable_hilbertBasis_configuration (e := e) (k := k + 1) hr
  exact Lp.norm_weylFibre_le (sliceElectric_add hr) (sliceElectric_zero hr)
    (stronglyMeasurable_inner_sliceElectric hr) (norm_sliceElectric_le hr) (slicePhase_add hr)
    (slicePhase_zero hr) (stronglyMeasurable_inner_slicePhase hr) (norm_slicePhase_le hr)
    (fun j t ↦ sliceElectric_comp_slicePhase hr hφ hrq (hδ j) (linkRead_linkExtension hs) t) hh
    (fun j t ↦ sliceElectric_comp_fibreMatrix hr t _)
    (fun j a ↦ slicePhase_comp_fibreMatrix hr a _) (hasSum_norm_fockCoeff_sq emb u)
    (fun p j ↦ fockCoeff_comp_fibreMatrix emb u (Υ j) p.1 p.2) ξ

/-- **Presentation independence of the slice realisation** ([LP1, §7.1]: "uniqueness of the
normal form makes the representation independent of its presentation";
`MeasureTheory.Lp.weylFibre_eq_of_weylPresentation_eq` at the slice objects): two presentations
with integer charges of the same element `∑ⱼ e^{i⟨δⱼ, A⟩} (gⱼ Υⱼ)(E)` of `L²(ℝ^S; 𝓕_Λ)` have the
same fibres `∑ⱼ W δⱼ gⱼ(E_S + 2πξ) ι(Υⱼ)` on the slice space. -/
theorem weylFibre_slice_eq_of_weylPresentation_eq (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1)))
    {q : ℝ} (hrq : r * q = 2 * Real.pi) {J' : Type*} [Fintype J']
    {δ' : J' → EuclideanSpace ℝ S} {ν' : J' → Measure (EuclideanSpace ℝ S)} [∀ j, SFinite (ν' j)]
    {h' : J' → EuclideanSpace ℝ S → ℂ} (hδ : ∀ j, HasIntegerCharge k q s (δ j))
    (hδ' : ∀ j, HasIntegerCharge k q s (δ' j)) (hh : ∀ j, Integrable (h j) (ν j))
    (hh' : ∀ j, Integrable (h' j) (ν' j)) (Υ : J → Matrix (Finset Λ') (Finset Λ') ℂ)
    (Υ' : J' → Matrix (Finset Λ') (Finset Λ') ℂ)
    (hX : Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ')) δ ν h
        (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ j)) =
      Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ')) δ' ν' h'
        fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ' j))
    (ξ : EuclideanSpace ℝ S) :
    Lp.weylFibre (sliceElectric e (Finset K) hr (linkExtension φ s))
        (slicePhase e (Finset K) hr φ s) δ ν h
        (fun j ↦ Lp.fibreMatrix (fockLocalisation K emb (Υ j))) ξ =
      Lp.weylFibre (sliceElectric e (Finset K) hr (linkExtension φ s))
        (slicePhase e (Finset K) hr φ s) δ' ν' h'
        (fun j ↦ Lp.fibreMatrix (fockLocalisation K emb (Υ' j))) ξ := by
  have := secondCountableTopology_slice (e := e) (k := k + 1) (I := Finset K) hr
  obtain ⟨w, hw, ⟨u⟩⟩ := exists_countable_hilbertBasis_configuration (e := e) (k := k + 1) hr
  exact Lp.weylFibre_eq_of_weylPresentation_eq (sliceElectric_add hr) (sliceElectric_zero hr)
    (stronglyMeasurable_inner_sliceElectric hr) (norm_sliceElectric_le hr) (slicePhase_add hr)
    (slicePhase_zero hr) (stronglyMeasurable_inner_slicePhase hr) (norm_slicePhase_le hr)
    (fun j t ↦ sliceElectric_comp_slicePhase hr hφ hrq (hδ j) (linkRead_linkExtension hs) t)
    (fun j t ↦ sliceElectric_comp_slicePhase hr hφ hrq (hδ' j) (linkRead_linkExtension hs) t) hh
    hh' (fun j t ↦ sliceElectric_comp_fibreMatrix hr t _)
    (fun j t ↦ sliceElectric_comp_fibreMatrix hr t _)
    (fun j a ↦ slicePhase_comp_fibreMatrix hr a _) (fun j a ↦ slicePhase_comp_fibreMatrix hr a _)
    (hasSum_norm_fockCoeff_sq emb u) (fun p j ↦ fockCoeff_comp_fibreMatrix emb u (Υ j) p.1 p.2)
    (fun p j ↦ fockCoeff_comp_fibreMatrix emb u (Υ' j) p.1 p.2) hX ξ

variable {J₂ J₃ : Type*} [Fintype J₂] [Fintype J₃] {δ₂ : J₂ → EuclideanSpace ℝ S}
  {δ₃ : J₃ → EuclideanSpace ℝ S} {ν₂ : J₂ → Measure (EuclideanSpace ℝ S)}
  {ν₃ : J₃ → Measure (EuclideanSpace ℝ S)} [∀ j, SFinite (ν₂ j)] [∀ j, SFinite (ν₃ j)]
  {h₂ : J₂ → EuclideanSpace ℝ S → ℂ} {h₃ : J₃ → EuclideanSpace ℝ S → ℂ}

/-- **The slice fibres are multiplicative**
(`MeasureTheory.Lp.weylFibre_mul_of_weylPresentation_mul` at the slice objects): for presentations
with integer charges and `x₁ x₂ = x₃` on `L²(ℝ^S; 𝓕_Λ)`, `G₁(ξ) G₂(ξ) = G₃(ξ)` on the slice
space. -/
theorem weylFibre_slice_mul_of_weylPresentation_mul (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1)))
    {q : ℝ} (hrq : r * q = 2 * Real.pi) (hδ : ∀ j, HasIntegerCharge k q s (δ j))
    (hδ₂ : ∀ j, HasIntegerCharge k q s (δ₂ j)) (hδ₃ : ∀ j, HasIntegerCharge k q s (δ₃ j))
    (hh : ∀ j, Integrable (h j) (ν j)) (hh₂ : ∀ j, Integrable (h₂ j) (ν₂ j))
    (hh₃ : ∀ j, Integrable (h₃ j) (ν₃ j)) (Υ : J → Matrix (Finset Λ') (Finset Λ') ℂ)
    (Υ₂ : J₂ → Matrix (Finset Λ') (Finset Λ') ℂ) (Υ₃ : J₃ → Matrix (Finset Λ') (Finset Λ') ℂ)
    (hX : Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ')) δ ν h
        (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ j)) *
      Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ')) δ₂ ν₂ h₂
        (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ₂ j)) =
      Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ')) δ₃ ν₃ h₃
        fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ₃ j))
    (ξ : EuclideanSpace ℝ S) :
    Lp.weylFibre (sliceElectric e (Finset K) hr (linkExtension φ s))
        (slicePhase e (Finset K) hr φ s) δ ν h
        (fun j ↦ Lp.fibreMatrix (fockLocalisation K emb (Υ j))) ξ *
      Lp.weylFibre (sliceElectric e (Finset K) hr (linkExtension φ s))
        (slicePhase e (Finset K) hr φ s) δ₂ ν₂ h₂
        (fun j ↦ Lp.fibreMatrix (fockLocalisation K emb (Υ₂ j))) ξ =
      Lp.weylFibre (sliceElectric e (Finset K) hr (linkExtension φ s))
        (slicePhase e (Finset K) hr φ s) δ₃ ν₃ h₃
        (fun j ↦ Lp.fibreMatrix (fockLocalisation K emb (Υ₃ j))) ξ := by
  have := secondCountableTopology_slice (e := e) (k := k + 1) (I := Finset K) hr
  obtain ⟨w, hw, ⟨u⟩⟩ := exists_countable_hilbertBasis_configuration (e := e) (k := k + 1) hr
  have hcov {δ' : EuclideanSpace ℝ S} (hδ' : HasIntegerCharge k q s δ') (t : EuclideanSpace ℝ S) :=
    sliceElectric_comp_slicePhase (I := Finset K) hr hφ hrq hδ' (linkRead_linkExtension hs) t
  exact Lp.weylFibre_mul_of_weylPresentation_mul (sliceElectric_add hr) (sliceElectric_zero hr)
    (stronglyMeasurable_inner_sliceElectric hr) (norm_sliceElectric_le hr) (slicePhase_add hr)
    (slicePhase_zero hr) (stronglyMeasurable_inner_slicePhase hr) (norm_slicePhase_le hr)
    (fun j ↦ hcov (hδ j)) (fun j ↦ hcov (hδ₂ j)) (fun j ↦ hcov (hδ₃ j)) hh hh₂ hh₃
    (fun j t ↦ sliceElectric_comp_fibreMatrix hr t _)
    (fun j t ↦ sliceElectric_comp_fibreMatrix hr t _)
    (fun j t ↦ sliceElectric_comp_fibreMatrix hr t _)
    (fun j a ↦ slicePhase_comp_fibreMatrix hr a _) (fun j a ↦ slicePhase_comp_fibreMatrix hr a _)
    (fun j a ↦ slicePhase_comp_fibreMatrix hr a _) (hasSum_norm_fockCoeff_sq emb u)
    (fun p j ↦ fockCoeff_comp_fibreMatrix emb u (Υ j) p.1 p.2)
    (fun p j ↦ fockCoeff_comp_fibreMatrix emb u (Υ₂ j) p.1 p.2)
    (fun p j ↦ fockCoeff_comp_fibreMatrix emb u (Υ₃ j) p.1 p.2) hX ξ

/-- **The slice fibres preserve adjoints**
(`MeasureTheory.Lp.weylFibre_star_of_weylPresentation_star` at the slice objects): for
presentations with integer charges and `x₁⋆ = x₂` on `L²(ℝ^S; 𝓕_Λ)`, `G₁(ξ)⋆ = G₂(ξ)`. -/
theorem weylFibre_slice_star_of_weylPresentation_star (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1)))
    {q : ℝ} (hrq : r * q = 2 * Real.pi) (hδ : ∀ j, HasIntegerCharge k q s (δ j))
    (hδ₂ : ∀ j, HasIntegerCharge k q s (δ₂ j)) (hh : ∀ j, Integrable (h j) (ν j))
    (hh₂ : ∀ j, Integrable (h₂ j) (ν₂ j)) (Υ : J → Matrix (Finset Λ') (Finset Λ') ℂ)
    (Υ₂ : J₂ → Matrix (Finset Λ') (Finset Λ') ℂ)
    (hX : star (Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ')) δ ν h
        (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ j))) =
      Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ')) δ₂ ν₂ h₂
        fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ₂ j))
    (ξ : EuclideanSpace ℝ S) :
    star (Lp.weylFibre (sliceElectric e (Finset K) hr (linkExtension φ s))
        (slicePhase e (Finset K) hr φ s) δ ν h
        (fun j ↦ Lp.fibreMatrix (fockLocalisation K emb (Υ j))) ξ) =
      Lp.weylFibre (sliceElectric e (Finset K) hr (linkExtension φ s))
        (slicePhase e (Finset K) hr φ s) δ₂ ν₂ h₂
        (fun j ↦ Lp.fibreMatrix (fockLocalisation K emb (Υ₂ j))) ξ := by
  have := secondCountableTopology_slice (e := e) (k := k + 1) (I := Finset K) hr
  obtain ⟨w, hw, ⟨u⟩⟩ := exists_countable_hilbertBasis_configuration (e := e) (k := k + 1) hr
  have hcov {δ' : EuclideanSpace ℝ S} (hδ' : HasIntegerCharge k q s δ') (t : EuclideanSpace ℝ S) :=
    sliceElectric_comp_slicePhase (I := Finset K) hr hφ hrq hδ' (linkRead_linkExtension hs) t
  exact Lp.weylFibre_star_of_weylPresentation_star (sliceElectric_add hr)
    (sliceElectric_zero hr) (stronglyMeasurable_inner_sliceElectric hr) (norm_sliceElectric_le hr)
    (slicePhase_add hr) (slicePhase_zero hr) (stronglyMeasurable_inner_slicePhase hr)
    (norm_slicePhase_le hr) (fun j ↦ hcov (hδ j)) (fun j ↦ hcov (hδ₂ j)) hh hh₂
    (fun j t ↦ sliceElectric_comp_fibreMatrix hr t _)
    (fun j t ↦ sliceElectric_comp_fibreMatrix hr t _)
    (fun j a ↦ slicePhase_comp_fibreMatrix hr a _) (fun j a ↦ slicePhase_comp_fibreMatrix hr a _)
    (hasSum_norm_fockCoeff_sq emb u) (fun p j ↦ fockCoeff_comp_fibreMatrix emb u (Υ j) p.1 p.2)
    (fun p j ↦ fockCoeff_comp_fibreMatrix emb u (Υ₂ j) p.1 p.2) hX ξ

end SliceInstance

end AbelianGauge
