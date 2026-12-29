/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.TransferUnitMul
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.TransferTraceSigma
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.SigmaCongrLeft
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Schatten.Unitary

/-!
# Transfer operators on two mirror spaces related by a relabeling of both sides

Two slab integrands on two different mirror spaces `Z' × J'` and `Z × J`, related by
measure-preserving relabelings `A` of the upper and `B` of the lower mirror data and unimodular
signs `s`, `t`,

`g'(x, w, x')_{I' I} = s(x', I') g((B (x, I)).1, w, (A (x', I')).1)_{(A (x', I')).2, (B (x, I)).2}
  t(x, I)`,

have conjugate transfer operators `𝔖[g'] = U 𝔖[g] W`, `U = M_s V_A`, `W = V_{B⁻¹} M_t`, surjective
linear isometries between the two `L²` spaces (`transferOp_eq_comp_comp_of_relabel`, with no
integrability hypothesis: both kernels are square integrable or neither is), hence equal Schatten
norms at every exponent (`schattenNorm_transferOp_eq_of_relabel`,
`ContinuousLinearMap.schattenNorm_eq_of_eq_comp_comp`). The relabelings may change the class
system of the mirrors: on disjoint unions of mirror spaces, a class bijection `κ` with
measure-preserving maps of the classes and relabelings of the Fock blocks transports a block
kernel from the classes `(a', b')` to `(κ_B a', κ_A b')`
(`transferOp_sigmaKernel_eq_comp_comp_of_sigmaCongr`,
`schattenNorm_transferOp_sigmaKernel_eq_of_sigmaCongr`).

This is the CLASS-SHIFT operator of [LP1] `prop:unequal-slabs`, proof L4297–4299 (archived
`QED3/OLD/…/LPM1.tex`, e9825ce): the slab operator depends on the levels, not on the class system
presenting them; two presentations give operators with the same Schatten norms.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.2
  `eq:slab-operator-rules`; archived `QED3/OLD/…/LPM1.tex` §10.
-/

@[expose] public section

open Set
open scoped ENNReal ComplexConjugate

namespace MeasureTheory

/-! ### Kernels relabeled on both sides between two spaces -/

section Relabel

variable {Y Y' : Type*} [MeasurableSpace Y] [MeasurableSpace Y'] {μ : Measure Y} {μ' : Measure Y'}

/-- **The kernel of a kernel operator relabeled on both sides between two spaces**: if `T` has
the kernel `k` and `A`, `B : Y' ≃ᵐ Y` are measure preserving, `s`, `t` unimodular, then
`M_s V_A T V_{B⁻¹} M_t` has the kernel `(y, x) ↦ s y k(A y, B x) t x`. -/
theorem HasL2Kernel.relabel_unitMul {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {k : Y × Y → ℂ}
    (hT : HasL2Kernel T k) (A B : Y' ≃ᵐ Y) (hA : MeasurePreserving A μ' μ)
    (hB : MeasurePreserving B μ' μ) (s t : Y' → ℂ) (hs : Measurable s) (hs1 : ∀ y, ‖s y‖ = 1)
    (ht : Measurable t) (ht1 : ∀ y, ‖t y‖ = 1) :
    HasL2Kernel ((Lp.unitMulₗᵢ s hs hs1).toContinuousLinearMap ∘L
      (Lp.compMeasurePreservingₗᵢ ℂ A hA).toContinuousLinearMap ∘L T ∘L
        (Lp.compMeasurePreservingₗᵢ ℂ B.symm hB.symm).toContinuousLinearMap ∘L
          (Lp.unitMulₗᵢ t ht ht1).toContinuousLinearMap)
      fun p ↦ s p.1 * k (A p.1, B p.2) * t p.2 := fun f ↦ by
  set f₁ := Lp.unitMulₗᵢ t ht ht1 f
  set F := Lp.compMeasurePreservingₗᵢ ℂ B.symm hB.symm f₁
  have h1 : (f₁ : Y' → ℂ) =ᵐ[μ'] fun x ↦ t x * f x := Lp.coeFn_unitMulₗᵢ t ht ht1 f
  have h2 : (F : Y → ℂ) =ᵐ[μ] fun x ↦ t (B.symm x) * f (B.symm x) :=
    (Lp.coeFn_compMeasurePreserving f₁ hB.symm).trans
      (hB.symm.quasiMeasurePreserving.ae_eq_comp h1)
  filter_upwards [Lp.coeFn_unitMulₗᵢ s hs hs1 (Lp.compMeasurePreservingₗᵢ ℂ A hA (T F)),
    Lp.coeFn_compMeasurePreserving (T F) hA, hA.quasiMeasurePreserving.ae_eq_comp (hT F)]
    with y e1 e2 e3
  change (Lp.unitMulₗᵢ s hs hs1 (Lp.compMeasurePreservingₗᵢ ℂ A hA (T F)) : Y' → ℂ) y = _
  rw [e1, show (Lp.compMeasurePreservingₗᵢ ℂ A hA (T F) : Y' → ℂ) =
    (Lp.compMeasurePreserving A hA (T F) : Y' → ℂ) from rfl, e2, Function.comp_apply]
  have e3' : (T F : Y → ℂ) (A y) = ∫ x, k (A y, x) * F x ∂μ := e3
  rw [e3', integral_congr_ae (h2.mono fun x hx ↦ by rw [hx]),
    ← hB.integral_comp B.measurableEmbedding, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [MeasurableEquiv.symm_apply_apply]
  ring

variable {Z Z' S J J' : Type*} [MeasurableSpace Z] [MeasurableSpace Z'] [MeasurableSpace S]
  {ν : Measure S} {ζ : Measure Z} {ζ' : Measure Z'}

omit [MeasurableSpace Z] [MeasurableSpace Z'] in
/-- **The transfer kernel of an integrand relabeled on both sides between two spaces**. -/
theorem transferKernel_eq_of_relabel_mul {g : Z → S → Z → Matrix J J ℂ}
    {g' : Z' → S → Z' → Matrix J' J' ℂ} (A B : Z' × J' → Z × J) (s t : Z' × J' → ℂ)
    (hrel : ∀ x w x' I' I, g' x w x' I' I =
      s (x', I') * g (B (x, I)).1 w (A (x', I')).1 (A (x', I')).2 (B (x, I)).2 * t (x, I))
    (p : (Z' × J') × (Z' × J')) :
    transferKernel ν g' p = s p.1 * transferKernel ν g (A p.1, B p.2) * t p.2 := by
  simp only [transferKernel, hrel, Prod.mk.eta]
  rw [integral_mul_const, integral_const_mul]

variable [MeasurableSpace J] [Countable J] [MeasurableSpace J'] [Countable J']

/-- **The relabeling rule between two spaces**: if
`g'(x, w, x')_{I' I} = s(x', I') g((B (x, I)).1, w, (A (x', I')).1)_{(A (x', I')).2, (B (x, I)).2}
t(x, I)` with `A`, `B` measure preserving and `|s| = |t| = 1`, then
`𝔖[g'] = M_s V_A 𝔖[g] V_{B⁻¹} M_t`, with no integrability hypothesis (both transfer kernels are
square integrable or neither is; in the second case both operators are `0`). -/
theorem transferOp_eq_comp_comp_of_relabel [SFinite ζ] [SFinite ζ']
    {g : Z → S → Z → Matrix J J ℂ} {g' : Z' → S → Z' → Matrix J' J' ℂ} (A B : Z' × J' ≃ᵐ Z × J)
    (hA : MeasurePreserving A (ζ'.prod Measure.count) (ζ.prod Measure.count))
    (hB : MeasurePreserving B (ζ'.prod Measure.count) (ζ.prod Measure.count))
    (s t : Z' × J' → ℂ) (hs : Measurable s) (hs1 : ∀ y, ‖s y‖ = 1) (ht : Measurable t)
    (ht1 : ∀ y, ‖t y‖ = 1)
    (hrel : ∀ x w x' I' I, g' x w x' I' I =
      s (x', I') * g (B (x, I)).1 w (A (x', I')).1 (A (x', I')).2 (B (x, I)).2 * t (x, I)) :
    transferOp ν ζ' g' = (Lp.unitMulₗᵢ s hs hs1).toContinuousLinearMap ∘L
      (Lp.compMeasurePreservingₗᵢ ℂ A hA).toContinuousLinearMap ∘L transferOp ν ζ g ∘L
        (Lp.compMeasurePreservingₗᵢ ℂ B.symm hB.symm).toContinuousLinearMap ∘L
          (Lp.unitMulₗᵢ t ht ht1).toContinuousLinearMap := by
  classical
  have hk : transferKernel ν g' = fun p ↦ s p.1 * transferKernel ν g (A p.1, B p.2) * t p.2 :=
    funext (transferKernel_eq_of_relabel_mul A B s t hrel)
  have hAB : MeasurePreserving (fun p : (Z' × J') × (Z' × J') ↦ (A p.1, B p.2))
      ((ζ'.prod Measure.count).prod (ζ'.prod Measure.count))
      ((ζ.prod Measure.count).prod (ζ.prod Measure.count)) := hA.prod hB
  by_cases hK : MemLp (transferKernel ν g) 2 ((ζ.prod Measure.count).prod (ζ.prod Measure.count))
  · have hc := hK.comp_measurePreserving hAB
    have hm : MemLp (transferKernel ν g') 2
        ((ζ'.prod Measure.count).prod (ζ'.prod Measure.count)) := by
      rw [hk]
      refine hc.of_le (((hs.comp measurable_fst).aestronglyMeasurable.mul
        hc.aestronglyMeasurable).mul (ht.comp measurable_snd).aestronglyMeasurable)
        (ae_of_all _ fun p ↦ ?_)
      rw [norm_mul, norm_mul, hs1, ht1, one_mul, mul_one]
      rfl
    have hR := (hasL2Kernel_transferOp_of_memLp hK).relabel_unitMul A B hA hB s t hs hs1 ht ht1
    have hL := hasL2Kernel_transferOp_of_memLp hm
    rw [hk] at hL
    exact hL.unique hR
  · have hm : ¬ MemLp (transferKernel ν g') 2
        ((ζ'.prod Measure.count).prod (ζ'.prod Measure.count)) := fun hm ↦ hK (by
      have hc := hm.comp_measurePreserving (hA.symm.prod hB.symm)
      have hk' : transferKernel ν g = fun p ↦ conj (s (A.symm p.1)) *
          transferKernel ν g' (A.symm p.1, B.symm p.2) * conj (t (B.symm p.2)) := funext fun p ↦ by
        have h1 := Complex.conj_mul' (s (A.symm p.1))
        have h2 := Complex.mul_conj' (t (B.symm p.2))
        rw [hs1, Complex.ofReal_one, one_pow] at h1
        rw [ht1, Complex.ofReal_one, one_pow] at h2
        rw [transferKernel_eq_of_relabel_mul A B s t hrel, MeasurableEquiv.apply_symm_apply,
          MeasurableEquiv.apply_symm_apply, Prod.mk.eta]
        linear_combination (-(transferKernel ν g p * (t (B.symm p.2) *
          conj (t (B.symm p.2))))) * h1 + (-transferKernel ν g p) * h2
      rw [hk']
      refine hc.of_le (((Complex.continuous_conj.measurable.comp
        ((hs.comp A.symm.measurable).comp measurable_fst)).aestronglyMeasurable.mul
          hc.aestronglyMeasurable).mul (Complex.continuous_conj.measurable.comp
            ((ht.comp B.symm.measurable).comp measurable_snd)).aestronglyMeasurable)
        (ae_of_all _ fun p ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, hs1, ht1, one_mul, mul_one]
      rfl)
    have e : transferOp ν ζ' g' = 0 := by rw [transferOp, dite_eq_right hm]
    have e' : transferOp ν ζ g = 0 := by rw [transferOp, dite_eq_right hK]
    rw [e, e', ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
      ContinuousLinearMap.comp_zero]

/-- **Two transfer operators related by a relabeling of both sides between two spaces have the
same Schatten norms** (`transferOp_eq_comp_comp_of_relabel`: `𝔖[g'] = U 𝔖[g] W` and
`𝔖[g] = U⁻¹ 𝔖[g'] W⁻¹` with surjective linear isometries `U`, `W`, contractions;
`ContinuousLinearMap.schattenNorm_eq_of_eq_comp_comp`), at every exponent. -/
theorem schattenNorm_transferOp_eq_of_relabel [SFinite ζ] [SFinite ζ']
    {g : Z → S → Z → Matrix J J ℂ} {g' : Z' → S → Z' → Matrix J' J' ℂ} (A B : Z' × J' ≃ᵐ Z × J)
    (hA : MeasurePreserving A (ζ'.prod Measure.count) (ζ.prod Measure.count))
    (hB : MeasurePreserving B (ζ'.prod Measure.count) (ζ.prod Measure.count))
    (s t : Z' × J' → ℂ) (hs : Measurable s) (hs1 : ∀ y, ‖s y‖ = 1) (ht : Measurable t)
    (ht1 : ∀ y, ‖t y‖ = 1)
    (hrel : ∀ x w x' I' I, g' x w x' I' I =
      s (x', I') * g (B (x, I)).1 w (A (x', I')).1 (A (x', I')).2 (B (x, I)).2 * t (x, I))
    (p : ℝ) :
    (transferOp ν ζ' g').schattenNorm p = (transferOp ν ζ g).schattenNorm p := by
  set U := (Lp.unitMulₗᵢ s hs hs1).comp (Lp.compMeasurePreservingₗᵢ ℂ A hA)
  set W := (Lp.compMeasurePreservingₗᵢ ℂ B.symm hB.symm).comp (Lp.unitMulₗᵢ t ht ht1)
  have hU : Function.Surjective U :=
    (Lp.unitMulₗᵢ_surjective s hs hs1).comp (Lp.compMeasurePreserving_surjective A hA)
  have hW : Function.Surjective W :=
    (Lp.compMeasurePreserving_surjective B.symm hB.symm).comp (Lp.unitMulₗᵢ_surjective t ht ht1)
  set eU := LinearIsometryEquiv.ofSurjective U hU
  set eW := LinearIsometryEquiv.ofSurjective W hW
  have h : transferOp ν ζ' g' = eU.toLinearIsometry.toContinuousLinearMap ∘L
      transferOp ν ζ g ∘L eW.toLinearIsometry.toContinuousLinearMap :=
    (transferOp_eq_comp_comp_of_relabel A B hA hB s t hs hs1 ht ht1 hrel).trans
      (ContinuousLinearMap.ext fun f ↦ rfl)
  have h' : transferOp ν ζ g = eU.symm.toLinearIsometry.toContinuousLinearMap ∘L
      transferOp ν ζ' g' ∘L eW.symm.toLinearIsometry.toContinuousLinearMap := by
    rw [h]
    ext1 f
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.symm_apply_apply]
  exact ContinuousLinearMap.schattenNorm_eq_of_eq_comp_comp
    (LinearIsometry.norm_toContinuousLinearMap_le eU.toLinearIsometry)
    (LinearIsometry.norm_toContinuousLinearMap_le eW.toLinearIsometry)
    (LinearIsometry.norm_toContinuousLinearMap_le eU.symm.toLinearIsometry)
    (LinearIsometry.norm_toContinuousLinearMap_le eW.symm.toLinearIsometry) h h' p

/-- **The relabeling rule on one space, unitary form**: under the hypotheses of
`transferOp_eq_comp_comp_of_relabel` with `Z' = Z`, `J' = J`, `𝔖[g'] = U 𝔖[g] W` with `U`, `W`
unitary (`unitMul_comp_compMeasurePreserving_mem_unitary`, `Lp.compMeasurePreserving_surjective`,
`Lp.unitMulₗᵢ_surjective`). -/
theorem exists_transferOp_eq_comp_comp_of_relabel [SFinite ζ] {g g' : Z → S → Z → Matrix J J ℂ}
    (A B : Z × J ≃ᵐ Z × J) (hA : MeasurePreserving A (ζ.prod Measure.count) (ζ.prod Measure.count))
    (hB : MeasurePreserving B (ζ.prod Measure.count) (ζ.prod Measure.count))
    (s t : Z × J → ℂ) (hs : Measurable s) (hs1 : ∀ y, ‖s y‖ = 1) (ht : Measurable t)
    (ht1 : ∀ y, ‖t y‖ = 1)
    (hrel : ∀ x w x' I' I, g' x w x' I' I =
      s (x', I') * g (B (x, I)).1 w (A (x', I')).1 (A (x', I')).2 (B (x, I)).2 * t (x, I)) :
    ∃ U ∈ unitary (Lp ℂ 2 (ζ.prod (Measure.count : Measure J)) →L[ℂ]
        Lp ℂ 2 (ζ.prod (Measure.count : Measure J))),
      ∃ W ∈ unitary (Lp ℂ 2 (ζ.prod (Measure.count : Measure J)) →L[ℂ]
          Lp ℂ 2 (ζ.prod (Measure.count : Measure J))),
        transferOp ν ζ g' = U ∘L transferOp ν ζ g ∘L W :=
  ⟨_, unitMul_comp_compMeasurePreserving_mem_unitary A hA s hs hs1, _,
    mul_mem (LinearIsometry.toContinuousLinearMap_mem_unitary _
      (Lp.compMeasurePreserving_surjective B.symm hB.symm))
      (LinearIsometry.toContinuousLinearMap_mem_unitary _ (Lp.unitMulₗᵢ_surjective t ht ht1)),
    (transferOp_eq_comp_comp_of_relabel A B hA hB s t hs hs1 ht ht1 hrel).trans
      (ContinuousLinearMap.ext fun _ ↦ rfl)⟩

end Relabel

/-! ### Block kernels on two disjoint unions of mirror spaces -/

section SigmaCongr

open scoped Matrix

variable {O O' : Type*} {Z : O → Type*} {Z' : O' → Type*} [∀ q, MeasurableSpace (Z q)]
  [∀ q, MeasurableSpace (Z' q)] {S : Type*} [MeasurableSpace S] {ν : Measure S}
  {Φ : O → Type*} {Φ' : O' → Type*} [MeasurableSpace (Σ q, Φ q)] [Countable (Σ q, Φ q)]
  [MeasurableSingletonClass (Σ q, Φ q)] [MeasurableSpace (Σ q, Φ' q)] [Countable (Σ q, Φ' q)]
  [MeasurableSingletonClass (Σ q, Φ' q)]

/-- **The relabeling of the mirror data along a class bijection**: `⟨c, z⟩ ↦ ⟨κ c, ρ c z⟩` on
the mirror variables and `⟨d, K⟩ ↦ ⟨κ d, f d K⟩` on the Fock blocks. -/
noncomputable def sigmaRelabelEquiv (κ : O' ≃ O) (ρ : ∀ c, Z' c ≃ᵐ Z (κ c))
    (f : ∀ c, Φ' c ≃ Φ (κ c)) : (Σ q, Z' q) × (Σ q, Φ' q) ≃ᵐ (Σ q, Z q) × (Σ q, Φ q) :=
  (MeasurableEquiv.sigmaCongr κ ρ).prodCongr (MeasurableEquiv.ofCountable (Equiv.sigmaCongr κ f))

theorem sigmaRelabelEquiv_apply (κ : O' ≃ O) (ρ : ∀ c, Z' c ≃ᵐ Z (κ c))
    (f : ∀ c, Φ' c ≃ Φ (κ c)) (c : O') (z : Z' c) (d : O') (K : Φ' d) :
    sigmaRelabelEquiv κ ρ f (⟨c, z⟩, ⟨d, K⟩) = (⟨κ c, ρ c z⟩, ⟨κ d, f d K⟩) :=
  rfl

/-- **The relabeling of the mirror data along a class bijection is measure preserving** when the
maps of the classes are (`MeasurePreserving.sigmaCongr`). -/
theorem measurePreserving_sigmaRelabelEquiv [Finite O] [Finite O'] {ζ : ∀ q, Measure (Z q)}
    {ζ' : ∀ q, Measure (Z' q)} [∀ q, SigmaFinite (ζ q)] [∀ q, SigmaFinite (ζ' q)] (κ : O' ≃ O)
    (ρ : ∀ c, Z' c ≃ᵐ Z (κ c))
    (hρ : ∀ c, MeasurePreserving (ρ c) (ζ' c) (ζ (κ c))) (f : ∀ c, Φ' c ≃ Φ (κ c)) :
    MeasurePreserving (sigmaRelabelEquiv κ ρ f)
      ((Measure.sigma ζ').prod (Measure.count : Measure (Σ q, Φ' q)))
      ((Measure.sigma ζ).prod (Measure.count : Measure (Σ q, Φ q))) :=
  (MeasurePreserving.sigmaCongr κ ρ hρ).prod
    (MeasurableEquiv.measurePreserving_count (MeasurableEquiv.ofCountable _))

variable [DecidableEq O] [DecidableEq O'] [∀ q, Zero (Z q)] [∀ q, Zero (Z' q)]

omit [MeasurableSpace S]
  [MeasurableSpace (Σ q, Φ q)] [Countable (Σ q, Φ q)] [MeasurableSingletonClass (Σ q, Φ q)]
  [MeasurableSpace (Σ q, Φ' q)] [Countable (Σ q, Φ' q)]
  [MeasurableSingletonClass (Σ q, Φ' q)] in
/-- **The block kernels of two class systems related along class bijections**, entrywise: the
block `(a', b')` of the second system is the block `(κ_B a', κ_A b')` of the first, read through
the maps of the classes and the relabelings of the Fock blocks, with the signs `σ_B` of the lower
and `σ_A` of the upper Fock states. -/
theorem sigmaKernel_eq_mul_mul_of_sigmaCongr (κA κB : O' ≃ O) (ρA : ∀ c, Z' c ≃ᵐ Z (κA c))
    (ρB : ∀ c, Z' c ≃ᵐ Z (κB c)) (fA : ∀ c, Φ' c ≃ Φ (κA c)) (fB : ∀ c, Φ' c ≃ Φ (κB c))
    (σA : ∀ c, Φ' c → ℂ) (σB : ∀ c, Φ' c → ℂ) {a' b' : O'}
    {E : Z (κB a') → S → Z (κA b') → Matrix (Φ (κB a')) (Φ (κA b')) ℂ}
    {E' : Z' a' → S → Z' b' → Matrix (Φ' a') (Φ' b') ℂ}
    (hrel : ∀ z w z' K K'', E' z w z' K K'' =
      σB a' K * E (ρB a' z) w (ρA b' z') (fB a' K) (fA b' K'') * σA b' K'')
    (x : Σ q, Z' q) (w : S) (x' : Σ q, Z' q) (I' I : Σ q, Φ' q) :
    sigmaKernel a' b' (fun z w z' ↦ (Matrix.sigmaBlock a' b' (E' z w z'))ᵀ) x w x' I' I =
      σA I'.1 I'.2 * sigmaKernel (κB a') (κA b')
        (fun z w z' ↦ (Matrix.sigmaBlock (κB a') (κA b') (E z w z'))ᵀ)
        ⟨κB x.1, ρB x.1 x.2⟩ w ⟨κA x'.1, ρA x'.1 x'.2⟩ ⟨κA I'.1, fA I'.1 I'.2⟩
        ⟨κB I.1, fB I.1 I.2⟩ * σB I.1 I.2 := by
  obtain ⟨c, z⟩ := x
  obtain ⟨c', z'⟩ := x'
  obtain ⟨d', K''⟩ := I'
  obtain ⟨d, K⟩ := I
  by_cases hc : c = a' ∧ c' = b'
  · obtain ⟨rfl, rfl⟩ := hc
    rw [sigmaKernel_mk, sigmaKernel_mk, Matrix.transpose_apply, Matrix.transpose_apply]
    by_cases hd : d = c ∧ d' = c'
    · obtain ⟨rfl, rfl⟩ := hd
      rw [Matrix.sigmaBlock_apply_mk, Matrix.sigmaBlock_apply_mk, hrel]
      ring
    · have hd' : ¬(κB d = κB c ∧ κA d' = κA c') := fun h ↦
        hd ⟨κB.injective h.1, κA.injective h.2⟩
      simp only [Matrix.sigmaBlock, Matrix.of_apply, hd, hd', dite_false, mul_zero, zero_mul]
  · have hc' : ¬(κB c = κB a' ∧ κA c' = κA b') := fun h ↦
      hc ⟨κB.injective h.1, κA.injective h.2⟩
    rw [sigmaKernel_of_not _ _ _ hc, sigmaKernel_of_not _ _ _ hc']
    simp

omit [∀ q, MeasurableSpace (Z' q)] [∀ q, Zero (Z' q)] [MeasurableSpace S]
  [MeasurableSpace (Σ q, Φ q)] [Countable (Σ q, Φ q)] [MeasurableSingletonClass (Σ q, Φ q)] in
/-- **The block kernels of one class system related along a class bijection of the upper
classes**, entrywise: the block `(a, b)` is the block `(a, κ b)` read through the map `ρ b` of
the upper class and the relabeling `f b` of its Fock block, with the signs `σ` of the upper Fock
states (the lower data unchanged). -/
theorem sigmaKernel_eq_mul_of_sigmaCongr (κ : O ≃ O) (ρ : ∀ c, Z c ≃ᵐ Z (κ c))
    (f : ∀ c, Φ c ≃ Φ (κ c)) (σ : ∀ c, Φ c → ℂ) {a b : O}
    {E : Z a → S → Z (κ b) → Matrix (Φ a) (Φ (κ b)) ℂ} {E' : Z a → S → Z b → Matrix (Φ a) (Φ b) ℂ}
    (hrel : ∀ z w z' K K'', E' z w z' K K'' = E z w (ρ b z') K (f b K'') * σ b K'')
    (x : Σ q, Z q) (w : S) (x' : Σ q, Z q) (I' I : Σ q, Φ q) :
    sigmaKernel a b (fun z w z' ↦ (Matrix.sigmaBlock a b (E' z w z'))ᵀ) x w x' I' I =
      σ I'.1 I'.2 * sigmaKernel a (κ b) (fun z w z' ↦ (Matrix.sigmaBlock a (κ b) (E z w z'))ᵀ)
        x w ⟨κ x'.1, ρ x'.1 x'.2⟩ ⟨κ I'.1, f I'.1 I'.2⟩ I := by
  obtain ⟨c, z⟩ := x
  obtain ⟨c', z'⟩ := x'
  obtain ⟨d', K''⟩ := I'
  obtain ⟨d, K⟩ := I
  by_cases hc : c = a ∧ c' = b
  · obtain ⟨rfl, rfl⟩ := hc
    rw [sigmaKernel_mk, sigmaKernel_mk, Matrix.transpose_apply, Matrix.transpose_apply]
    by_cases hd : d = c ∧ d' = c'
    · obtain ⟨rfl, rfl⟩ := hd
      rw [Matrix.sigmaBlock_apply_mk, Matrix.sigmaBlock_apply_mk, hrel]
      ring
    · have hd' : ¬(d = c ∧ κ d' = κ c') := fun h ↦ hd ⟨h.1, κ.injective h.2⟩
      simp only [Matrix.sigmaBlock, Matrix.of_apply, hd, hd', dite_false, mul_zero]
  · have hc' : ¬(c = a ∧ κ c' = κ b) := fun h ↦ hc ⟨h.1, κ.injective h.2⟩
    rw [sigmaKernel_of_not _ _ _ hc, sigmaKernel_of_not _ _ _ hc']
    simp

variable (ζ : ∀ q, Measure (Z q)) (ζ' : ∀ q, Measure (Z' q)) [∀ q, SigmaFinite (ζ q)]
  [∀ q, SigmaFinite (ζ' q)] [Finite O] [Finite O']

/-- **CLASS-SHIFT for block kernels** (the transport of a slab operator between two class systems
of mirrors): if the block `(a', b')` of the second system is the block `(κ_B a', κ_A b')` of the
first read through measure-preserving maps of the classes `ρ_A`, `ρ_B`, relabelings `f_A`, `f_B`
of the Fock blocks and unimodular signs `σ_A`, `σ_B` (`sigmaKernel_eq_mul_mul_of_sigmaCongr`),
then `𝔖' = M_σA V_A 𝔖 V_B⁻¹ M_σB` (`transferOp_eq_comp_comp_of_relabel`), no integrability
hypothesis. -/
theorem transferOp_sigmaKernel_eq_comp_comp_of_sigmaCongr (κA κB : O' ≃ O)
    (ρA : ∀ c, Z' c ≃ᵐ Z (κA c)) (hρA : ∀ c, MeasurePreserving (ρA c) (ζ' c) (ζ (κA c)))
    (ρB : ∀ c, Z' c ≃ᵐ Z (κB c)) (hρB : ∀ c, MeasurePreserving (ρB c) (ζ' c) (ζ (κB c)))
    (fA : ∀ c, Φ' c ≃ Φ (κA c)) (fB : ∀ c, Φ' c ≃ Φ (κB c)) (σA σB : ∀ c, Φ' c → ℂ)
    (hσA : ∀ c K, ‖σA c K‖ = 1) (hσB : ∀ c K, ‖σB c K‖ = 1) {a' b' : O'}
    {E : Z (κB a') → S → Z (κA b') → Matrix (Φ (κB a')) (Φ (κA b')) ℂ}
    {E' : Z' a' → S → Z' b' → Matrix (Φ' a') (Φ' b') ℂ}
    (hrel : ∀ z w z' K K'', E' z w z' K K'' =
      σB a' K * E (ρB a' z) w (ρA b' z') (fB a' K) (fA b' K'') * σA b' K'') :
    transferOp ν (Measure.sigma ζ')
        (sigmaKernel a' b' fun z w z' ↦ (Matrix.sigmaBlock a' b' (E' z w z'))ᵀ) =
      (Lp.unitMulₗᵢ (fun p : (Σ q, Z' q) × (Σ q, Φ' q) ↦ σA p.2.1 p.2.2)
          ((measurable_of_countable fun I : Σ q, Φ' q ↦ σA I.1 I.2).comp measurable_snd)
          fun _ ↦ hσA _ _).toContinuousLinearMap ∘L
        (Lp.compMeasurePreservingₗᵢ ℂ (sigmaRelabelEquiv κA ρA fA)
          (measurePreserving_sigmaRelabelEquiv κA ρA hρA fA)).toContinuousLinearMap ∘L
        transferOp ν (Measure.sigma ζ) (sigmaKernel (κB a') (κA b')
          fun z w z' ↦ (Matrix.sigmaBlock (κB a') (κA b') (E z w z'))ᵀ) ∘L
        (Lp.compMeasurePreservingₗᵢ ℂ (sigmaRelabelEquiv κB ρB fB).symm
          (measurePreserving_sigmaRelabelEquiv κB ρB hρB fB).symm).toContinuousLinearMap ∘L
        (Lp.unitMulₗᵢ (fun p : (Σ q, Z' q) × (Σ q, Φ' q) ↦ σB p.2.1 p.2.2)
          ((measurable_of_countable fun I : Σ q, Φ' q ↦ σB I.1 I.2).comp measurable_snd)
          fun _ ↦ hσB _ _).toContinuousLinearMap :=
  transferOp_eq_comp_comp_of_relabel (sigmaRelabelEquiv κA ρA fA) (sigmaRelabelEquiv κB ρB fB)
    (measurePreserving_sigmaRelabelEquiv κA ρA hρA fA)
    (measurePreserving_sigmaRelabelEquiv κB ρB hρB fB) _ _
    ((measurable_of_countable fun I : Σ q, Φ' q ↦ σA I.1 I.2).comp measurable_snd)
    (fun _ ↦ hσA _ _) ((measurable_of_countable fun I : Σ q, Φ' q ↦ σB I.1 I.2).comp measurable_snd)
    (fun _ ↦ hσB _ _)
    fun x w x' I' I ↦ sigmaKernel_eq_mul_mul_of_sigmaCongr κA κB ρA ρB fA fB σA σB hrel x w x' I' I

/-- **CLASS-SHIFT for block kernels, Schatten norms**: under the hypotheses of
`transferOp_sigmaKernel_eq_comp_comp_of_sigmaCongr`, the two block operators have the same
Schatten norms at every exponent (`schattenNorm_transferOp_eq_of_relabel`). -/
theorem schattenNorm_transferOp_sigmaKernel_eq_of_sigmaCongr (κA κB : O' ≃ O)
    (ρA : ∀ c, Z' c ≃ᵐ Z (κA c)) (hρA : ∀ c, MeasurePreserving (ρA c) (ζ' c) (ζ (κA c)))
    (ρB : ∀ c, Z' c ≃ᵐ Z (κB c)) (hρB : ∀ c, MeasurePreserving (ρB c) (ζ' c) (ζ (κB c)))
    (fA : ∀ c, Φ' c ≃ Φ (κA c)) (fB : ∀ c, Φ' c ≃ Φ (κB c)) (σA σB : ∀ c, Φ' c → ℂ)
    (hσA : ∀ c K, ‖σA c K‖ = 1) (hσB : ∀ c K, ‖σB c K‖ = 1) {a' b' : O'}
    {E : Z (κB a') → S → Z (κA b') → Matrix (Φ (κB a')) (Φ (κA b')) ℂ}
    {E' : Z' a' → S → Z' b' → Matrix (Φ' a') (Φ' b') ℂ}
    (hrel : ∀ z w z' K K'', E' z w z' K K'' =
      σB a' K * E (ρB a' z) w (ρA b' z') (fB a' K) (fA b' K'') * σA b' K'') (p : ℝ) :
    (transferOp ν (Measure.sigma ζ')
        (sigmaKernel a' b' fun z w z' ↦ (Matrix.sigmaBlock a' b' (E' z w z'))ᵀ)).schattenNorm p =
      (transferOp ν (Measure.sigma ζ) (sigmaKernel (κB a') (κA b')
          fun z w z' ↦ (Matrix.sigmaBlock (κB a') (κA b') (E z w z'))ᵀ)).schattenNorm p :=
  schattenNorm_transferOp_eq_of_relabel (sigmaRelabelEquiv κA ρA fA) (sigmaRelabelEquiv κB ρB fB)
    (measurePreserving_sigmaRelabelEquiv κA ρA hρA fA)
    (measurePreserving_sigmaRelabelEquiv κB ρB hρB fB) _ _
    ((measurable_of_countable fun I : Σ q, Φ' q ↦ σA I.1 I.2).comp measurable_snd)
    (fun _ ↦ hσA _ _) ((measurable_of_countable fun I : Σ q, Φ' q ↦ σB I.1 I.2).comp measurable_snd)
    (fun _ ↦ hσB _ _)
    (fun x w x' I' I ↦
      sigmaKernel_eq_mul_mul_of_sigmaCongr κA κB ρA ρB fA fB σA σB hrel x w x' I' I) p

end SigmaCongr

end MeasureTheory
