/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceDisjointKernel
public import GibbsMeasure.Mathlib.Algebra.BigOperators.Group.List.Basic
public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.PiSigma
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Common heat sandwiches for disjoint local slice operators

Local regularisations on disjoint supports collect around the ordered product of quotient
realisations. Potential characters may be arbitrary: conjugation translates the Gaussian
symbols without changing their gauge grades. Finite Fubini on independent blocks changes
coordinates to one full potential before periodisation.
Gauge grades telescope through the ordered Fock matrices inside one gauge average. Identifying
the once-periodised transfer kernel and the printed mixed trace remains owed in C10-MT.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain BoundedContinuousFunction ExteriorAlgebra
  AffineSignedPerm

open scoped InnerProductSpace

namespace AbelianGauge

/-- A partition of the finite slice links identifies the independent Euclidean block
parameters with one full potential. No common infinite-lattice hull is required. -/
theorem exists_measurableEquiv_linkExtension_sum
    {X ι α : Type*} [Fintype X] [LinearOrder ι] [Fintype ι] [Fintype α]
    {S : α → Type*} [∀ i, Fintype (S i)] {k : ℕ} (φ : (ι → ℤ) → X)
    (s : ∀ i, S i → CubicalCell (ι → ℤ) ι k)
    (hg : Function.Bijective fun σ : Sigma S ↦
      (⟨φ (s σ.1 σ.2).site, (s σ.1 σ.2).dirs⟩ : CubicalCell X ι k)) :
    ∃ E : (∀ i, EuclideanSpace ℝ (S i)) ≃ᵐ (CubicalCell X ι k → ℝ),
      MeasurePreserving E (Measure.pi fun _ ↦ volume) volume ∧
        ∀ t, E t = ∑ i, linkExtension φ (s i) (t i) := by
  classical
  let g := Equiv.ofBijective _ hg
  let E₁ := MeasurableEquiv.piCongrRight fun i ↦
    (MeasurableEquiv.toLp 2 (S i → ℝ)).symm
  let E₂ := (MeasurableEquiv.piCurry fun i (_ : S i) ↦ ℝ).symm
  let E₃ := MeasurableEquiv.piCongrLeft (fun _ : CubicalCell X ι k ↦ ℝ) g
  refine ⟨(E₁.trans E₂).trans E₃, ?_, fun t ↦ ?_⟩
  · exact (measurePreserving_piCongrLeft
      (fun _ : CubicalCell X ι k ↦ (volume : Measure ℝ)) g).comp
      ((measurePreserving_piCurry_pi S (volume : Measure ℝ)).symm.comp
        (measurePreserving_pi (fun i ↦ (volume : Measure (EuclideanSpace ℝ (S i))))
          (fun i ↦ (volume : Measure (S i → ℝ)))
          (fun i ↦ EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (S i))))
  ext b
  obtain ⟨σ, rfl⟩ := g.surjective b
  have hcell (i : α) (τ : S i) :
      (⟨φ (s σ.1 σ.2).site, (s σ.1 σ.2).dirs⟩ : CubicalCell X ι k) =
        ⟨φ (s i τ).site, (s i τ).dirs⟩ ↔ σ = ⟨i, τ⟩ :=
      hg.injective.eq_iff (a := σ) (b := ⟨i, τ⟩)
  have hsum : (∑ i, linkExtension φ (s i) (t i))
      ⟨φ (s σ.1 σ.2).site, (s σ.1 σ.2).dirs⟩ = t σ.1 σ.2 := by
    calc
      _ = ∑ τ : Sigma S, if σ = τ then t τ.1 τ.2 else 0 := by
        rw [Fintype.sum_sigma]
        simp only [Finset.sum_apply, linkExtension_apply, hcell]
      _ = t σ.1 σ.2 := by simp
  have heval : ((E₁.trans E₂).trans E₃) t (g σ) = t σ.1 σ.2 := by
    simp only [E₁, E₂, E₃, MeasurableEquiv.coe_trans, Function.comp_apply,
      MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    rfl
  exact heval.trans hsum.symm

/-- Independent scalar translation integrals combine into one integral over all their
parameters. The finite family may be empty; each parameter space has its own measure. -/
theorem ofFn_prod_weakIntegral_smul_sliceTranslation
    {X ι I : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Finite I]
    {e : ι → X} {r : ℝ} {k N : ℕ} (hr : 0 < r)
    {Ω : Fin N → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, SigmaFinite (μ i)]
    (s : ∀ i, Ω i → Configuration e r k) (hs : ∀ i, Measurable (s i))
    (h : ∀ i, Ω i → ℂ) (hh : ∀ i, Integrable (h i) (μ i)) :
    (List.ofFn fun i ↦ ContinuousLinearMap.weakIntegral (μ i) (fun u ↦ h i u •
      (sliceTranslation I hr (s i u) : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
        Lp ℂ 2 (sliceMeasure e r k I)))).prod =
      ContinuousLinearMap.weakIntegral (Measure.pi μ) (fun u ↦ (∏ i, h i (u i)) •
        (sliceTranslation I hr (∑ i, s i (u i)) : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
          Lp ℂ 2 (sliceMeasure e r k I))) := by
  have := measurableAdd₂_configuration (e := e) (k := k) hr
  induction N with
  | zero =>
    have : IsFiniteMeasure (Measure.pi μ) := ⟨by
      rw [Measure.pi_empty_univ]
      exact ENNReal.one_lt_top⟩
    simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.prod_empty,
      Finset.sum_empty, one_smul, sliceTranslation_zero]
    rw [ContinuousLinearMap.weakIntegral_eq_integral (integrable_const _)]
    simp [measureReal_def]
  | succ N ih =>
    have ht : Integrable (fun u : ∀ i : Fin N, Ω i.succ ↦ ∏ i, h i.succ (u i))
        (Measure.pi fun i ↦ μ i.succ) := .fin_nat_prod fun i ↦ hh i.succ
    have hst : Measurable fun u : ∀ i : Fin N, Ω i.succ ↦ ∑ i, s i.succ (u i) := by
      fun_prop
    have hsf : Measurable fun u : ∀ i, Ω i ↦ ∑ i, s i (u i) := by fun_prop
    have hf := weakIntegrable_smul_sliceTranslation (I := I) hr hsf (.fin_nat_prod hh)
    let E := MeasurableEquiv.piFinSuccAbove Ω 0
    have hE : MeasurePreserving E (Measure.pi μ)
        ((μ 0).prod (Measure.pi fun i : Fin N ↦ μ i.succ)) := by
      simpa only [E, Fin.zero_succAbove] using measurePreserving_piFinSuccAbove μ 0
    have hspair : Measurable fun u : Ω 0 × (∀ i : Fin N, Ω i.succ) ↦
        s 0 u.1 + ∑ i, s i.succ (u.2 i) :=
      ((hs 0).comp measurable_fst).add (hst.comp measurable_snd)
    have hpair := weakIntegrable_smul_sliceTranslation (I := I) hr hspair ((hh 0).mul_prod ht)
    have hind := ih (fun i ↦ μ i.succ) (fun i ↦ s i.succ) (fun i ↦ hs i.succ)
      (fun i ↦ h i.succ) (fun i ↦ hh i.succ)
    let F := fun i ↦ ContinuousLinearMap.weakIntegral (μ i) (fun u ↦ h i u •
      (sliceTranslation I hr (s i u) : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
        Lp ℂ 2 (sliceMeasure e r k I)))
    have hsplit : (List.ofFn F).prod = F 0 *
        (List.ofFn fun i : Fin N ↦ F i.succ).prod :=
      congrArg List.prod (List.ofFn_succ (f := F))
    refine hsplit.trans ((congrArg (fun A : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r k I) ↦ F 0 * A) hind).trans ?_)
    change ContinuousLinearMap.weakIntegral (μ 0) _ ∘L
      ContinuousLinearMap.weakIntegral (Measure.pi fun i : Fin N ↦ μ i.succ) _ = _
    refine (weakIntegral_smul_sliceTranslation_comp hr (hs 0) hst (hh 0) ht).trans ?_
    refine ContinuousLinearMap.eq_weakIntegral_of_inner hf fun x y ↦ ?_
    refine (ContinuousLinearMap.inner_weakIntegral hpair x y).trans ?_
    refine Eq.trans ?_ (hE.symm.integral_comp' (fun u ↦
      ⟪x, ((∏ i, h i (u i)) • (sliceTranslation I hr (∑ i, s i (u i)) :
        Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I))) y⟫_ℂ))
    apply integral_congr_ae
    exact ae_of_all _ fun u ↦ by
      have hu := E.apply_symm_apply u
      have h0 : E.symm u 0 = u.1 := congrArg Prod.fst hu
      have hs (i : Fin N) : E.symm u i.succ = u.2 i :=
        congrFun (congrArg Prod.snd hu) i
      simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, h0, hs]

/-- Twisted electric integrals on a finite partition combine into one full-potential density.
This changes coordinates before any periodisation; arbitrary real Fourier twists are retained. -/
theorem ofFn_prod_twistedOp_linkExtension_eq_weakIntegral
    {X ι I : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Finite I]
    {e : ι → X} {r : ℝ} {k N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)]
    (hr : 0 < r) (φ : (ι → ℤ) → X) (s : ∀ i, S i → CubicalCell (ι → ℤ) ι k)
    (hg : Function.Bijective fun σ : Sigma S ↦
      (⟨φ (s σ.1 σ.2).site, (s σ.1 σ.2).dirs⟩ : CubicalCell X ι k))
    (κ : ∀ i, EuclideanSpace ℝ (S i) → ℂ) (hκ : ∀ i, Integrable (κ i))
    (ξ : ∀ i, EuclideanSpace ℝ (S i)) :
    let h := fun i t ↦ κ i t * ((Real.fourierChar (inner ℝ t (ξ i)) : Circle) : ℂ)
    let H := fun A : CubicalCell X ι k → ℝ ↦
      ∏ i, h i (linkRead k (s i) fun b ↦ A ⟨φ b.site, b.dirs⟩)
    (List.ofFn fun i ↦ Lp.twistedOp volume (κ i)
      (sliceElectric e I hr (linkExtension φ (s i))) (ξ i)).prod =
      ContinuousLinearMap.weakIntegral volume (fun A ↦ H A •
        (sliceTranslation I hr (realShift e r k A) : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
          Lp ℂ 2 (sliceMeasure e r k I))) := by
  classical
  intro h H
  have hh (i : Fin N) : Integrable (h i) :=
    (hκ i).norm.mono' ((hκ i).aestronglyMeasurable.mul
      (by fun_prop : Continuous fun t : EuclideanSpace ℝ (S i) ↦
        ((Real.fourierChar (inner ℝ t (ξ i)) : Circle) : ℂ)).aestronglyMeasurable)
      (ae_of_all _ fun t ↦ le_of_eq (by rw [norm_mul, Circle.norm_coe, mul_one]))
  have hs (i : Fin N) : Measurable fun t ↦ realShift e r k (linkExtension φ (s i) t) :=
    measurable_realShift.comp
      (LinearMap.continuous_of_finiteDimensional (linkExtension φ (s i))).measurable
  obtain ⟨E, hE, hEt⟩ := exists_measurableEquiv_linkExtension_sum φ s hg
  have hread (u : ∀ i, EuclideanSpace ℝ (S i)) (i : Fin N) :
      linkRead k (s i) (fun b ↦ E u ⟨φ b.site, b.dirs⟩) = u i := by
    ext σ
    have hcell (j : Fin N) (τ : S j) :
        (⟨φ (s i σ).site, (s i σ).dirs⟩ : CubicalCell X ι k) =
          ⟨φ (s j τ).site, (s j τ).dirs⟩ ↔ (⟨i, σ⟩ : Sigma S) = ⟨j, τ⟩ :=
      hg.injective.eq_iff (a := ⟨i, σ⟩) (b := ⟨j, τ⟩)
    change E u ⟨φ (s i σ).site, (s i σ).dirs⟩ = u i σ
    rw [hEt]
    calc
      _ = ∑ τ : Sigma S, if (⟨i, σ⟩ : Sigma S) = τ then u τ.1 τ.2 else 0 := by
        rw [Fintype.sum_sigma]
        simp only [Finset.sum_apply, linkExtension_apply, hcell]
      _ = u i σ := by simp
  have hHE (u : ∀ i, EuclideanSpace ℝ (S i)) : H (E u) = ∏ i, h i (u i) := by
    simp only [H, hread]
  have hHi : Integrable H := (hE.integrable_comp_emb E.measurableEmbedding).1
    ((Integrable.fintype_prod_dep hh).congr (ae_of_all _ fun u ↦ (hHE u).symm))
  have hf := weakIntegrable_smul_sliceTranslation (I := I) hr
    (measurable_realShift (e := e) (r := r) (k := k)) hHi
  have hshift (u : ∀ i, EuclideanSpace ℝ (S i)) :
      (∑ i, realShift e r k (linkExtension φ (s i) (u i))) = realShift e r k (E u) := by
    rw [hEt, map_sum]
  have := measurableAdd₂_configuration (e := e) (k := k) hr
  have hsb : Measurable fun u : ∀ i, EuclideanSpace ℝ (S i) ↦
      ∑ i, realShift e r k (linkExtension φ (s i) (u i)) :=
    Finset.measurable_sum _ fun i _ ↦ (hs i).comp (measurable_pi_apply i)
  have hb := weakIntegrable_smul_sliceTranslation (I := I) hr hsb
    (Integrable.fintype_prod_dep hh)
  have hp := ofFn_prod_weakIntegral_smul_sliceTranslation (I := I) hr
    (fun _ ↦ volume) (fun i t ↦ realShift e r k (linkExtension φ (s i) t)) hs h hh
  change (List.ofFn fun i ↦ ContinuousLinearMap.weakIntegral volume (fun t ↦ h i t •
    (sliceTranslation I hr (realShift e r k (linkExtension φ (s i) t)) :
      Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I)))).prod = _
  refine hp.trans (ContinuousLinearMap.eq_weakIntegral_of_inner hf fun x y ↦ ?_)
  refine (ContinuousLinearMap.inner_weakIntegral hb x y).trans ?_
  refine Eq.trans ?_ (hE.integral_comp' (fun A ↦
    ⟪x, (H A • (sliceTranslation I hr (realShift e r k A) :
      Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I))) y⟫_ℂ))
  apply integral_congr_ae
  exact ae_of_all _ fun u ↦ congrArg₂
    (fun (c : ℂ) (z : Configuration e r k) ↦
      ⟪x, (c • (sliceTranslation I hr z : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
        Lp ℂ 2 (sliceMeasure e r k I))) y⟫_ℂ) (hHE u).symm (hshift u)

variable {n : ℕ} {X K spin α : Type*} [AddCommGroup X] [Fintype X]
  [LinearOrder K] [Fintype K] [Fintype spin]
  [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)]
  {e : Fin n → X} {r q : ℝ} {J S : α → Type*}
  [∀ i, Fintype (J i)] [∀ i, Fintype (S i)]
  [∀ i, LinearOrder (J i × Fin 2 × spin)]

/-- The translated, heat-regularised local quotient operators share one outer heat product.
Local link and mode supports are disjoint on the finite slice; no box containing their union
is required. The ordered middle product is retained, including for an empty family. -/
theorem list_prod_sliceRealisation_conj_heat_mul_mul_heat (hr : 0 < r)
    (hrq : r * q = 2 * Real.pi) (l : List α)
    (L : ∀ i, S i → (Fin n → ℤ) × Fin n) (yJ : ∀ i, J i → Fin n → ℤ)
    (emb : ∀ i, (J i × Fin 2 × spin) ↪ K)
    (hL : ∀ i, Function.Injective fun σ ↦
      (linkEquiv (Fintype.linearCombination ℤ e (L i σ).1, (L i σ).2) :
        CubicalCell X (Fin n) (0 + 1)))
    (hd : l.Pairwise fun i j ↦ ∀ σ τ,
      (linkEquiv (Fintype.linearCombination ℤ e (L i σ).1, (L i σ).2) :
        CubicalCell X (Fin n) (0 + 1)) ≠
      linkEquiv (Fintype.linearCombination ℤ e (L j τ).1, (L j τ).2))
    (hm : l.Pairwise fun i j ↦
      Disjoint (Finset.univ.map (emb i)) (Finset.univ.map (emb j)))
    (x : ∀ i, Lp (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S i))) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S i))))
    (hx : ∀ i, x i ∈ localWeylAlgebra 0 q
      (fun m : J i × Fin 2 × spin ↦ vertexEquiv (yJ i m.1)) modeCharge
      (fun σ ↦ linkEquiv (L i σ)))
    (β : ∀ i, EuclideanSpace ℝ (S i)) (t : α → ℝ) (ht : ∀ i, 0 ≤ t i) :
    let φ := Fintype.linearCombination ℤ e
    let h := fun i ↦ Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin)))
      (Lp.heatSymbol (V := EuclideanSpace ℝ (S i))
        (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin))) (t i) (ht i))
    let B := fun i ↦ sliceRealisation (k := 0) e K hr φ (fun σ ↦ linkEquiv (L i σ))
      (emb i) q (Lp.weyl _ (β i) * x i * Lp.weyl _ (-β i))
    let H := fun i ↦ sliceRealisation (k := 0) e K hr φ (fun σ ↦ linkEquiv (L i σ))
      (emb i) q (Lp.weyl _ (β i) * h i * Lp.weyl _ (-β i))
    (l.map fun i ↦ sliceRealisation (k := 0) e K hr φ (fun σ ↦ linkEquiv (L i σ))
      (emb i) q (Lp.weyl _ (β i) * (h i * x i * h i) * Lp.weyl _ (-β i))).prod =
      (l.map H).prod * (l.map B).prod * (l.map H).prod := by
  intro φ h B H
  have hφ (z : Fin n → ℤ) (i : Fin n) : φ (z + Pi.single i 1) = φ z + e i := by
    simp [φ, map_add]
  have hh (i : α) : h i ∈ localWeylAlgebra 0 q
      (fun m : J i × Fin 2 × spin ↦ vertexEquiv (yJ i m.1)) modeCharge
      (fun σ ↦ linkEquiv (L i σ)) :=
    fourierMultiplier_heatSymbol_mem_localWeylAlgebra q _ _ (ht i)
  have hconj (i : α) {z} (hz : z ∈ localWeylAlgebra 0 q
      (fun m : J i × Fin 2 × spin ↦ vertexEquiv (yJ i m.1)) modeCharge
      (fun σ ↦ linkEquiv (L i σ))) :
      Lp.weyl _ (β i) * z * Lp.weyl _ (-β i) ∈ localWeylAlgebra 0 q
        (fun m : J i × Fin 2 × spin ↦ vertexEquiv (yJ i m.1)) modeCharge
        (fun σ ↦ linkEquiv (L i σ)) :=
    (Lp.weylPair (EuclideanSpace ℝ (S i))
      (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin)))).W_mul_mul_W_neg_mem_subalgebra
      _ (β i) hz
  have hreg (i : α) : sliceRealisation (k := 0) e K hr φ
      (fun σ ↦ linkEquiv (L i σ)) (emb i) q
      (Lp.weyl _ (β i) * (h i * x i * h i) * Lp.weyl _ (-β i)) = H i * B i * H i := by
    exact (sliceRealisation_conj_mul (emb i) hr hφ (hL i) hrq
      (mul_mem (hh i) (hx i)) (hh i) (β i)).symm.trans
        (congrArg (fun T ↦ T * H i)
          (sliceRealisation_conj_mul (emb i) hr hφ (hL i) hrq (hh i) (hx i) (β i)).symm)
  have hcomm (i j : α)
      (hij : ∀ σ τ,
        (linkEquiv (φ (L i σ).1, (L i σ).2) : CubicalCell X (Fin n) (0 + 1)) ≠
          linkEquiv (φ (L j τ).1, (L j τ).2))
      (hmij : Disjoint (Finset.univ.map (emb i)) (Finset.univ.map (emb j)))
      {z w} (hz : z ∈ localWeylAlgebra 0 q
        (fun m : J i × Fin 2 × spin ↦ vertexEquiv (yJ i m.1)) modeCharge
        (fun σ ↦ linkEquiv (L i σ)))
      (hw : w ∈ localWeylAlgebra 0 q
        (fun m : J j × Fin 2 × spin ↦ vertexEquiv (yJ j m.1)) modeCharge
        (fun σ ↦ linkEquiv (L j σ))) :
      Commute
        (sliceRealisation (k := 0) e K hr φ (fun σ ↦ linkEquiv (L i σ)) (emb i) q z)
        (sliceRealisation (k := 0) e K hr φ (fun σ ↦ linkEquiv (L j σ)) (emb j) q w) := by
    refine commute_sliceRealisation_of_disjoint
      (e := e) (φ := φ) (q := q) (x := z) (y := w)
      (S₁ := S i) (S₂ := S j) (J₁ := J i) (J₂ := J j)
      (L₁ := L i) (L₂ := L j) (y₁ := yJ i) (y₂ := yJ j) hr hφ
      (s₀ := Sum.elim (fun σ ↦ linkEquiv (L i σ)) (fun σ ↦ linkEquiv (L j σ)))
      ?_ hrq ⟨Sum.inl, Sum.inl_injective⟩ ⟨Sum.inr, Sum.inr_injective⟩
      (fun _ ↦ rfl) (fun _ ↦ rfl) (emb i) (emb j)
      (fun _ _ ↦ Sum.inl_ne_inr) hmij ?_ ?_
    · intro a b hab
      cases a with
      | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl (hL i hab)
        | inr b => exact (hij a b hab).elim
      | inr a =>
        cases b with
        | inl b => exact (hij b a hab.symm).elim
        | inr b => exact congrArg Sum.inr (hL j hab)
    · exact hz
    · exact hw
  have hHH : l.Pairwise fun i j ↦ Commute (H i) (H j) :=
    (hd.and hm).imp fun {i j} hij ↦
      hcomm i j hij.1 hij.2 (hconj i (hh i)) (hconj j (hh j))
  have hHB : l.Pairwise fun i j ↦ Commute (H i) (B j) :=
    (hd.and hm).imp fun {i j} hij ↦
      hcomm i j hij.1 hij.2 (hconj i (hh i)) (hconj j (hx j))
  have hBH : l.Pairwise fun i j ↦ Commute (B i) (H j) :=
    (hd.and hm).imp fun {i j} hij ↦
      hcomm i j hij.1 hij.2 (hconj i (hx i)) (hconj j (hh j))
  simp_rw [hreg]
  exact List.prod_map_mul_mul_of_commute l H B hHH hHB hBH

/-- A regularized local step is its scalar electric density times the actual localized Fock
coefficient. The spin conjugations and inverse Gaussian density are retained. -/
theorem insStepMatrix_regularizedKernel
    {Y J₀ S₀ : Type*} [AddCommGroup Y] [Fintype Y]
    [Fintype J₀] [Fintype S₀] [DecidableEq S₀]
    [LinearOrder (J₀ × Fin 2 × spin)] (e' : Fin n → Y) (ev : spin → ℝ)
    (cl : J₀ ↪ SlabLabel n Y) (L : S₀ → (Fin n → ℤ) × Fin n)
    (t : ℝ) (Q : Matrix S₀ S₀ ℝ) (lam : S₀ → ℂ) (a : ℂ) (δ : EuclideanSpace ℝ S₀)
    (M : Matrix (Finset (J₀ × Fin 2 × spin)) (Finset (J₀ × Fin 2 × spin)) ℂ)
    (A : CubicalCell Y (Fin n) 1 → ℝ) (ā : CubicalCell Y (Fin n) 0 → ℝ)
    (E : CubicalCell Y (Fin n) 1 → ℝ) :
    let φ := Fintype.linearCombination ℤ e'
    let s := fun (σ : S₀) ↦ linkEquiv (L σ)
    let k := fun (x y : S₀ → ℝ) ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      (Lp.regularizedKernel t Q lam a δ
        (Matrix.toEuclideanCLM (𝕜 := ℂ) M) (WithLp.toLp 2 x) (WithLp.toLp 2 y))
    let F := fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2) (revLinkModeEmb cl)
      (fockWeight (fun m : J₀ × Fin 2 × spin ↦ Complex.I * (ev m.2.2 : ℂ)) * M *
        fockWeight (fun m : J₀ × Fin 2 × spin ↦ -Complex.I * (ev m.2.2 : ℂ)))
    let p := Complex.exp ((inner ℝ δ (linkRead 1 s fun b ↦
      (A + CubicalCochain.coboundary e' 0 ā + E) ⟨φ b.site, b.dirs⟩) : ℝ) * Complex.I) *
        Lp.regularizedDensity t Q lam a δ
          (-linkRead 1 s fun b ↦ E ⟨φ b.site, b.dirs⟩)
    let g := (((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1
      (E (linkEquiv (φ (L σ).1, (L σ).2))))⁻¹ : ℝ) : ℂ)
    insStepMatrix (r := r) e' spin ev cl L k A ā 0 E =
      (g * p) • F := by
  intro φ s k F p g
  have hzero : slabModePhase spin (0 : CubicalCell Y (Fin n) 0 → AddCircle r) =
      fun _ ↦ 1 := by funext m; simp [slabModePhase]
  have hk (x y : S₀ → ℝ) : k x y =
      (Complex.exp ((inner ℝ δ (WithLp.toLp 2 x) : ℝ) * Complex.I) *
        Lp.regularizedDensity t Q lam a δ
          (WithLp.toLp 2 y - WithLp.toLp 2 x)) • M := by
    exact (congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      (Lp.regularizedKernel_eq t Q lam a δ
        (Matrix.toEuclideanCLM (𝕜 := ℂ) M)
        (WithLp.toLp 2 x) (WithLp.toLp 2 y))).trans (by
          rw [map_smul, StarAlgEquiv.symm_apply_apply])
  have hstep :
      insStepMatrix (r := r) e' spin ev cl L k A ā 0 E =
        (g * p) • F := by
    have hdiff :
        WithLp.toLp 2 (fun σ ↦ (A + CubicalCochain.coboundary e' 0 ā)
          (linkEquiv (φ (L σ).1, (L σ).2))) -
          WithLp.toLp 2 (fun σ ↦ (A + CubicalCochain.coboundary e' 0 ā + E)
            (linkEquiv (φ (L σ).1, (L σ).2))) =
        -linkRead 1 s (fun b ↦ E ⟨φ b.site, b.dirs⟩) := by
      ext σ
      change (A _ + CubicalCochain.coboundary e' 0 ā _) -
        (A _ + CubicalCochain.coboundary e' 0 ā _ + E _) = -E _
      ring_nf
      rfl
    have hupper : WithLp.toLp 2 (fun σ ↦
        (A + CubicalCochain.coboundary e' 0 ā + E)
          (linkEquiv (φ (L σ).1, (L σ).2))) =
        linkRead 1 s (fun b ↦
          (A + CubicalCochain.coboundary e' 0 ā + E) ⟨φ b.site, b.dirs⟩) := by
      ext σ
      rfl
    dsimp only [φ] at hdiff hupper
    rw [insStepMatrix, hk]
    simp only [linkInsMatrix_eq_fockLocalisation_mul_fockWeight,
      Matrix.mul_smul, Matrix.smul_mul, fockLocalisation_smul, smul_smul,
      hzero, fockWeight_one, Matrix.mul_one]
    rw [hdiff, hupper]
  exact hstep

/-- The unperiodised disjoint product has one full-slice Gaussian normalisation. Each local
normal form retains its own lift, spin conjugation and density; the electric character and
temporal phase occur once. This precedes the quotient-kernel identification owed in C10-MT. -/
theorem exp_mul_list_prod_insStepMatrix_regularizedKernel
    {Y : Type*} [AddCommGroup Y] [Fintype Y] (e' : Fin n → Y) [Fintype α]
    [∀ i, DecidableEq (S i)] {S' : Type*} [Fintype S'] [DecidableEq S']
    (l : List α) (hl : l.Perm Finset.univ.toList)
    (ev : spin → ℝ) (cl : ∀ i, J i ↪ SlabLabel n Y)
    (L : ∀ i, S i → (Fin n → ℤ) × Fin n)
    (s' : S' → CubicalCell (Fin n → ℤ) (Fin n) 1)
    (hg : Function.Bijective (Sum.elim
      (fun σ : Sigma S ↦ (linkEquiv
        (Fintype.linearCombination ℤ e' (L σ.1 σ.2).1, (L σ.1 σ.2).2) :
          CubicalCell Y (Fin n) 1))
      fun σ ↦ ⟨Fintype.linearCombination ℤ e' (s' σ).site, (s' σ).dirs⟩))
    (t : α → ℝ) (Q : ∀ i, Matrix (S i) (S i) ℝ) (lam : ∀ i, S i → ℂ)
    (a : α → ℂ) (δ : ∀ i, EuclideanSpace ℝ (S i))
    (M : ∀ i, Matrix (Finset (J i × Fin 2 × spin)) (Finset (J i × Fin 2 × spin)) ℂ)
    (A : α → CubicalCell Y (Fin n) 1 → ℝ) (ā : CubicalCell Y (Fin n) 0 → ℝ)
    (θ : CubicalCell Y (Fin n) 0 → AddCircle r)
    (β E : CubicalCell Y (Fin n) 1 → ℝ) :
    let φ := Fintype.linearCombination ℤ e'
    let s := fun i (σ : S i) ↦ linkEquiv (L i σ)
    let k := fun i (x y : S i → ℝ) ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      (Lp.regularizedKernel (t i) (Q i) (lam i) (a i) (δ i)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (M i)) (WithLp.toLp 2 x) (WithLp.toLp 2 y))
    let F := fun i ↦ fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2) (revLinkModeEmb (cl i))
      (fockWeight (fun m : J i × Fin 2 × spin ↦ Complex.I * (ev m.2.2 : ℂ)) * M i *
        fockWeight (fun m : J i × Fin 2 × spin ↦ -Complex.I * (ev m.2.2 : ℂ)))
    let p := fun i ↦ Complex.exp ((inner ℝ (δ i) (linkRead 1 (s i) fun b ↦
      (A i + CubicalCochain.coboundary e' 0 ā + E) ⟨φ b.site, b.dirs⟩) : ℝ) * Complex.I) *
        Lp.regularizedDensity (t i) (Q i) (lam i) (a i) (δ i)
          (-linkRead 1 (s i) fun b ↦ E ⟨φ b.site, b.dirs⟩)
    (((Real.exp (-(∑ b, E b ^ 2) / 2) : ℂ) *
      Complex.exp ((∑ b, β b * E b : ℝ) * Complex.I))) •
        ((l.map fun i ↦ insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i)
          (A i) ā 0 E).prod * fockWeight (slabModePhase spin θ)) =
      (((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) : ℝ) : ℂ) *
        Matrix.gaussianKernel ((1 / 2 : ℝ) • (1 : Matrix S' S' ℝ)) 0
          (fun σ ↦ E ⟨φ (s' σ).site, (s' σ).dirs⟩) *
        Complex.exp ((∑ b, β b * E b : ℝ) * Complex.I) * ∏ i, p i) •
          ((l.map F).prod * fockWeight (slabModePhase spin θ)) := by
  intro φ s k F p
  let g := fun i ↦ (((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1
    (E (linkEquiv (φ (L i σ).1, (L i σ).2))))⁻¹ : ℝ) : ℂ)
  have hstep (i : α) :
      insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i) (A i) ā 0 E =
        (g i * p i) • F i :=
    insStepMatrix_regularizedKernel (r := r) e' ev (cl i) (L i) (t i) (Q i) (lam i)
      (a i) (δ i) (M i) (A i) ā E
  have hprod (l : List α) :
      (l.map fun i ↦ insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i)
        (A i) ā 0 E).prod =
      (l.map fun i ↦ g i * p i).prod • (l.map F).prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [hstep, ih, smul_mul_smul_comm]
  have hgp : (l.map fun i ↦ g i * p i).prod = (∏ i, g i) * ∏ i, p i := by
    rw [List.prod_map_mul]
    have hg' : (l.map g).prod = ∏ i, g i := by
      simpa only [Finset.prod_map_toList] using (hl.map g).prod_eq
    have hp' : (l.map p).prod = ∏ i, p i := by
      simpa only [Finset.prod_map_toList] using (hl.map p).prod_eq
    rw [hg', hp']
  have hG := exp_mul_prod_inv_prod_gaussianPDFReal_eq_kernel_compl
    (fun i σ ↦ (linkEquiv (φ (L i σ).1, (L i σ).2) : CubicalCell Y (Fin n) 1))
    (fun σ ↦ (⟨φ (s' σ).site, (s' σ).dirs⟩ : CubicalCell Y (Fin n) 1)) hg E
  have hdec : (fun i j : S' ↦ Classical.propDecidable (i = j)) =
      (inferInstance : DecidableEq S') := Subsingleton.elim _ _
  rw [hdec] at hG
  rw [hprod, smul_mul_assoc, smul_smul, hgp]
  congr 1
  change (Real.exp (-(∑ b, E b ^ 2) / 2) : ℂ) *
    Complex.exp ((∑ b, β b * E b : ℝ) * Complex.I) * ((∏ i, g i) * ∏ i, p i) = _
  calc _ = ((Real.exp (-(∑ b, E b ^ 2) / 2) : ℂ) * ∏ i, g i) *
      Complex.exp ((∑ b, β b * E b : ℝ) * Complex.I) * ∏ i, p i := by ring
    _ = _ := by rw [hG]

/-- The canonical quotient phases multiply over a finite family. Combining their index
sets uses the same representative and requires no box containing the union of the supports. -/
theorem slicePhaseFun_sigma
    {X ι I α : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι] [Fintype α]
    {S : α → Type*} [∀ i, Fintype (S i)] {e : ι → X} {r : ℝ} {k : ℕ}
    (φ : (ι → ℤ) → X) (s : ∀ i, S i → CubicalCell (ι → ℤ) ι (k + 1))
    (δ : ∀ i, EuclideanSpace ℝ (S i)) (p : Configuration e r (k + 1) × I) :
    slicePhaseFun e I φ (fun σ : Sigma S ↦ s σ.1 σ.2)
        (WithLp.toLp 2 fun σ : Sigma S ↦ δ σ.1 σ.2) p =
      ∏ i, slicePhaseFun e I φ (s i) (δ i) p := by
  simp only [slicePhaseFun, inner_linkRead, Fintype.sum_sigma, Complex.ofReal_sum,
    Finset.sum_mul, Complex.exp_sum]

/-- Gauge grades telescope through an ordered product of localized Fock matrices. Every
intermediate occupation character cancels; no commutation of the matrices is needed. -/
theorem list_prod_fockLocalisation_entry_gaugeCharacter
    {n : ℕ} {Y spin α : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y] [Fintype spin]
    {J S : α → Type*} [∀ j, Fintype (J j)] [∀ j, Fintype (S j)]
    [∀ j, LinearOrder (J j × Fin 2 × spin)] {r q : ℝ}
    (e' : Fin n → Y) (hrq : r * q = 2 * Real.pi) (l : List α)
    (cl : ∀ j, J j ↪ SlabLabel n Y) (yJ : ∀ j, J j → Fin n → ℤ)
    (hcl : ∀ j x, (cl j x).1 = Fintype.linearCombination ℤ e' (yJ j x))
    (L : ∀ j, S j → (Fin n → ℤ) × Fin n) (δ : ∀ j, EuclideanSpace ℝ (S j))
    (M : ∀ j, Matrix (Finset (J j × Fin 2 × spin)) (Finset (J j × Fin 2 × spin)) ℂ)
    (hM : ∀ j, Matrix.toEuclideanCLM (𝕜 := ℂ) (M j) ∈ gaugeGrading
      (fockGauge q (fun m : J j × Fin 2 × spin ↦ vertexEquiv (yJ j m.1)) modeCharge)
      (linkCoboundary 0 fun σ ↦ linkEquiv (L j σ)).toAddMonoidHom (δ j))
    (a : CubicalCell Y (Fin n) 0 → ℝ)
    (i i' : Finset (SlabIndex spin n Y ×ₗ Fin 2)) :
    let U := fun j ↦ fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2) (revLinkModeEmb (cl j)) (M j)
    let d := fun j ↦ inner ℝ (δ j) (WithLp.toLp 2 (linkGradient (L j)
      (fun y ↦ a (vertexEquiv (Fintype.linearCombination ℤ e' y)))))
    gaugeCharacter r (slabCharge spin i) a * (l.map U).prod i i' =
      Complex.exp (((l.map d).sum : ℝ) * Complex.I) *
        ((l.map U).prod i i' * gaugeCharacter r (slabCharge spin i') a) := by
  classical
  intro U d
  let w := fun I ↦ gaugeCharacter r (slabCharge spin I) a
  let z := fun j ↦ Complex.exp ((d j : ℝ) * Complex.I)
  have hint (j : α) : SemiconjBy (Matrix.diagonal w) (U j) (z j • U j) := by
    change Matrix.diagonal w * U j = (z j • U j) * Matrix.diagonal w
    calc
      Matrix.diagonal w * U j = z j • (U j * Matrix.diagonal w) := by
        ext I J
        have hc : w I * U j I J = z j * (U j I J * w J) :=
          fockLocalisation_entry_gaugeCharacter hrq (cl j) (yJ j) (hcl j)
            (L j) (hM j) a I J
        exact (Matrix.diagonal_mul w (U j) I J).trans (hc.trans
          (congrArg (fun c : ℂ ↦ z j * c) (Matrix.mul_diagonal w (U j) I J)).symm)
      _ = (z j • U j) * Matrix.diagonal w := (smul_mul_assoc _ _ _).symm
  have hsmul : (l.map fun j ↦ z j • U j).prod = (l.map z).prod • (l.map U).prod := by
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]
  have hz : (l.map z).prod = Complex.exp (((l.map d).sum : ℝ) * Complex.I) := by
    clear hsmul
    induction l with
    | nil => simp [z]
    | cons j l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, Complex.ofReal_add,
        add_mul, Complex.exp_add, ih]
      rfl
  have hp := (SemiconjBy.list_prod (Matrix.diagonal w) l U (fun j ↦ z j • U j)
    (fun j _ ↦ hint j)).eq
  have hp' := hp.trans ((congrArg
    (fun A : Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2))
      (Finset (SlabIndex spin n Y ×ₗ Fin 2)) ℂ ↦ A * Matrix.diagonal w) hsmul).trans
        (smul_mul_assoc (l.map z).prod (l.map U).prod (Matrix.diagonal w)))
  have he := congrFun (congrFun hp' i) i'
  exact (Matrix.diagonal_mul w (l.map U).prod i i').symm.trans
    (he.trans ((congrArg (fun a : ℂ ↦ (l.map z).prod * a)
      (Matrix.mul_diagonal w (l.map U).prod i i')).trans
        (congrArg (fun a : ℂ ↦ a * ((l.map U).prod i i' * w i')) hz)))

/-- Translations on each block pass through the later phases and Fock matrices on disjoint
blocks. The matrix coefficients keep their original order. -/
theorem list_prod_slicePhase_fibreMatrix_twistedOp
    {X ι K α : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [Fintype K] [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)]
    {e : ι → X} {r q : ℝ} {k : ℕ} {S : α → Type*} [∀ i, Fintype (S i)]
    (hr : 0 < r) (φ : (ι → ℤ) → X)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i) (hrq : r * q = 2 * Real.pi)
    (l : List α) (s : ∀ i, S i → CubicalCell (ι → ℤ) ι (k + 1))
    (hd : l.Pairwise fun i j ↦ ∀ σ τ,
      (⟨φ (s i σ).site, (s i σ).dirs⟩ : CubicalCell X ι (k + 1)) ≠
        ⟨φ (s j τ).site, (s j τ).dirs⟩)
    (δ : ∀ i, EuclideanSpace ℝ (S i)) (hδ : ∀ i, HasIntegerCharge k q (s i) (δ i))
    (M : α → Matrix (Finset K) (Finset K) ℂ)
    (κ : ∀ i, EuclideanSpace ℝ (S i) → ℂ) (hκ : ∀ i, Integrable (κ i))
    (ξ : ∀ i, EuclideanSpace ℝ (S i)) :
    let W := fun i ↦ slicePhase e (Finset K) hr φ (s i) (δ i)
    let T := fun i ↦ Lp.twistedOp volume (κ i)
      (sliceElectric e (Finset K) hr (linkExtension φ (s i))) (ξ i)
    (l.map fun i ↦ W i *
      Lp.fibreMatrix (μ := (volume : Measure (Configuration e r (k + 1)))) (M i) * T i).prod =
      (l.map fun i ↦ W i *
      Lp.fibreMatrix (μ := (volume : Measure (Configuration e r (k + 1)))) (M i)).prod *
        (l.map T).prod := by
  intro W T
  refine List.prod_map_mul_of_commute l (fun i ↦ W i *
      Lp.fibreMatrix (μ := (volume : Measure (Configuration e r (k + 1)))) (M i)) T ?_
  refine hd.imp fun {i j} hij ↦ ?_
  have hTW : Commute (T i) (W j) := by
    change T i ∘L W j = W j ∘L T i
    refine twistedOp_sliceElectric_comp_slicePhase
      (e := e) (I := Finset K) (k := k) (s := s j)
      (V := EuclideanSpace ℝ (S i)) (L := linkExtension φ (s i)) hr hφ hrq (hδ j) ?_ (hκ i) (ξ i)
    intro t
    ext τ
    change linkExtension φ (s i) t ⟨φ (s j τ).site, (s j τ).dirs⟩ = 0
    rw [linkExtension_apply]
    exact Finset.sum_eq_zero fun σ _ ↦ ite_eq_right (hij σ τ).symm
  have hTM : Commute (T i)
      (Lp.fibreMatrix (μ := (volume : Measure (Configuration e r (k + 1)))) (M j)) := by
    change T i ∘L
      Lp.fibreMatrix (μ := (volume : Measure (Configuration e r (k + 1)))) (M j) =
        Lp.fibreMatrix (μ := (volume : Measure (Configuration e r (k + 1)))) (M j) ∘L T i
    exact twistedOp_sliceElectric_comp_fibreMatrix
      (e := e) (K := K) (k := k + 1) (V := EuclideanSpace ℝ (S i))
      (L := linkExtension φ (s i)) hr (hκ i) (ξ i) (M j)
  exact hTW.mul_right hTM

/-- The product phase of gauge-graded localized coefficients moves outside one gauge
average. Telescoping changes the row occupation charge to the column occupation charge. -/
theorem gaugeAverage_list_prod_slicePhase_fockLocalisation
    {n : ℕ} {Y spin α : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y] [Fintype spin]
    {J S : α → Type*} [∀ j, Fintype (J j)] [∀ j, Fintype (S j)]
    [∀ j, LinearOrder (J j × Fin 2 × spin)] {r q : ℝ}
    (e' : Fin n → Y) (hr : 0 < r) (hrq : r * q = 2 * Real.pi) (l : List α)
    (cl : ∀ j, J j ↪ SlabLabel n Y) (yJ : ∀ j, J j → Fin n → ℤ)
    (hcl : ∀ j x, (cl j x).1 = Fintype.linearCombination ℤ e' (yJ j x))
    (L : ∀ j, S j → (Fin n → ℤ) × Fin n) (δ : ∀ j, EuclideanSpace ℝ (S j))
    (hδ : ∀ j, HasIntegerCharge 0 q (fun σ ↦ linkEquiv (L j σ)) (δ j))
    (M : ∀ j, Matrix (Finset (J j × Fin 2 × spin)) (Finset (J j × Fin 2 × spin)) ℂ)
    (hM : ∀ j, Matrix.toEuclideanCLM (𝕜 := ℂ) (M j) ∈ gaugeGrading
      (fockGauge q (fun m : J j × Fin 2 × spin ↦ vertexEquiv (yJ j m.1)) modeCharge)
      (linkCoboundary 0 fun σ ↦ linkEquiv (L j σ)).toAddMonoidHom (δ j))
    (f : Configuration e' r 1 → ℂ) (c c' : Configuration e' r 1)
    (i i' : Finset (SlabIndex spin n Y ×ₗ Fin 2)) :
    let U := (l.map fun j ↦ fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2)
      (revLinkModeEmb (cl j)) (M j)).prod
    let Φ := fun c ↦ (l.map fun j ↦
      slicePhaseFun e' (Finset (SlabIndex spin n Y ×ₗ Fin 2))
        (Fintype.linearCombination ℤ e') (fun σ ↦ linkEquiv (L j σ)) (δ j) (c, i)).prod
    gaugeAverage e' r 0 (slabCharge spin i) (fun z ↦ Φ (c + z) * U i i' * f z) (c' - c) =
      Φ c' * U i i' * gaugeAverage e' r 0 (slabCharge spin i') f (c' - c) := by
  intro U Φ
  have hφ (x : Fin n → ℤ) (j : Fin n) :
      Fintype.linearCombination ℤ e' (x + Pi.single j 1) =
        Fintype.linearCombination ℤ e' x + e' j := by
    simp only [map_add, Fintype.linearCombination_apply_single, one_smul]
  have hphase (a : CubicalCell Y (Fin n) 0 → ℝ) :
      Φ (c + (c' - c - realShift e' r 1 (CubicalCochain.coboundary e' 0 a))) =
        Complex.exp (-((l.map fun j ↦ inner ℝ (δ j) (WithLp.toLp 2
          (linkGradient (L j) (fun y ↦ a (vertexEquiv
            (Fintype.linearCombination ℤ e' y)))))).sum : ℂ) * Complex.I) * Φ c' := by
    dsimp only [Φ]
    clear U Φ
    have hc : c + (c' - c - realShift e' r 1 (CubicalCochain.coboundary e' 0 a)) =
        c' + realShift e' r 1 (-CubicalCochain.coboundary e' 0 a) := by
      rw [map_neg]
      abel
    have hd (j : α) : linkRead 1 (fun σ ↦ linkEquiv (L j σ))
        (fun b ↦ CubicalCochain.coboundary e' 0 a
          ⟨Fintype.linearCombination ℤ e' b.site, b.dirs⟩) =
        WithLp.toLp 2 (linkGradient (L j)
          (fun y ↦ a (vertexEquiv (Fintype.linearCombination ℤ e' y)))) := by
      ext σ
      change CubicalCochain.coboundary e' 0 a
        (linkEquiv (Fintype.linearCombination ℤ e' (L j σ).1, (L j σ).2)) = _
      exact (congrFun (linkGradient_eq_coboundary (e' := e') (L j) a) σ).symm
    have hdneg (j : α) : linkRead 1 (fun σ ↦ linkEquiv (L j σ))
        (fun b ↦ (-CubicalCochain.coboundary e' 0 a)
          ⟨Fintype.linearCombination ℤ e' b.site, b.dirs⟩) =
        -(WithLp.toLp 2 (linkGradient (L j)
          (fun y ↦ a (vertexEquiv (Fintype.linearCombination ℤ e' y))))) := by
      change linkRead 1 (fun σ ↦ linkEquiv (L j σ))
        (-(fun b ↦ CubicalCochain.coboundary e' 0 a
          ⟨Fintype.linearCombination ℤ e' b.site, b.dirs⟩)) = _
      rw [map_neg, hd]
    change (l.map _).prod = _
    simp_rw [slicePhaseFun, hc,
      exp_inner_linkRead_boxRepLift_add_realShift hr.ne' hφ hrq (hδ _)]
    simp_rw [hdneg, inner_neg_right, Complex.ofReal_neg]
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, Complex.ofReal_add,
        neg_add_rev, add_mul, Complex.exp_add] at ih ⊢
      rw [ih]
      ring
  have hpoint (a : CubicalCell Y (Fin n) 0 → ℝ) :
      gaugeCharacter r (slabCharge spin i) a *
          (Φ (c + (c' - c - realShift e' r 1 (CubicalCochain.coboundary e' 0 a))) *
            U i i' * f (c' - c - realShift e' r 1 (CubicalCochain.coboundary e' 0 a))) =
        (Φ c' * U i i') * (gaugeCharacter r (slabCharge spin i') a *
          f (c' - c - realShift e' r 1 (CubicalCochain.coboundary e' 0 a))) := by
    rw [hphase]
    have hgrade := list_prod_fockLocalisation_entry_gaugeCharacter e' hrq l cl yJ hcl
      L δ M hM a i i'
    let p : ℂ := ((l.map fun j ↦ inner ℝ (δ j) (WithLp.toLp 2
      (linkGradient (L j) (fun y ↦ a (vertexEquiv
        (Fintype.linearCombination ℤ e' y)))))).sum : ℝ)
    change gaugeCharacter r (slabCharge spin i) a * U i i' =
      Complex.exp (p * Complex.I) * (U i i' * gaugeCharacter r (slabCharge spin i') a)
      at hgrade
    have hp : Complex.exp (-p * Complex.I) * Complex.exp (p * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
    calc _ = Complex.exp (-p * Complex.I) *
          (gaugeCharacter r (slabCharge spin i) a * U i i') * Φ c' *
            f (c' - c - realShift e' r 1 (CubicalCochain.coboundary e' 0 a)) := by ring
      _ = _ := by
        rw [hgrade, ← mul_assoc, ← mul_assoc, hp, one_mul]
        ring
  unfold gaugeAverage
  rw [integral_congr_ae (ae_of_all _ hpoint), integral_const_mul]
  ring

/-- Each local phase can be read at its own lift before multiplying. The resulting quotient
phase uses the canonical representative on the disjoint union of the index sets; no common
box or common lift is required. The temporal potential and the full electric shift remain. -/
theorem prod_exp_inner_linkRead_eq_slicePhaseFun_sigma
    {X ι I α : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι]
    [Fintype α] {S : α → Type*} [∀ i, Fintype (S i)]
    {e : ι → X} {r q : ℝ} (hr : r ≠ 0)
    (φ : (ι → ℤ) → X) (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hrq : r * q = 2 * Real.pi)
    (s : ∀ i, S i → CubicalCell (ι → ℤ) ι 1)
    (δ : ∀ i, EuclideanSpace ℝ (S i))
    (hδ : ∀ i, HasIntegerCharge 0 q (s i) (δ i))
    (lo hi : α → ι → ℤ) (hs : ∀ i σ, s i σ ∈ boxCells coordFrame (lo i) (hi i) 1)
    (c : Configuration e r 1) (A : α → CubicalCell X ι 1 → ℝ)
    (hA : ∀ i, IsLiftOn φ c (boxCells coordFrame (lo i) (hi i) 1)
      (boxCells coordFrame (lo i) (hi i) 2)
      (fun b ↦ A i ⟨φ b.site, b.dirs⟩))
    (a E : CubicalCell X ι 1 → ℝ) (j : I) :
    (∏ i, Complex.exp ((inner ℝ (δ i) (linkRead 1 (s i) fun b ↦
        (A i + a + E) ⟨φ b.site, b.dirs⟩) : ℝ) * Complex.I)) =
      (∏ i, Complex.exp ((inner ℝ (δ i) (linkRead 1 (s i) fun b ↦
        a ⟨φ b.site, b.dirs⟩) : ℝ) * Complex.I)) *
      slicePhaseFun e I φ (fun σ : Sigma S ↦ s σ.1 σ.2)
        (WithLp.toLp 2 fun σ : Sigma S ↦ δ σ.1 σ.2)
        (c + realShift e r 1 E, j) := by
  rw [slicePhaseFun_sigma, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hbase := exp_inner_linkRead_boxRepLift_eq_of_isLiftOn_boxCells
    hr hφ hrq (hδ i) (hs i) (hA i)
  change _ = Complex.exp _ * Complex.exp _
  rw [exp_inner_linkRead_boxRepLift_add_realShift hr hφ hrq (hδ i), hbase]
  have hread : linkRead 1 (s i) (fun b ↦ (A i + a + E) ⟨φ b.site, b.dirs⟩) =
      linkRead 1 (s i) (fun b ↦ A i ⟨φ b.site, b.dirs⟩) +
        linkRead 1 (s i) (fun b ↦ a ⟨φ b.site, b.dirs⟩) +
        linkRead 1 (s i) (fun b ↦ E ⟨φ b.site, b.dirs⟩) := by
    change linkRead 1 (s i) (_ + _ + _) = _
    rw [map_add, map_add]
  rw [hread, inner_add_right, inner_add_right, Complex.ofReal_add, Complex.ofReal_add,
    add_mul, add_mul, Complex.exp_add, Complex.exp_add]
  ring

/-- Ordered quotient phases and constant Fock matrices collect into the phase on the
union and the ordered matrix product. This uses the existing slice space throughout. -/
theorem list_prod_slicePhase_fibreMatrix
    {X ι K α : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [Fintype K] [DecidableEq K] [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)]
    [Fintype α] {e : ι → X} {r : ℝ} {k : ℕ}
    {S : α → Type*} [∀ i, Fintype (S i)]
    (hr : 0 < r) (φ : (ι → ℤ) → X)
    (s : ∀ i, S i → CubicalCell (ι → ℤ) ι (k + 1))
    (δ : ∀ i, EuclideanSpace ℝ (S i)) (M : α → Matrix (Finset K) (Finset K) ℂ)
    (l : List α) (hl : l.Perm Finset.univ.toList) :
    (l.map fun i ↦ slicePhase e (Finset K) hr φ (s i) (δ i) *
      Lp.fibreMatrix (μ := (volume : Measure (Configuration e r (k + 1)))) (M i)).prod =
      slicePhase e (Finset K) hr φ (fun σ : Sigma S ↦ s σ.1 σ.2)
        (WithLp.toLp 2 fun σ : Sigma S ↦ δ σ.1 σ.2) *
      Lp.fibreMatrix (μ := (volume : Measure (Configuration e r (k + 1))))
        (l.map M).prod := by
  let W := fun i ↦ slicePhase e (Finset K) hr φ (s i) (δ i)
  let F := fun i ↦ Lp.fibreMatrix (E := ℂ)
    (μ := (volume : Measure (Configuration e r (k + 1)))) (M i)
  have hp : l.Pairwise fun i j ↦ Commute (F i) (W j) :=
    List.pairwise_of_forall_mem_list fun i _ j _ ↦
      (slicePhase_comp_fibreMatrix (φ := φ) (s := s j) hr (δ j) (M i)).symm
  have hm (l : List α) : (l.map F).prod =
      Lp.fibreMatrix (μ := (volume : Measure (Configuration e r (k + 1))))
        (l.map M).prod := by
    induction l with
    | nil => exact Lp.fibreMatrix_one.symm
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      exact (Lp.fibreMatrix_mul (M i) (l.map M).prod).symm
  have hw (l : List α) (f : Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K))) :
      ((l.map W).prod f : Configuration e r (k + 1) × Finset K → ℂ)
        =ᵐ[sliceMeasure e r (k + 1) (Finset K)] fun p ↦
      (l.map fun i ↦ slicePhaseFun e (Finset K) φ (s i) (δ i) p).prod * f p := by
    induction l with
    | nil => exact ae_of_all _ fun p ↦ (one_mul (f p)).symm
    | cons i l ih =>
      filter_upwards [coeFn_slicePhase hr (δ i) ((l.map W).prod f), ih] with p hp hq
      change (W i ((l.map W).prod f) : Configuration e r (k + 1) × Finset K → ℂ) p = _
      simp only [List.map_cons, List.prod_cons]
      rw [hp, hq, mul_assoc]
  have hW : (l.map W).prod = slicePhase e (Finset K) hr φ
      (fun σ : Sigma S ↦ s σ.1 σ.2) (WithLp.toLp 2 fun σ : Sigma S ↦ δ σ.1 σ.2) := by
    ext1 f
    apply Lp.ext
    filter_upwards [hw l f, coeFn_slicePhase hr
      (WithLp.toLp 2 fun σ : Sigma S ↦ δ σ.1 σ.2) f] with p hp hq
    have he : (l.map fun i ↦ slicePhaseFun e (Finset K) φ (s i) (δ i) p).prod =
        ∏ i, slicePhaseFun e (Finset K) φ (s i) (δ i) p := by
      simpa only [Finset.prod_map_toList] using
        (hl.map fun i ↦ slicePhaseFun e (Finset K) φ (s i) (δ i) p).prod_eq
    rw [hp, hq, slicePhaseFun_sigma, he]
  exact (List.prod_map_mul_of_commute l W F hp).trans
    (congrArg₂ (· * ·) hW (hm l))

end AbelianGauge
