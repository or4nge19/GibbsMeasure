/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceHeatProduct

/-!
# Once-periodised kernels of ordered local slice products

Separate local lifts give the same canonical quotient phases. The full covering-space
product is periodised once, and gauge grades telescope inside one gauge average. Both
spin conjugations, the temporal phase and the full-slab normalisation are retained.
The printed mixed and variance traces remain owed in C10-MT.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm Complex
open scoped RealInnerProductSpace ENNReal

namespace AbelianGauge

/-- A finite partition turns Gaussian decay on each block into Gaussian decay in all
potentials. The Fourier twists have unit modulus, including for arbitrary real twists. -/
theorem norm_prod_linkRead_le
    {X ι α : Type*} [Fintype X] [Fintype ι] [Fintype α]
    {S : α → Type*} [∀ i, Fintype (S i)] {k : ℕ}
    (φ : (ι → ℤ) → X) (s : ∀ i, S i → CubicalCell (ι → ℤ) ι k)
    (hg : Function.Bijective fun σ : Sigma S ↦
      (⟨φ (s σ.1 σ.2).site, (s σ.1 σ.2).dirs⟩ : CubicalCell X ι k))
    (κ : ∀ i, EuclideanSpace ℝ (S i) → ℂ) (ξ : ∀ i, EuclideanSpace ℝ (S i))
    (C : α → ℝ) (ε : ℝ)
    (hκ : ∀ i u, ‖κ i u‖ ≤ C i * Real.exp (-(ε * ∑ σ, u σ ^ 2)))
    (A : CubicalCell X ι k → ℝ) :
    ‖∏ i, κ i (linkRead k (s i) fun b ↦ A ⟨φ b.site, b.dirs⟩) *
      ((Real.fourierChar (inner ℝ (linkRead k (s i) fun b ↦ A ⟨φ b.site, b.dirs⟩)
        (ξ i)) : Circle) : ℂ)‖ ≤
      (∏ i, C i) * Real.exp (-(ε * ∑ b, A b ^ 2)) := by
  have hsum : (∑ i, ∑ σ, A ⟨φ (s i σ).site, (s i σ).dirs⟩ ^ 2) =
      ∑ b, A b ^ 2 := by
    exact (Fintype.sum_sigma (fun σ : Sigma S ↦
      A ⟨φ (s σ.1 σ.2).site, (s σ.1 σ.2).dirs⟩ ^ 2)).symm.trans
        (hg.sum_comp (fun b ↦ A b ^ 2))
  simp only [norm_prod, norm_mul, Circle.norm_coe, mul_one]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hκ i _)).trans_eq ?_
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  change (∏ i, C i) * Real.exp (-(ε * ∑ i, ∑ σ,
    A ⟨φ (s i σ).site, (s i σ).dirs⟩ ^ 2)) = _
  rw [hsum]

/-- Blockwise measurable densities below Gaussians have an integrable full-potential
product with a uniformly bounded fibre density. Periodisation is applied only to this product. -/
theorem exists_fibreDensity_norm_prod_linkRead_le
    {X ι α : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [Fintype α] {S : α → Type*} [∀ i, Fintype (S i)]
    {e : ι → X} {r : ℝ} {k : ℕ} (hr : 0 < r)
    (φ : (ι → ℤ) → X) (s : ∀ i, S i → CubicalCell (ι → ℤ) ι k)
    (hg : Function.Bijective fun σ : Sigma S ↦
      (⟨φ (s σ.1 σ.2).site, (s σ.1 σ.2).dirs⟩ : CubicalCell X ι k))
    (κ : ∀ i, EuclideanSpace ℝ (S i) → ℂ) (hm : ∀ i, Measurable (κ i))
    (ξ : ∀ i, EuclideanSpace ℝ (S i)) (C : α → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hκ : ∀ i u, ‖κ i u‖ ≤ C i * Real.exp (-(ε * ∑ σ, u σ ^ 2))) :
    let H := fun A : CubicalCell X ι k → ℝ ↦
      ∏ i, κ i (linkRead k (s i) fun b ↦ A ⟨φ b.site, b.dirs⟩) *
        ((Real.fourierChar (inner ℝ (linkRead k (s i) fun b ↦ A ⟨φ b.site, b.dirs⟩)
          (ξ i)) : Circle) : ℂ)
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧
      (∀ c, fibreDensity e r k (fun A ↦ ‖H A‖ₑ) c ≤ M) ∧ ∫⁻ A, ‖H A‖ₑ ≠ ∞ := by
  intro H
  have hH : Measurable H := by
    refine Finset.measurable_prod _ fun i _ ↦ ?_
    have hs : Measurable fun A : CubicalCell X ι k → ℝ ↦
        linkRead k (s i) fun b ↦ A ⟨φ b.site, b.dirs⟩ :=
      (MeasurableEquiv.toLp 2 (S i → ℝ)).measurable.comp
        (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)
    exact ((hm i).comp hs).mul
      ((by fun_prop : Continuous fun u : EuclideanSpace ℝ (S i) ↦
        ((Real.fourierChar (inner ℝ u (ξ i)) : Circle) : ℂ)).measurable.comp hs)
  obtain ⟨M, hM, hfd, hint⟩ :=
    exists_fibreDensity_ofReal_mul_exp_neg_mul_le (e := e) hr (∏ i, C i) hε
  have hle (c) := fibreDensity_mono (e := e) hr.ne'
    (fun A ↦ ENNReal.ofReal_le_ofReal (norm_prod_linkRead_le φ s hg κ ξ C ε hκ A)) c
  simp only [ofReal_norm] at hle
  refine ⟨M, hM, fun c ↦ (hle c).trans (hfd c), ?_⟩
  rw [← lintegral_fibreDensity hr hH.enorm]
  exact ne_top_of_le_ne_top hint (lintegral_mono hle)

/-- The electric integrals of a finite partition are periodised only after being composed.
The explicit kernel contains the gauge average of their single full-potential density. -/
theorem hasL2Kernel_ofFn_prod_twistedOp_linkExtension_comp_sliceGaugeProjection
    {X ι I : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {e : ι → X} {r : ℝ} {k N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)]
    (hr : 0 < r) (φ : (ι → ℤ) → X) (s : ∀ i, S i → CubicalCell (ι → ℤ) ι (k + 1))
    (hg : Function.Bijective fun σ : Sigma S ↦
      (⟨φ (s σ.1 σ.2).site, (s σ.1 σ.2).dirs⟩ : CubicalCell X ι (k + 1)))
    (κ : ∀ i, EuclideanSpace ℝ (S i) → ℂ) (hm : ∀ i, Measurable (κ i))
    (hi : ∀ i, Integrable (κ i)) (ξ : ∀ i, EuclideanSpace ℝ (S i))
    (C : Fin N → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hκ : ∀ i u, ‖κ i u‖ ≤ C i * Real.exp (-(ε * ∑ σ, u σ ^ 2)))
    (ζ : I → CubicalCell X ι k → ℤ) :
    let H := fun A : CubicalCell X ι (k + 1) → ℝ ↦
      ∏ i, κ i (linkRead (k + 1) (s i) fun b ↦ A ⟨φ b.site, b.dirs⟩) *
        ((Real.fourierChar (inner ℝ (linkRead (k + 1) (s i) fun b ↦
          A ⟨φ b.site, b.dirs⟩) (ξ i)) : Circle) : ℂ)
    HasL2Kernel ((List.ofFn fun i ↦ Lp.twistedOp volume (κ i)
      (sliceElectric e I hr (linkExtension φ (s i))) (ξ i)).prod ∘L
        sliceGaugeProjection e r k I hr ζ) (fun p ↦ if p.1.2 = p.2.2 then
      gaugeAverage e r k (ζ p.1.2) (fun x ↦ cfibreDensity e r (k + 1) H (-x))
        (p.1.1 - p.2.1) else 0) := by
  intro H
  have hH : Measurable H := by
    refine Finset.measurable_prod _ fun i _ ↦ ?_
    have hs : Measurable fun A : CubicalCell X ι (k + 1) → ℝ ↦
        linkRead (k + 1) (s i) fun b ↦ A ⟨φ b.site, b.dirs⟩ :=
      (MeasurableEquiv.toLp 2 (S i → ℝ)).measurable.comp
        (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)
    exact ((hm i).comp hs).mul
      ((by fun_prop : Continuous fun u : EuclideanSpace ℝ (S i) ↦
        ((Real.fourierChar (inner ℝ u (ξ i)) : Circle) : ℂ)).measurable.comp hs)
  obtain ⟨M, hM, hfd, hint⟩ := exists_fibreDensity_norm_prod_linkRead_le
    hr φ s hg κ hm ξ C hε hκ
  refine HasL2Kernel.congr_op ?_
    (hasL2Kernel_weakIntegral_smul_sliceTranslation_comp_sliceGaugeProjection
      hr ζ hH hint hM hfd)
  exact congrArg (fun A : Lp ℂ 2 (sliceMeasure e r (k + 1) I) →L[ℂ]
    Lp ℂ 2 (sliceMeasure e r (k + 1) I) ↦ A ∘L sliceGaugeProjection e r k I hr ζ)
      (ofFn_prod_twistedOp_linkExtension_eq_weakIntegral hr φ s hg κ hi ξ).symm

/-- A measurable family below one strict Gaussian remains integrable over the temporal
gauge box after periodisation and the temporal coboundary shift. -/
theorem integrable_cfibreDensity_sub_realShift_of_le
    {n : ℕ} {Y : Type*} [AddCommGroup Y] [Fintype Y]
    {e' : Fin n → Y} {r C ε : ℝ} (hr : 0 < r)
    {h : Configuration e' r 1 × (CubicalCell Y (Fin n) 0 → ℝ) →
      (CubicalCell Y (Fin n) 1 → ℝ) → ℂ}
    (hh : Measurable (Function.uncurry h)) (hε : 0 < ε)
    (hb : ∀ p E, ‖h p E‖ ≤ C * Real.exp (-(ε * ∑ b, E b ^ 2)))
    (x x' : Configuration e' r 1) :
    Integrable (fun ξ ↦ cfibreDensity e' r 1 (h (x, ξ))
      (x' - x - realShift e' r 1 (coboundary e' 0 ξ)))
        (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) := by
  have : IsFiniteMeasure (boxMeasure₁ r) := isFiniteMeasure_restrict.2 (by simp)
  obtain ⟨M, hM, hfd, -⟩ :=
    exists_fibreDensity_ofReal_mul_exp_neg_mul_le (e := e') (k := 1) hr C hε
  have hle p c : fibreDensity e' r 1 (fun E ↦ ‖h p E‖ₑ) c ≤ M := by
    refine (fibreDensity_mono hr.ne' (fun E ↦ ?_) c).trans (hfd c)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hb p E)
  have hm := (measurable_cfibreDensity_sub_realShift hr hh fun p c ↦
    ne_top_of_le_ne_top hM (hle p c)).comp
      (f := fun ξ : CubicalCell Y (Fin n) 0 → ℝ ↦ ((x, ξ), x'))
      ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  refine ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded_enorm (C := M)
    (by simpa using hM) (ae_of_all _ fun ξ ↦ ?_)⟩
  exact (enorm_cfibreDensity_le hr.ne' (h (x, ξ)) _).trans (hle (x, ξ) _)

section SlabProduct

variable {n : ℕ} {Y spin α : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
  [Fintype spin] {r : ℝ} (e' : Fin n → Y)

/-- The actual transfer kernel of an ordered insertion product has one gauge average
and one gauge volume. Both magnetic multipliers and the temporal background are retained. -/
theorem transferKernel_sliceInsIntegrand_list_prod [Fact (0 < r)]
    {J S : α → Type*} [∀ i, Fintype (J i)] [∀ i, Fintype (S i)]
    [∀ i, LinearOrder (J i × Fin 2 × spin)]
    {Kout : Type*}
    {ev : spin → ℝ} (hev : ∀ σ, |ev σ| ≤ 1)
    (l : List α) (cl : ∀ i, J i ↪ SlabLabel n Y)
    (L : ∀ i, S i → (Fin n → ℤ) × Fin n)
    (hL : ∀ i, Function.Injective fun σ ↦
      (linkEquiv (Fintype.linearCombination ℤ e' (L i σ).1, (L i σ).2) :
        CubicalCell Y (Fin n) 1))
    (hd : l.Pairwise fun i j ↦ ∀ σ τ,
      (linkEquiv (Fintype.linearCombination ℤ e' (L i σ).1, (L i σ).2) :
        CubicalCell Y (Fin n) 1) ≠
      linkEquiv (Fintype.linearCombination ℤ e' (L j τ).1, (L j τ).2))
    {k : ∀ i, (S i → ℝ) → (S i → ℝ) →
      Matrix (Finset (J i × Fin 2 × spin)) (Finset (J i × Fin 2 × spin)) ℂ}
    (hkm : ∀ i a b, Measurable (Function.uncurry fun A' A ↦ k i A' A a b))
    {C : α → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hk : ∀ i A' A a b, ‖k i A' A a b‖ ≤
      C i * Real.exp (-(ε * ∑ σ, (A' σ - A σ) ^ 2)))
    (Ā : α → Configuration e' r 1 → CubicalCell Y (Fin n) 1 → ℝ)
    (bph : CubicalCell Y (Fin n) 0 → AddCircle r) (β : CubicalCell Y (Fin n) 1 → ℝ)
    {N : Configuration e' r 1 → Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Kout ℂ}
    (b b' : CubicalCell Y (Fin n) 2 → ℝ)
    (yJ : ∀ i, J i → Fin n → ℤ) {q : ℝ} (hrq : r * q = 2 * Real.pi)
    (hcl : ∀ i j, (cl i j).1 = Fintype.linearCombination ℤ e' (yJ i j))
    (hcov : ∀ i A' A a, k i (A' + linkGradient (L i) a) (A + linkGradient (L i) a) *
      fockWeight (modePhase q (siteEval (yJ i)) a) =
        fockWeight (modePhase q (siteEval (yJ i)) a) * k i A' A)
    (p : (Configuration e' r 1 × Kout) × (Configuration e' r 1 × Kout)) :
    let h := fun (p : Configuration e' r 1 × (CubicalCell Y (Fin n) 0 → ℝ))
      (a b : Finset (SlabIndex spin n Y ×ₗ Fin 2)) (E : CubicalCell Y (Fin n) 1 → ℝ) ↦
      (Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) *
        Complex.exp ((∑ σ, β σ * E σ : ℝ) * Complex.I) *
        ((l.map fun i ↦ insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i)
          (Ā i p.1) (fun v ↦ (AddCircle.equivIco r 0 ((p.2 v : AddCircle r) + bph v) : ℝ))
          0 E).prod * fockWeight (slabModePhase spin fun v ↦ (p.2 v : AddCircle r))) a b
    transferKernel (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
      (sliceInsIntegrand e' r N b b' fun x ξ x' ↦ Matrix.of fun a b ↦
        cfibreDensity e' r 1 (h (x, ξ) a b)
          (x' - x - realShift e' r 1 (coboundary e' 0 ξ))) p =
      sliceInsIntegrand e' r N b b' (fun x _ x' ↦ Matrix.of fun a b ↦
        ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) *
          gaugeAverage e' r 0 (slabCharge spin a) (cfibreDensity e' r 1 fun E ↦
            (Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) * cexp ((∑ σ, β σ * E σ : ℝ) * I) *
              (l.map fun i ↦ insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i)
                (Ā i x) (fun v ↦ (AddCircle.equivIco r 0 (bph v) : ℝ)) 0 E).prod a b)
            (x' - x)) p.2.1 0 p.1.1 p.1.2 p.2.2 := by
  intro h
  have hr : 0 < r := Fact.out
  obtain ⟨D, -, hη, hbound⟩ :=
    exists_norm_exp_mul_list_prod_insStepMatrix_apply_le e' hev l cl L hL hd hε hk β
  have hdom p a b E : ‖h p a b E‖ ≤
      D * Real.exp (-(min ε (1 / 2) * ∑ σ, E σ ^ 2)) :=
    hbound (fun i ↦ Ā i p.1)
      (fun _ v ↦ (AddCircle.equivIco r 0 ((p.2 v : AddCircle r) + bph v) : ℝ))
      (fun v ↦ (p.2 v : AddCircle r)) E a b
  have hh x a b : Measurable (Function.uncurry fun
      (p : Configuration e' r 1 × (CubicalCell Y (Fin n) 0 → ℝ)) E ↦
        h (x, p.2) a b E) := by
    have hθ : Measurable fun z : (Configuration e' r 1 ×
        (CubicalCell Y (Fin n) 0 → ℝ)) × (CubicalCell Y (Fin n) 1 → ℝ) ↦
        fun v ↦ (z.1.2 v : AddCircle r) :=
      measurable_pi_iff.2 fun v ↦ AddCircle.measurable_mk'.comp
        ((measurable_pi_apply v).comp (measurable_snd.comp measurable_fst))
    have hm := measurable_list_prod_insStepMatrix_apply e' l ev cl L hkm
      (fun j ↦ measurable_const (a := Ā j x))
      (fun _ ↦ measurable_pi_iff.2 fun v ↦ measurable_subtype_coe.comp
        ((AddCircle.measurableEquivIco r 0).measurable.comp
          (((measurable_pi_apply v).comp hθ).add_const (bph v)))) hθ measurable_snd a b
    have hg : Measurable fun E : CubicalCell Y (Fin n) 1 → ℝ ↦
        (Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) *
          Complex.exp ((∑ σ, β σ * E σ : ℝ) * Complex.I) := by fun_prop
    exact (hg.comp measurable_snd).mul hm
  have hint x x' a b := integrable_cfibreDensity_sub_realShift_of_le hr (hh x a b) hη
    (fun z E ↦ hdom (x, z.2) a b E) x x'
  refine (transferKernel_sliceInsIntegrand N b b' hint p).trans ?_
  apply congrArg (fun Ψ ↦ sliceInsIntegrand e' r N b b' Ψ p.2.1 0 p.1.1 p.1.2 p.2.2)
  funext x ξ x'
  ext a b
  exact integral_cfibreDensity_list_prod_insStepMatrix_eq_gaugeAverage e' l ev hrq
    cl yJ hcl L k hcov _ (fun i ↦ Ā i x) bph (x' - x) a b

end SlabProduct

/-- The whole regularised family is periodised once and then gauge-averaged. Each insertion
uses its own box lift; spin conversion and the temporal-background phase are explicit.
This kernel calculation precedes the source operator and trace identifications in C10-MT. -/
theorem gaugeAverage_cfibreDensity_list_prod_insStepMatrix_regularizedKernel
    {n : ℕ} {Y spin α : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    [Fintype spin] [Fintype α] {J S : α → Type*}
    [∀ j, Fintype (J j)] [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    [∀ j, LinearOrder (J j × Fin 2 × spin)] {S' : Type*} [Fintype S'] [DecidableEq S']
    {r q : ℝ} (e' : Fin n → Y) (hr : 0 < r) (hrq : r * q = 2 * Real.pi)
    (l : List α) (hl : l.Perm Finset.univ.toList)
    (ev : spin → ℝ) (cl : ∀ j, J j ↪ SlabLabel n Y) (yJ : ∀ j, J j → Fin n → ℤ)
    (hcl : ∀ j x, (cl j x).1 = Fintype.linearCombination ℤ e' (yJ j x))
    (L : ∀ j, S j → (Fin n → ℤ) × Fin n)
    (s' : S' → CubicalCell (Fin n → ℤ) (Fin n) 1)
    (hg : Function.Bijective (Sum.elim
      (fun σ : Sigma S ↦ (linkEquiv
        (Fintype.linearCombination ℤ e' (L σ.1 σ.2).1, (L σ.1 σ.2).2) :
          CubicalCell Y (Fin n) 1))
      fun σ ↦ ⟨Fintype.linearCombination ℤ e' (s' σ).site, (s' σ).dirs⟩))
    (t : α → ℝ) (Q : ∀ j, Matrix (S j) (S j) ℝ) (lam : ∀ j, S j → ℂ)
    (a : α → ℂ) (δ : ∀ j, EuclideanSpace ℝ (S j))
    (hδ : ∀ j, HasIntegerCharge 0 q (fun σ ↦ linkEquiv (L j σ)) (δ j))
    (M : ∀ j, Matrix (Finset (J j × Fin 2 × spin)) (Finset (J j × Fin 2 × spin)) ℂ)
    (hM : ∀ j, Matrix.toEuclideanCLM (𝕜 := ℂ) (M j) ∈ gaugeGrading
      (fockGauge q (fun m : J j × Fin 2 × spin ↦ vertexEquiv (yJ j m.1)) modeCharge)
      (linkCoboundary 0 fun σ ↦ linkEquiv (L j σ)).toAddMonoidHom (δ j))
    (lo hi : α → Fin n → ℤ)
    (hs : ∀ j σ, linkEquiv (L j σ) ∈ boxCells coordFrame (lo j) (hi j) 1)
    (c c' : Configuration e' r 1) (A : α → CubicalCell Y (Fin n) 1 → ℝ)
    (hA : ∀ j, IsLiftOn (Fintype.linearCombination ℤ e') c
      (boxCells coordFrame (lo j) (hi j) 1) (boxCells coordFrame (lo j) (hi j) 2)
      (fun b ↦ A j ⟨Fintype.linearCombination ℤ e' b.site, b.dirs⟩))
    (ā : CubicalCell Y (Fin n) 0 → ℝ) (β : CubicalCell Y (Fin n) 1 → ℝ)
    (i i' : Finset (SlabIndex spin n Y ×ₗ Fin 2)) :
    let φ := Fintype.linearCombination ℤ e'
    let s := fun j (σ : S j) ↦ linkEquiv (L j σ)
    let k := fun j (x y : S j → ℝ) ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      (Lp.regularizedKernel (t j) (Q j) (lam j) (a j) (δ j)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (M j)) (WithLp.toLp 2 x) (WithLp.toLp 2 y))
    let H := fun E : CubicalCell Y (Fin n) 1 → ℝ ↦
      Matrix.gaussianKernel ((1 / 2 : ℝ) • (1 : Matrix S' S' ℝ)) 0
        (fun σ ↦ -E ⟨φ (s' σ).site, (s' σ).dirs⟩) *
      cexp (-((∑ b, β b * E b : ℝ) : ℂ) * I) *
      ∏ j, Lp.regularizedDensity (t j) (Q j) (lam j) (a j) (δ j)
        (linkRead 1 (s j) fun b ↦ E ⟨φ b.site, b.dirs⟩)
    let U := (l.map fun j ↦ fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2)
      (revLinkModeEmb (cl j)) (fockWeight (fun m : J j × Fin 2 × spin ↦ I * (ev m.2.2 : ℂ)) *
        M j * fockWeight (fun m : J j × Fin 2 × spin ↦ -I * (ev m.2.2 : ℂ)))).prod
    let Φ := fun x ↦ slicePhaseFun e' (Finset (SlabIndex spin n Y ×ₗ Fin 2)) φ
      (fun σ : Sigma S ↦ s σ.1 σ.2) (WithLp.toLp 2 fun σ : Sigma S ↦ δ σ.1 σ.2) (x, i)
    gaugeAverage e' r 0 (slabCharge spin i) (cfibreDensity e' r 1 fun E ↦
      (Real.exp (-(∑ b, E b ^ 2) / 2) : ℂ) * cexp ((∑ b, β b * E b : ℝ) * I) *
        (l.map fun j ↦ insStepMatrix (r := r) e' spin ev (cl j) (L j) (k j)
          (A j) ā 0 E).prod i i') (c' - c) =
      ((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) : ℝ) : ℂ) *
      (∏ j, cexp ((inner ℝ (δ j) (linkRead 1 (s j) fun b ↦
        coboundary e' 0 ā ⟨φ b.site, b.dirs⟩) : ℝ) * I)) *
      Φ c' * U i i' * gaugeAverage e' r 0 (slabCharge spin i')
        (fun x ↦ cfibreDensity e' r 1 H (-x)) (c' - c) := by
  intro φ s k H U Φ
  let C : ℂ := ((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) : ℝ) : ℂ)
  let z : ℂ := ∏ j, cexp ((inner ℝ (δ j) (linkRead 1 (s j) fun b ↦
    coboundary e' 0 ā ⟨φ b.site, b.dirs⟩) : ℝ) * I)
  let M' := fun j ↦ fockWeight (fun m : J j × Fin 2 × spin ↦ I * (ev m.2.2 : ℂ)) *
    M j * fockWeight (fun m : J j × Fin 2 × spin ↦ -I * (ev m.2.2 : ℂ))
  have hφ (x : Fin n → ℤ) (j : Fin n) : φ (x + Pi.single j 1) = φ x + e' j := by
    simp only [φ, map_add, Fintype.linearCombination_apply_single, one_smul]
  have hgrade (j : α) : Matrix.toEuclideanCLM (𝕜 := ℂ) (M' j) ∈ gaugeGrading
      (fockGauge q (fun m : J j × Fin 2 × spin ↦ vertexEquiv (yJ j m.1)) modeCharge)
      (linkCoboundary 0 (s j)).toAddMonoidHom (δ j) :=
    Lp.diagonal_mul_mem_gaugeGrading
      (u := fun a A ↦ cexp (fockGaugePhase q
        (fun m : J j × Fin 2 × spin ↦ vertexEquiv (yJ j m.1)) modeCharge a A * I))
      (hM j) _ _
  have hphase (E : CubicalCell Y (Fin n) 1 → ℝ) :
      (∏ j, cexp ((inner ℝ (δ j) (linkRead 1 (s j) fun b ↦
        (A j + coboundary e' 0 ā + E) ⟨φ b.site, b.dirs⟩) : ℝ) * I)) =
      z * Φ (c + realShift e' r 1 E) :=
    prod_exp_inner_linkRead_eq_slicePhaseFun_sigma hr.ne' φ hφ hrq s δ hδ
      lo hi hs c A hA (coboundary e' 0 ā) E i
  have hH (E : CubicalCell Y (Fin n) 1 → ℝ) : H (-E) =
      Matrix.gaussianKernel ((1 / 2 : ℝ) • (1 : Matrix S' S' ℝ)) 0
        (fun σ ↦ E ⟨φ (s' σ).site, (s' σ).dirs⟩) *
      cexp ((∑ b, β b * E b : ℝ) * I) *
      ∏ j, Lp.regularizedDensity (t j) (Q j) (lam j) (a j) (δ j)
        (-linkRead 1 (s j) fun b ↦ E ⟨φ b.site, b.dirs⟩) := by
    simp only [H, Pi.neg_apply, neg_neg, mul_neg, Finset.sum_neg_distrib,
      Complex.ofReal_neg]
    rfl
  have hθ : slabModePhase spin (0 : CubicalCell Y (Fin n) 0 → AddCircle r) =
      (fun _ ↦ (1 : ℂ)) := by funext m; simp [slabModePhase]
  have hpoint (E : CubicalCell Y (Fin n) 1 → ℝ) :
      (Real.exp (-(∑ b, E b ^ 2) / 2) : ℂ) * cexp ((∑ b, β b * E b : ℝ) * I) *
        (l.map fun j ↦ insStepMatrix (r := r) e' spin ev (cl j) (L j) (k j)
          (A j) ā 0 E).prod i i' =
      (C * z) * (Φ (c + realShift e' r 1 E) * U i i' * H (-E)) := by
    have h := congrArg (fun N ↦ N i i')
      (exp_mul_list_prod_insStepMatrix_regularizedKernel (r := r) e' l hl ev cl L s' hg
        t Q lam a δ M A ā 0 β E)
    simp only [hθ, fockWeight_one, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul] at h
    change _ = (C * Matrix.gaussianKernel ((1 / 2 : ℝ) • 1) 0
      (fun σ ↦ E ⟨φ (s' σ).site, (s' σ).dirs⟩) *
      cexp ((∑ b, β b * E b : ℝ) * I) *
      ∏ j, cexp ((inner ℝ (δ j) (linkRead 1 (s j) fun b ↦
        (A j + coboundary e' 0 ā + E) ⟨φ b.site, b.dirs⟩) : ℝ) * I) *
        Lp.regularizedDensity (t j) (Q j) (lam j) (a j) (δ j)
          (-linkRead 1 (s j) fun b ↦ E ⟨φ b.site, b.dirs⟩)) * U i i' at h
    rw [Finset.prod_mul_distrib, hphase] at h
    rw [hH]
    exact h.trans (by ring)
  have hcf (x : Configuration e' r 1) : cfibreDensity e' r 1 (fun E ↦
      (Real.exp (-(∑ b, E b ^ 2) / 2) : ℂ) * cexp ((∑ b, β b * E b : ℝ) * I) *
        (l.map fun j ↦ insStepMatrix (r := r) e' spin ev (cl j) (L j) (k j)
          (A j) ā 0 E).prod i i') x =
      (C * z) * (Φ (c + x) * U i i' * cfibreDensity e' r 1 H (-x)) := by
    refine (congrArg (fun f : (CubicalCell Y (Fin n) 1 → ℝ) → ℂ ↦
      cfibreDensity e' r 1 f x) (funext hpoint)).trans ?_
    rw [cfibreDensity_const_mul hr.ne']
    have hf : (fun E ↦ Φ (c + realShift e' r 1 E) * U i i' * H (-E)) =
        (fun E ↦ Φ (c + realShift e' r 1 E) * (U i i' * H (-E))) := by
      funext E
      ring
    rw [hf]
    have hp := congrFun (cfibreDensity_mul_realShift e' r 1 (fun x ↦ Φ (c + x))
      (fun E ↦ U i i' * H (-E))) x
    rw [hp, cfibreDensity_const_mul hr.ne', ← cfibreDensity_neg hr.ne']
    ring
  refine (congrArg (fun f : Configuration e' r 1 → ℂ ↦
    gaugeAverage e' r 0 (slabCharge spin i) f (c' - c)) (funext hcf)).trans ?_
  have hconst : gaugeAverage e' r 0 (slabCharge spin i)
      (fun x ↦ (C * z) * (Φ (c + x) * U i i' * cfibreDensity e' r 1 H (-x))) (c' - c) =
      (C * z) * gaugeAverage e' r 0 (slabCharge spin i)
        (fun x ↦ Φ (c + x) * U i i' * cfibreDensity e' r 1 H (-x)) (c' - c) := by
    unfold gaugeAverage
    conv_rhs => rw [mul_left_comm (C * z)]
    congr 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with a
    ring
  refine hconst.trans ?_
  have hΦ (x : Configuration e' r 1) :
      (l.map fun j ↦ slicePhaseFun e' (Finset (SlabIndex spin n Y ×ₗ Fin 2))
        φ (s j) (δ j) (x, i)).prod = Φ x := by
    dsimp only [Φ]
    rw [slicePhaseFun_sigma]
    simpa only [Finset.prod_map_toList] using
      (hl.map fun j ↦ slicePhaseFun e' (Finset (SlabIndex spin n Y ×ₗ Fin 2))
        φ (s j) (δ j) (x, i)).prod_eq
  have hga := gaugeAverage_list_prod_slicePhase_fockLocalisation e' hr hrq l cl yJ hcl
    L δ hδ M' hgrade (fun x ↦ cfibreDensity e' r 1 H (-x)) c c' i i'
  change gaugeAverage e' r 0 (slabCharge spin i)
    (fun x ↦ (l.map fun j ↦ slicePhaseFun e'
      (Finset (SlabIndex spin n Y ×ₗ Fin 2)) φ (s j) (δ j) (c + x, i)).prod *
        U i i' * cfibreDensity e' r 1 H (-x)) (c' - c) =
    (l.map fun j ↦ slicePhaseFun e' (Finset (SlabIndex spin n Y ×ₗ Fin 2))
      φ (s j) (δ j) (c', i)).prod * U i i' *
        gaugeAverage e' r 0 (slabCharge spin i')
          (fun x ↦ cfibreDensity e' r 1 H (-x)) (c' - c) at hga
  simp only [hΦ] at hga
  exact (congrArg (fun w : ℂ ↦ (C * z) * w) hga).trans (by ring)

/-- The once-periodised full transfer kernel of regularised local factors, with independent
local lifts, arbitrary electric character, both magnetic weights and source spin conversion.
This is a kernel identity; the printed trace corollaries remain owed in C10-MT. -/
theorem transferKernel_sliceInsIntegrand_list_prod_regularizedKernel
    {n : ℕ} {Y spin α : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    [Fintype spin] [Fintype α] {J S : α → Type*}
    [∀ j, Fintype (J j)] [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    [∀ j, LinearOrder (J j × Fin 2 × spin)] {S' : Type*} [Fintype S'] [DecidableEq S']
    {r q : ℝ} [Fact (0 < r)] (e' : Fin n → Y) (hrq : r * q = 2 * Real.pi)
    (l : List α) (hl : l.Perm Finset.univ.toList)
    {ev : spin → ℝ} (hev : ∀ σ, |ev σ| ≤ 1) (cl : ∀ j, J j ↪ SlabLabel n Y)
    (yJ : ∀ j, J j → Fin n → ℤ)
    (hcl : ∀ j x, (cl j x).1 = Fintype.linearCombination ℤ e' (yJ j x))
    (L : ∀ j, S j → (Fin n → ℤ) × Fin n)
    (s' : S' → CubicalCell (Fin n → ℤ) (Fin n) 1)
    (hg : Function.Bijective (Sum.elim
      (fun σ : Sigma S ↦ (linkEquiv
        (Fintype.linearCombination ℤ e' (L σ.1 σ.2).1, (L σ.1 σ.2).2) :
          CubicalCell Y (Fin n) 1))
      fun σ ↦ ⟨Fintype.linearCombination ℤ e' (s' σ).site, (s' σ).dirs⟩))
    (t : α → ℝ) (ht : ∀ j, 0 < t j)
    (Q : ∀ j, Matrix (S j) (S j) ℝ) (hQ : ∀ j, (Q j).PosSemidef) (lam : ∀ j, S j → ℂ)
    (a : α → ℂ) (δ : ∀ j, EuclideanSpace ℝ (S j))
    (hδ : ∀ j, HasIntegerCharge 0 q (fun σ ↦ linkEquiv (L j σ)) (δ j))
    (M : ∀ j, Matrix (Finset (J j × Fin 2 × spin)) (Finset (J j × Fin 2 × spin)) ℂ)
    (hM : ∀ j, Matrix.toEuclideanCLM (𝕜 := ℂ) (M j) ∈ gaugeGrading
      (fockGauge q (fun m : J j × Fin 2 × spin ↦ vertexEquiv (yJ j m.1)) modeCharge)
      (linkCoboundary 0 fun σ ↦ linkEquiv (L j σ)).toAddMonoidHom (δ j))
    (lo hi : α → Fin n → ℤ)
    (hs : ∀ j σ, linkEquiv (L j σ) ∈ boxCells coordFrame (lo j) (hi j) 1)
    (Ā : α → Configuration e' r 1 → CubicalCell Y (Fin n) 1 → ℝ)
    (η : Configuration e' r 1)
    (hĀ : ∀ j c, IsLiftOn (Fintype.linearCombination ℤ e') (c + η)
      (boxCells coordFrame (lo j) (hi j) 1) (boxCells coordFrame (lo j) (hi j) 2)
      (fun b ↦ Ā j c ⟨Fintype.linearCombination ℤ e' b.site, b.dirs⟩))
    (bph : CubicalCell Y (Fin n) 0 → AddCircle r) (β : CubicalCell Y (Fin n) 1 → ℝ)
    {Kout : Type*}
    (N : Configuration e' r 1 → Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Kout ℂ)
    (b b' : CubicalCell Y (Fin n) 2 → ℝ)
    (p : (Configuration e' r 1 × Kout) × (Configuration e' r 1 × Kout)) :
    let φ := Fintype.linearCombination ℤ e'
    let s := fun j (σ : S j) ↦ linkEquiv (L j σ)
    let k := fun j (x y : S j → ℝ) ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      (Lp.regularizedKernel (t j) (Q j) (lam j) (a j) (δ j)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (M j)) (WithLp.toLp 2 x) (WithLp.toLp 2 y))
    let H := fun E : CubicalCell Y (Fin n) 1 → ℝ ↦
      Matrix.gaussianKernel ((1 / 2 : ℝ) • (1 : Matrix S' S' ℝ)) 0
        (fun σ ↦ -E ⟨φ (s' σ).site, (s' σ).dirs⟩) *
      cexp (-((∑ b, β b * E b : ℝ) : ℂ) * I) *
      ∏ j, Lp.regularizedDensity (t j) (Q j) (lam j) (a j) (δ j)
        (linkRead 1 (s j) fun b ↦ E ⟨φ b.site, b.dirs⟩)
    let U := (l.map fun j ↦ fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2)
      (revLinkModeEmb (cl j)) (fockWeight (fun m : J j × Fin 2 × spin ↦ I * (ev m.2.2 : ℂ)) *
        M j * fockWeight (fun m : J j × Fin 2 × spin ↦ -I * (ev m.2.2 : ℂ)))).prod
    let h := fun (p : Configuration e' r 1 × (CubicalCell Y (Fin n) 0 → ℝ))
      (i i' : Finset (SlabIndex spin n Y ×ₗ Fin 2)) (E : CubicalCell Y (Fin n) 1 → ℝ) ↦
      (Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) * cexp ((∑ σ, β σ * E σ : ℝ) * I) *
        ((l.map fun j ↦ insStepMatrix (r := r) e' spin ev (cl j) (L j) (k j)
          (Ā j p.1) (fun v ↦ (AddCircle.equivIco r 0 ((p.2 v : AddCircle r) + bph v) : ℝ))
          0 E).prod * fockWeight (slabModePhase spin fun v ↦ (p.2 v : AddCircle r))) i i'
    transferKernel (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
      (sliceInsIntegrand e' r N b b' fun x ξ x' ↦ Matrix.of fun i i' ↦
        cfibreDensity e' r 1 (h (x, ξ) i i')
          (x' - x - realShift e' r 1 (coboundary e' 0 ξ))) p =
      sliceInsIntegrand e' r N b b' (fun c _ c' ↦ Matrix.of fun i i' ↦
        ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) *
          ((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) : ℝ) : ℂ) *
          (∏ j, cexp ((inner ℝ (δ j) (linkRead 1 (s j) fun b ↦
            coboundary e' 0 (fun v ↦ (AddCircle.equivIco r 0 (bph v) : ℝ))
              ⟨φ b.site, b.dirs⟩) : ℝ) * I)) *
          slicePhaseFun e' (Finset (SlabIndex spin n Y ×ₗ Fin 2)) φ
            (fun σ : Sigma S ↦ s σ.1 σ.2) (WithLp.toLp 2 fun σ : Sigma S ↦ δ σ.1 σ.2)
            (c' + η, i) * U i i' *
          gaugeAverage e' r 0 (slabCharge spin i')
            (fun z ↦ cfibreDensity e' r 1 H (-z)) (c' - c))
        p.2.1 0 p.1.1 p.1.2 p.2.2 := by
  let : DecidableEq α := Classical.decEq α
  intro φ s k H U h
  have hr : 0 < r := Fact.out
  have hL (j : α) : Function.Injective fun σ ↦
      (linkEquiv (φ (L j σ).1, (L j σ).2) : CubicalCell Y (Fin n) 1) := by
    intro x y hxy
    have hσ := Sum.inl_injective (hg.injective (a₁ := Sum.inl ⟨j, x⟩)
      (a₂ := Sum.inl ⟨j, y⟩) hxy)
    exact eq_of_heq (Sigma.mk.inj_iff.mp hσ).2
  have hd : l.Pairwise fun i j ↦ ∀ σ τ,
      (linkEquiv (φ (L i σ).1, (L i σ).2) : CubicalCell Y (Fin n) 1) ≠
        linkEquiv (φ (L j τ).1, (L j τ).2) := by
    refine (hl.nodup_iff.mpr (Finset.nodup_toList _)).pairwise_of_forall_ne ?_
    intro i _ j _ hij σ τ heq
    exact hij (congrArg Sigma.fst (Sum.inl_injective
      (hg.injective (a₁ := Sum.inl ⟨i, σ⟩) (a₂ := Sum.inl ⟨j, τ⟩) heq)))
  have hkm (j : α) (i i') :
      Measurable (Function.uncurry fun x y ↦ k j x y i i') := by
    have he := (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (n := Finset (J j × Fin 2 × spin))).symm.toAlgEquiv.toLinearMap
        |>.continuous_of_finiteDimensional
    have hxy : Continuous fun p : (S j → ℝ) × (S j → ℝ) ↦
        (WithLp.toLp 2 p.1, WithLp.toLp 2 p.2) := by fun_prop
    exact ((continuous_apply i').comp ((continuous_apply i).comp
      (he.comp ((Lp.continuous_regularizedKernel (t j) (Q j) (lam j) (a j) (δ j)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (M j))).comp hxy)))).measurable
  choose C ε hε hb using fun j ↦
    Lp.exists_norm_regularizedKernel_entry_le (ht j) (hQ j) (lam j) (a j) (δ j) (M j)
  let ε₀ := Finset.univ.inf' Finset.univ_nonempty (fun j : Option α ↦ j.elim 1 ε)
  have hε₀ : 0 < ε₀ := by
    rw [Finset.lt_inf'_iff]
    intro j _
    cases j with
    | none => exact zero_lt_one
    | some j => exact hε j
  have hεle (j : α) : ε₀ ≤ ε j :=
    Finset.inf'_le (fun j : Option α ↦ j.elim 1 ε) (Finset.mem_univ (some j))
  have hkb (j : α) (x y : S j → ℝ) (i i') : ‖k j x y i i'‖ ≤
      max (C j) 0 * Real.exp (-(ε₀ * ∑ σ, (x σ - y σ) ^ 2)) := by
    refine (hb j (WithLp.toLp 2 x) (WithLp.toLp 2 y) i i').trans ?_
    refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (le_max_right _ _)
    exact neg_le_neg (mul_le_mul_of_nonneg_right (hεle j)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hcov (j : α) (x y : S j → ℝ) (a₀ : (Fin n → ℤ) → ℝ) :
      k j (x + linkGradient (L j) a₀) (y + linkGradient (L j) a₀) *
        fockWeight (modePhase q (siteEval (yJ j)) a₀) =
      fockWeight (modePhase q (siteEval (yJ j)) a₀) * k j x y :=
    regularizedKernel_linkGradient_mul_fockWeight_modePhase (hM j)
      (t j) (Q j) (lam j) (a j) (WithLp.toLp 2 x) (WithLp.toLp 2 y) a₀
  refine (transferKernel_sliceInsIntegrand_list_prod e' hev l cl L hL hd hkm
    hε₀ hkb Ā bph β b b' yJ hrq hcl hcov p).trans ?_
  apply congrArg (fun Ψ ↦ sliceInsIntegrand e' r N b b' Ψ p.2.1 0 p.1.1 p.1.2 p.2.2)
  funext c ξ c'
  ext i i'
  have hphase := gaugeAverage_cfibreDensity_list_prod_insStepMatrix_regularizedKernel
    e' hr hrq l hl ev cl yJ hcl L s' hg t Q lam a δ hδ M hM lo hi hs
      (c + η) (c' + η) (fun j ↦ Ā j c) (fun j ↦ hĀ j c)
        (fun v ↦ (AddCircle.equivIco r 0 (bph v) : ℝ)) β i i'
  simp only [add_sub_add_right_eq_sub] at hphase
  simpa only [φ, s, k, H, U, Matrix.of_apply, mul_assoc] using
    congrArg (fun z : ℂ ↦ ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) * z) hphase

end AbelianGauge
