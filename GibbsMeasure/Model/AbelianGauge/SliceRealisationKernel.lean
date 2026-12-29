/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylGaussianPresentation
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CutLocalization.Diagonal
public import GibbsMeasure.Model.AbelianGauge.SliceLocalNorm
public import GibbsMeasure.Model.AbelianGauge.SliceInsertionTrace

/-!
# Kernels of heat-regularised slice realisations

The all-link density of a heat-regularised local Weyl operator, composed with heat on the
complementary links, has Gaussian decay. Its bounded fibre density gives the explicit integral
kernel of the translation integral and gauge projection acting on L² of the slice quotient.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain Complex
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace AbelianGauge

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
  {e : ι → X} {r : ℝ} {k : ℕ} {S S' : Type*} [Fintype S] [Fintype S']
  [DecidableEq S] [DecidableEq S']
  {φ : (ι → ℤ) → X} {s : S → CubicalCell (ι → ℤ) ι k}
  {s' : S' → CubicalCell (ι → ℤ) ι k}

/-- The density on all potentials obtained from the regularised density on `s` and the heat
kernel on `s'`, with their Fourier characters. The partition of the links is used by the
kernel and decay theorems, rather than stored in this density. -/
def sliceRegularizedDensity (φ : (ι → ℤ) → X) (s : S → CubicalCell (ι → ℤ) ι k)
    (s' : S' → CubicalCell (ι → ℤ) ι k) (t : ℝ) (Q : Matrix S S ℝ) (lam : S → ℂ) (a : ℂ)
    (δ ξ : EuclideanSpace ℝ S) (t' : ℝ) (ξ' : EuclideanSpace ℝ S')
    (A : CubicalCell X ι k → ℝ) : ℂ :=
  Lp.regularizedDensity t Q lam a δ (linkRead k s fun b ↦ A ⟨φ b.site, b.dirs⟩) *
    ((Real.fourierChar ⟪linkRead k s fun b ↦ A ⟨φ b.site, b.dirs⟩, ξ⟫ : Circle) : ℂ) *
    (Matrix.gaussianKernel (t' • 1) 0
        (-(linkRead k s' fun b ↦ A ⟨φ b.site, b.dirs⟩)).ofLp *
      ((Real.fourierChar ⟪linkRead k s' fun b ↦ A ⟨φ b.site, b.dirs⟩, ξ'⟫ : Circle) : ℂ))

omit [Fintype X] [Fintype ι] [AddCommGroup X] [LinearOrder ι] in
/-- The all-link regularised density is measurable. -/
theorem measurable_sliceRegularizedDensity
    (t : ℝ) (Q : Matrix S S ℝ) (lam : S → ℂ) (a : ℂ) (δ ξ : EuclideanSpace ℝ S)
    (t' : ℝ) (ξ' : EuclideanSpace ℝ S') :
    Measurable (sliceRegularizedDensity φ s s' t Q lam a δ ξ t' ξ') := by
  have hs : Measurable fun A : CubicalCell X ι k → ℝ ↦
      linkRead k s fun b ↦ A ⟨φ b.site, b.dirs⟩ :=
    (MeasurableEquiv.toLp 2 (S → ℝ)).measurable.comp
      (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)
  have hs' : Measurable fun A : CubicalCell X ι k → ℝ ↦
      linkRead k s' fun b ↦ A ⟨φ b.site, b.dirs⟩ :=
    (MeasurableEquiv.toLp 2 (S' → ℝ)).measurable.comp
      (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)
  have hκ : Continuous (Lp.regularizedDensity t Q lam a δ) :=
    continuous_const.mul ((EuclideanSpace.continuous_gaussianKernel _ _).comp
      continuous_neg)
  have hξ : Measurable fun v : EuclideanSpace ℝ S ↦
      ((Real.fourierChar ⟪v, ξ⟫ : Circle) : ℂ) := by fun_prop
  have hξ' : Measurable fun v : EuclideanSpace ℝ S' ↦
      ((Real.fourierChar ⟪v, ξ'⟫ : Circle) : ℂ) := by fun_prop
  exact (hκ.measurable.comp hs |>.mul (hξ.comp hs)).mul
    (((EuclideanSpace.continuous_gaussianKernel _ _).measurable.comp hs'.neg).mul
      (hξ'.comp hs'))

omit [AddCommGroup X] [LinearOrder ι] in
/-- Strict heat regularisation on both parts of a partition gives Gaussian decay in every
potential, including the complementary links. -/
theorem exists_norm_sliceRegularizedDensity_le
    (hg : Function.Bijective (Sum.elim (fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι k))
      fun σ' ↦ ⟨φ (s' σ').site, (s' σ').dirs⟩))
    {t : ℝ} (ht : 0 < t) {Q : Matrix S S ℝ} (hQ : Q.PosSemidef)
    (lam : S → ℂ) (a : ℂ) (δ ξ : EuclideanSpace ℝ S) {t' : ℝ} (ht' : 0 < t')
    (ξ' : EuclideanSpace ℝ S') :
    ∃ C ε : ℝ, 0 < ε ∧ ∀ A,
      ‖sliceRegularizedDensity φ s s' t Q lam a δ ξ t' ξ' A‖ ≤
        C * Real.exp (-(ε * ∑ b, A b ^ 2)) := by
  obtain ⟨C, ε, hε, hC⟩ := Lp.exists_norm_regularizedDensity_le ht hQ lam a δ
  obtain ⟨D, hD⟩ := Matrix.norm_gaussianKernel_le (Matrix.PosDef.one.smul ht')
    (0 : S' → ℂ)
  let η : ℝ := 1 / (8 * (1 + ∑ i, ∑ j, |(t' • (1 : Matrix S' S' ℝ)) i j|))
  have hη : 0 < η := by dsimp [η]; positivity
  have hD' (v : EuclideanSpace ℝ S') :
      ‖Matrix.gaussianKernel (t' • 1) 0 (-v).ofLp‖ ≤
        max D 0 * Real.exp (-(η * ∑ i, v i ^ 2)) := by
    refine (hD (-v).ofLp).trans ?_
    have hv : (-v).ofLp ⬝ᵥ (-v).ofLp = ∑ i, v i ^ 2 := by
      simp only [dotProduct, WithLp.ofLp_neg, Pi.neg_apply, neg_mul_neg, sq]
    rw [hv]
    have he : -(∑ i, v i ^ 2) /
        (8 * (1 + ∑ i, ∑ j, |(t' • (1 : Matrix S' S' ℝ)) i j|)) =
          -(η * ∑ i, v i ^ 2) := by dsimp [η]; ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  refine ⟨max C 0 * max D 0, min ε η, lt_min hε hη, fun A ↦ ?_⟩
  simp only [sliceRegularizedDensity, norm_mul, Circle.norm_coe, mul_one]
  have hC' := (hC (linkRead k s fun b ↦ A ⟨φ b.site, b.dirs⟩)).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le)
  refine (mul_le_mul hC' (hD' _) (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, ← Real.exp_add]
  gcongr
  have hs0 : 0 ≤ ∑ σ, linkRead k s (fun b ↦ A ⟨φ b.site, b.dirs⟩) σ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs'0 : 0 ≤ ∑ σ, linkRead k s' (fun b ↦ A ⟨φ b.site, b.dirs⟩) σ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← sum_sq_linkRead_add_sum_sq_linkRead hg A, mul_add]
  rw [← neg_add]
  exact neg_le_neg (add_le_add
    (mul_le_mul_of_nonneg_right (min_le_left ε η) hs0)
    (mul_le_mul_of_nonneg_right (min_le_right ε η) hs'0))

/-- Gaussian domination gives a uniform finite bound for the fibre density and integrability
of the all-link density on the covering space. -/
theorem exists_fibreDensity_norm_sliceRegularizedDensity_le (hr : 0 < r)
    (hg : Function.Bijective (Sum.elim (fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι k))
      fun σ' ↦ ⟨φ (s' σ').site, (s' σ').dirs⟩))
    {t : ℝ} (ht : 0 < t) {Q : Matrix S S ℝ} (hQ : Q.PosSemidef)
    (lam : S → ℂ) (a : ℂ) (δ ξ : EuclideanSpace ℝ S) {t' : ℝ} (ht' : 0 < t')
    (ξ' : EuclideanSpace ℝ S') :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧
      (∀ c, fibreDensity e r k
        (fun A ↦ ‖sliceRegularizedDensity φ s s' t Q lam a δ ξ t' ξ' A‖ₑ) c ≤ M) ∧
      ∫⁻ A, ‖sliceRegularizedDensity φ s s' t Q lam a δ ξ t' ξ' A‖ₑ ≠ ∞ := by
  obtain ⟨C, ε, hε, hC⟩ := exists_norm_sliceRegularizedDensity_le hg ht hQ lam a δ ξ ht' ξ'
  obtain ⟨M, hM, hfd, hint⟩ := exists_fibreDensity_ofReal_mul_exp_neg_mul_le (e := e) hr C hε
  have hle (c) := fibreDensity_mono (e := e) hr.ne'
    (fun A ↦ ENNReal.ofReal_le_ofReal (hC A)) c
  simp only [ofReal_norm] at hle
  refine ⟨M, hM, fun c ↦ (hle c).trans (hfd c), ?_⟩
  rw [← lintegral_fibreDensity hr
    (measurable_sliceRegularizedDensity t Q lam a δ ξ t' ξ').enorm]
  exact ne_top_of_le_ne_top hint (lintegral_mono hle)

section GaussianPresentation

variable {Λ' : Type*} [LinearOrder Λ'] [Fintype Λ']
  {s : S → CubicalCell (ι → ℤ) ι (k + 1)}

omit [Fintype ι] [DecidableEq S] in
open BoundedContinuousFunction in
/-- Every local algebra element has the matrix Gaussian presentation used in the kernel
calculation, retaining its coefficient gauge grades and deriving their integer charges. -/
theorem exists_sum_weyl_mul_gaussian_hasIntegerCharge {q : ℝ}
    {site : Λ' → CubicalCell (ι → ℤ) ι k} {c : Λ' → ℤ}
    {x : Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s) :
    ∃ (n : ℕ) (δ : Fin n → EuclideanSpace ℝ S) (Q : Fin n → Matrix S S ℝ)
      (lam : Fin n → S → ℂ) (a : Fin n → ℂ)
      (Υ : Fin n → Matrix (Finset Λ') (Finset Λ') ℂ)
      (u : Fin n → EuclideanSpace ℝ S →ᵇ
        (EuclideanSpace ℂ (Finset Λ') →L[ℂ] EuclideanSpace ℂ (Finset Λ'))),
      (∀ j, (Q j).PosSemidef) ∧ (∀ j, HasIntegerCharge k q s (δ j)) ∧
      (∀ j, Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ j) ∈
        gaugeGrading (fockGauge q site c) (linkCoboundary k s).toAddMonoidHom (δ j)) ∧
      (∀ j ξ, u j ξ = (a j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ j)) ∧
      x = ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j) := by
  obtain ⟨n, δ, Q, lam, a, Υ, u, hQ, hΥ, h0, hu, hx⟩ :=
    Lp.exists_eq_sum_weyl_mul_gaussian hx
  refine ⟨n, δ, Q, lam, a,
    fun j ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Υ j), u, hQ, ?_, ?_, ?_, hx⟩
  · intro j
    by_cases h : Υ j = 0
    · rw [h0 j h]
      exact hasIntegerCharge_of_forall_eq_mul_intCast (n := 0) s fun _ ↦ by simp
    · exact hasIntegerCharge_of_mem_gaugeGrading q site c (hΥ j) h
  · simpa only [StarAlgEquiv.apply_symm_apply] using hΥ
  · simpa only [StarAlgEquiv.apply_symm_apply] using hu

end GaussianPresentation

section Realisation

variable {K Λ' : Type*} [LinearOrder K] [Fintype K] [MeasurableSpace (Finset K)]
  [MeasurableSingletonClass (Finset K)] [LinearOrder Λ'] [Fintype Λ']
  {s : S → CubicalCell (ι → ℤ) ι (k + 1)} (emb : Λ' ↪ K)

open BoundedContinuousFunction in
/-- The quotient kernel of the translated heat sandwich and complementary heat. The density
hypotheses of the translation-kernel theorem follow from strict heat regularisation. This is
the analytic kernel calculation used in [LP1, eq:diag-mixed-trace]; the gauge-volume factor is
restored by scalar multiplication. -/
theorem hasL2Kernel_sliceRealisation_conj_heat_mul_mul_heat (hr : 0 < r)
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
    (β : EuclideanSpace ℝ S) {t' : ℝ} (ht' : 0 < t') (β' : EuclideanSpace ℝ S')
    (ζ : Finset K → CubicalCell X ι k → ℤ) :
    HasL2Kernel
      (((sliceRealisation e K hr φ s emb q (Lp.weyl (EuclideanSpace ℂ (Finset Λ')) β *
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
        (sliceElectric e (Finset K) hr (linkExtension φ s')) (-(2 * Real.pi)⁻¹ • β')) ∘L
        sliceGaugeProjection e r k (Finset K) hr ζ)
      fun p ↦ ∑ j, slicePhaseFun e (Finset K) φ s (δ j) p.1 *
        fockLocalisation K emb (Υ j) p.1.2 p.2.2 *
        gaugeAverage e r k (ζ p.2.2) (fun x ↦ cfibreDensity e r (k + 1)
          (sliceRegularizedDensity φ s s' t (Q j) (lam j) (a j) (δ j)
            (-(2 * Real.pi)⁻¹ • β) t' (-(2 * Real.pi)⁻¹ • β')) (-x)) (p.1.1 - p.2.1) := by
  classical
  choose C hC hfd hint using fun j ↦
    exists_fibreDensity_norm_sliceRegularizedDensity_le (e := e) hr hg ht (hQ j)
      (lam j) (a j) (δ j) (-(2 * Real.pi)⁻¹ • β) ht' (-(2 * Real.pi)⁻¹ • β')
  have hsum : ∑ j, C j ≠ ∞ := ENNReal.sum_ne_top.2 fun j _ ↦ hC j
  have hfd' (j : J) (c) : fibreDensity e r (k + 1)
      (fun A ↦ ‖sliceRegularizedDensity φ s s' t (Q j) (lam j) (a j) (δ j)
        (-(2 * Real.pi)⁻¹ • β) t' (-(2 * Real.pi)⁻¹ • β') A‖ₑ) c ≤ ∑ j, C j :=
    (hfd j c).trans (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ j))
  refine HasL2Kernel.congr_op
    (congrArg (· ∘L sliceGaugeProjection e r k (Finset K) hr ζ)
      (sliceRealisation_conj_heat_mul_mul_heat_comp_twistedOp emb hr hφ hg hrq ht hQ
        lam a δ Υ hu hδ hx β ht' β').symm) ?_
  exact hasL2Kernel_sum_slicePhase_fibreMatrix_weakIntegral_sliceGaugeProjection hr δ
    (fun j ↦ fockLocalisation K emb (Υ j)) ζ
    (fun j ↦ measurable_sliceRegularizedDensity _ _ _ _ _ _ _ _) hint hsum hfd'

open BoundedContinuousFunction in
/-- The explicit quotient kernel with the gauge-volume factor `r^v` of
[LP1, eq:diag-mixed-trace], `v` the number of gauge parameters. The heat parameters remain
arbitrary; the source uses `t = 1/8`, `t' = 1/2`. -/
theorem hasL2Kernel_gaugeVolume_smul_sliceRealisation_conj_heat_mul_mul_heat (hr : 0 < r)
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
    (β : EuclideanSpace ℝ S) {t' : ℝ} (ht' : 0 < t') (β' : EuclideanSpace ℝ S')
    (ζ : Finset K → CubicalCell X ι k → ℤ) :
    HasL2Kernel (((r ^ Fintype.card (CubicalCell X ι k) : ℝ) : ℂ) •
      (((sliceRealisation e K hr φ s emb q (Lp.weyl (EuclideanSpace ℂ (Finset Λ')) β *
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
        (sliceElectric e (Finset K) hr (linkExtension φ s')) (-(2 * Real.pi)⁻¹ • β')) ∘L
        sliceGaugeProjection e r k (Finset K) hr ζ))
      fun p ↦ ((r ^ Fintype.card (CubicalCell X ι k) : ℝ) : ℂ) *
        (∑ j, slicePhaseFun e (Finset K) φ s (δ j) p.1 *
        fockLocalisation K emb (Υ j) p.1.2 p.2.2 *
        gaugeAverage e r k (ζ p.2.2) (fun x ↦ cfibreDensity e r (k + 1)
          (sliceRegularizedDensity φ s s' t (Q j) (lam j) (a j) (δ j)
            (-(2 * Real.pi)⁻¹ • β) t' (-(2 * Real.pi)⁻¹ • β')) (-x)) (p.1.1 - p.2.1)) := by
  have hK := hasL2Kernel_sliceRealisation_conj_heat_mul_mul_heat emb hr hφ hg hrq ht hQ
    lam a δ Υ hu hδ hx β ht' β' ζ
  have hmul := hK.mul_left (M :=
    ((r ^ Fintype.card (CubicalCell X ι k) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _)
    (m := fun _ ↦ ((r ^ Fintype.card (CubicalCell X ι k) : ℝ) : ℂ))
    (fun f ↦ by
      filter_upwards [Lp.coeFn_smul
        ((r ^ Fintype.card (CubicalCell X ι k) : ℝ) : ℂ) f] with x hx
      simpa only [_root_.smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply,
        smul_eq_mul] using hx)
  simpa only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp] using hmul

open scoped Classical in
open BoundedContinuousFunction in
/-- The explicit quotient kernel for every local Weyl algebra element, at the heat times
`1/8` and `1/2` of [LP1, eq:diag-mixed-trace]. The Gaussian presentation and complementary
links are constructed. Both the operator and its kernel carry the gauge volume `r^v`.
The identification with the insertion transfer operator is the separate K4(c) calculation. -/
theorem exists_hasL2Kernel_sliceRealisation (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i) (hφs : Function.Surjective φ)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1)))
    {q : ℝ} (hrq : r * q = 2 * Real.pi) {site : Λ' → CubicalCell (ι → ℤ) ι k} {c : Λ' → ℤ}
    {x : Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ')) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s) (β : CubicalCell X ι (k + 1) → ℝ)
    (ζ : Finset K → CubicalCell X ι k → ℤ) :
    let SCompl := {b : CubicalCell X ι (k + 1) // b ∉ Set.range fun σ ↦
      (⟨φ (s σ).site, (s σ).dirs⟩ : CubicalCell X ι (k + 1))}
    let sCompl : SCompl → CubicalCell (ι → ℤ) ι (k + 1) :=
      fun b ↦ ⟨Function.surjInv hφs b.1.site, b.1.dirs⟩
    let βS := linkRead (k + 1) s fun b ↦ β ⟨φ b.site, b.dirs⟩
    let βCompl := linkRead (k + 1) sCompl fun b ↦ β ⟨φ b.site, b.dirs⟩
    let R := sliceRealisation e K hr φ s emb q
      (Lp.weyl (EuclideanSpace ℂ (Finset Λ')) βS *
        Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ'))
          (Lp.heatSymbol (V := EuclideanSpace ℝ S) (EuclideanSpace ℂ (Finset Λ'))
            (1 / 8) (by norm_num)) * Lp.weyl (EuclideanSpace ℂ (Finset Λ')) (-βS))
    ∃ (n : ℕ) (δ : Fin n → EuclideanSpace ℝ S) (Q : Fin n → Matrix S S ℝ)
      (lam : Fin n → S → ℂ) (a : Fin n → ℂ)
      (Υ : Fin n → Matrix (Finset Λ') (Finset Λ') ℂ),
      (∀ j, (Q j).PosSemidef) ∧ (∀ j, HasIntegerCharge k q s (δ j)) ∧
      (∃ u : Fin n → EuclideanSpace ℝ S →ᵇ
          (EuclideanSpace ℂ (Finset Λ') →L[ℂ] EuclideanSpace ℂ (Finset Λ')),
        (∀ j ξ, u j ξ = (a j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) •
          Matrix.toEuclideanCLM (𝕜 := ℂ) (Υ j)) ∧
        x = ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j)) ∧
      HasL2Kernel (((r ^ Fintype.card (CubicalCell X ι k) : ℝ) : ℂ) •
        (((R * sliceRealisation e K hr φ s emb q
            (Lp.weyl (EuclideanSpace ℂ (Finset Λ')) βS * x *
              Lp.weyl (EuclideanSpace ℂ (Finset Λ')) (-βS)) * R) ∘L
          Lp.twistedOp volume (fun v : EuclideanSpace ℝ SCompl ↦
            Matrix.gaussianKernel ((1 / 2 : ℝ) • 1) 0 (-v).ofLp)
            (sliceElectric e (Finset K) hr (linkExtension φ sCompl))
              (-(2 * Real.pi)⁻¹ • βCompl)) ∘L
          sliceGaugeProjection e r k (Finset K) hr ζ))
        fun p ↦ ((r ^ Fintype.card (CubicalCell X ι k) : ℝ) : ℂ) *
          (∑ j, slicePhaseFun e (Finset K) φ s (δ j) p.1 *
            fockLocalisation K emb (Υ j) p.1.2 p.2.2 *
            gaugeAverage e r k (ζ p.2.2) (fun z ↦ cfibreDensity e r (k + 1)
              (sliceRegularizedDensity φ s sCompl (1 / 8) (Q j) (lam j) (a j) (δ j)
                (-(2 * Real.pi)⁻¹ • βS) (1 / 2) (-(2 * Real.pi)⁻¹ • βCompl)) (-z))
                  (p.1.1 - p.2.1)) := by
  classical
  obtain ⟨n, δ, Q, lam, a, Υ, u, hQ, hδ, _, hu, hrep⟩ :=
    exists_sum_weyl_mul_gaussian_hasIntegerCharge hx
  refine ⟨n, δ, Q, lam, a, Υ, hQ, hδ, ⟨u, hu, hrep⟩, ?_⟩
  subst x
  exact hasL2Kernel_gaugeVolume_smul_sliceRealisation_conj_heat_mul_mul_heat emb hr hφ
    (bijective_sum_elim_linkCompl hφs hs) hrq (by norm_num) hQ lam a δ Υ hu hδ hx
    (linkRead (k + 1) s fun b ↦ β ⟨φ b.site, b.dirs⟩) (by norm_num) _ ζ

end Realisation

section SlabEncoding

open AffineSignedPerm ExteriorAlgebra Matrix

variable {Y spin J : Type*} [Fintype Y] [Fintype spin] [Fintype J]
  [LinearOrder (J × Fin 2 × spin)] {n : ℕ}

/-- The insertion slab and the slice realisation use the same localisation of the Fock
matrix. The change of crossing orientation is the existing embedding `revLinkModeEmb` and
the local diagonal factors; all remaining phases form the global Fock weight. -/
theorem linkInsMatrix_eq_fockLocalisation_mul_fockWeight (ev : spin → ℝ)
    (cl : J ↪ SlabLabel n Y)
    (A : Matrix (Finset (J × Fin 2 × spin)) (Finset (J × Fin 2 × spin)) ℂ)
    (θ : SlabIndex spin n Y ×ₗ Fin 2 → ℂ) :
    linkInsMatrix ev cl A θ =
      fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2) (revLinkModeEmb cl)
        (fockWeight (fun m ↦ I * (ev m.2.2 : ℂ)) * A *
          fockWeight (fun m ↦ -I * (ev m.2.2 : ℂ))) * fockWeight θ := by
  classical
  let emb : J × Fin 2 × spin ↪ SlabIndex spin n Y ×ₗ Fin 2 := revLinkModeEmb cl
  let d : SlabIndex spin n Y ×ₗ Fin 2 → ℂ :=
    fun m ↦ I * (ev (slabLabel (ofLex m).1).2 : ℂ)
  let d' : SlabIndex spin n Y ×ₗ Fin 2 → ℂ :=
    fun m ↦ -I * (ev (slabLabel (ofLex m).1).2 : ℂ)
  have hd (m) : d (emb m) = I * (ev m.2.2 : ℂ) := by
    simp only [d, emb, revLinkModeEmb, Function.Embedding.coeFn_mk,
      ofLex_toLex, Equiv.apply_symm_apply]
  have hd' (m) : d' (emb m) = -I * (ev m.2.2 : ℂ) := by
    simp only [d', emb, revLinkModeEmb, Function.Embedding.coeFn_mk,
      ofLex_toLex, Equiv.apply_symm_apply]
  have key := fockTensor_fockMap_diagonal emb A d d' θ
  unfold linkInsMatrix fockLocalisation
  simpa only [hd, hd'] using key

omit [Fintype J] [LinearOrder (J × Fin 2 × spin)] in
open scoped Classical in
/-- The occupation charge of the relabelled crossing modes is the sum of their original
local charges at the same vertices. The reversal in `revLinkModeEmb` supplies the sign. -/
theorem slabCharge_map_revLinkModeEmb (cl : J ↪ SlabLabel n Y)
    (a : Finset (J × Fin 2 × spin)) (v : CubicalCell Y (Fin n) 0) :
    slabCharge spin (a.map (revLinkModeEmb cl)) v =
      ∑ m ∈ a, if CubicalCell.vertexEquiv (cl m.1).1 = v then
        ExteriorAlgebra.modeCharge m else 0 := by
  classical
  simp only [slabCharge, Finset.sum_map, revLinkModeEmb, Function.Embedding.coeFn_mk, ofLex_toLex,
    Equiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  obtain ⟨j, g, σ⟩ := m
  fin_cases g <;> rfl

end SlabEncoding

end AbelianGauge
