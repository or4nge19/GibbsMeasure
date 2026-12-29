/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceHeatKernel
public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylConvolution

/-!
# Operators of once-periodised local slice products

Strict heat regularisation on the local blocks and their complement bounds the full
covering density before periodisation. This supplies the analytic hypotheses of the
projected kernel calculation. For one tuple of regularized terms, the actual transfer
operator is the ordered local phase/matrix/electric product, complementary heat and one
gauge projection between both magnetic weights. The twisted slice heat splits into two
quarter-time factors. `SliceHeatFiniteSum` assembles the local normal forms. The printed
mixed trace and variance trace remain owed in C10-MT.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm Complex
open scoped RealInnerProductSpace ENNReal

universe u

namespace AbelianGauge

/-- The literal local density product, complementary heat and real electric character
have a finite uniformly bounded fibre density and an integrable norm. The bounds follow
from strict regularisation, including when there are no local blocks. -/
theorem exists_fibreDensity_norm_gaussian_mul_prod_regularizedDensity_le
    {X ι α : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [Fintype α] {S : α → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {S' : Type*} [Fintype S'] [DecidableEq S'] {e : ι → X} {r : ℝ} {k : ℕ}
    (hr : 0 < r) (φ : (ι → ℤ) → X)
    (s : ∀ j, S j → CubicalCell (ι → ℤ) ι k)
    (s' : S' → CubicalCell (ι → ℤ) ι k)
    (hg : Function.Bijective (Sum.elim
      (fun σ : Sigma S ↦ (⟨φ (s σ.1 σ.2).site, (s σ.1 σ.2).dirs⟩ : CubicalCell X ι k))
      fun σ ↦ ⟨φ (s' σ).site, (s' σ).dirs⟩))
    (t : α → ℝ) (ht : ∀ j, 0 < t j)
    (Q : ∀ j, Matrix (S j) (S j) ℝ) (hQ : ∀ j, (Q j).PosSemidef)
    (lam : ∀ j, S j → ℂ) (a : α → ℂ) (δ : ∀ j, EuclideanSpace ℝ (S j))
    {t' : ℝ} (ht' : 0 < t') (β : CubicalCell X ι k → ℝ) :
    let H := fun E : CubicalCell X ι k → ℝ ↦
      Matrix.gaussianKernel (t' • (1 : Matrix S' S' ℝ)) 0
        (fun σ ↦ -E ⟨φ (s' σ).site, (s' σ).dirs⟩) *
      cexp (-((∑ b, β b * E b : ℝ) : ℂ) * I) *
      ∏ j, Lp.regularizedDensity (t j) (Q j) (lam j) (a j) (δ j)
        (linkRead k (s j) fun b ↦ E ⟨φ b.site, b.dirs⟩)
    Measurable H ∧ ∃ M : ℝ≥0∞, M ≠ ∞ ∧
      (∀ c, fibreDensity e r k (fun E ↦ ‖H E‖ₑ) c ≤ M) ∧ ∫⁻ E, ‖H E‖ₑ ≠ ∞ := by
  intro H
  have hH : Measurable H := by
    have hs (j : α) : Measurable fun E : CubicalCell X ι k → ℝ ↦
        linkRead k (s j) fun b ↦ E ⟨φ b.site, b.dirs⟩ :=
      (MeasurableEquiv.toLp 2 (S j → ℝ)).measurable.comp
        (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)
    have hs' : Measurable fun E : CubicalCell X ι k → ℝ ↦
        WithLp.toLp 2 fun σ ↦ -E ⟨φ (s' σ).site, (s' σ).dirs⟩ := by fun_prop
    have hκ (j : α) : Continuous (Lp.regularizedDensity (t j) (Q j) (lam j) (a j) (δ j)) :=
      continuous_const.mul ((EuclideanSpace.continuous_gaussianKernel _ _).comp continuous_neg)
    exact (((EuclideanSpace.continuous_gaussianKernel _ _).measurable.comp hs').mul
      (by fun_prop)).mul (Finset.measurable_prod _ fun j _ ↦ (hκ j).measurable.comp (hs j))
  refine ⟨hH, ?_⟩
  choose C ε hε hb using fun j ↦
    Lp.exists_norm_regularizedDensity_le (ht j) (hQ j) (lam j) (a j) (δ j)
  obtain ⟨D, hD⟩ := Matrix.norm_gaussianKernel_le (Matrix.PosDef.one.smul ht') (0 : S' → ℂ)
  let η : ℝ := 1 / (8 * (1 + ∑ i, ∑ j, |(t' • (1 : Matrix S' S' ℝ)) i j|))
  have hη : 0 < η := by dsimp [η]; positivity
  let ε₀ := Finset.univ.inf' Finset.univ_nonempty (fun j : Option α ↦ j.elim η ε)
  have hε₀ : 0 < ε₀ := by
    rw [Finset.lt_inf'_iff]
    intro j _
    cases j with
    | none => exact hη
    | some j => exact hε j
  have hεle (j : α) : ε₀ ≤ ε j :=
    Finset.inf'_le (fun j : Option α ↦ j.elim η ε) (Finset.mem_univ (some j))
  have hηle : ε₀ ≤ η :=
    Finset.inf'_le (fun j : Option α ↦ j.elim η ε) (Finset.mem_univ none)
  have hkb (j : α) (u : EuclideanSpace ℝ (S j)) :
      ‖Lp.regularizedDensity (t j) (Q j) (lam j) (a j) (δ j) u‖ ≤
        max (C j) 0 * Real.exp (-(ε₀ * ∑ σ, u σ ^ 2)) := by
    refine (hb j u).trans (mul_le_mul (le_max_left _ _)
      (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (le_max_right _ _))
    exact neg_le_neg (mul_le_mul_of_nonneg_right (hεle j)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hDb (v : EuclideanSpace ℝ S') :
      ‖Matrix.gaussianKernel (t' • 1) 0 (-v).ofLp‖ ≤
        max D 0 * Real.exp (-(ε₀ * ∑ σ, v σ ^ 2)) := by
    refine (hD (-v).ofLp).trans ?_
    have hv : (-v).ofLp ⬝ᵥ (-v).ofLp = ∑ σ, v σ ^ 2 := by
      simp only [dotProduct, WithLp.ofLp_neg, Pi.neg_apply, neg_mul_neg, sq]
    rw [hv]
    have he : -(∑ σ, v σ ^ 2) /
        (8 * (1 + ∑ i, ∑ j, |(t' • (1 : Matrix S' S' ℝ)) i j|)) =
          -(η * ∑ σ, v σ ^ 2) := by dsimp [η]; ring
    rw [he]
    exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hηle
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))))
      (Real.exp_pos _).le (le_max_right _ _)
  have hbound (E : CubicalCell X ι k → ℝ) : ‖H E‖ ≤
      (max D 0 * ∏ j, max (C j) 0) * Real.exp (-(ε₀ * ∑ b, E b ^ 2)) := by
    have hp := Finset.prod_le_prod₀
      (fun j (_ : j ∈ Finset.univ) ↦ norm_nonneg
        (Lp.regularizedDensity (t j) (Q j) (lam j) (a j) (δ j)
          (linkRead k (s j) fun b ↦ E ⟨φ b.site, b.dirs⟩)))
      (fun j _ ↦ hkb j (linkRead k (s j) fun b ↦ E ⟨φ b.site, b.dirs⟩))
    have hn : ‖cexp (-((∑ b, β b * E b : ℝ) : ℂ) * I)‖ = 1 := by
      rw [← ofReal_neg, norm_exp_ofReal_mul_I]
    simp only [H, norm_mul, norm_prod, hn, mul_one]
    refine (mul_le_mul (hDb (linkRead k s' fun b ↦ E ⟨φ b.site, b.dirs⟩)) hp
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)).trans_eq ?_
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib,
      ← Finset.mul_sum, mul_mul_mul_comm, ← Real.exp_add, ← neg_add, ← mul_add]
    congr 4
    have hsum := sum_sq_linkRead_add_sum_sq_linkRead hg E
    rw [Fintype.sum_sigma] at hsum
    exact (add_comm _ _).trans hsum
  obtain ⟨M, hM, hfd, hint⟩ := exists_fibreDensity_ofReal_mul_exp_neg_mul_le
    (e := e) hr (max D 0 * ∏ j, max (C j) 0) hε₀
  have hle (c) := fibreDensity_mono (e := e) hr.ne'
    (fun E ↦ ENNReal.ofReal_le_ofReal (hbound E)) c
  simp only [ofReal_norm] at hle
  refine ⟨M, hM, fun c ↦ (hle c).trans (hfd c), ?_⟩
  rw [← lintegral_fibreDensity hr hH.enorm]
  exact ne_top_of_le_ne_top hint (lintegral_mono hle)

/-- One regularized tuple has its actual square-integrable whole transfer kernel.
The density is periodised once. Its projected weak integral retains the ordered spin
coefficients, temporal phase, full-slab Gaussian normalisation and both magnetic weights.
No measurability of the local lifts is assumed: the quotient kernel supplies it after
periodisation. The full finite normal forms are assembled in
`transferOp_sliceInsIntegrand_list_prod_sum_regularizedKernel` (C10-MT). -/
theorem hasL2Kernel_sliceInsIntegrand_list_prod_regularizedKernel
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
    (Ā : α → Configuration e' r (0 + 1) → CubicalCell Y (Fin n) 1 → ℝ)
    (η : Configuration e' r (0 + 1))
    (hĀ : ∀ j c, IsLiftOn (Fintype.linearCombination ℤ e') (c + η)
      (boxCells coordFrame (lo j) (hi j) 1) (boxCells coordFrame (lo j) (hi j) 2)
      (fun b ↦ Ā j c ⟨Fintype.linearCombination ℤ e' b.site, b.dirs⟩))
    (bph : CubicalCell Y (Fin n) 0 → AddCircle r) (β : CubicalCell Y (Fin n) 1 → ℝ)
    {Kout : Type*} [Fintype Kout] [MeasurableSpace Kout] [MeasurableSingletonClass Kout]
    [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    (N : Configuration e' r (0 + 1) → Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Kout ℂ)
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {CN : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ CN)
    (b b' : CubicalCell Y (Fin n) 2 → ℝ) :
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
    let z : ℂ :=
      ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) *
      ((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) : ℝ) : ℂ) *
      ∏ j, cexp ((inner ℝ (δ j) (linkRead 1 (s j) fun b ↦
        coboundary e' 0 (fun v ↦ (AddCircle.equivIco r 0 (bph v) : ℝ))
          ⟨φ b.site, b.dirs⟩) : ℝ) * I)
    MemLp (transferKernel (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
      (sliceInsIntegrand e' r N b b' fun x ξ x' ↦ Matrix.of fun i i' ↦
        cfibreDensity e' r 1 (h (x, ξ) i i')
          (x' - x - realShift e' r 1 (coboundary e' 0 ξ)))) 2
      ((sliceMeasure e' r (0 + 1) Kout).prod (sliceMeasure e' r (0 + 1) Kout)) ∧
      HasL2Kernel
        (sliceInsertionSandwich (k := 0) Fact.out b b' hN hNC η
        (sliceInsertionW (k := 0) Fact.out φ (fun σ : Sigma S ↦ s σ.1 σ.2)
          (WithLp.toLp 2 fun σ : Sigma S ↦ δ σ.1 σ.2) (z • U) H (slabCharge spin)))
        (transferKernel (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
      (sliceInsIntegrand e' r N b b' fun x ξ x' ↦ Matrix.of fun i i' ↦
        cfibreDensity e' r 1 (h (x, ξ) i i')
          (x' - x - realShift e' r 1 (coboundary e' 0 ξ)))) := by
  let : DecidableEq α := Classical.decEq α
  intro φ s k H U h z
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
  obtain ⟨hH, D, hD, hfd, hint⟩ :=
    exists_fibreDensity_norm_gaussian_mul_prod_regularizedDensity_le
      (e := e') (k := 0 + 1) hr φ s s' hg t ht Q hQ lam a δ one_half_pos β
  have hW := hasL2Kernel_sliceInsertionW (e := e') (k := 0) (φ := φ)
    (s := fun σ : Sigma S ↦ s σ.1 σ.2) hr
    (WithLp.toLp 2 fun σ : Sigma S ↦ δ σ.1 σ.2) (z • U) (slabCharge spin) hH hint hD hfd
  have := sigmaFinite_volume_configuration (e := e') (k := 0 + 1) hr
  have := measurableAdd₂_configuration (e := e') (k := 0 + 1) hr
  have := measurableNeg_configuration (e := e') (k := 0 + 1) hr
  have := isAddLeftInvariant_volume (e := e') (k := 0 + 1) hr
  have := isNegInvariant_volume (e := e') (k := 0 + 1) hr
  have hrow (p : Configuration e' r (0 + 1) × Finset (SlabIndex spin n Y ×ₗ Fin 2)) :
      MemLp (fun q : Configuration e' r (0 + 1) × Finset (SlabIndex spin n Y ×ₗ Fin 2) ↦
        slicePhaseFun e' (Finset (SlabIndex spin n Y ×ₗ Fin 2)) φ
          (fun σ : Sigma S ↦ s σ.1 σ.2) (WithLp.toLp 2 fun σ : Sigma S ↦ δ σ.1 σ.2)
          (p.1 + η, p.2) * (z • U) p.2 q.2 *
        gaugeAverage e' r 0 (slabCharge spin q.2) (fun x ↦ cfibreDensity e' r 1 H (-x))
          ((p.1 + η) - (q.1 + η))) 2
            (sliceMeasure e' r (0 + 1) (Finset (SlabIndex spin n Y ×ₗ Fin 2))) := by
    simp only [add_sub_add_right_eq_sub]
    refine memLp_prod_count_iff.mpr fun i ↦ ?_
    simpa only [Function.comp_apply] using
      ((memLp_gaugeAverage_cfibreDensity (e := e') (k := 0) hr (slabCharge spin i)
        hH hint hD hfd).comp_measurePreserving
          (Measure.measurePreserving_sub_left
            (volume : Measure (Configuration e' r (0 + 1))) p.1)).const_mul
        (slicePhaseFun e' (Finset (SlabIndex spin n Y ×ₗ Fin 2)) φ
          (fun σ : Sigma S ↦ s σ.1 σ.2) (WithLp.toLp 2 fun σ : Sigma S ↦ δ σ.1 σ.2)
          (p.1 + η, p.2) * (z • U) p.2 i)
  let K := fun p : (Configuration e' r (0 + 1) × Kout) ×
      (Configuration e' r (0 + 1) × Kout) ↦
    ∑ i, ∑ i', star (magneticWeight e' r 0 b' N p.1.1 i p.1.2) *
      (slicePhaseFun e' (Finset (SlabIndex spin n Y ×ₗ Fin 2)) φ
        (fun σ : Sigma S ↦ s σ.1 σ.2) (WithLp.toLp 2 fun σ : Sigma S ↦ δ σ.1 σ.2)
        (p.1.1 + η, i) * (z • U) i i' *
      gaugeAverage e' r 0 (slabCharge spin i') (fun x ↦ cfibreDensity e' r 1 H (-x))
        (p.1.1 - p.2.1)) * magneticWeight e' r 0 b N p.2.1 i' p.2.2
  have hband : HasL2Kernel (sliceInsertionSandwich (k := 0) hr b b' hN hNC η
      (sliceInsertionW (k := 0) hr φ (fun σ : Sigma S ↦ s σ.1 σ.2)
        (WithLp.toLp 2 fun σ : Sigma S ↦ δ σ.1 σ.2) (z • U) H (slabCharge spin))) K := by
    simpa only [add_sub_add_right_eq_sub] using
      hasL2Kernel_sliceInsertionSandwich (k := 0) hr b b' hN hNC η hW hrow
  have hker : transferKernel
      (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
      (sliceInsIntegrand e' r N b b' fun x ξ x' ↦ Matrix.of fun i i' ↦
        cfibreDensity e' r 1 (h (x, ξ) i i')
          (x' - x - realShift e' r 1 (coboundary e' 0 ξ))) = K := by
    funext p
    rw [transferKernel_sliceInsIntegrand_list_prod_regularizedKernel e' hrq l hl hev
      cl yJ hcl L s' hg t ht Q hQ lam a δ hδ M hM lo hi hs Ā η hĀ bph β N b b' p]
    simp only [K, sliceInsIntegrand, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
    simp only [z, Matrix.smul_apply, smul_eq_mul]
    ring
  have hK : Measurable K := by
    have hw (b₀) (i) : Measurable fun p : Configuration e' r (0 + 1) × Kout ↦
        magneticWeight e' r 0 b₀ N p.1 i p.2 :=
      measurable_from_prod_countable_left fun j ↦ measurable_magneticWeight b₀ hN i j
    have hgauge (i) := measurable_gaugeAverage (e := e') (k := 0) hr (slabCharge spin i)
      ((measurable_cfibreDensity hr.ne' hH fun c ↦ ne_top_of_le_ne_top hD (hfd c)).comp
        measurable_neg)
    have hphase := measurable_slicePhaseFun (e := e')
      (I := Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr.ne' φ
      (fun σ : Sigma S ↦ s σ.1 σ.2) (WithLp.toLp 2 fun σ : Sigma S ↦ δ σ.1 σ.2)
    refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun i' _ ↦ ?_
    exact ((Complex.continuous_conj.measurable.comp ((hw b' i).comp measurable_fst)).mul
      (((hphase.comp (by fun_prop)).mul_const _).mul
        ((hgauge i').comp ((measurable_sub_configuration hr.ne').comp
          ((measurable_fst.comp measurable_fst).prodMk
            (measurable_fst.comp measurable_snd)))))).mul ((hw b i').comp measurable_snd)
  obtain ⟨D₀, -, hη₀, hbound⟩ :=
    exists_norm_exp_mul_list_prod_insStepMatrix_apply_le e' hev l cl L hL hd hε₀ hkb β
  have hdom p i i' E : ‖h p i i' E‖ ≤
      D₀ * Real.exp (-(min ε₀ (1 / 2) * ∑ σ, E σ ^ 2)) :=
    hbound (fun j ↦ Ā j p.1)
      (fun _ v ↦ (AddCircle.equivIco r 0 ((p.2 v : AddCircle r) + bph v) : ℝ))
      (fun v ↦ (p.2 v : AddCircle r)) E i i'
  have h2 := lintegral_transferAbsKernel_sliceInsIntegrand_cfibreDensity_sq_ne_top
    hr hNC b b' (h := h) hη₀ hdom
  have hmem : MemLp (transferKernel
      (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
      (sliceInsIntegrand e' r N b b' fun x ξ x' ↦ Matrix.of fun i i' ↦
        cfibreDensity e' r 1 (h (x, ξ) i i')
          (x' - x - realShift e' r 1 (coboundary e' 0 ξ)))) 2
      ((sliceMeasure e' r (0 + 1) Kout).prod (sliceMeasure e' r (0 + 1) Kout)) :=
    L2Kernel.memLp_two_of_lintegral_ne_top
    (hK.aestronglyMeasurable.congr (ae_of_all _ fun p ↦ (congrFun hker p).symm))
    (ne_top_of_le_ne_top h2 (lintegral_mono fun p ↦
      pow_le_pow_left₀ (zero_le) (enorm_transferKernel_le _ p) 2))
  exact ⟨hmem, HasL2Kernel.congr_kernel hker.symm hband⟩

/-- One tuple of regularized local Gaussian terms gives the actual whole transfer operator.
The density is periodised once. Its projected weak integral retains the ordered spin
coefficients, temporal phase, full-slab Gaussian normalisation and both magnetic weights.
No measurability of the local lifts is assumed: the quotient kernel supplies it after
periodisation. The full finite normal forms are assembled in
`transferOp_sliceInsIntegrand_list_prod_sum_regularizedKernel` (C10-MT). -/
theorem transferOp_sliceInsIntegrand_list_prod_regularizedKernel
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
    (Ā : α → Configuration e' r (0 + 1) → CubicalCell Y (Fin n) 1 → ℝ)
    (η : Configuration e' r (0 + 1))
    (hĀ : ∀ j c, IsLiftOn (Fintype.linearCombination ℤ e') (c + η)
      (boxCells coordFrame (lo j) (hi j) 1) (boxCells coordFrame (lo j) (hi j) 2)
      (fun b ↦ Ā j c ⟨Fintype.linearCombination ℤ e' b.site, b.dirs⟩))
    (bph : CubicalCell Y (Fin n) 0 → AddCircle r) (β : CubicalCell Y (Fin n) 1 → ℝ)
    {Kout : Type*} [Fintype Kout] [MeasurableSpace Kout] [MeasurableSingletonClass Kout]
    [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    (N : Configuration e' r (0 + 1) → Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Kout ℂ)
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {CN : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ CN)
    (b b' : CubicalCell Y (Fin n) 2 → ℝ) :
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
    let z : ℂ :=
      ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) *
      ((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) : ℝ) : ℂ) *
      ∏ j, cexp ((inner ℝ (δ j) (linkRead 1 (s j) fun b ↦
        coboundary e' 0 (fun v ↦ (AddCircle.equivIco r 0 (bph v) : ℝ))
          ⟨φ b.site, b.dirs⟩) : ℝ) * I)
    transferOp (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
      (volume : Measure (Configuration e' r (0 + 1)))
      (sliceInsIntegrand e' r N b b' fun x ξ x' ↦ Matrix.of fun i i' ↦
        cfibreDensity e' r 1 (h (x, ξ) i i')
          (x' - x - realShift e' r 1 (coboundary e' 0 ξ))) =
      sliceInsertionSandwich (k := 0) Fact.out b b' hN hNC η
        (sliceInsertionW (k := 0) Fact.out φ (fun σ : Sigma S ↦ s σ.1 σ.2)
          (WithLp.toLp 2 fun σ : Sigma S ↦ δ σ.1 σ.2) (z • U) H (slabCharge spin)) := by
  intro φ s k H U h z
  have hker := hasL2Kernel_sliceInsIntegrand_list_prod_regularizedKernel
    e' hrq l hl hev cl yJ hcl L s' hg t ht Q hQ lam a δ hδ M hM
    lo hi hs Ā η hĀ bph β N hN hNC b b'
  exact (hasL2Kernel_transferOp_of_memLp
    (ζ := (volume : Measure (Configuration e' r (0 + 1)))) hker.1).unique hker.2

/-- Finite disjoint electric blocks and their complement share one covering density. -/
theorem list_prod_twistedOp_linkExtension_comp_eq_weakIntegral
    {X ι I α : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Finite I] [Fintype α]
    {e : ι → X} {r : ℝ} {k : ℕ} {S : α → Type u} [∀ i, Fintype (S i)]
    {S' : Type u} [Fintype S'] (hr : 0 < r) (φ : (ι → ℤ) → X)
    (l : List α) (hl : l.Perm Finset.univ.toList)
    (s : ∀ i, S i → CubicalCell (ι → ℤ) ι k)
    (s' : S' → CubicalCell (ι → ℤ) ι k)
    (hg : Function.Bijective (Sum.elim
      (fun σ : Sigma S ↦ (⟨φ (s σ.1 σ.2).site, (s σ.1 σ.2).dirs⟩ : CubicalCell X ι k))
      fun σ ↦ ⟨φ (s' σ).site, (s' σ).dirs⟩))
    (κ : ∀ i, EuclideanSpace ℝ (S i) → ℂ) (hκ : ∀ i, Integrable (κ i))
    (κ' : EuclideanSpace ℝ S' → ℂ) (hκ' : Integrable κ')
    (β : CubicalCell X ι k → ℝ) :
    let H := fun A : CubicalCell X ι k → ℝ ↦
      κ' (linkRead k s' fun b ↦ A ⟨φ b.site, b.dirs⟩) *
      cexp (-((∑ b, β b * A b : ℝ) : ℂ) * Complex.I) *
      ∏ i, κ i (linkRead k (s i) fun b ↦ A ⟨φ b.site, b.dirs⟩)
    (l.map fun i ↦ Lp.twistedOp volume (κ i)
      (sliceElectric e I hr (linkExtension φ (s i)))
      (-(2 * Real.pi)⁻¹ • linkRead k (s i) fun b ↦ β ⟨φ b.site, b.dirs⟩)).prod ∘L
      Lp.twistedOp volume κ' (sliceElectric e I hr (linkExtension φ s'))
        (-(2 * Real.pi)⁻¹ • linkRead k s' fun b ↦ β ⟨φ b.site, b.dirs⟩) =
      ContinuousLinearMap.weakIntegral volume (fun A ↦ H A •
        (sliceTranslation I hr (realShift e r k A) : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
          Lp ℂ 2 (sliceMeasure e r k I))) := by
  classical
  intro H
  let D : α ⊕ Unit → Type u := Sum.elim S (fun _ ↦ S')
  let : ∀ i, Fintype (D i) := Sum.rec (fun j ↦ (inferInstance : Fintype (S j)))
    (fun _ ↦ (inferInstance : Fintype S'))
  let d : ∀ i, D i → CubicalCell (ι → ℤ) ι k := Sum.rec s (fun _ ↦ s')
  let f : ∀ i, EuclideanSpace ℝ (D i) → ℂ := Sum.rec κ (fun _ ↦ κ')
  let m : List (α ⊕ Unit) := l.map Sum.inl ++ [Sum.inr ()]
  have hnd : m.Nodup := by
    refine List.nodup_append'.mpr ⟨?_, by simp, ?_⟩
    · exact (hl.nodup_iff.mpr (Finset.nodup_toList _)).map Sum.inl_injective
    · simp
  have hsurj : Function.Surjective m.get := List.get_surjective_iff.mpr (by
    intro i
    cases i with
    | inl i => simp [m, hl.mem_iff]
    | inr i => cases i; simp [m])
  let E : Fin m.length ≃ α ⊕ Unit :=
    Equiv.ofBijective m.get ⟨hnd.injective_get, hsurj⟩
  have hd : Function.Bijective fun σ : Sigma D ↦
      (⟨φ (d σ.1 σ.2).site, (d σ.1 σ.2).dirs⟩ : CubicalCell X ι k) := by
    constructor
    · rintro ⟨i, x⟩ ⟨j, y⟩ h
      cases i with
      | inl i =>
        cases j with
        | inl j =>
          have he := Sum.inl_injective (hg.injective (a₁ := Sum.inl ⟨i, x⟩)
            (a₂ := Sum.inl ⟨j, y⟩) h)
          exact congrArg (fun z : Sigma S ↦ (⟨Sum.inl z.1, z.2⟩ : Sigma D)) he
        | inr j => exact (Sum.inl_ne_inr (hg.injective
            (a₁ := Sum.inl ⟨i, x⟩) (a₂ := Sum.inr y) h)).elim
      | inr i =>
        cases j with
        | inl j => exact (Sum.inr_ne_inl (hg.injective
            (a₁ := Sum.inr x) (a₂ := Sum.inl ⟨j, y⟩) h)).elim
        | inr j =>
          cases i; cases j
          exact congrArg (fun z : S' ↦ (⟨Sum.inr (), z⟩ : Sigma D))
            (Sum.inr_injective (hg.injective (a₁ := Sum.inr x) (a₂ := Sum.inr y) h))
    · intro b
      obtain ⟨z, hz⟩ := hg.surjective b
      cases z with
      | inl z => exact ⟨⟨Sum.inl z.1, z.2⟩, hz⟩
      | inr z => exact ⟨⟨Sum.inr (), z⟩, hz⟩
  have hgE : Function.Bijective fun σ : Sigma (fun i ↦ D (E i)) ↦
      (⟨φ (d (E σ.1) σ.2).site, (d (E σ.1) σ.2).dirs⟩ : CubicalCell X ι k) :=
    hd.comp (Equiv.sigmaCongrLeft E).bijective
  have hf (i : α ⊕ Unit) : Integrable (f i) := by
    cases i with
    | inl i => exact hκ i
    | inr i => exact hκ'
  let T := fun i : α ⊕ Unit ↦ Lp.twistedOp volume (f i)
    (sliceElectric e I hr (linkExtension φ (d i)))
      (-(2 * Real.pi)⁻¹ • linkRead k (d i) fun b ↦ β ⟨φ b.site, b.dirs⟩)
  have hp := ofFn_prod_twistedOp_linkExtension_eq_weakIntegral
    (e := e) (I := I) (k := k) (N := m.length) (S := fun i ↦ D (E i)) hr φ
    (fun i ↦ d (E i)) hgE (fun i ↦ f (E i)) (fun i ↦ hf (E i))
    (fun i ↦ -(2 * Real.pi)⁻¹ • linkRead k (d (E i)) fun b ↦ β ⟨φ b.site, b.dirs⟩)
  have hlist : (List.ofFn fun i ↦ T (E i)) = m.map T := by
    exact List.ofFn_getElem_eq_map m T
  change (List.ofFn fun i ↦ T (E i)).prod = _ at hp
  rw [hlist] at hp
  simp only [m, List.map_append, List.map_map, List.map_cons, List.map_nil,
    List.prod_append, List.prod_cons, List.prod_nil, mul_one] at hp
  refine hp.trans ?_
  congr 1
  funext A
  apply congrArg (fun z : ℂ ↦ z •
    (sliceTranslation I hr (realShift e r k A) : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r k I)))
  refine (E.prod_comp (fun i : α ⊕ Unit ↦
    f i (linkRead k (d i) fun b ↦ A ⟨φ b.site, b.dirs⟩) *
      ((Real.fourierChar (inner ℝ (linkRead k (d i) fun b ↦ A ⟨φ b.site, b.dirs⟩)
        (-(2 * Real.pi)⁻¹ • linkRead k (d i) fun b ↦
          β ⟨φ b.site, b.dirs⟩)) : Circle) : ℂ))).trans ?_
  have hc (i : α ⊕ Unit) :
      ((Real.fourierChar (inner ℝ (linkRead k (d i) fun b ↦ A ⟨φ b.site, b.dirs⟩)
        (-(2 * Real.pi)⁻¹ • linkRead k (d i) fun b ↦ β ⟨φ b.site, b.dirs⟩)) : Circle) : ℂ) =
      cexp (-((∑ σ, β ⟨φ (d i σ).site, (d i σ).dirs⟩ *
        A ⟨φ (d i σ).site, (d i σ).dirs⟩ : ℝ) : ℂ) * Complex.I) := by
    have hs : inner ℝ (linkRead k (d i) fun b ↦ β ⟨φ b.site, b.dirs⟩)
        (linkRead k (d i) fun b ↦ A ⟨φ b.site, b.dirs⟩) =
          ∑ σ, β ⟨φ (d i σ).site, (d i σ).dirs⟩ *
            A ⟨φ (d i σ).site, (d i σ).dirs⟩ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      change (∑ σ, A ⟨φ (d i σ).site, (d i σ).dirs⟩ *
        β ⟨φ (d i σ).site, (d i σ).dirs⟩) = _
      simp only [mul_comm]
    have hchar := Lp.fourierChar_neg_inv_twoPi
      (linkRead k (d i) fun b ↦ β ⟨φ b.site, b.dirs⟩)
      (linkRead k (d i) fun b ↦ A ⟨φ b.site, b.dirs⟩)
    rw [inner_neg_right, ofReal_neg, hs] at hchar
    rw [real_inner_comm]
    simpa only [smul_neg, neg_smul] using hchar
  simp_rw [hc]
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.sum_mul,
    Finset.sum_neg_distrib, ← ofReal_sum]
  have hsum : (∑ i, ∑ σ, β ⟨φ (d i σ).site, (d i σ).dirs⟩ *
      A ⟨φ (d i σ).site, (d i σ).dirs⟩) = ∑ b, β b * A b := by
    exact (Fintype.sum_sigma (fun σ : Sigma D ↦
      β ⟨φ (d σ.1 σ.2).site, (d σ.1 σ.2).dirs⟩ *
        A ⟨φ (d σ.1 σ.2).site, (d σ.1 σ.2).dirs⟩)).symm.trans
          (hd.sum_comp (fun b ↦ β b * A b))
  rw [hsum, Fintype.prod_sum_type]
  simp only [D, f, d, Fintype.prod_unique, H]
  ac_rfl

/-- Ordered local phase/matrix/electric terms share one projected full-potential integral. -/
theorem sliceInsertionW_eq_list_prod_comp_twistedOp
    {X ι K α : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [LinearOrder K] [Fintype K] [MeasurableSpace (Finset K)]
    [MeasurableSingletonClass (Finset K)] [Fintype α]
    {e : ι → X} {r q : ℝ} {k : ℕ} {S : α → Type u} [∀ i, Fintype (S i)]
    {S' : Type u} [Fintype S'] (hr : 0 < r) (φ : (ι → ℤ) → X)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i) (hrq : r * q = 2 * Real.pi)
    (l : List α) (hl : l.Perm Finset.univ.toList)
    (s : ∀ i, S i → CubicalCell (ι → ℤ) ι (k + 1))
    (s' : S' → CubicalCell (ι → ℤ) ι (k + 1))
    (hg : Function.Bijective (Sum.elim
      (fun σ : Sigma S ↦ (⟨φ (s σ.1 σ.2).site, (s σ.1 σ.2).dirs⟩ :
        CubicalCell X ι (k + 1))) fun σ ↦ ⟨φ (s' σ).site, (s' σ).dirs⟩))
    (δ : ∀ i, EuclideanSpace ℝ (S i)) (hδ : ∀ i, HasIntegerCharge k q (s i) (δ i))
    (M : α → Matrix (Finset K) (Finset K) ℂ)
    (κ : ∀ i, EuclideanSpace ℝ (S i) → ℂ) (hκ : ∀ i, Integrable (κ i))
    (κ' : EuclideanSpace ℝ S' → ℂ) (hκ' : Integrable κ')
    (β : CubicalCell X ι (k + 1) → ℝ) (ζ : Finset K → CubicalCell X ι k → ℤ) :
    let H := fun A : CubicalCell X ι (k + 1) → ℝ ↦
      κ' (linkRead (k + 1) s' fun b ↦ A ⟨φ b.site, b.dirs⟩) *
      cexp (-((∑ b, β b * A b : ℝ) : ℂ) * I) *
      ∏ i, κ i (linkRead (k + 1) (s i) fun b ↦ A ⟨φ b.site, b.dirs⟩)
    let T := fun i ↦ Lp.twistedOp volume (κ i)
      (sliceElectric e (Finset K) hr (linkExtension φ (s i)))
      (-(2 * Real.pi)⁻¹ • linkRead (k + 1) (s i) fun b ↦ β ⟨φ b.site, b.dirs⟩)
    let T' := Lp.twistedOp volume κ' (sliceElectric e (Finset K) hr (linkExtension φ s'))
      (-(2 * Real.pi)⁻¹ • linkRead (k + 1) s' fun b ↦ β ⟨φ b.site, b.dirs⟩)
    sliceInsertionW hr φ (fun σ : Sigma S ↦ s σ.1 σ.2)
      (WithLp.toLp 2 fun σ : Sigma S ↦ δ σ.1 σ.2) (l.map M).prod H ζ =
      ((l.map fun i ↦ slicePhase e (Finset K) hr φ (s i) (δ i) *
        Lp.fibreMatrix (μ := (volume : Measure (Configuration e r (k + 1)))) (M i) *
        T i).prod ∘L T') ∘L sliceGaugeProjection e r k (Finset K) hr ζ := by
  intro H T T'
  have hd : l.Pairwise fun i j ↦ ∀ σ τ,
      (⟨φ (s i σ).site, (s i σ).dirs⟩ : CubicalCell X ι (k + 1)) ≠
        ⟨φ (s j τ).site, (s j τ).dirs⟩ := by
    refine (hl.nodup_iff.mpr (Finset.nodup_toList _)).pairwise_of_forall_ne ?_
    intro i _ j _ hij σ τ heq
    exact hij (congrArg Sigma.fst (Sum.inl_injective
      (hg.injective (a₁ := Sum.inl ⟨i, σ⟩) (a₂ := Sum.inl ⟨j, τ⟩) heq)))
  have hcollect := list_prod_slicePhase_fibreMatrix_twistedOp
    hr φ hφ hrq l s hd δ hδ M κ hκ
    (fun i ↦ -(2 * Real.pi)⁻¹ • linkRead (k + 1) (s i) fun b ↦ β ⟨φ b.site, b.dirs⟩)
  have hmatrix := list_prod_slicePhase_fibreMatrix (e := e) (K := K) hr φ s δ M l hl
  have hE := list_prod_twistedOp_linkExtension_comp_eq_weakIntegral
    (e := e) (I := Finset K) hr φ l hl s s' hg κ hκ κ' hκ' β
  symm
  change ((l.map fun i ↦ slicePhase e (Finset K) hr φ (s i) (δ i) *
    Lp.fibreMatrix (μ := (volume : Measure (Configuration e r (k + 1)))) (M i) * T i).prod *
      T') * sliceGaugeProjection e r k (Finset K) hr ζ = _
  let W := slicePhase e (Finset K) hr φ (fun σ : Sigma S ↦ s σ.1 σ.2)
    (WithLp.toLp 2 fun σ : Sigma S ↦ δ σ.1 σ.2)
  let F := Lp.fibreMatrix (E := ℂ)
    (μ := (volume : Measure (Configuration e r (k + 1)))) (l.map M).prod
  let P := sliceGaugeProjection e r k (Finset K) hr ζ
  refine (congrArg (fun A : Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K)) →L[ℂ]
    Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K)) ↦ (A * T') * P) hcollect).trans ?_
  refine (congrArg (fun A : Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K)) →L[ℂ]
    Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K)) ↦
      ((A * (l.map T).prod) * T') * P) hmatrix).trans ?_
  change (((W * F) * (l.map T).prod) * T') * P = _
  rw [mul_assoc _ _ T']
  exact congrArg (fun A : Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K)) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K)) ↦ ((W * F) * A) * P) hE

/-- For one tuple of regularized terms, the actual whole transfer operator is the
ordered local electric product followed by complementary heat and one gauge projection,
between both magnetic weights. The local finite normal-form sums remain owed in C10-MT. -/
theorem transferOp_sliceInsIntegrand_list_prod_regularizedKernel_eq_list_prod
    {n : ℕ} {Y spin α : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    [Fintype spin] [Fintype α] {J : α → Type*} {S : α → Type u}
    [∀ j, Fintype (J j)] [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    [∀ j, LinearOrder (J j × Fin 2 × spin)] {S' : Type u} [Fintype S'] [DecidableEq S']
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
    (Ā : α → Configuration e' r (0 + 1) → CubicalCell Y (Fin n) 1 → ℝ)
    (η : Configuration e' r (0 + 1))
    (hĀ : ∀ j c, IsLiftOn (Fintype.linearCombination ℤ e') (c + η)
      (boxCells coordFrame (lo j) (hi j) 1) (boxCells coordFrame (lo j) (hi j) 2)
      (fun b ↦ Ā j c ⟨Fintype.linearCombination ℤ e' b.site, b.dirs⟩))
    (bph : CubicalCell Y (Fin n) 0 → AddCircle r) (β : CubicalCell Y (Fin n) 1 → ℝ)
    {Kout : Type*} [Fintype Kout] [MeasurableSpace Kout] [MeasurableSingletonClass Kout]
    [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    (N : Configuration e' r (0 + 1) → Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Kout ℂ)
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {CN : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ CN)
    (b b' : CubicalCell Y (Fin n) 2 → ℝ) :
    let φ := Fintype.linearCombination ℤ e'
    let s := fun j (σ : S j) ↦ linkEquiv (L j σ)
    let k := fun j (x y : S j → ℝ) ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      (Lp.regularizedKernel (t j) (Q j) (lam j) (a j) (δ j)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (M j)) (WithLp.toLp 2 x) (WithLp.toLp 2 y))
    let F := fun j ↦ fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2)
      (revLinkModeEmb (cl j)) (fockWeight (fun m : J j × Fin 2 × spin ↦ I * (ev m.2.2 : ℂ)) *
        M j * fockWeight (fun m : J j × Fin 2 × spin ↦ -I * (ev m.2.2 : ℂ)))
    let h := fun (p : Configuration e' r 1 × (CubicalCell Y (Fin n) 0 → ℝ))
      (i i' : Finset (SlabIndex spin n Y ×ₗ Fin 2)) (E : CubicalCell Y (Fin n) 1 → ℝ) ↦
      (Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) * cexp ((∑ σ, β σ * E σ : ℝ) * I) *
        ((l.map fun j ↦ insStepMatrix (r := r) e' spin ev (cl j) (L j) (k j)
          (Ā j p.1) (fun v ↦ (AddCircle.equivIco r 0 ((p.2 v : AddCircle r) + bph v) : ℝ))
          0 E).prod * fockWeight (slabModePhase spin fun v ↦ (p.2 v : AddCircle r))) i i'
    let z : ℂ :=
      ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) *
      ((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) : ℝ) : ℂ) *
      ∏ j, cexp ((inner ℝ (δ j) (linkRead 1 (s j) fun b ↦
        coboundary e' 0 (fun v ↦ (AddCircle.equivIco r 0 (bph v) : ℝ))
          ⟨φ b.site, b.dirs⟩) : ℝ) * I)
    let T := fun j ↦ Lp.twistedOp volume
      (Lp.regularizedDensity (t j) (Q j) (lam j) (a j) (δ j))
      (sliceElectric (k := 0 + 1) e' (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Fact.out
        (linkExtension φ (s j)))
      (-(2 * Real.pi)⁻¹ • linkRead 1 (s j) fun b ↦ β ⟨φ b.site, b.dirs⟩)
    let T' := Lp.twistedOp volume
      (fun v : EuclideanSpace ℝ S' ↦
        Matrix.gaussianKernel ((1 / 2 : ℝ) • (1 : Matrix S' S' ℝ)) 0 (-v).ofLp)
      (sliceElectric (k := 0 + 1) e' (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Fact.out
        (linkExtension φ s'))
      (-(2 * Real.pi)⁻¹ • linkRead 1 s' fun b ↦ β ⟨φ b.site, b.dirs⟩)
    transferOp (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
      (volume : Measure (Configuration e' r (0 + 1)))
      (sliceInsIntegrand e' r N b b' fun x ξ x' ↦ Matrix.of fun i i' ↦
        cfibreDensity e' r 1 (h (x, ξ) i i')
          (x' - x - realShift e' r 1 (coboundary e' 0 ξ))) =
      z • sliceInsertionSandwich (k := 0) Fact.out b b' hN hNC η
        (((l.map fun j ↦
          slicePhase (k := 0) e' (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Fact.out φ (s j) (δ j) *
          Lp.fibreMatrix (μ := (volume : Measure (Configuration e' r (0 + 1)))) (F j) *
          T j).prod ∘L T') ∘L
            sliceGaugeProjection e' r 0 (Finset (SlabIndex spin n Y ×ₗ Fin 2))
              Fact.out (slabCharge spin)) := by
  intro φ s k F h z T T'
  have hr : 0 < r := Fact.out
  have hφ (x) (i) : φ (x + Pi.single i 1) = φ x + e' i := by
    simp [φ, map_add]
  have hproject := sliceInsertionW_eq_list_prod_comp_twistedOp
    (e := e') (k := 0) hr φ hφ hrq l hl s s' hg δ hδ F
    (fun j ↦ Lp.regularizedDensity (t j) (Q j) (lam j) (a j) (δ j))
    (fun j ↦ Lp.integrable_regularizedDensity (ht j) (hQ j) (lam j) (a j) (δ j))
    (fun v : EuclideanSpace ℝ S' ↦
      Matrix.gaussianKernel ((1 / 2 : ℝ) • (1 : Matrix S' S' ℝ)) 0 (-v).ofLp)
    ((EuclideanSpace.integrable_gaussianKernel
      (Matrix.PosDef.one.smul one_half_pos) (0 : S' → ℂ)).comp_neg)
    β (slabCharge spin)
  let H := fun E : CubicalCell Y (Fin n) 1 → ℝ ↦
    Matrix.gaussianKernel ((1 / 2 : ℝ) • (1 : Matrix S' S' ℝ)) 0
      (fun σ ↦ -E ⟨φ (s' σ).site, (s' σ).dirs⟩) *
    cexp (-((∑ b, β b * E b : ℝ) : ℂ) * I) *
    ∏ j, Lp.regularizedDensity (t j) (Q j) (lam j) (a j) (δ j)
      (linkRead 1 (s j) fun b ↦ E ⟨φ b.site, b.dirs⟩)
  have hscale := sliceInsertionW_smul (e := e') (k := 0) hr φ
    (fun σ : Sigma S ↦ s σ.1 σ.2) (WithLp.toLp 2 fun σ : Sigma S ↦ δ σ.1 σ.2)
    z (l.map F).prod H (slabCharge spin)
  have hsand := congrArg (fun A : Lp ℂ 2
      (sliceMeasure e' r (0 + 1) (Finset (SlabIndex spin n Y ×ₗ Fin 2))) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e' r (0 + 1) (Finset (SlabIndex spin n Y ×ₗ Fin 2))) ↦
    sliceInsertionSandwich (k := 0) hr b b' hN hNC η A) hscale
  have hscalar := sliceInsertionSandwich_smul (k := 0) hr b b' hN hNC η z
    (sliceInsertionW (k := 0) hr φ (fun σ : Sigma S ↦ s σ.1 σ.2)
      (WithLp.toLp 2 fun σ : Sigma S ↦ δ σ.1 σ.2) (l.map F).prod H (slabCharge spin))
  have hproduct := congrArg (fun A : Lp ℂ 2
      (sliceMeasure e' r (0 + 1) (Finset (SlabIndex spin n Y ×ₗ Fin 2))) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e' r (0 + 1) (Finset (SlabIndex spin n Y ×ₗ Fin 2))) ↦
    z • sliceInsertionSandwich (k := 0) hr b b' hN hNC η A) hproject
  exact (transferOp_sliceInsIntegrand_list_prod_regularizedKernel
    e' hrq l hl hev cl yJ hcl L s' hg t ht Q hQ lam a δ hδ M hM
    lo hi hs Ā η hĀ bph β N hN hNC b b').trans
      (hsand.trans (hscalar.trans hproduct))

/-- The half-time twisted slice heat is the square of its quarter-time operator. -/
theorem twistedOp_sliceElectric_gaussianKernel_half
    {X ι K S : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Finite K]
    [Fintype S] [DecidableEq S] {e : ι → X} {r : ℝ} {k : ℕ}
    (hr : 0 < r) (L : EuclideanSpace ℝ S →ₗ[ℝ] CubicalCell X ι k → ℝ)
    (ξ : EuclideanSpace ℝ S) :
    Lp.twistedOp volume (fun v : EuclideanSpace ℝ S ↦
        Matrix.gaussianKernel ((1 / 2 : ℝ) • (1 : Matrix S S ℝ)) 0 v.ofLp)
      (sliceElectric e K hr L) ξ =
      (Lp.twistedOp volume (fun v : EuclideanSpace ℝ S ↦
        Matrix.gaussianKernel ((1 / 4 : ℝ) • (1 : Matrix S S ℝ)) 0 v.ofLp)
        (sliceElectric e K hr L) ξ) ^ 2 := by
  have h := Lp.twistedOp_gaussianKernel_add
    (sliceElectric_add (e := e) (I := K) (L := L) hr)
    (norm_sliceElectric_le (e := e) (I := K) (L := L) hr)
    (stronglyMeasurable_inner_sliceElectric (e := e) (I := K) (L := L) hr)
    (Matrix.PosDef.one.smul (show (0 : ℝ) < 1 / 4 by norm_num))
    (Matrix.PosDef.one.smul (show (0 : ℝ) < 1 / 4 by norm_num))
    (0 : S → ℂ) 0 ξ
  simpa only [← add_smul, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
    add_zero, pow_two, ContinuousLinearMap.mul_def] using h

end AbelianGauge
